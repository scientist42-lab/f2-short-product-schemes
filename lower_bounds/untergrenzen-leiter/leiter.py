"""Lower-bound ladder: cheap necessary conditions first, the full SAT formula last; every result is checked
before it reaches the table (own_bounds.json).

Steps for "does cell X have a scheme of rank r?" (each step can only answer "no" or "do not know"):
  lp    rank-profile LP with exact dual certificate (F2 and F3), milliseconds
  u, w  one-factor code condition as SAT (F2): only the u (or w) vectors, with
        #{t : x_t . z = 1} >= rank of the slice of z, terms sorted. A relaxation: UNSAT here means no scheme.
  full  tensor equations plus implied constraints (formal-sat/enc.py), F2
Before a one-factor step runs, the ledger sackgassen.json is asked: a side with a checked witness at some rank
can never exclude that rank or a higher one (skipped), and an attempt that stayed open is repeated only with a
larger time limit. Every one-factor run writes its outcome back to the ledger.
Standard check of an UNSAT answer: cadical with LRAT proof, two independently written LRAT checkers,
cryptominisat5 as second solver, and the held scheme of the cell planted into the same generator at the held rank
(must be accepted, otherwise the generator excludes valid schemes). A failed check is reported and nothing is written.
"""
from __future__ import annotations

import argparse, ast, hashlib, json, os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
EXP = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(EXP, "formal-sat"))
sys.path.insert(0, os.path.join(EXP, "rangprofil-lp"))
import enc  # noqa: E402
import rp_lp  # noqa: E402
sackgassen = None

TABLE = os.path.join(EXP, "..", "table.json")
OWN = os.path.join(EXP, "tabelle-schliessen", "own_bounds.json")
CHK_A = os.path.join(EXP, "formal-sat", "checkers", "lrat_checker_a.py")
CHK_B = os.path.join(EXP, "formal-sat", "checkers", "lrat_checker_b.py")
WORK = os.path.join(HERE, "work")
LOG = os.path.join(HERE, "leiter.jsonl")


def sha(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for blk in iter(lambda: fh.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def slices(T: list, m: int, side: str, z: int) -> list:
    """Rows of the slice matrix of z on one side (bitmasks)."""
    na, nb = len(T), len(T[0])
    if side == "u":
        out = []
        for j in range(nb):
            acc = 0
            for i in range(na):
                if z >> i & 1:
                    acc ^= T[i][j]
            out.append(acc)
        return out
    return [sum(enc.par(T[i][j] & z) << j for j in range(nb)) for i in range(na)]


def build_oneside(T: list, m: int, r: int, side: str):
    """CNF: r vectors x_t with #{t : x_t . z = 1} >= rank(slice of z) for all z != 0, rows sorted."""
    dim = len(T) if side == "u" else m
    cnf = enc.CNF()
    X = [[cnf.new() for _ in range(dim)] for _ in range(r)]
    for t in range(r - 1):
        eq = enc.T_
        for a, b in zip(X[t], X[t + 1]):
            cnf.add(cnf.neg(eq), -a, b)
            nxt = cnf.new()
            cnf.add(cnf.neg(eq), a, b, nxt)
            cnf.add(cnf.neg(eq), -a, -b, nxt)
            eq = nxt
    P = []
    for t in range(r):
        row = [enc.F_] * (1 << dim)
        for x in range(1, 1 << dim):
            low = (x & -x).bit_length() - 1
            row[x] = cnf.xor2(row[x & (x - 1)], X[t][low])
        P.append(row)
    for z in range(1, 1 << dim):
        d = enc.rank_rows(slices(T, m, side, z))
        if d == 0:
            continue
        s = [enc.T_] + [enc.F_] * d
        for t in range(r):
            s = [enc.T_] + [cnf.or2(s[j], cnf.and2(P[t][z], s[j - 1])) for j in range(1, d + 1)]
        cnf.add(s[d])
    return cnf, X


def generate(cell: dict, r: int, method: str):
    """Return (cnf, variable blocks) for one method; blocks = dict side -> matrix of variables."""
    T, m = enc.tensor(cell["fam"], cell["n"], cell["l"])
    if method in ("u", "w"):
        cnf, X = build_oneside(T, m, r, method)
        return T, m, cnf, {method: X}
    cnf, U, V, W = enc.build(T, m, r)
    return T, m, cnf, {"u": U, "v": V, "w": W}


def plant(cell: dict, method: str, tag: str) -> dict:
    """Plant the held scheme at the held rank into the generator of this method; it must stay satisfiable."""
    d = json.load(open(cell["held_file"]))
    bits = lambda rows: [sum((x & 1) << i for i, x in enumerate(row)) for row in rows]
    u, v, w = bits(d["u"]), bits(d["v"]), bits(d["w"])
    T, m, cnf, blocks = generate(cell, len(u), method)
    assert enc.valid(T, m, u, v, w), "held scheme invalid"
    n = cell["n"]
    key = {"u": lambda x: [x[0] >> i & 1 for i in range(n)],
           "w": lambda x: [x[2] >> i & 1 for i in range(m)]}.get(
               method, lambda x: [x[0] >> i & 1 for i in range(n)] + [x[1] >> i & 1 for i in range(n)]
               + [x[2] >> i & 1 for i in range(m)])
    rows = sorted(zip(u, v, w), key=key)
    extra = []
    for t, trip in enumerate(rows):
        for side, idx in (("u", 0), ("v", 1), ("w", 2)):
            if side in blocks:
                extra += [[var if trip[idx] >> i & 1 else -var] for i, var in enumerate(blocks[side][t])]
    path = os.path.join(WORK, tag + ".plant.cnf")
    cnf.write(path, extra)
    st, wall, _ = enc.run(path, 120)
    os.remove(path)
    return {"planted_rank": len(u), "status": st, "ok": st == "SAT"}


def check_unsat(path: str, cap: int, keep_model: bool = False) -> dict:
    """Standard check of an UNSAT answer. Returns a record with ok True only if every part agrees.

    With keep_model a SAT answer carries the set of true variables under "model" (not JSON serialisable).
    """
    rec: dict = {"sha256": sha(path)}
    lrat = path + ".lrat"
    t0 = time.time()
    out = subprocess.run(["nice", "-n", "19", "cadical", "--lrat", "--no-binary", "-t", str(cap), path, lrat],
                         capture_output=True, text=True).stdout
    rec["cadical"] = "UNSAT" if "s UNSATISFIABLE" in out else "SAT" if "s SATISFIABLE" in out else "UNKNOWN"
    rec["cadical_s"] = round(time.time() - t0, 2)
    if rec["cadical"] != "UNSAT":
        rec["ok"] = False
        if rec["cadical"] == "SAT" and keep_model:       # for the dead-end ledger, removed before logging
            rec["model"] = {int(x) for ln in out.splitlines() if ln.startswith("v ") for x in ln[2:].split() if int(x) > 0}
        if os.path.exists(lrat):
            os.remove(lrat)
        return rec
    a = subprocess.run(["nice", "-n", "19", sys.executable, "-I", "-B", CHK_A, path, lrat], capture_output=True, text=True)
    b = subprocess.run(["nice", "-n", "19", sys.executable, "-I", "-B", CHK_B, path, lrat], capture_output=True, text=True)
    rec["checker_a"] = a.returncode == 0 and "VERIFIED" in a.stdout
    rec["checker_b"] = b.returncode == 0 and "LRAT VERIFIED" in b.stdout
    rec["lrat_bytes"] = os.path.getsize(lrat)
    os.remove(lrat)
    t0 = time.time()
    c = subprocess.run(["nice", "-n", "19", "cryptominisat5", "--verb", "0", "--threads", "1", "--maxtime",
                        str(max(cap, 60) * 4), path], capture_output=True, text=True).stdout
    rec["cms"] = "UNSAT" if "s UNSATISFIABLE" in c else "SAT" if "s SATISFIABLE" in c else "UNKNOWN"
    rec["cms_s"] = round(time.time() - t0, 2)
    # a second solver that times out does not refute; a second solver that says SAT does
    rec["ok"] = bool(rec["checker_a"] and rec["checker_b"] and rec["cms"] != "SAT")
    rec["second_solver_agrees"] = rec["cms"] == "UNSAT"
    return rec


def load_cells(only: list, max_n: int, min_n: int = 2, field: str = "") -> list:
    rows = json.load(open(TABLE))["rows"]
    out = []
    for x in rows:
        if x["status"] != "offen" or not min_n <= int(x["n"]) <= max_n or (field and x["field"] != field):
            continue
        if only and x["cell"] not in only:
            continue
        held = x.get("held") or x.get("held_unnamed")
        if isinstance(held, str):
            held = ast.literal_eval(held)
        if not held:
            continue
        l = x.get("l")
        l = int(l) if l not in (None, "", "None") else None
        hf = held.get("copy") or held.get("source")
        out.append({"cell": x["cell"], "q": int(x["field"][1]), "fam": x["family"], "n": int(x["n"]), "l": l,
                    "lb": x["lb_used"], "held": held["rank"],
                    "held_file": os.path.join(os.path.dirname(EXP), hf) if hf and not os.path.isabs(hf) else hf})
    return out


def write_bound(entry: dict) -> None:
    """Append one checked bound to the interface file (lock, so parallel ladders do not lose entries)."""
    import fcntl
    with open(OWN + ".lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        data = json.load(open(OWN, encoding="utf-8"))
        if any(e["cell"] == entry["cell"] and e["lb"] == entry["lb"] and e["kind"] == entry["kind"]
               for e in data["entries"]):
            return
        data["entries"].append(entry)
        tmp = OWN + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=1, ensure_ascii=False)
        os.replace(tmp, OWN)


def climb(cell: dict, caps: dict, methods: list, write: bool) -> None:
    """Raise the lower bound of one cell step by step until no method decides the next rank."""
    r = cell["lb"]                                       # question: is rank r impossible? then lb = r + 1
    while r < cell["held"]:
        decided = None
        for method in methods:
            rec = {"cell": cell["cell"], "r": r, "method": method, "time": time.strftime("%H:%M:%S")}
            if method == "lp":
                prof = rp_lp.profile(cell["fam"], cell["n"], cell["l"], cell["q"])
                c = rp_lp.certificate(prof, cell["n"], r, cell["q"])
                rec["status"] = "UNSAT" if c is not None else "UNKNOWN"
                if c is not None:
                    rec["cert_bound"] = str(c)
                    decided = {"kind": "lp", "src": f"Code-Schranke Rangprofil-LP, Rang {r} ausgeschlossen (exaktes "
                               "Zertifikat, untergrenzen-leiter)", "cert": {"excluded_r": r, "cert_bound": str(c),
                                                                           "total": cell["q"] ** cell["n"] - 1}}
            elif cell["q"] == 2:
                known = sackgassen.lookup(cell["cell"], method, r, caps[method]) if (sackgassen is not None and method in ("u", "w")) else None
                if known:                                # dead end or open attempt with at least this time limit
                    rec["status"] = "SKIP_" + known[0].upper()
                    rec["ledger"] = {k: known[1][k] for k in ("from_r", "r", "cap_s", "src", "time") if k in known[1]}
                    with open(LOG, "a", encoding="utf-8") as fh:
                        fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
                    print(json.dumps({k: rec[k] for k in ("cell", "r", "method", "status")}), flush=True)
                    continue
                tag = f"{cell['cell'].replace(':', '_')}_r{r}_{method}"
                T, m, cnf, blocks = generate(cell, r, method)
                path = os.path.join(WORK, tag + ".cnf")
                cnf.write(path)
                rec.update({"vars": cnf.n, "clauses": len(cnf.cl)})
                chk = check_unsat(path, caps[method], keep_model=True)
                model = chk.pop("model", None)
                rec["status"] = chk["cadical"]
                rec["check"] = chk
                if sackgassen is not None and method in ("u", "w"):
                    if chk["cadical"] == "SAT":
                        xs = sackgassen.witness_from_model(blocks[method], model)
                        rec["dead_end_stored"] = sackgassen.add_exhausted(cell, method, r, xs, "leiter.py")
                    elif chk["cadical"] == "UNKNOWN":
                        sackgassen.add_open(cell, method, r, caps[method], "leiter.py")
                    elif chk["cadical"] == "UNSAT" and chk["ok"]:
                        sackgassen.resolve(cell["cell"], method, r)
                if chk["cadical"] == "UNSAT":
                    rec["plant"] = plant(cell, method, tag) if cell["held_file"] else {"ok": False, "status": "no file"}
                    if chk["ok"] and rec["plant"]["ok"]:
                        one = method in ("u", "w")
                        decided = {"kind": "sat-oneside" if one else "sat",
                                   "src": (f"SAT-Schranke: Rang {r} unloesbar (nur ein Faktor, Seite {method}: Gewicht >= "
                                           "Scheibenrang; untergrenzen-leiter, LRAT von zwei Pruefern angenommen)" if one else
                                           f"SAT-Schranke: Rang {r} unloesbar (eigene Kodierung formal-sat/enc.py, "
                                           "untergrenzen-leiter, LRAT von zwei Pruefern angenommen)"),
                                   "cert": {"excluded_r": r, "method": method, "sha256": chk["sha256"],
                                            "cadical_s": chk["cadical_s"], "cms": chk["cms"], "cms_s": chk["cms_s"],
                                            "planted": rec["plant"]}}
                    else:
                        rec["status"] = "UNSAT_CHECK_FAILED"
                os.remove(path)
            else:
                continue
            with open(LOG, "a", encoding="utf-8") as fh:
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
            print(json.dumps({k: rec[k] for k in ("cell", "r", "method", "status")}), flush=True)
            if decided:
                break
        if not decided:
            return
        r += 1
        if write:
            write_bound({"cell": cell["cell"], "lb": r, **decided})


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cells", default="", help="comma list like F2:T6,F2:M6_7; empty = all open cells")
    ap.add_argument("--max-n", type=int, default=6)
    ap.add_argument("--min-n", type=int, default=2)
    ap.add_argument("--field", default="", help="F2 or F3; empty = both")
    ap.add_argument("--max-w", type=int, default=12, help="skip the w side above this output dimension")
    ap.add_argument("--methods", default="lp,u,w,full")
    ap.add_argument("--cap-one", type=int, default=120, help="seconds for a one-factor formula")
    ap.add_argument("--cap-full", type=int, default=300, help="seconds for the full formula")
    ap.add_argument("--write", action="store_true", help="write checked bounds to own_bounds.json")
    a = ap.parse_args()
    os.makedirs(WORK, exist_ok=True)
    caps = {"u": a.cap_one, "w": a.cap_one, "full": a.cap_full}
    for cell in load_cells([c for c in a.cells.split(",") if c], a.max_n, a.min_n, a.field):
        m = {"P": 2 * cell["n"] - 1, "M": cell["l"]}.get(cell["fam"], cell["n"])
        # the w side repeats the u side for T, C (same rank structure); it adds something for P and M only
        methods = [x for x in a.methods.split(",") if x != "w" or (cell["fam"] in ("P", "M") and m <= a.max_w)]
        climb(cell, caps, methods, a.write)
    print("done", flush=True)
