"""Normal form for the cells M(n, n+1) over F2 and its tests.

Lemma (measured in orbits.py): the symmetry group H of M(n, n+1) over F2 (2^(n-1) elements, same matrix on u and v)
keeps the top coordinate of every u and v vector and acts simply transitively on the u vectors with top coordinate 1.
Together with the swap of u and v (the tensor is symmetric in its two inputs):

  every scheme is equivalent to one with N_u <= N_v; if N_u >= 1, also to one in which term 0 has
  u_0 = (0, ..., 0, 1), with the same N_u and N_v. The other terms may be sorted.

Formula: own encoding (formal-sat/enc.py) without its term order, plus the order on terms 1..r-1, plus the pin of
u_0, plus the case N_u = K and N_v >= K.

Modes:  plant   held scheme and its 2 * |H| images, normalised in every possible way, must satisfy the formula
        equiv   per case K: pinned and unpinned formula must have the same answer
        run     cases K = 0..r of one cell and rank, pinned or not, plain cadical with a time cap
"""
from __future__ import annotations
import argparse, itertools, json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

EXP = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(EXP, "untergrenzen-leiter"))
sys.path.insert(0, os.path.join(EXP, "muster-schemata", "M1-symmetrie"))
import leiter, falltest          # noqa: E402
import m1lib as L, mgroup as G   # noqa: E402
enc = leiter.enc
HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, "work")


def lex_from(cnf, U, V, W, first: int) -> None:
    """Same order clauses as enc.build, for the terms first..r-1 only."""
    for t in range(first, len(U) - 1):
        x = U[t] + V[t] + W[t]; y = U[t + 1] + V[t + 1] + W[t + 1]; eq = enc.T_
        for a, b in zip(x, y):
            cnf.add(cnf.neg(eq), -a, b)
            nxt = cnf.new(); cnf.add(cnf.neg(eq), a, b, nxt); cnf.add(cnf.neg(eq), -a, -b, nxt); eq = nxt


def build(n: int, r: int, K, pin: bool, swap: bool = True):
    """K None: no case. pin needs K >= 1."""
    T, m = enc.tensor("M", n, n + 1)
    use_pin = pin and K is not None and K >= 1
    cnf, U, V, W = enc.build(T, m, r, lex=not use_pin)
    if use_pin:
        lex_from(cnf, U, V, W, 1)
        for i in range(n):
            cnf.add(U[0][i] if i == n - 1 else -U[0][i])
    if K is not None:
        cu = falltest.count_ge(cnf, [U[t][n - 1] for t in range(r)], r)
        cnf.add(cu[K])
        if K < r:
            cnf.add(cnf.neg(cu[K + 1]))
        if swap:
            cnf.add(falltest.count_ge(cnf, [V[t][n - 1] for t in range(r)], r)[K])
    return cnf, U, V, W


def solve(path: str, cap: int) -> dict:
    t0 = time.time()
    out = subprocess.run(["nice", "-n", "19", "cadical", "-t", str(cap), path], capture_output=True, text=True).stdout
    st = "UNSAT" if "s UNSATISFIABLE" in out else "SAT" if "s SATISFIABLE" in out else "UNKNOWN"
    mt = re.search(r"total process time since initialization:\s+([0-9.]+)", out)
    model = {int(x) for ln in out.splitlines() if ln.startswith("v ") for x in ln.split()[1:] if x != "0"} if st == "SAT" else None
    return {"status": st, "cpu_s": float(mt.group(1)) if mt else None, "wall_s": round(time.time() - t0, 2), "model": model}


def group(n: int):
    cell = L.Cell(2, "M", n, n + 1)
    grp = G.mgroup(n, n + 1, 2)
    return cell, grp, [G.alpha_matrix(g["s"], g["p"], n, n + 1, 2) for g in grp]


def normal_forms(cell, grp, mats, terms):
    """All normalised versions of a scheme: swap if needed, then every term with top u coordinate 1 as term 0."""
    n = cell.n; top = tuple([0] * (n - 1) + [1])
    nu = sum(t[0][n - 1] for t in terms); nv = sum(t[1][n - 1] for t in terms)
    if nu > nv:
        terms = [(v, u, w) for u, v, w in terms]; nu, nv = nv, nu
    out = []
    for i, (u, _, _) in enumerate(terms):
        if u[n - 1] != 1:
            continue
        gi = [k for k, A in enumerate(mats) if tuple(L.vecmat(u, A, 2)) == top]
        assert len(gi) == 1, "group does not act simply transitively"
        new = [tuple(tuple(x) for x in t) for t in G.act_m(cell, terms, grp[gi[0]])]
        assert L.check(cell, new) and new[i][0] == top
        assert sum(t[0][n - 1] for t in new) == nu and sum(t[1][n - 1] for t in new) == nv, "boundary counts changed"
        rest = sorted(new[:i] + new[i + 1:], key=lambda t: t[0] + t[1] + t[2])
        out.append((nu, [new[i]] + rest))
    return nu, nv, out


def plant(a) -> None:
    os.makedirs(WORK, exist_ok=True)
    n = a.n; cell, grp, mats = group(n)
    sch = L.load(a.scheme, f"F2:M{n}_{n + 1}")
    base = [tuple(tuple(x) for x in t) for t in sch.terms]
    assert L.check(cell, base)
    r = len(base)
    images = []
    for g in grp:
        for sw in (False, True):
            img = [tuple(tuple(x) for x in t) for t in G.act_m(cell, base, g, swap=sw)]
            assert L.check(cell, img), "group element is not a symmetry"
            images.append(img)
    print(f"M({n},{n + 1}) rank {r}: {len(images)} images of the held scheme, all valid", flush=True)
    forms = {}
    for img in images:
        nu, nv, nf = normal_forms(cell, grp, mats, img)
        for K, terms in nf:
            forms[(K, tuple(terms))] = terms
    print(f"distinct normal forms: {len(forms)}; cases K: {sorted({k for k, _ in forms})}", flush=True)
    built = {}
    ok = bad = 0
    for (K, _), terms in sorted(forms.items()):
        if K not in built:
            built[K] = build(n, r, K, True)
        cnf, U, V, W = built[K]
        extra = []
        for t, (u, v, w) in enumerate(terms):
            extra += [[U[t][i] if u[i] else -U[t][i]] for i in range(n)]
            extra += [[V[t][i] if v[i] else -V[t][i]] for i in range(n)]
            extra += [[W[t][i] if w[i] else -W[t][i]] for i in range(n + 1)]
        path = os.path.join(WORK, f"plant_{n}_{os.getpid()}.cnf"); cnf.write(path, extra)
        st = solve(path, 60)["status"]
        ok += st == "SAT"; bad += st != "SAT"
    # negative control: a normal form with one flipped w bit must be rejected
    (K, _), terms = sorted(forms.items())[0]
    cnf, U, V, W = built[K]
    extra = []
    for t, (u, v, w) in enumerate(terms):
        w = tuple(1 - x if (t == 1 and i == 0) else x for i, x in enumerate(w))
        extra += [[U[t][i] if u[i] else -U[t][i]] for i in range(n)] + [[V[t][i] if v[i] else -V[t][i]] for i in range(n)]
        extra += [[W[t][i] if w[i] else -W[t][i]] for i in range(n + 1)]
    path = os.path.join(WORK, f"plant_{n}_{os.getpid()}.cnf"); cnf.write(path, extra)
    neg = solve(path, 60)["status"]
    print(json.dumps({"test": "plant", "cell": f"M{n}_{n + 1}", "rank": r, "normal_forms": len(forms), "accepted": ok,
                      "rejected": bad, "negative_control_flipped_bit": neg}), flush=True)


def decode(model, U, V, W):
    val = lambda x: 1 if x in model else 0
    return [(tuple(val(x) for x in U[t]), tuple(val(x) for x in V[t]), tuple(val(x) for x in W[t])) for t in range(len(U))]


def one_case(n, r, K, pin, cap, tag, certify=False):
    cnf, U, V, W = build(n, r, K, pin)
    path = os.path.join(WORK, f"M{n}_{n + 1}_r{r}_K{K}_{'pin' if pin else 'nopin'}_{tag}.cnf"); cnf.write(path)
    if certify:
        chk = leiter.check_unsat(path, cap)
        return {"cell": f"M{n}_{n + 1}", "r": r, "K": K, "pin": pin, "vars": cnf.n, "clauses": len(cnf.cl), "cap": cap, "mode": "certify",
                "status": chk["cadical"], "cpu_s": chk.get("cadical_s"), "check": chk, "time": time.strftime("%H:%M:%S")}
    res = solve(path, cap)
    rec = {"cell": f"M{n}_{n + 1}", "r": r, "K": K, "pin": pin, "vars": cnf.n, "clauses": len(cnf.cl), "cap": cap,
           "status": res["status"], "cpu_s": res["cpu_s"], "wall_s": res["wall_s"], "time": time.strftime("%H:%M:%S")}
    if res["status"] == "SAT":
        terms = decode(res["model"], U, V, W)
        rec["model_valid"] = L.check(L.Cell(2, "M", n, n + 1), terms)
        if pin and K >= 1:
            rec["model_pinned"] = terms[0][0] == tuple([0] * (n - 1) + [1])
    os.remove(path)
    return rec


def equiv(a) -> None:
    os.makedirs(WORK, exist_ok=True)
    jobs = [(K, pin) for K in range(0, a.r + 1) for pin in (False, True)]
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        recs = list(pool.map(lambda j: one_case(a.n, a.r, j[0], j[1], a.cap, "eq"), jobs))
    by = {(x["K"], x["pin"]): x for x in recs}
    same = diff = undec = 0
    for K in range(0, a.r + 1):
        p, q = by[(K, False)], by[(K, True)]
        with open(os.path.join(HERE, a.log), "a") as fh:
            fh.write(json.dumps({"test": "equiv", "cell": p["cell"], "r": a.r, "K": K, "nopin": p["status"], "pin": q["status"],
                                 "nopin_cpu_s": p["cpu_s"], "pin_cpu_s": q["cpu_s"], "nopin_model_valid": p.get("model_valid"),
                                 "pin_model_valid": q.get("model_valid"), "pin_model_pinned": q.get("model_pinned")}) + "\n")
        if "UNKNOWN" in (p["status"], q["status"]): undec += 1
        elif p["status"] == q["status"]: same += 1
        else: diff += 1; print("CONTRADICTION", K, p["status"], q["status"], flush=True)
    bad_models = sum(x.get("model_valid") is False or x.get("model_pinned") is False for x in recs)
    print(json.dumps({"test": "equiv", "cell": f"M{a.n}_{a.n + 1}", "r": a.r, "cases": a.r + 1, "same": same, "contradictions": diff,
                      "undecided": undec, "sat_cases": sum(by[(K, True)]["status"] == "SAT" for K in range(a.r + 1)), "bad_models": bad_models,
                      "cpu_nopin": round(sum(by[(K, False)]["cpu_s"] or 0 for K in range(a.r + 1)), 2),
                      "cpu_pin": round(sum(by[(K, True)]["cpu_s"] or 0 for K in range(a.r + 1)), 2)}), flush=True)


def run(a) -> None:
    os.makedirs(WORK, exist_ok=True)
    ks = list(range(0, a.r + 1))
    def one(K):
        rec = one_case(a.n, a.r, K, a.pin, a.cap, "cert" if a.certify else "run", a.certify)
        with open(os.path.join(HERE, a.log), "a") as fh:
            fh.write(json.dumps(rec) + "\n")
        print(json.dumps({k: rec[k] for k in ("cell", "r", "K", "pin", "status", "cpu_s")}), flush=True)
        return rec
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        recs = list(pool.map(one, ks))
    print(json.dumps({"summary": f"M{a.n}_{a.n + 1}_r{a.r}", "pin": a.pin, "cases": len(recs), "closed": sum(x["status"] == "UNSAT" for x in recs),
                      "sat": sum(x["status"] == "SAT" for x in recs), "open": [x["K"] for x in recs if x["status"] == "UNKNOWN"],
                      "sum_cpu_s": round(sum(x["cpu_s"] or 0 for x in recs), 1),
                      "checked": sum(bool(x.get("check", {}).get("ok")) for x in recs) if a.certify else None}), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=["plant", "equiv", "run"]); ap.add_argument("n", type=int)
    ap.add_argument("--r", type=int); ap.add_argument("--scheme"); ap.add_argument("--pin", action="store_true")
    ap.add_argument("--certify", action="store_true"); ap.add_argument("--cap", type=int, default=600); ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--log", default="nf.jsonl")
    a = ap.parse_args()
    {"plant": plant, "equiv": equiv, "run": run}[a.mode](a)
