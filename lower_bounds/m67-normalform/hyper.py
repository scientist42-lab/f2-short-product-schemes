"""Substitution step without any group, for any cell over F2:

  rank(cell) >= 1 + min over the 2^(n-1) hyperplanes H = {a' + l(a') x^(n-1)} of rank(cell restricted to H x V_n),

because some term has u_t(x^(n-1)) = 1 (x^(n-1) * b is not identically 0) and restricting a to the kernel of u_t,
which is one of these hyperplanes, removes that term. Runs the reduced tensors at rank r (plain cadical or --certify)."""
from __future__ import annotations
import argparse, json, os, sys, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nf, subst
from nf import enc, leiter
HERE = os.path.dirname(os.path.abspath(__file__)); WORK = os.path.join(HERE, "work")


def reduced(fam: str, n: int, l, form):
    T, m = enc.tensor(fam, n, l)
    rows = []
    for i in range(n - 1):
        rows.append([T[i][j] ^ (T[n - 1][j] if form[i] else 0) for j in range(n)])
    return rows, m


def main(a) -> None:
    os.makedirs(WORK, exist_ok=True)
    name = f"F2_{a.fam}{a.n}" + (f"_{a.l}" if a.l else "")
    forms = [tuple(x >> j & 1 for j in range(a.n - 1)) for x in range(2 ** (a.n - 1))]
    if a.only is not None:
        forms = [f for f in forms if "".join(map(str, f)) in a.only.split(",")]
    def one(lf):
        T, m = reduced(a.fam, a.n, a.l, lf); tag = "".join(map(str, lf))
        cnf, U, V, W = enc.build(T, m, a.r)
        path = os.path.join(WORK, f"{name}_hyp_l{tag}_r{a.r}.cnf"); cnf.write(path)
        rec = {"cell": name, "l": tag, "r": a.r, "vars": cnf.n, "clauses": len(cnf.cl), "cap": a.cap, "time": time.strftime("%H:%M:%S")}
        if a.certify:
            chk = leiter.check_unsat(path, a.cap); rec.update({"status": chk["cadical"], "cpu_s": chk.get("cadical_s"), "check": chk})
        else:
            res = nf.solve(path, a.cap); rec.update({"status": res["status"], "cpu_s": res["cpu_s"]})
            if res["status"] == "SAT":
                terms = nf.decode(res["model"], U, V, W); acc = [[0] * len(T[0]) for _ in T]
                for u, v, w in terms:
                    wm = sum(b << k for k, b in enumerate(w))
                    for i in range(len(T)):
                        for j in range(len(T[0])):
                            if u[i] and v[j]: acc[i][j] ^= wm
                rec["model_valid"] = acc == T
            os.remove(path)
        with open(os.path.join(HERE, a.log), "a") as fh: fh.write(json.dumps(rec) + "\n")
        print(json.dumps({k: rec.get(k) for k in ("cell", "l", "r", "status", "cpu_s", "model_valid")}), flush=True)
        return rec
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        recs = list(pool.map(one, forms))
    print(json.dumps({"summary": f"{name} hyperplanes, reduced rank {a.r}", "forms": len(recs), "unsat": sum(x["status"] == "UNSAT" for x in recs),
                      "sat": [x["l"] for x in recs if x["status"] == "SAT"], "open": [x["l"] for x in recs if x["status"] == "UNKNOWN"],
                      "checked": sum(bool(x.get("check", {}).get("ok")) for x in recs) if a.certify else None}), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("fam"); ap.add_argument("n", type=int); ap.add_argument("--l", type=int); ap.add_argument("--r", type=int, required=True)
    ap.add_argument("--only"); ap.add_argument("--cap", type=int, default=600); ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--certify", action="store_true"); ap.add_argument("--log", default="hyper.jsonl")
    main(ap.parse_args())
