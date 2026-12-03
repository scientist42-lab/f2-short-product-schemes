"""F3 version of the one-step substitution for the cells M(n, n+1): group check on the tensor, then SAT on the
reduced tensor (a of degree < n-1, b of degree < n, n+1 outputs) with the F3 encoding formal-sat/enc3.py.

rank(M(n, n+1)) >= 1 + rank(reduced tensor), if the symmetry group reaches every u vector with nonzero top
coordinate from (0, ..., 0, 1) up to sign (a sign of u can be moved into w)."""
from __future__ import annotations
import argparse, itertools, json, os, sys, time
EXP = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(EXP, "untergrenzen-leiter")); sys.path.insert(0, os.path.join(EXP, "formal-sat"))
sys.path.insert(0, os.path.join(EXP, "muster-schemata", "M1-symmetrie"))
import leiter, enc as E, enc3   # noqa: E402
import m1lib as L, mgroup as G  # noqa: E402
HERE = os.path.dirname(os.path.abspath(__file__)); WORK = os.path.join(HERE, "work")


def pmul(a, b, m):
    c = [0] * m
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y and i + j < m: c[i + j] = (c[i + j] + x * y) % 3
    return c


def check_group(n: int) -> None:
    m = n + 1
    grp = G.mgroup(n, m, 3)
    ok = 0; orbit = set()
    top = tuple([0] * (n - 1) + [1])
    for g in grp:
        A = G.alpha_matrix(g["s"], g["p"], n, m, 3); B = G.alpha_matrix(g["s"], g["q"], n, m, 3)
        img = lambda M, j: [M[r][j] for r in range(n)]
        gamma = {}; good = True
        for i in range(n):
            for j in range(n):
                val = pmul(img(A, i), img(B, j), m); k = i + j
                if k >= m: good &= not any(val)
                elif k in gamma: good &= gamma[k] == val
                else: gamma[k] = val
        good &= enc3.rank3([[gamma[k][i] for k in range(m)] for i in range(m)]) == m
        ok += good
        u = tuple(L.vecmat(top, A, 3)); orbit.add(u); orbit.add(tuple((-x) % 3 for x in u))
    want = {x for x in itertools.product(range(3), repeat=n) if x[n - 1]}
    print(json.dumps({"test": "group", "cell": f"F3:M{n}_{m}", "elements": len(grp), "symmetries_checked_on_tensor": ok,
                      "orbit_of_top_form_with_signs": len(orbit), "forms_with_nonzero_top": len(want), "transitive": orbit == want}), flush=True)


def run_one(a) -> None:
    os.makedirs(WORK, exist_ok=True)
    n = a.n; T, m = enc3.tensor3("M", n, n + 1)
    A = [[int(i == p) for p in range(n)] for i in range(n - 1)]; B = [[int(j == q) for q in range(n)] for j in range(n)]
    R = enc3.restrict(T, A, B)
    cnf, U, V, W = enc3.build(R, a.r)
    path = os.path.join(WORK, f"F3_M{n}_{m}_sub1_r{a.r}.cnf"); cnf.write(path)
    rec = {"cell": f"F3:M{n}_{m}", "step": 1, "r": a.r, "vars": cnf.n, "clauses": len(cnf.cl), "cap": a.cap, "time": time.strftime("%H:%M:%S")}
    if a.certify:
        chk = leiter.check_unsat(path, a.cap); rec.update({"status": chk["cadical"], "check": chk})
    else:
        st, wall, model = E.run(path, a.cap); rec.update({"status": st, "wall_s": round(wall, 2)})
        if st == "SAT": rec["model_valid"] = enc3.valid(R, enc3.decode(model, U, V, W))
    with open(os.path.join(HERE, a.log), "a") as fh: fh.write(json.dumps(rec) + "\n")
    print(json.dumps(rec)[:420], flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=["group", "one"]); ap.add_argument("n", type=int); ap.add_argument("--r", type=int)
    ap.add_argument("--cap", type=int, default=600); ap.add_argument("--certify", action="store_true"); ap.add_argument("--log", default="subst3.jsonl")
    a = ap.parse_args()
    check_group(a.n) if a.mode == "group" else run_one(a)
