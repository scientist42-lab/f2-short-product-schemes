"""Substitution step for the cells M(n, n+1) over F2, with SAT on the reduced tensors.

Argument (rank r scheme sum_t (u_t.a)(v_t.b) w_t = a*b mod x^(n+1), a, b of degree < n):
 1. Some term has u_t(x^(n-1)) = 1, otherwise x^(n-1) * b would be 0 for all b. By the group lemma (orbits.py: the
    symmetry group acts transitively on the u vectors with top coordinate 1; every group element is checked here
    directly on the tensor) we may assume u_t = (0, ..., 0, 1). Restricting a to a_(n-1) = 0 kills this term:
    r - 1 terms compute the product on V_(n-1) x V_n.
 2. In that scheme some term has v_s(x^(n-1)) = 1, otherwise a * x^(n-1) would be 0 for all a in V_(n-1) (false, a = 1).
    Restricting b to the hyperplane H' = kernel of v_s kills it: r - 2 terms compute the product on V_(n-1) x H'.
    H' is one of the 2^(n-1) hyperplanes b_(n-1) = l(b_0..b_(n-2)).
 So rank(M(n, n+1)) >= 2 + min over the 2^(n-1) linear forms l of rank(R_l), with
    R_l(a, b') = a * (b' + l(b') x^(n-1)) mod x^(n+1),   a, b' of degree < n - 1.
 One step only: rank(M(n, n+1)) >= 1 + rank(product on V_(n-1) x V_n mod x^(n+1)).

Modes: group   direct check of the group elements on the tensor
       two     for every l: is R_l solvable at rank r? (plain cadical, or --certify for the standard check)
       one     the one-step tensor at rank r
"""
from __future__ import annotations
import argparse, json, os, sys, time
from concurrent.futures import ThreadPoolExecutor

EXP = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(EXP, "untergrenzen-leiter"))
sys.path.insert(0, os.path.join(EXP, "muster-schemata", "M1-symmetrie"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leiter                    # noqa: E402
import m1lib as L, mgroup as G   # noqa: E402
import nf                        # noqa: E402
enc = leiter.enc
HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, "work")


def mul_trunc(a: int, b: int, m: int) -> int:
    """Product of two F2 polynomials (bitmasks), lowest m coefficients."""
    c = 0
    i = 0
    while a >> i:
        if a >> i & 1:
            c ^= b << i
        i += 1
    return c & ((1 << m) - 1)


def restricted(n: int, l_form, two: bool):
    """T[i][j] = bitmask of outputs. a basis: x^i, i < n-1. b basis: x^j + l_j x^(n-1), j < n-1 (two) or x^j, j < n."""
    m = n + 1
    A = [1 << i for i in range(n - 1)]
    B = [(1 << j) | (l_form[j] << (n - 1)) for j in range(n - 1)] if two else [1 << j for j in range(n)]
    return [[mul_trunc(x, y, m) for y in B] for x in A], m


def check_group(n: int) -> None:
    """Every group element (A on a and on b) maps the tensor to itself up to an invertible map on the outputs."""
    m = n + 1
    grp = G.mgroup(n, m, 2)
    ok = 0
    for g in grp:
        A = G.alpha_matrix(g["s"], g["p"], n, m, 2); B = G.alpha_matrix(g["s"], g["q"], n, m, 2)
        img = lambda M, j: sum(M[r][j] << r for r in range(n))            # image of x^j as bitmask
        gamma = {}
        good = True
        for i in range(n):
            for j in range(n):
                val = mul_trunc(img(A, i), img(B, j), m)
                k = i + j
                if k >= m:
                    good &= val == 0
                elif k in gamma:
                    good &= gamma[k] == val
                else:
                    gamma[k] = val
        rows = [[gamma[k] >> i & 1 for k in range(m)] for i in range(m)]
        good &= L.rank_mod(rows, 2) == m
        ok += good
    top = tuple([0] * (n - 1) + [1])
    mats = [G.alpha_matrix(g["s"], g["p"], n, m, 2) for g in grp]
    orbit = {tuple(L.vecmat(top, A, 2)) for A in mats}
    print(json.dumps({"test": "group", "cell": f"M{n}_{m}", "elements": len(grp), "symmetries_checked_on_tensor": ok,
                      "orbit_of_top_form": len(orbit), "all_top_forms": len(orbit) == 2 ** (n - 1) and all(u[n - 1] == 1 for u in orbit)}), flush=True)


def run_two(a) -> None:
    os.makedirs(WORK, exist_ok=True)
    n = a.n
    forms = [tuple(x >> j & 1 for j in range(n - 1)) for x in range(2 ** (n - 1))]
    def one(lf):
        T, m = restricted(n, lf, True)
        cnf, U, V, W = enc.build(T, m, a.r)
        tag = "".join(map(str, lf))
        path = os.path.join(WORK, f"M{n}_{m}_sub2_l{tag}_r{a.r}.cnf"); cnf.write(path)
        rec = {"cell": f"M{n}_{m}", "step": 2, "l": tag, "r": a.r, "vars": cnf.n, "clauses": len(cnf.cl), "cap": a.cap, "time": time.strftime("%H:%M:%S")}
        if a.certify:
            chk = leiter.check_unsat(path, a.cap); rec.update({"status": chk["cadical"], "check": chk})
        else:
            res = nf.solve(path, a.cap); rec.update({"status": res["status"], "cpu_s": res["cpu_s"]})
            if res["status"] == "SAT":
                terms = nf.decode(res["model"], U, V, W)
                acc = [[0] * len(T[0]) for _ in T]
                for u, v, w in terms:
                    wm = sum(b << k for k, b in enumerate(w))
                    for i in range(len(T)):
                        for j in range(len(T[0])):
                            if u[i] and v[j]: acc[i][j] ^= wm
                rec["model_valid"] = acc == T
            os.remove(path)
        with open(os.path.join(HERE, a.log), "a") as fh:
            fh.write(json.dumps(rec) + "\n")
        print(json.dumps({k: rec.get(k) for k in ("cell", "l", "r", "status", "cpu_s", "model_valid")}), flush=True)
        return rec
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        recs = list(pool.map(one, forms))
    print(json.dumps({"summary": f"M{n}_{n + 1} two-step, reduced rank {a.r}", "forms": len(recs),
                      "unsat": sum(x["status"] == "UNSAT" for x in recs), "sat": [x["l"] for x in recs if x["status"] == "SAT"],
                      "open": [x["l"] for x in recs if x["status"] == "UNKNOWN"],
                      "checked": sum(bool(x.get("check", {}).get("ok")) for x in recs) if a.certify else None}), flush=True)


def run_one(a) -> None:
    os.makedirs(WORK, exist_ok=True)
    T, m = restricted(a.n, None, False)
    cnf, U, V, W = enc.build(T, m, a.r)
    path = os.path.join(WORK, f"M{a.n}_{m}_sub1_r{a.r}.cnf"); cnf.write(path)
    if a.certify:
        chk = leiter.check_unsat(path, a.cap); rec = {"status": chk["cadical"], "check": chk}
    else:
        res = nf.solve(path, a.cap); rec = {"status": res["status"], "cpu_s": res["cpu_s"]}
    rec.update({"cell": f"M{a.n}_{m}", "step": 1, "r": a.r, "vars": cnf.n, "clauses": len(cnf.cl), "cap": a.cap})
    with open(os.path.join(HERE, a.log), "a") as fh:
        fh.write(json.dumps(rec) + "\n")
    print(json.dumps(rec)[:400], flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=["group", "two", "one"]); ap.add_argument("n", type=int); ap.add_argument("--r", type=int)
    ap.add_argument("--cap", type=int, default=600); ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--certify", action="store_true"); ap.add_argument("--log", default="subst.jsonl")
    a = ap.parse_args()
    {"group": lambda a: check_group(a.n), "two": run_two, "one": run_one}[a.mode](a)
