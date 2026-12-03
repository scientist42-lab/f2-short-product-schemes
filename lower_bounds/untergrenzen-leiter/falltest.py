"""Case split test for SAT lower-bound formulas over F_2.

Split 'no scheme of rank r for the cell' into the cases N_u = K, K = 0..r, where N_u is the number of
terms whose u vector has a nonzero top coordinate. The cases are exhaustive and invariant under term
permutation, so the own encoding (formal-sat/enc.py, with its term order) stays valid inside each case.
With --swap the cell must be symmetric in u and v (families P, T, M, C): then N_u <= N_v may be assumed.

Modes:
  --timing  plain cadical on the unsplit formula and on every case; compares solver process time.
  --certify every case goes through the standard check (cadical with LRAT, two checkers, cryptominisat5);
            closed cases are appended to faelle.jsonl as lemmas with checksum.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leiter  # noqa: E402

enc = leiter.enc
HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, "work_faelle")


def count_ge(cnf, xs: list, kmax: int) -> list:
    """Literals s[j] <=> at least j of xs are true, j = 0..kmax."""
    s = [enc.T_] + [enc.F_] * kmax
    for x in xs:
        s = [enc.T_] + [cnf.or2(s[j], cnf.and2(x, s[j - 1])) for j in range(1, kmax + 1)]
    return s


def build_case(fam: str, n: int, l, r: int, K, swap: bool, split: str = "nu"):
    """Own formula for rank r, plus N_u = K (and N_v >= K with swap). K None = unsplit.

    split "first": the case is 'the u vector of term 0 has weight K' (K = 0..n), the split named in the proposal.
    """
    T, m = enc.tensor(fam, n, l)
    cnf, U, V, W = enc.build(T, m, r)
    if K is not None and split == "first":
        c0 = count_ge(cnf, list(U[0]), n)
        cnf.add(c0[K])
        if K < n:
            cnf.add(cnf.neg(c0[K + 1]))
    elif K is not None:
        cu = count_ge(cnf, [U[t][n - 1] for t in range(r)], r)
        cnf.add(cu[K])
        if K < r:
            cnf.add(cnf.neg(cu[K + 1]))
        if swap:
            cv = count_ge(cnf, [V[t][n - 1] for t in range(r)], r)
            cnf.add(cv[K])
    return cnf


def plain(path: str, cap: int) -> dict:
    t0 = time.time()
    out = subprocess.run(["nice", "-n", "19", "cadical", "-t", str(cap), path], capture_output=True, text=True).stdout
    st = "UNSAT" if "s UNSATISFIABLE" in out else "SAT" if "s SATISFIABLE" in out else "UNKNOWN"
    m = re.search(r"total process time since initialization:\s+([0-9.]+)", out)
    return {"status": st, "cpu_s": float(m.group(1)) if m else None, "wall_s": round(time.time() - t0, 2)}


def run(a) -> None:
    os.makedirs(WORK, exist_ok=True)
    name = f"F2_{a.fam}{a.n}" + (f"_{a.l}" if a.l else "") + f"_r{a.r}"
    top = a.n if a.split == "first" else a.r
    ks = [None] + list(range(0, top + 1)) if a.timing and not a.no_base else list(range(0, top + 1))

    def one(K):
        cnf = build_case(a.fam, a.n, a.l, a.r, K, a.swap, a.split)
        kind = "w0" if a.split == "first" else "nu"
        path = os.path.join(WORK, f"{name}_{'unsplit' if K is None else '%s%d' % (kind, K)}{'_sw' if a.swap and K is not None else ''}.cnf")
        cnf.write(path)
        label = f"wt(u of term 0) = {K}" if a.split == "first" else f"N_u = {K}" + (", N_v >= N_u" if a.swap else "")
        rec = {"cell": name, "r": a.r, "case": "unsplit" if K is None else label, "split": a.split,
               "K": K, "swap": a.swap, "vars": cnf.n, "clauses": len(cnf.cl), "cap": a.cap, "time": time.strftime("%H:%M:%S")}
        if a.timing:
            rec.update(plain(path, a.cap)); rec["mode"] = "timing"
        else:
            chk = leiter.check_unsat(path, a.cap); rec.update({"mode": "certify", "status": chk["cadical"], "check": chk})
        with open(os.path.join(HERE, a.log), "a") as fh:
            fh.write(json.dumps(rec) + "\n")
        if not a.timing and rec["status"] == "UNSAT" and rec["check"]["ok"]:
            with open(os.path.join(HERE, "faelle.jsonl"), "a") as fh:
                fh.write(json.dumps({"cell": name, "excluded_r": a.r, "case": rec["case"], "sha256": rec["check"]["sha256"],
                                     "cadical_s": rec["check"]["cadical_s"], "cms": rec["check"]["cms"],
                                     "generator": "falltest.build_case", "time": rec["time"]}) + "\n")
        print(json.dumps({k: rec[k] for k in ("cell", "case", "status") if k in rec} |
                         {"cpu_s": rec.get("cpu_s"), "wall_s": rec.get("wall_s") or rec.get("check", {}).get("cadical_s")}), flush=True)
        return rec

    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        recs = list(pool.map(one, ks))
    if a.timing:
        base = ([x for x in recs if x["K"] is None] or [{"status": "not run", "cpu_s": None}])[0]
        cases = [x for x in recs if x["K"] is not None]
        tot = sum(x["cpu_s"] or x["wall_s"] for x in cases)
        print(json.dumps({"summary": name, "unsplit": [base["status"], base["cpu_s"]],
                          "cases": len(cases), "closed": sum(x["status"] == "UNSAT" for x in cases),
                          "sat": sum(x["status"] == "SAT" for x in cases), "open": sum(x["status"] == "UNKNOWN" for x in cases),
                          "sum_case_cpu_s": round(tot, 2), "slowest_case": max(cases, key=lambda x: x["cpu_s"] or 0)["case"],
                          "slowest_cpu_s": max((x["cpu_s"] or 0) for x in cases)}), flush=True)
    else:
        print(json.dumps({"summary": name, "cases": len(recs), "closed_and_checked": sum(x["status"] == "UNSAT" and x["check"]["ok"] for x in recs),
                          "sat": sum(x["status"] == "SAT" for x in recs), "open": sum(x["status"] == "UNKNOWN" for x in recs)}), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("fam"); ap.add_argument("n", type=int); ap.add_argument("r", type=int)
    ap.add_argument("--l", type=int, default=None)
    ap.add_argument("--swap", action="store_true")
    ap.add_argument("--split", default="nu", choices=["nu", "first"])
    ap.add_argument("--no-base", action="store_true", help="timing mode without the unsplit run")
    ap.add_argument("--timing", action="store_true")
    ap.add_argument("--cap", type=int, default=600)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--log", default="falltest.jsonl")
    run(ap.parse_args())
