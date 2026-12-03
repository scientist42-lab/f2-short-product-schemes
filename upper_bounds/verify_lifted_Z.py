#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT
Copyright (c) 2026 Scientist42

Independent exact-rational verifier (Python 3 stdlib only) for lifted integer (Z)
and dyadic (Z[1/2]) bilinear schemes in schemes/lifted_Z/.

Verifies:
  1. Exact tensor recomputation over Q (fractions.Fraction): sum_t u_ti v_tj w_tk == T_ijk.
  2. Declared metadata invariants: rank, lcm_denom, ring (Z vs dyadic Z[1/2]),
     max_abs_coeff, and nnz.
  3. Optional --selftest: single-entry mutant rejection (18 mutants per scheme across u, v, w).
"""
import argparse
import json
import math
import sys
from fractions import Fraction
from pathlib import Path


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def target_tensor_Z(problem: str):
    if problem.startswith("MatMul_"):
        parts = problem.split("_")
        if len(parts) != 2:
            raise ValueError(f"Unsupported MatMul problem name: {problem}")
        dims = parts[1].split("x")
        if len(dims) != 3 or not all(d.isdigit() for d in dims):
            raise ValueError(f"Unsupported MatMul dimensions: {problem}")
        m, n, p = (int(x) for x in dims)
        na, nb, nc = m * n, n * p, m * p
        T = [[[0] * nc for _ in range(nb)] for _ in range(na)]
        for i in range(m):
            for j in range(n):
                for k in range(p):
                    T[i * n + j][j * p + k][i * p + k] = 1
        return T, (na, nb, nc)
    if problem.startswith("P") and problem[1:].isdigit():
        n = int(problem[1:])
        T = [[[0] * (2 * n - 1) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                T[i][j][i + j] = 1
        return T, (n, n, 2 * n - 1)
    if problem.startswith("T") and problem[1:].isdigit():
        n = int(problem[1:])
        T = [[[0] * n for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i + j < n:
                    T[i][j][i + j] = 1
        return T, (n, n, n)
    if problem.startswith("Cneg") and problem[4:].isdigit():
        n = int(problem[4:])
        T = [[[0] * n for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i + j < n:
                    T[i][j][i + j] += 1
                else:
                    T[i][j][i + j - n] -= 1
        return T, (n, n, n)
    if problem.startswith("M") and "_" in problem:
        n, l = (int(x) for x in problem[1:].split("_"))
        T = [[[0] * l for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i + j < l:
                    T[i][j][i + j] = 1
        return T, (n, n, l)
    raise ValueError(f"Unsupported lifted problem name: {problem}")


def check_tensor_Q(U, V, W, T, na: int, nb: int, nc: int) -> bool:
    r = len(U)
    for i in range(na):
        for j in range(nb):
            row = T[i][j]
            for k in range(nc):
                s = Fraction(0)
                for t in range(r):
                    ui = U[t][i]
                    if ui:
                        vj = V[t][j]
                        if vj:
                            wk = W[t][k]
                            if wk:
                                s += ui * vj * wk
                if s != row[k]:
                    return False
    return True


def parse_exact_entry(x) -> Fraction:
    if isinstance(x, bool):
        raise ValueError(f"Boolean entry not allowed: {x!r}")
    if isinstance(x, int):
        return Fraction(x)
    if isinstance(x, str):
        s = x.strip()
        if "/" in s:
            num, den = s.split("/", 1)
            return Fraction(int(num), int(den))
        return Fraction(int(s))
    raise ValueError(f"Non-exact entry type {type(x).__name__}: {x!r}")


def verify_scheme(path: Path, selftest: bool = False):
    d = json.loads(path.read_text(encoding="utf-8"))
    prob = d["problem"]
    T, (na, nb, nc) = target_tensor_Z(prob)
    U = [[parse_exact_entry(x) for x in row] for row in d["u"]]
    V = [[parse_exact_entry(x) for x in row] for row in d["v"]]
    W = [[parse_exact_entry(x) for x in row] for row in d["w"]]
    r = len(U)
    if type(d.get("rank")) is not int or not (r == d["rank"] == len(V) == len(W)):
        return False, f"{path.name}: rank mismatch or non-int rank", 0, 0
    if any(len(row) != na for row in U) or any(len(row) != nb for row in V) or any(len(row) != nc for row in W):
        return False, f"{path.name}: dimension mismatch", 0, 0
    if any((not any(U[t])) or (not any(V[t])) or (not any(W[t])) for t in range(r)):
        return False, f"{path.name}: contains all-zero factor vector", 0, 0

    if not check_tensor_Q(U, V, W, T, na, nb, nc):
        return False, f"{path.name}: tensor mismatch over Q", 0, 0

    den = 1
    maxc = 0
    nnz = 0
    for M in (U, V, W):
        for row in M:
            for val in row:
                if val != 0:
                    nnz += 1
                    den = lcm(den, val.denominator)
                    maxc = max(maxc, abs(val.numerator))
    is_pow2 = (den & (den - 1)) == 0
    ring = "Z" if den == 1 else ("Z[1/2]" if is_pow2 else f"Z[1/{den}]")
    if ring != d["ring"] or den != d["lcm_denom"] or maxc != d["max_abs_coeff"] or nnz != d["nnz"]:
        return False, f"{path.name}: metadata mismatch ({ring}, d={den}, maxc={maxc}, nnz={nnz})", 0, 0

    rej = 0
    tot = 0
    if selftest:
        # 18 deterministic distinct single-entry mutants (6 each in U, V, W)
        for mat_idx, (mat, dim) in enumerate(((U, na), (V, nb), (W, nc))):
            seen = set()
            coords = []
            total_cells = r * dim
            stride = 1
            for cand in (7, 5, 3, 1):
                if total_cells > 0 and cand < total_cells:
                    from math import gcd
                    if gcd(cand, total_cells) == 1:
                        stride = cand
                        break
            idx = (mat_idx * 3 + 1) % total_cells
            while len(coords) < min(6, total_cells):
                ti, ci = divmod(idx, dim)
                if (ti, ci) not in seen:
                    seen.add((ti, ci))
                    coords.append((ti, ci))
                idx = (idx + stride) % total_cells
            for ti, ci in coords:
                old = mat[ti][ci]
                mat[ti][ci] = old + 1
                tot += 1
                if not check_tensor_Q(U, V, W, T, na, nb, nc):
                    rej += 1
                mat[ti][ci] = old

    return True, f"OK {path.name:32s} {prob:13s} r={r:2d} ring={ring:6s} d={den} max|c|={maxc} nnz={nnz:3d}", rej, tot


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true", help="Run 18 single-entry mutant rejections per scheme")
    ap.add_argument("files", nargs="+")
    args = ap.parse_args()

    valid = 0
    invalid = 0
    mut_rej = 0
    mut_tot = 0
    for f in args.files:
        p = Path(f)
        if p.name == "lift_f3_report.json":
            continue
        ok, msg, rj, tt = verify_scheme(p, selftest=args.selftest)
        print(msg)
        if ok:
            valid += 1
        else:
            invalid += 1
        mut_rej += rj
        mut_tot += tt

    print(f"Summary: {valid + invalid} files, {invalid} invalid")
    if args.selftest:
        print(f"mutants rejected: {mut_rej} of {mut_tot}")
        if mut_rej != mut_tot:
            sys.exit(1)
    if invalid > 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
