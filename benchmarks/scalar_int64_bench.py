#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT
Copyright (c) 2026 Scientist42

scalar_int64_bench.py — Standalone Pure-int64_t Scalar C99 Benchmark
for all 13 Lifted Characteristic-0 Bilinear Schemes (schemes/lifted_Z/*.json).

Measures flat unmasked signed 64-bit integer arithmetic (no modular % Q division),
verifies exact equality against schoolbook across 256 random int64_t inputs,
computes exact A_SB, A_CSE, nnz, and break-even rho_min = (A_CSE - A_SB) / (M_SB - r),
and records CPU model, GCC version, and median wall-clock speedup ratios.
"""
import argparse
import json
import platform
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent


def parse_frac_mat(M):
    return [[Fraction(x) for x in row] for row in M]


def greedy_cse_dag(mat, is_w=False):
    """Build an explicit pair-CSE DAG for a rational matrix."""
    if is_w:
        rows = [[mat[t][k] for t in range(len(mat))] for k in range(len(mat[0]))]
        n_in = len(mat)
    else:
        rows = [row[:] for row in mat]
        n_in = len(mat[0])

    exprs = []
    for row in rows:
        d = {}
        for idx, v in enumerate(row):
            if v != 0:
                d[idx] = v
        exprs.append(d)

    naive_adds = sum(max(0, len(d) - 1) for d in exprs)
    ops = []
    next_var = n_in
    while True:
        counts = {}
        for d in exprs:
            keys = sorted(d.keys())
            L = len(keys)
            for a_i in range(L):
                ka = keys[a_i]
                va = d[ka]
                for b_i in range(a_i + 1, L):
                    kb = keys[b_i]
                    vb = d[kb]
                    if va == vb:
                        pair = (ka, kb, 1)
                    elif va == -vb:
                        pair = (ka, kb, -1)
                    else:
                        continue
                    counts[pair] = counts.get(pair, 0) + 1
        if not counts:
            break
        best_pair, best_cnt = max(counts.items(), key=lambda kv: kv[1])
        if best_cnt < 2:
            break
        ka, kb, rel = best_pair
        ops.append((next_var, ka, kb, rel))
        for d in exprs:
            if ka in d and kb in d:
                va, vb = d[ka], d[kb]
                if (rel == 1 and va == vb) or (rel == -1 and va == -vb):
                    del d[ka]
                    del d[kb]
                    d[next_var] = va
        next_var += 1

    cse_adds = len(ops) + sum(max(0, len(d) - 1) for d in exprs)
    return ops, exprs, n_in, next_var, naive_adds, cse_adds


def build_exact_tensor_Z(U, V, W):
    r = len(U)
    na, nb, nc = len(U[0]), len(V[0]), len(W[0])
    T = [[[0] * nc for _ in range(nb)] for _ in range(na)]
    for i in range(na):
        for j in range(nb):
            for k in range(nc):
                s = Fraction(0)
                for t in range(r):
                    if U[t][i] and V[t][j] and W[t][k]:
                        s += U[t][i] * V[t][j] * W[t][k]
                assert s.denominator == 1
                T[i][j][k] = int(s.numerator)
    return T


def emit_lin_int64(lines, prefix, ops, exprs, n_in, n_tot, in_arr, out_arr, delta=1):
    """Emit straight-line exact int64_t linear transform (scaled by delta for W if delta > 1)."""
    lines.append(f"  int64_t {prefix}[{n_tot}];")
    for i in range(n_in):
        lines.append(f"  {prefix}[{i}] = {in_arr}[{i}];")
    for dst, a, b, sgn in ops:
        op = "+" if sgn == 1 else "-"
        lines.append(f"  {prefix}[{dst}] = {prefix}[{a}] {op} {prefix}[{b}];")
    for o_idx, d in enumerate(exprs):
        if not d:
            lines.append(f"  {out_arr}[{o_idx}] = 0;")
            continue
        terms = []
        for k, f in sorted(d.items()):
            f_scaled = f * delta
            assert f_scaled.denominator == 1, f"Non-integer scaled coeff {f_scaled}!"
            c = int(f_scaled.numerator)
            if c == 1:
                terms.append(f"{prefix}[{k}]")
            elif c == -1:
                terms.append(f"(-{prefix}[{k}])")
            else:
                terms.append(f"({c}LL * {prefix}[{k}])")
        expr_s = " + ".join(terms)
        if delta == 1:
            lines.append(f"  {out_arr}[{o_idx}] = {expr_s};")
        else:
            lines.append(f"  {out_arr}[{o_idx}] = ({expr_s}) / {delta}LL;")


def benchmark_scheme_int64(scheme_path: Path, iters: int = 2_000_000):
    d = json.loads(scheme_path.read_text(encoding="utf-8"))
    U = parse_frac_mat(d["u"])
    V = parse_frac_mat(d["v"])
    W = parse_frac_mat(d["w"])
    delta = int(d["lcm_denom"])
    r = len(U)
    na, nb, nc = len(U[0]), len(V[0]), len(W[0])
    assert all(f.denominator == 1 for row in U for f in row)
    assert all(f.denominator == 1 for row in V for f in row)
    T_Z = build_exact_tensor_Z(U, V, W)

    sb_pairs = []
    for i in range(na):
        for j in range(nb):
            outs = [(k, T_Z[i][j][k]) for k in range(nc) if T_Z[i][j][k] != 0]
            if outs:
                sb_pairs.append((i, j, outs))
    sb_mults = len(sb_pairs)
    sb_adds = sum(len(outs) for _, _, outs in sb_pairs) - nc

    ops_u, ex_u, nin_u, ntot_u, na_u, cs_u = greedy_cse_dag(U, is_w=False)
    ops_v, ex_v, nin_v, ntot_v, na_v, cs_v = greedy_cse_dag(V, is_w=False)
    ops_w, ex_w, nin_w, ntot_w, na_w, cs_w = greedy_cse_dag(W, is_w=True)
    tot_cse_adds = cs_u + cs_v + cs_w
    tot_naive_adds = na_u + na_v + na_w
    rho_min = (tot_cse_adds - sb_adds) / (sb_mults - r)

    c_lines = [
        "#include <stdint.h>",
        "#include <stdio.h>",
        "#include <time.h>",
        f"#define NA {na}",
        f"#define NB {nb}",
        f"#define NC {nc}",
        f"#define R {r}",
        "static inline uint64_t splitmix64(uint64_t *s) {",
        "  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);",
        "  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;",
        "  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;",
        "  return z ^ (z >> 31);",
        "}",
        "__attribute__((noinline)) static void sb_int64(const int64_t a[NA], const int64_t b[NB], int64_t c[NC]) {",
        "  for (int k = 0; k < NC; k++) c[k] = 0;",
    ]
    for i, j, outs in sb_pairs:
        c_lines.append(f"  {{ int64_t p = a[{i}] * b[{j}];")
        for k, coeff in outs:
            if coeff == 1:
                c_lines.append(f"    c[{k}] += p;")
            elif coeff == -1:
                c_lines.append(f"    c[{k}] -= p;")
            else:
                c_lines.append(f"    c[{k}] += ({coeff}LL) * p;")
        c_lines.append("  }")
    c_lines.append("}")

    c_lines.append("__attribute__((noinline)) static void scheme_int64(const int64_t a[NA], const int64_t b[NB], int64_t c[NC]) {")
    c_lines.append("  int64_t au[R], bv[R], p[R];")
    emit_lin_int64(c_lines, "tu", ops_u, ex_u, nin_u, ntot_u, "a", "au", delta=1)
    emit_lin_int64(c_lines, "tv", ops_v, ex_v, nin_v, ntot_v, "b", "bv", delta=1)
    c_lines.append("  for (int t = 0; t < R; t++) p[t] = au[t] * bv[t];")
    emit_lin_int64(c_lines, "tw", ops_w, ex_w, nin_w, ntot_w, "p", "c", delta=delta)
    c_lines.append("}")

    c_lines += [
        "static double now_s(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + 1e-9 * ts.tv_nsec; }",
        "int main(void) {",
        "  uint64_t rng = 0x243f6a8885a308d3ULL;",
        "  int64_t a[NA], b[NB], c1[NC], c2[NC];",
        "  for (int tc = 0; tc < 256; tc++) {",
        "    for (int i = 0; i < NA; i++) a[i] = (int64_t)(splitmix64(&rng) % 2001ULL) - 1000LL;",
        "    for (int j = 0; j < NB; j++) b[j] = (int64_t)(splitmix64(&rng) % 2001ULL) - 1000LL;",
        "    sb_int64(a, b, c1); scheme_int64(a, b, c2);",
        "    for (int k = 0; k < NC; k++) if (c1[k] != c2[k]) { fprintf(stderr, \"MISMATCH tc=%d k=%d: %lld != %lld\\n\", tc, k, (long long)c1[k], (long long)c2[k]); return 1; }",
        "  }",
        "  volatile int64_t sink = 0;",
        "  double ratios[7];",
        "  for (int tr = -2; tr < 7; tr++) {",
        f"    double t0 = now_s(); for (int it = 0; it < {iters}; it++) {{ a[0] = (int64_t)it; sb_int64(a, b, c1); sink ^= c1[0]; }} double t_sb = now_s() - t0;",
        f"    t0 = now_s(); for (int it = 0; it < {iters}; it++) {{ a[0] = (int64_t)it; scheme_int64(a, b, c2); sink ^= c2[0]; }} double t_sc = now_s() - t0;",
        "    if (tr >= 0) ratios[tr] = t_sb / t_sc;",
        "  }",
        "  for (int i = 0; i < 7; i++) for (int j = i + 1; j < 7; j++) {",
        "    if (ratios[j] < ratios[i]) { double tmp = ratios[i]; ratios[i] = ratios[j]; ratios[j] = tmp; }",
        "  }",
        "  printf(\"%.6f %lld\\n\", ratios[3], (long long)sink);",
        "  return 0;",
        "}",
    ]

    with tempfile.TemporaryDirectory() as td:
        cpath = Path(td) / "bench_int64.c"
        bpath = Path(td) / "bench_int64"
        cpath.write_text("\n".join(c_lines) + "\n", encoding="utf-8")
        subprocess.run(["gcc", "-O3", "-march=native", str(cpath), "-o", str(bpath)], check=True)
        out = subprocess.run([str(bpath)], check=True, capture_output=True, text=True).stdout.strip().split()
        speedup = float(out[0])

    return {
        "problem": d["problem"],
        "ring": d["ring"],
        "lcm_denom": delta,
        "sb_mults": sb_mults,
        "scheme_rank": r,
        "sb_adds": sb_adds,
        "scheme_naive_adds": tot_naive_adds,
        "scheme_cse_adds": tot_cse_adds,
        "rho_min": round(rho_min, 2),
        "int64_speedup_x": round(speedup, 2),
        "verified_exact_256": True,
    }


def detect_env():
    cpu = platform.processor() or "unknown"
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.is_file():
        for ln in cpuinfo.read_text(encoding="utf-8", errors="ignore").splitlines():
            if ln.startswith("model name"):
                cpu = ln.split(":", 1)[1].strip()
                break
    gcc_ver = subprocess.run(["gcc", "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0].strip()
    return {"cpu_model": cpu, "compiler": gcc_ver, "cflags": "-O3 -march=native", "operand_type": "int64_t"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--schemes-dir", type=str, default=str(REPO / "schemes" / "lifted_Z"))
    ap.add_argument("--iters", type=int, default=2_000_000)
    ap.add_argument("--out", type=str, default=str(HERE / "scalar_int64_results.json"))
    args = ap.parse_args()

    env = detect_env()
    files = sorted(p for p in Path(args.schemes_dir).glob("*.json") if p.name != "lift_f3_report.json")
    rows = []
    print(f"=== Pure int64_t Scalar C99 Benchmark ({env['cpu_model']} | {env['compiler']} | {env['cflags']}) ===")
    for p in files:
        row = benchmark_scheme_int64(p, iters=args.iters)
        rows.append(row)
        print(
            f"  {row['problem']:14s} [{row['ring']:6s}] | mults: {row['sb_mults']:2d}->{row['scheme_rank']:2d} | "
            f"adds: {row['sb_adds']:2d}->{row['scheme_cse_adds']:2d} | rho_min={row['rho_min']:5.2f} | "
            f"int64 speedup={row['int64_speedup_x']:4.2f}x [256/256 OK]"
        )
    Path(args.out).write_text(json.dumps({"environment": env, "iters": args.iters, "results": rows}, indent=2) + "\n", encoding="utf-8")
    print(f"Saved results to {args.out}")


if __name__ == "__main__":
    main()
