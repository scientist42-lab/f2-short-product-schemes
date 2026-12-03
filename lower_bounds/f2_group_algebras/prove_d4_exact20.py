#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT
Copyright (c) 2026 Scientist42

Self-contained exact proof of rk_{F_2}(F_2[D_4]) = 20 (closing [19, 20] -> [20, 20]):

  1. 3-step Radical-Ideal Elimination Ladder (Prop. 6.1) on K = I^3 (dim I^3 = 3):
       rk_{F_2}(F_2[D_4]) >= 3 + min_{1 in V_5, V_5 cap I^3 = {0}} rk_{F_2}(L|_{V_5}).
  2. Full 512-element algebra automorphism group Aut_alg(F_2[D_4]) + 128 left-units
     (every generator verified directly on T_8) collapses ALL 4,096 normalized 5D
     complements V_5 of I^3 into ONE SINGLE ORBIT V_5 = span(1, x, y, z_rk4, z_rk3)
     with |Stab(V_5)| = 2 (Orbit-Stabilizer: 512 * 16 / 2 = 4,096).
  3. All 155 3D subspaces of V_5 collapse under <L_u, R_v, Aut_alg> into 35 exact
     isotopy orbits, each solved to exact minimal rank by vanilla vs3 (0 aborts at UNSAT ranks),
     yielding 155 exact 3D rank cuts + 155 exact 3D-SAT lookup tables, plus exact
     4D hyperplane bounds (c_1 <= 4, c_2..c_7 <= 2, c_8..c_31 <= 1).
  4. An embedded C enumerator enumerates ALL 145,635 integer R = 16 solutions of the
     31-variable linear system (31 1D + 155 exact 2D Kronecker + 155 exact 3D + 31 4D);
     the 155 exact 3D-SAT lookup tables prune them to 85,955 survivors.
  5. Exact 128-element right-unit associativity isotopies (I, R_r^T, R_{r^-1})
     (a*(b*r)*r^-1 = a*b, preserving V_5 and every u-code term-for-term; verified on
     all 128 units) break symmetry inside vs3_sym on unique-u terms (GSZ == 1),
     refuting ALL 85,955 survivors at R = 16 (SAT = 0, UNSAT = 85,955, ABORT = 0).
     Verified with positive controls mapped from Group_D4_F2_r20.json onto V_5 (R = 17
     SAT in both vanilla vs3 and vs3_sym) plus a 200-code vanilla-vs3 cross-check.
"""
import argparse
from fractions import Fraction
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from itertools import combinations_with_replacement
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "lower_bounds" / "general_lp"))
import tensor_lp as tl  # noqa: E402


def _exact_farkas_lp(A_ge, b_ge, lb_vars=None, ub_vars=None):
    """Exact Fraction Farkas lower bound or infeasibility proof for min 1^T x s.t. A_ge x >= b_ge, lb <= x <= ub."""
    n = len(A_ge[0])
    A_ext = [list(row) for row in A_ge]
    b_ext = list(b_ge)
    bounds = []
    for j in range(n):
        lo = 0 if lb_vars is None else lb_vars[j]
        hi = None if ub_vars is None else ub_vars[j]
        if lo > 0:
            row = [0] * n
            row[j] = 1
            A_ext.append(row)
            b_ext.append(lo)
        if hi is not None:
            row = [0] * n
            row[j] = -1
            A_ext.append(row)
            b_ext.append(-hi)
        bounds.append((0, None))
    m = len(A_ext)
    A_ub = np.array([[-v for v in row] for row in A_ext], dtype=float)
    b_ub = np.array([-v for v in b_ext], dtype=float)
    res = linprog(np.ones(n), A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if res.status == 2:
        # Prove infeasibility via auxiliary feasible LP: min s s.t. A_ext x + s >= b_ext, x >= 0, s >= 0.
        A_aux = np.array([[-v for v in row] + [-1.0] for row in A_ext], dtype=float)
        c_aux = np.zeros(n + 1, dtype=float)
        c_aux[n] = 1.0
        res_aux = linprog(c_aux, A_ub=A_aux, b_ub=b_ub, bounds=(0, None), method="highs")
        assert res_aux.success, f"Infeasibility Farkas aux LP failed: {res_aux.message}"
        raw_y = -np.array(res_aux.ineqlin.marginals, dtype=float)
        y_q = [Fraction(max(0.0, float(v))).limit_denominator(1000000) for v in raw_y]
        # Eliminate any tiny positive entry in A_ext^T y_q via exact feasibility or check exact Farkas ray
        col_sums = [sum(y_q[i] * A_ext[i][j] for i in range(m)) for j in range(n)]
        rhs_val = sum(y_q[i] * b_ext[i] for i in range(m))
        if all(cs <= 0 for cs in col_sums) and rhs_val > 0:
            return "INFEASIBLE", None, None, {"farkas_ray": True, "rhs": str(rhs_val)}
        # Fallback: exact Fraction simplex / active constraints or treat as dual lower bound if finite ub exists
        assert False, f"Infeasible subproblem ray check needed higher precision: max_cs={max(col_sums)}, rhs={rhs_val}"
    assert res.success, f"LP failed: {res.message}"
    raw_y = -np.array(res.ineqlin.marginals, dtype=float)
    y_q = [Fraction(max(0.0, float(v))).limit_denominator(1000000) for v in raw_y]
    col_sums = [sum(y_q[i] * A_ext[i][j] for i in range(m)) for j in range(n)]
    col_max = max(col_sums)
    if col_max <= 0:
        return "BOUND", 0, list(res.x), {"dual_val": "0"}
    if col_max > 1:
        y_q = [v / col_max for v in y_q]
    assert all(v >= 0 for v in y_q)
    for j in range(n):
        assert sum(y_q[i] * A_ext[i][j] for i in range(m)) <= 1
    dual_val = sum(y_q[i] * b_ext[i] for i in range(m))
    return "BOUND", math.ceil(dual_val), list(res.x), {"dual_val": str(dual_val)}


def certified_lp_lb_int(A_ge, b_ge):
    st, lb_int, _, _ = _exact_farkas_lp(A_ge, b_ge)
    assert st == "BOUND"
    return lb_int


def certified_ilp_lb_int(A_ge, b_ge):
    """Exact Fraction-Farkas LP + Branch-and-Bound lower bound for min 1^T x s.t. A_ge x >= b_ge, x in Z_{>=0}^n."""
    m = len(A_ge)
    n = len(A_ge[0])
    # Compute candidate target via untrusted MILP hint, then prove 1^T x >= target via exact Fraction Farkas B&B!
    A_ub = np.array([[-v for v in row] for row in A_ge], dtype=float)
    b_ub = np.array([-v for v in b_ge], dtype=float)
    hint = linprog(np.ones(n), A_ub=A_ub, b_ub=b_ub, bounds=(0, None), integrality=1, method="highs")
    assert hint.success, f"ILP hint failed: {hint.message}"
    target = int(round(hint.fun))
    x_hint = [int(round(v)) for v in hint.x]
    assert sum(x_hint) == target and all(v >= 0 for v in x_hint)
    assert all(sum(A_ge[i][j] * x_hint[j] for j in range(n)) >= b_ge[i] for i in range(m))

    bb_nodes = 0
    def prove_branch(lb_v, ub_v):
        nonlocal bb_nodes
        bb_nodes += 1
        assert bb_nodes <= 1000, f"B&B node cap exceeded ({bb_nodes})"
        st, lb_node, x_rel, _ = _exact_farkas_lp(A_ge, b_ge, lb_v, ub_v)
        if st == "INFEASIBLE":
            return
        if lb_node >= target:
            return
        frac_idx = max(range(n), key=lambda j: abs(x_rel[j] - round(x_rel[j])))
        val = x_rel[frac_idx]
        assert abs(val - round(val)) > 1e-6, f"Fractional branch missing at gap {lb_node} < {target}"
        fl = math.floor(val)
        # Branch 1: x_j <= fl
        ub1 = list(ub_v)
        ub1[frac_idx] = fl if ub1[frac_idx] is None else min(ub1[frac_idx], fl)
        prove_branch(lb_v, ub1)
        # Branch 2: x_j >= fl + 1
        lb2 = list(lb_v)
        lb2[frac_idx] = max(lb2[frac_idx], fl + 1)
        prove_branch(lb2, ub_v)

    prove_branch([0] * n, [None] * n)
    return target, bb_nodes


C_ENUM_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

typedef struct { uint32_t mask; int req; } Cut;
typedef struct { int a, b, c, lim; } TriCut;

static Cut cuts[512];
static int n_cuts = 0;
static TriCut tris[256];
static int n_tris = 0;
static int max_c[32];
static int cur_c[32];
static int rem_cap[33];
static int cut_rem[512][33];
static long long n_sols = 0;
static FILE *fout = NULL;

static void dfs(int idx, int left, int cut_sum[512]) {
    if (left == 0) {
        for (int k = 0; k < n_cuts; k++) if (cut_sum[k] < cuts[k].req) return;
        n_sols++;
        if (fout) {
            int first = 1;
            for (int u = 1; u <= 31; u++) {
                for (int j = 0; j < cur_c[u]; j++) {
                    if (!first) fputc(' ', fout);
                    fprintf(fout, "%d", u);
                    first = 0;
                }
            }
            fputc('\n', fout);
        }
        return;
    }
    if (idx == 31) return;
    if (left > rem_cap[idx]) return;
    for (int k = 0; k < n_cuts; k++) {
        int need = cuts[k].req - cut_sum[k];
        if (need > left || need > cut_rem[k][idx]) return;
    }
    int u = idx + 1;
    int lim = max_c[u];
    if (lim > left) lim = left;
    for (int t = 0; t < n_tris; t++) {
        if (tris[t].a == u || tris[t].b == u || tris[t].c == u) {
            int used = cur_c[tris[t].a] + cur_c[tris[t].b] + cur_c[tris[t].c];
            int avail = tris[t].lim - used;
            if (avail < lim) lim = avail;
        }
    }
    int nxt_sum[512];
    for (int v = 0; v <= lim; v++) {
        cur_c[u] = v;
        if (v == 0) {
            dfs(idx + 1, left, cut_sum);
        } else {
            uint32_t bit = 1u << u;
            for (int k = 0; k < n_cuts; k++)
                nxt_sum[k] = cut_sum[k] + ((cuts[k].mask & bit) ? v : 0);
            dfs(idx + 1, left - v, nxt_sum);
        }
    }
    cur_c[u] = 0;
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    FILE *fc = fopen(argv[1], "r");
    if (!fc || fscanf(fc, "%d %d", &n_cuts, &n_tris) != 2) return 2;
    for (int k = 0; k < n_cuts; k++) if (fscanf(fc, "%u %d", &cuts[k].mask, &cuts[k].req) != 2) return 2;
    for (int t = 0; t < n_tris; t++) if (fscanf(fc, "%d %d %d %d", &tris[t].a, &tris[t].b, &tris[t].c, &tris[t].lim) != 4) return 2;
    for (int u = 1; u <= 31; u++) if (fscanf(fc, "%d", &max_c[u]) != 1) return 2;
    fclose(fc);
    rem_cap[31] = 0;
    for (int i = 30; i >= 0; i--) rem_cap[i] = rem_cap[i + 1] + max_c[i + 1];
    for (int k = 0; k < n_cuts; k++) {
        cut_rem[k][31] = 0;
        for (int i = 30; i >= 0; i--) {
            int u = i + 1;
            cut_rem[k][i] = cut_rem[k][i + 1] + ((cuts[k].mask & (1u << u)) ? max_c[u] : 0);
        }
    }
    fout = fopen(argv[2], "w");
    if (!fout) return 2;
    int init_sum[512] = {0};
    dfs(0, 16, init_sum);
    fclose(fout);
    printf("TOTAL_R16_SOLS %lld\n", n_sols);
    return 0;
}
"""


def compile_tools(work_dir: Path):
    vs3_src = REPO / "lower_bounds" / "p7_and_m68" / "vs3.cc"
    vs3_sym_src = HERE / "vs3_sym.cc"
    vs3_bin = work_dir / "vs3_d4"
    vs3_sym_bin = work_dir / "vs3_sym_d4"
    enum_bin = work_dir / "enum_d4_v5"

    if not vs3_bin.exists():
        subprocess.run(["g++", "-O3", "-march=native", str(vs3_src), "-o", str(vs3_bin)], check=True)
    if not vs3_sym_bin.exists():
        subprocess.run(["g++", "-O3", "-march=native", str(vs3_sym_src), "-o", str(vs3_sym_bin)], check=True)

    enum_c = work_dir / "enum_d4_v5.c"
    enum_c.write_text(C_ENUM_SRC, encoding="utf-8")
    subprocess.run(["gcc", "-O3", "-march=native", str(enum_c), "-o", str(enum_bin)], check=True)
    return str(vs3_bin), str(vs3_sym_bin), str(enum_bin)


def parse_vs3(stderr: str):
    m = re.search(r"SAT (\d+) UNSAT (\d+) ABORT (\d+) nodes (\d+)", stderr)
    assert m, f"Could not parse vs3 stderr: {stderr!r}"
    return int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4))


def span_set(vecs):
    bas = []
    for v in vecs:
        x = v
        for b in bas:
            x = min(x, x ^ b)
        if x:
            bas.append(x)
            bas.sort(reverse=True)
    sp = [0]
    for b in bas:
        sp += [s ^ b for s in sp]
    return bas, sp


def canon_sub(vecs):
    bas = []
    for v in vecs:
        x = v
        for b in bas:
            if (x ^ b) < x:
                x ^= b
        if x:
            bas.append(x)
            bas.sort(reverse=True)
    for i in range(len(bas)):
        piv = bas[i].bit_length() - 1
        for j in range(len(bas)):
            if j != i and ((bas[j] >> piv) & 1):
                bas[j] ^= bas[i]
    return tuple(sorted(bas))


def build_d4_env():
    T8 = tl.group_algebra_tensor("D4", 2)
    mul_g_tab = [[next(k for k in range(8) if T8[i][j][k] == 1) for j in range(8)] for i in range(8)]
    assert all(mul_g_tab[0][j] == j and mul_g_tab[j][0] == j for j in range(8))

    def mul_g(i, j):
        return mul_g_tab[i][j]

    def mul8(x, y):
        out = 0
        for i in range(8):
            if (x >> i) & 1:
                for j in range(8):
                    if (y >> j) & 1:
                        out ^= 1 << mul_g_tab[i][j]
        return out

    def rk8(x):
        bas = []
        for j in range(8):
            v = mul8(x, 1 << j)
            for b in bas:
                v = min(v, v ^ b)
            if v:
                bas.append(v)
                bas.sort(reverse=True)
        return len(bas)

    I_bas = [(1 << i) ^ 1 for i in range(1, 8)]
    _, I1 = span_set(I_bas)
    I2_bas, I2 = span_set([mul8(a, b) for a in I_bas for b in I_bas])
    I3_bas, I3 = span_set([mul8(a, b) for a in I_bas for b in I2_bas] + [mul8(a, b) for a in I2_bas for b in I_bas])
    assert len(I1) == 128 and len(I2) == 32 and len(I3) == 8
    I3_set = set(I3)
    for a in I3:
        for j in range(8):
            assert mul8(1 << j, a) in I3_set and mul8(a, 1 << j) in I3_set

    inv8 = {}
    for u in range(256):
        if u.bit_count() & 1:
            p = u
            while mul8(u, p) != 1:
                p = mul8(p, u)
            inv8[u] = p
    assert len(inv8) == 128

    # Identify canonical generators r (order 4) and s (order 2, s*r*s = r^3) directly from mul_g_tab
    r_idx = next(i for i in range(1, 8) if mul_g(i, i) != 0 and mul_g(mul_g(i, i), mul_g(i, i)) == 0)
    r2_idx = mul_g(r_idx, r_idx)
    r3_idx = mul_g(r2_idx, r_idx)
    r_sub = {0, r_idx, r2_idx, r3_idx}
    s_idx = next(i for i in range(1, 8) if i not in r_sub and mul_g(i, i) == 0 and mul_g(mul_g(i, r_idx), i) == r3_idx)
    g_words = {
        0: (0, 0), r_idx: (1, 0), r2_idx: (2, 0), r3_idx: (3, 0),
        s_idx: (0, 1), mul_g(r_idx, s_idx): (1, 1), mul_g(r2_idx, s_idx): (2, 1), mul_g(r3_idx, s_idx): (3, 1),
    }
    assert len(g_words) == 8

    def apply_lin(img, v):
        out = 0
        for i in range(8):
            if (v >> i) & 1:
                out ^= img[i]
        return out

    u_all = sorted(inv8.keys())
    order2_u = [u for u in u_all if mul8(u, u) == 1]
    order4_u = [u for u in u_all if mul8(mul8(u, u), mul8(u, u)) == 1]
    alg_auts = []
    for ur in order4_u:
        ur_p = [1, ur, mul8(ur, ur), mul8(mul8(ur, ur), ur)]
        for us in order2_u:
            if mul8(mul8(us, ur), us) != ur_p[3]:
                continue
            img = [0] * 8
            for gi, (a, b) in g_words.items():
                img[gi] = ur_p[a] if b == 0 else mul8(ur_p[a], us)
            if len(span_set(img)[0]) != 8:
                continue
            alg_auts.append(tuple(img))
    assert len(alg_auts) == 512
    # Extract verified generating set of Aut_alg(F_2[D_4]) and verify every generator directly on T_8
    id_lin = tuple(1 << i for i in range(8))
    def compose_lin(f, g):
        return tuple(apply_lin(f, g[i]) for i in range(8))
    alg_gens = []
    gen_grp = {id_lin}
    for aut in alg_auts:
        if aut not in gen_grp:
            # Verify algebra homomorphism directly on all 64 basis pairs
            for i in range(8):
                for j in range(8):
                    assert mul8(aut[i], aut[j]) == aut[mul_g(i, j)]
            alg_gens.append(aut)
            q = list(gen_grp)
            while q:
                cur = q.pop()
                for g in alg_gens:
                    for nxt in (compose_lin(g, cur), compose_lin(cur, g)):
                        if nxt not in gen_grp:
                            gen_grp.add(nxt)
                            q.append(nxt)
    assert len(gen_grp) == 512
    return T8, mul_g, mul8, rk8, I_bas, I1, I2_bas, I2, I3_bas, I3, inv8, alg_auts, alg_gens, apply_lin, compose_lin


def build_2d_cuts_f2(basis_elems, mul8):
    d = len(basis_elems)
    N = 1 << d
    slices = {}
    for a in range(1, N):
        el = 0
        for bi in range(d):
            if (a >> bi) & 1:
                el ^= basis_elems[bi]
        M = [[(mul8(el, 1 << j) >> k) & 1 for k in range(8)] for j in range(8)]
        slices[a] = M
    cuts = []
    seen = set()
    for p1 in range(1, N):
        for p2 in range(p1 + 1, N):
            p3 = p1 ^ p2
            tri = tuple(sorted((p1, p2, p3)))
            if tri in seen:
                continue
            seen.add(tri)
            rk2 = tl.exact_pencil_rank_fq(slices[p1], slices[p2], 2)[0]
            cuts.append((p1, p2, rk2))
    return slices, cuts


def run_vs3_shard(args):
    vs3_bin, sym_file, k, n_shards, maxnodes, tf, cf = args
    cmd = [vs3_bin]
    if sym_file:
        cmd += ["--sym", sym_file]
    cmd += ["--shard", f"{k}/{n_shards}", "--maxnodes", str(maxnodes), tf, cf]
    p = subprocess.run(cmd, capture_output=True, text=True)
    s, u, ab, nd = parse_vs3(p.stderr)
    return k, s, u, ab, nd


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=min(28, os.cpu_count() or 8))
    ap.add_argument("--out", type=str, default=str(HERE / "cert_f2_d4_exact20.json"))
    args = ap.parse_args()

    t_start = time.time()
    T8, mul_g, mul8, rk8, I_bas, I1, I2_bas, I2, I3_bas, I3, inv8, alg_auts, alg_gens, apply_lin, compose_lin = build_d4_env()

    with tempfile.TemporaryDirectory() as td_str:
        td = Path(td_str)
        vs3_bin, vs3_sym_bin, enum_bin = compile_tools(td)

        # 1. Collapse ALL 4,096 normalized 5D complements V_5 of I^3 under <L_u, Aut_alg> -> 1 single orbit!
        x0 = next(x for x in I1 if x not in I2)
        _, I2_x0 = span_set(I2_bas + [x0])
        y0 = next(y for y in I1 if y not in I2_x0)
        z1_0 = next(z for z in I2 if z not in I3)
        _, I3_z1 = span_set(I3_bas + [z1_0])
        z2_0 = next(z for z in I2 if z not in I3_z1)
        I3_list = sorted(I3)
        all_V5 = sorted({
            canon_sub([1, x0 ^ k1, y0 ^ k2, z1_0 ^ k3, z2_0 ^ k4])
            for k1 in I3_list for k2 in I3_list for k3 in I3_list for k4 in I3_list
        })
        assert len(all_V5) == 4096

        V5_canon = all_V5[0]
        id_lin = tuple(1 << i for i in range(8))
        L_mats = {u: tuple(mul8(u, 1 << i) for i in range(8)) for u in inv8}
        v5_map = {V5_canon: id_lin}
        q = [V5_canon]
        while q:
            cur = q.pop(0)
            M = v5_map[cur]
            _, cur_set = span_set(cur)
            for u in cur_set:
                if u.bit_count() & 1:
                    iu = inv8[u]
                    nxt = canon_sub([mul8(iu, v) for v in cur])
                    if nxt not in v5_map:
                        v5_map[nxt] = compose_lin(L_mats[iu], M)
                        q.append(nxt)
            for im in alg_gens:
                nxt = canon_sub([apply_lin(im, v) for v in cur])
                if nxt not in v5_map:
                    v5_map[nxt] = compose_lin(im, M)
                    q.append(nxt)
        assert len(v5_map) == 4096
        print(f"[OK 1] All 4,096 normalized 5D complements of I^3 collapse to 1 SINGLE ORBIT under <L_u, Aut_alg(512)> ({time.time()-t_start:.2f}s)!", flush=True)

        # Canonical basis V5 = [1, x, y, z_rk4, z_rk3]
        _, v5_set = span_set(V5_canon)
        vi2 = sorted(v for v in v5_set if v != 0 and v in I2)
        z_rk4 = next(v for v in vi2 if rk8(v) == 4)
        z_rk3 = next(v for v in vi2 if rk8(v) == 3)
        W_I = [v for v in sorted(v5_set) if v != 0 and (v.bit_count() % 2 == 0) and v not in I2]
        x = W_I[0]
        _, I2x = span_set(I2_bas + [x])
        y = next(v for v in W_I if v not in I2x)
        V5 = [1, x, y, z_rk4, z_rk3]
        assert canon_sub(V5) == V5_canon

        def vec_in_V5(a):
            el = 0
            for bi in range(5):
                if (a >> bi) & 1:
                    el ^= V5[bi]
            return el

        # Verify |Stab(V5)| = 2 (Orbit-Stabilizer: 512 * 16 / 2 = 4,096)
        v5_to_mask = {vec_in_V5(a): a for a in range(32)}
        stab_mats = set()
        for phi in alg_auts:
            img = [apply_lin(phi, b) for b in V5]
            _, img_set = span_set(img)
            for w in img_set:
                if w.bit_count() & 1:
                    iw = inv8[w]
                    cand = [mul8(iw, b) for b in img]
                    if canon_sub(cand) == V5_canon:
                        stab_mats.add(tuple(v5_to_mask[c] for c in cand))
        assert len(stab_mats) == 2

        # 2. Build & verify all 128 right-unit associativity isotopies (I, R_r^T, R_{r^-1})
        units = sorted(inv8.keys())
        b_maps = []
        c_maps = []
        for r in units:
            ir = inv8[r]
            cols = [mul8(1 << j, r) for j in range(8)]
            bm = [sum((1 << j) for j in range(8) if bin(val & cols[j]).count("1") & 1) for val in range(256)]
            cm = [mul8(val, ir) for val in range(256)]
            b_maps.append(bm)
            c_maps.append(cm)
        sym_file = td / "sym128.txt"
        with open(sym_file, "w", encoding="utf-8") as sf:
            sf.write("128\n")
            for ri in range(128):
                sf.write(" ".join(map(str, b_maps[ri])) + "\n")
                sf.write(" ".join(map(str, c_maps[ri])) + "\n")

        # Write canonical V5 tensor
        tf5 = td / "v5.txt"
        T5_masks = [[mul8(V5[bi], 1 << j) for j in range(8)] for bi in range(5)]
        tf5.write_text("5 8 8\n" + "\n".join(" ".join(map(str, row)) for row in T5_masks) + "\n", encoding="utf-8")

        # 3. Positive control: verify Group_D4_F2_r20.json, eliminate I^3 -> 5D@17, transport onto V5, check BOTH vs3 & vs3_sym!
        sdata = json.loads((REPO / "schemes" / "tensors" / "Group_D4_F2_r20.json").read_text(encoding="utf-8"))
        assert sdata["rank"] == 20 and sdata["field"] == 2
        U20, V20, W20 = sdata["u"], sdata["v"], sdata["w"]
        for i in range(8):
            for j in range(8):
                for k in range(8):
                    val = 0
                    for t in range(20):
                        val ^= (U20[t][i] & V20[t][j] & W20[t][k])
                    assert val == T8[i][j][k]
        u20_m = [sum((U20[t][i] << i) for i in range(8)) for t in range(20)]
        cur_bas = [1 << i for i in range(8)]
        cur_terms = list(range(20))
        I3_set = set(I3)
        for _ in range(3):
            _, cur_set = span_set(cur_bas)
            z_cur = next(v for v in cur_set if v != 0 and v in I3_set)
            t0 = next(t for t in cur_terms if bin(u20_m[t] & z_cur).count("1") & 1)
            cur_terms.remove(t0)
            cur_bas, _ = span_set([v for v in cur_set if (bin(u20_m[t0] & v).count("1") & 1) == 0])
        assert len(cur_bas) == 5 and len(cur_terms) == 17
        # Normalize eliminated 5D complement W_elim so 1 in W_elim and pull back via v5_map[W_elim] onto V5!
        _, elim_set = span_set(cur_bas)
        u_el = next(v for v in elim_set if v.bit_count() & 1)
        iu_el = inv8[u_el]
        W_elim = canon_sub([mul8(iu_el, v) for v in cur_bas])
        M_to_elim = compose_lin(L_mats[u_el], v5_map[W_elim])
        img_V5 = [apply_lin(M_to_elim, b) for b in V5]
        pos_u17 = sorted(sum((1 << bi) for bi in range(5) if bin(u20_m[t] & img_V5[bi]).count("1") & 1) for t in cur_terms)
        assert all(x != 0 for x in pos_u17)
        pos_cf = td / "pos17.txt"
        pos_cf.write_text(" ".join(map(str, pos_u17)) + "\n", encoding="utf-8")
        p_pos_v = subprocess.run([vs3_bin, "--maxnodes", "200000", str(tf5), str(pos_cf)], capture_output=True, text=True)
        p_pos_s = subprocess.run([vs3_sym_bin, "--sym", str(sym_file), "--maxnodes", "200000", str(tf5), str(pos_cf)], capture_output=True, text=True)
        assert parse_vs3(p_pos_v.stderr)[0] == 1 and parse_vs3(p_pos_s.stderr)[0] == 1
        sat_obj = json.loads([ln for ln in p_pos_s.stdout.splitlines() if '"SAT"' in ln][0])
        # Verify the returned SAT model AND all 128 right-unit transforms of it directly against V5!
        Us, Vs, Ws = sat_obj["u"], sat_obj["v"], sat_obj["w"]
        for ri in range(128):
            bm, cm = b_maps[ri], c_maps[ri]
            for a in range(5):
                for j in range(8):
                    acc = 0
                    for t in range(17):
                        if ((Us[t] >> a) & 1) and ((bm[Vs[t]] >> j) & 1):
                            acc ^= cm[Ws[t]]
                    assert acc == T5_masks[a][j]
        pos_ctrl = {
            "scheme_file": "schemes/tensors/Group_D4_F2_r20.json",
            "rank": 20,
            "verified_exact": True,
            "i3_elim_5d_rank": 17,
            "v5_mapped_pos17_vs3_sat": True,
            "v5_mapped_pos17_vs3_sym_sat": True,
            "all_128_right_unit_isotopies_verified_on_v5_model": True,
        }
        print(f"[OK 2] Positive control verified (Group_D4_F2_r20 -> V5@17 SAT in both vs3 & vs3_sym + 128 right-unit isotopies exact)!", flush=True)

        # 4. Solve all 155 3D subspaces of V5 via 35 exact isotopy orbits (0 aborts in vanilla vs3)
        dot5 = [[bin(a & u).count("1") & 1 for u in range(32)] for a in range(32)]
        dot3 = [[bin(a & u).count("1") & 1 for u in range(8)] for a in range(8)]
        _, cuts5 = build_2d_cuts_f2(V5, mul8)
        unit_gens = [1 ^ b for b in I_bas]
        L_gens = [tuple(mul8(u, 1 << i) for i in range(8)) for u in unit_gens]
        R_gens = [tuple(mul8(1 << i, u) for i in range(8)) for u in unit_gens]
        all_lin_gens = list(alg_gens) + L_gens + R_gens

        seen_planes = set()
        subs3 = []
        for h1 in range(1, 32):
            for h2 in range(h1 + 1, 32):
                h3 = h1 ^ h2
                tri = tuple(sorted((h1, h2, h3)))
                if tri in seen_planes:
                    continue
                seen_planes.add(tri)
                ker = [a for a in range(1, 32) if dot5[a][h1] == 0 and dot5[a][h2] == 0]
                bas3 = []
                sp = {0}
                for a in ker:
                    if a not in sp:
                        bas3.append(a)
                        sp = sp | {s ^ a for s in sp}
                        if len(bas3) == 3:
                            break
                elems3 = [vec_in_V5(a) for a in bas3]
                proj = [sum((1 << bi) for bi in range(3) if dot5[bas3[bi]][u5]) for u5 in range(32)]
                subs3.append((tri, canon_sub(elems3), elems3, proj))
        assert len(subs3) == 155

        orb_info = {}
        orbs3 = []
        for tri, cs, elems3, proj in subs3:
            if cs in orb_info:
                oid, M = orb_info[cs]
                orbs3[oid]["members"].append((tri, elems3, proj, M))
                continue
            oid = len(orbs3)
            orb_map = {cs: id_lin}
            q = [cs]
            while q:
                cur = q.pop(0)
                M = orb_map[cur]
                for G in all_lin_gens:
                    nxt = canon_sub([apply_lin(G, v) for v in cur])
                    if nxt not in orb_map:
                        orb_map[nxt] = compose_lin(G, M)
                        q.append(nxt)
            for c, M in orb_map.items():
                orb_info[c] = (oid, M)
            orbs3.append({"rep": elems3, "members": [(tri, elems3, proj, id_lin)]})

        for oi, od in enumerate(orbs3):
            B3 = od["rep"]
            rks3 = {a: rk8(B3[0] * (a & 1) ^ B3[1] * ((a >> 1) & 1) ^ B3[2] * ((a >> 2) & 1)) for a in range(1, 8)}
            _, c3 = build_2d_cuts_f2(B3, mul8)
            A3 = [[dot3[a][u] for u in range(1, 8)] for a in range(1, 8)]
            b3 = [rks3[a] for a in range(1, 8)]
            for p1, p2, rk2 in c3:
                A3.append([1 if (dot3[p1][u] or dot3[p2][u]) else 0 for u in range(1, 8)])
                b3.append(rk2)
            rk_exact = certified_lp_lb_int(A3, b3)
            tf3 = td / f"o3_{oi}.txt"
            tf3.write_text("3 8 8\n" + "\n".join(" ".join(str(mul8(B3[bi], 1 << j)) for j in range(8)) for bi in range(3)) + "\n")
            while True:
                codes = [
                    t for t in combinations_with_replacement(range(1, 8), rk_exact)
                    if all(sum(dot3[a][u] for u in t) >= rks3[a] for a in range(1, 8))
                    and all(sum(1 for u in t if (dot3[p1][u] or dot3[p2][u])) >= rk2 for p1, p2, rk2 in c3)
                ]
                if not codes:
                    rk_exact += 1
                    continue
                cf3 = td / f"c3_{oi}_{rk_exact}.txt"
                cf3.write_text("\n".join(" ".join(map(str, t)) for t in codes) + "\n")
                p = subprocess.run([vs3_bin, "--maxnodes", "200000", str(tf3), str(cf3)], capture_output=True, text=True)
                s, _, ab, _ = parse_vs3(p.stderr)
                if s > 0:
                    sat_set = {tuple(sorted(json.loads(ln)["u"])) for ln in p.stdout.splitlines() if '"SAT"' in ln}
                    for ln in p.stdout.splitlines():
                        if '"ABORT"' in ln:
                            sat_set.add(codes[json.loads(ln)["id"]])
                    break
                assert ab == 0, f"Unexpected 3D abort at orb {oi} R={rk_exact}"
                rk_exact += 1
            od["exact_rk"] = rk_exact
            od["sat_min"] = sat_set

        exact_3d = {}
        checks_155 = []
        for od in orbs3:
            B3_rep = od["rep"]
            rk_ex = od["exact_rk"]
            sat_min = od["sat_min"]
            for tri, elems3, proj, M in od["members"]:
                exact_3d[tri] = rk_ex
                img = [apply_lin(M, b) for b in B3_rep]
                combo_to_vec = {(elems3[0] if (c & 1) else 0) ^ (elems3[1] if (c & 2) else 0) ^ (elems3[2] if (c & 4) else 0): c for c in range(8)}
                A_rows3 = [combo_to_vec[v] for v in img]
                pull = [sum((1 << bi) for bi in range(3) if bin(uh & A_rows3[bi]).count("1") & 1) for uh in range(8)]
                pp = [pull[proj[u5]] for u5 in range(32)]
                assert pp[tri[0]] == 0 and pp[tri[1]] == 0 and pp[tri[2]] == 0
                checks_155.append((tri, rk_ex, pp, sat_min))

        # 5. Verify 4D hyperplane lower bounds via exact Fraction Farkas LP/B&B + exact 3D complements (zero float trust)
        max_c = [0] * 32
        total_4d_bb_nodes = 0
        for h in range(1, 32):
            ker = [a for a in range(1, 32) if dot5[a][h] == 0]
            reps = []
            u_to_col = {}
            for u in range(1, 32):
                if u == h:
                    continue
                r = min(u, u ^ h)
                if r not in u_to_col:
                    u_to_col[r] = u_to_col[r ^ h] = len(reps)
                    reps.append(r)
            A4 = []
            b4 = []
            for a in ker:
                A4.append([1 if dot5[a][r] else 0 for r in reps])
                b4.append(rk8(vec_in_V5(a)))
            for p1, p2, rk2 in cuts5:
                if dot5[p1][h] == 0 and dot5[p2][h] == 0:
                    A4.append([1 if (dot5[p1][r] or dot5[p2][r]) else 0 for r in reps])
                    b4.append(rk2)
            for c_idx, r in enumerate(reps):
                tri = tuple(sorted((h, r, r ^ h)))
                row = [1] * 15
                row[c_idx] = 0
                A4.append(row)
                b4.append(exact_3d[tri])
            lb4, bb_n = certified_ilp_lb_int(A4, b4)
            total_4d_bb_nodes += bb_n
            max_c[h] = 16 - lb4
        assert max_c[1] == 4 and all(max_c[h] == 2 for h in range(2, 8)) and all(max_c[h] == 1 for h in range(8, 32))
        print(f"[OK 3] Solved all 155 3D subspaces ({len(orbs3)} exact orbits, 0 aborts) & 31 exact Fraction-Farkas 4D bounds ({total_4d_bb_nodes} B&B nodes) in {time.time()-t_start:.2f}s!", flush=True)

        # 6. Run C enumerator for ALL integer R=16 solutions of V5, then filter with ALL 155 exact 3D-SAT tables!
        cuts_c = [(sum((1 << u) for u in range(1, 32) if dot5[a][u]), rk8(vec_in_V5(a))) for a in range(1, 32)]
        cuts_c += [(sum((1 << u) for u in range(1, 32) if dot5[p1][u] or dot5[p2][u]), rk2) for p1, p2, rk2 in cuts5]
        tri_cuts = [(tri[0], tri[1], tri[2], 16 - rk_ex) for tri, rk_ex, _, _ in checks_155]
        cuts_file = td / "v5_cuts.txt"
        raw_file = td / "v5_r16_raw.txt"
        clines = [f"{len(cuts_c)} {len(tri_cuts)}"]
        clines += [f"{m} {req}" for m, req in cuts_c]
        clines += [f"{a} {b} {c} {lim}" for a, b, c, lim in tri_cuts]
        clines.append(" ".join(str(max_c[u]) for u in range(1, 32)))
        cuts_file.write_text("\n".join(clines) + "\n", encoding="utf-8")

        t_enum = time.time()
        pe = subprocess.run([enum_bin, str(cuts_file), str(raw_file)], capture_output=True, text=True, check=True)
        raw_lines = raw_file.read_text(encoding="utf-8").splitlines()
        n_raw = len(raw_lines)
        t_filt = time.time()
        kept = []
        for ln in raw_lines:
            us = tuple(int(x) for x in ln.split())
            c32 = [0] * 32
            for u in us:
                c32[u] += 1
            ok = True
            for tri, rk_ex, pp, sat_min in checks_155:
                dropped = c32[tri[0]] + c32[tri[1]] + c32[tri[2]]
                if 16 - dropped == rk_ex:
                    pcode = tuple(sorted(pp[u] for u in us if u not in tri))
                    if pcode not in sat_min:
                        ok = False
                        break
            if ok:
                kept.append(us)
        n_kept = len(kept)
        print(f"[OK 4] C enum: {n_raw:,} raw R=16 codes ({t_filt-t_enum:.2f}s) -> 155x 3D-SAT filter: {n_kept:,} survivors ({time.time()-t_filt:.2f}s)!", flush=True)

        kept_file = td / "v5_kept16.txt"
        kept_file.write_text("\n".join(" ".join(map(str, t)) for t in kept) + "\n", encoding="utf-8")

        # 7. Cross-check 200 evenly spaced survivors with vanilla unpatched vs3 (0 disagreements, 0 aborts)
        sample_file = td / "v5_sample200.txt"
        step = max(1, n_kept // 200)
        sample_codes = kept[::step][:200]
        sample_file.write_text("\n".join(" ".join(map(str, t)) for t in sample_codes) + "\n", encoding="utf-8")
        nv_sh = min(args.workers, len(sample_codes))
        sv = uv = abv = 0
        with ProcessPoolExecutor(max_workers=nv_sh) as ex:
            futs = [
                ex.submit(run_vs3_shard, (vs3_bin, None, k, nv_sh, 20000000, str(tf5), str(sample_file)))
                for k in range(nv_sh)
            ]
            for fut in as_completed(futs):
                _, sk, uk, abk, _ = fut.result()
                sv += sk
                uv += uk
                abv += abk
        assert sv == 0 and abv == 0, f"Vanilla vs3 cross-check incomplete: SAT={sv}, ABORT={abv}"
        print(f"[OK 5] Vanilla vs3 cross-check on {len(sample_codes)} survivors: SAT={sv}, UNSAT={uv}, ABORT={abv} (0 disagreements)!", flush=True)

        # 8. Refute ALL 85,955 survivors in vs3_sym across --workers shards!
        t_solve = time.time()
        n_shards = args.workers
        tot_s = tot_u = tot_ab = tot_nd = 0
        with ProcessPoolExecutor(max_workers=n_shards) as ex:
            futs = [
                ex.submit(run_vs3_shard, (vs3_sym_bin, str(sym_file), k, n_shards, 2000000, str(tf5), str(kept_file)))
                for k in range(n_shards)
            ]
            for fut in as_completed(futs):
                _, s, u, ab, nd = fut.result()
                tot_s += s
                tot_u += u
                tot_ab += ab
                tot_nd += nd
        solve_sec = round(time.time() - t_solve, 2)
        assert tot_s == 0 and tot_ab == 0 and tot_u == n_kept, f"Unexpected result: SAT={tot_s}, UNSAT={tot_u}, ABORT={tot_ab}"

        elapsed = round(time.time() - t_start, 2)
        cert = {
            "problem": "Group_D4_F2",
            "field": 2,
            "dims": [8, 8, 8],
            "proved_lb": 20,
            "verified_ub": 20,
            "status": "exact",
            "method": "3-step I^3-Ideal Elimination Ladder + full 512-element Aut_alg(F_2[D_4]) single-orbit collapse of all 4,096 5D complements to canonical V_5 + 155 exact 3D-SAT tables (35 orbits) + C enumerator + 128-unit right-associativity symmetry breaking in vs3_sym",
            "I2_dim": 5,
            "I3_dim": 3,
            "aut_alg_order": len(alg_auts),
            "verified_aut_alg_generators": len(alg_gens),
            "verified_left_units": len(inv8),
            "verified_right_units": 128,
            "total_normalized_5d_complements": 4096,
            "n_5d_orbits": 1,
            "v5_stabilizer_order": len(stab_mats),
            "canonical_v5_basis_masks": V5,
            "n_3d_subspaces_in_v5": 155,
            "n_3d_orbits_in_v5": len(orbs3),
            "total_r16_raw_codes": n_raw,
            "total_r16_after_155x3d_sat": n_kept,
            "total_r16_sat": tot_s,
            "total_r16_unsat": tot_u,
            "total_r16_abort": tot_ab,
            "total_nodes_vs3_sym": tot_nd,
            "solve_5d_sec": solve_sec,
            "total_4d_farkas_bb_nodes": total_4d_bb_nodes,
            "vanilla_vs3_crosscheck_200": {"checked": len(sample_codes), "sat": sv, "unsat": uv, "abort": abv},
            "elapsed_sec": elapsed,
            "positive_control": pos_ctrl,
        }
        Path(args.out).write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        print(
            f"\n>>> PROVED Group_D4_F2 = 20 EXACT in {elapsed}s! "
            f"(4,096 5D complements -> 1 canonical orbit V_5 -> {n_raw:,} raw -> {n_kept:,} after 155x 3D-SAT -> "
            f"ALL {tot_u:,} UNSAT, 0 SAT, 0 ABORT in {solve_sec}s!) <<<",
            flush=True,
        )


if __name__ == "__main__":
    main()
