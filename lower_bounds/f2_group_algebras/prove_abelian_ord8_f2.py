#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT
Copyright (c) 2026 Scientist42

Self-contained exact lower-bound proofs for the two remaining order-8 modular
group algebras over F_2:
  1. F_2[C_4 x C_2] >= 20 (with verified rank-21 scheme Group_C4xC2_F2_r21.json -> [20, 21], Gap 1)
     via the 3-step I^3-Ideal Elimination Ladder (dim I^3 = 3) + verified Aut_alg(I^3)
     + 128 left-units collapsing ALL 4,096 normalized 5D complements into 1 SINGLE
     canonical orbit V_5 (full stabilizer |Stab(V_5)| = 8 via Schreier generators) +
     155 conservative 3D-SAT tables (21 orbits) + exact Fraction Farkas LP bounds +
     C enumerator + 128-unit right-associativity symmetry breaking in vs3_sym!
  2. F_2[C_2^3] >= 19 (with verified rank-21 scheme Group_C2xC2xC2_F2_r21.json -> [19, 21], Gap 2)
     via the 3-step (z*I)-Ideal Elimination Ladder (dim z*I = 3) + verified Aut_alg(z*I)
     + 128 left-units collapsing ALL 4,096 normalized 5D complements into 1 SINGLE
     canonical orbit V_5 (|Stab(V_5)| = 384) + 155 conservative 3D-SAT tables (9 orbits) +
     C enumerator (0 feasible codes at R_5 = 15) + directly verified rank-16 witness on V_5
     proving the exact 3-step ladder sharpness barrier rk(V_5) = 16!

Every automorphism generator, left-unit, right-unit isotopy, positive control (mapped from
the verified rank-21 schemes onto the 5D orbit reps), exact Fraction Farkas dual bound,
and 60-code vanilla-vs3 cross-check is verified directly on the 8x8x8 group-algebra tensor.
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
    if (argc < 4) return 2;
    int target_R = atoi(argv[1]);
    FILE *fc = fopen(argv[2], "r");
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
    fout = fopen(argv[3], "w");
    if (!fout) return 2;
    int init_sum[512] = {0};
    dfs(0, target_R, init_sum);
    fclose(fout);
    printf("TOTAL_SOLS %lld\n", n_sols);
    return 0;
}
"""


def compile_tools(work_dir: Path):
    vs3_src = REPO / "lower_bounds" / "p7_and_m68" / "vs3.cc"
    vs3_sym_src = HERE / "vs3_sym.cc"
    vs3_bin = work_dir / "vs3_ab"
    vs3_sym_bin = work_dir / "vs3_sym_ab"
    enum_bin = work_dir / "enum_ab_v5"

    if not vs3_bin.exists():
        subprocess.run(["g++", "-O3", "-march=native", str(vs3_src), "-o", str(vs3_bin)], check=True)
    if not vs3_sym_bin.exists():
        subprocess.run(["g++", "-O3", "-march=native", str(vs3_sym_src), "-o", str(vs3_sym_bin)], check=True)

    enum_c = work_dir / "enum_ab_v5.c"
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


def apply_lin(img, v):
    out = 0
    for i in range(8):
        if (v >> i) & 1:
            out ^= img[i]
    return out


def compose_lin(f, g):
    return tuple(apply_lin(f, g[i]) for i in range(8))


def build_2d_cuts_f2(basis_elems, mul8):
    d = len(basis_elems)
    N = 1 << d
    slices = {}
    for a in range(1, N):
        el = 0
        for bi in range(d):
            if (a >> bi) & 1:
                el ^= basis_elems[bi]
        slices[a] = [[(mul8(el, 1 << j) >> k) & 1 for k in range(8)] for j in range(8)]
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


def run_vs3_3d_shard(args):
    vs3_bin, sym_file, k, n_shards, maxnodes, tf, cf = args
    cmd = [vs3_bin]
    if sym_file:
        cmd += ["--sym", sym_file]
    cmd += ["--shard", f"{k}/{n_shards}", "--maxnodes", str(maxnodes), tf, cf]
    p = subprocess.run(cmd, capture_output=True, text=True)
    s, u, ab, nd = parse_vs3(p.stderr)
    hits = [ln for ln in p.stdout.splitlines() if ('"SAT"' in ln or '"ABORT"' in ln)]
    return k, s, u, ab, nd, hits


def inv_lin8(M):
    """Exact inverse of an invertible 8x8 F_2 matrix stored as 8 column bitmasks."""
    rows = [sum((((M[c] >> r) & 1) << c) for c in range(8)) for r in range(8)]
    inv_rows = [1 << r for r in range(8)]
    for col in range(8):
        piv = next(r for r in range(col, 8) if (rows[r] >> col) & 1)
        rows[col], rows[piv] = rows[piv], rows[col]
        inv_rows[col], inv_rows[piv] = inv_rows[piv], inv_rows[col]
        for r in range(8):
            if r != col and ((rows[r] >> col) & 1):
                rows[r] ^= rows[col]
                inv_rows[r] ^= inv_rows[col]
    inv_cols = tuple(sum((((inv_rows[r] >> c) & 1) << r) for r in range(8)) for c in range(8))
    assert compose_lin(inv_cols, M) == tuple(1 << i for i in range(8))
    return inv_cols


def certified_lp_lb_int(A_ge, b_ge):
    """Exact Fraction Farkas-dual integer lower bound for min 1^T x s.t. A_ge x >= b_ge, x >= 0."""
    m = len(A_ge)
    n = len(A_ge[0])
    A_ub = np.array([[-v for v in row] for row in A_ge], dtype=float)
    b_ub = np.array([-v for v in b_ge], dtype=float)
    res = linprog(np.ones(n), A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs")
    assert res.success, f"LP failed: {res.message}"
    raw_y = -np.array(res.ineqlin.marginals, dtype=float)
    y_q = [Fraction(max(0.0, float(v))).limit_denominator(100000) for v in raw_y]
    col_sums = [sum(y_q[i] * A_ge[i][j] for i in range(m)) for j in range(n)]
    col_max = max(col_sums)
    if col_max <= 0:
        return 0
    if col_max > 1:
        y_q = [v / col_max for v in y_q]
    assert all(v >= 0 for v in y_q)
    for j in range(n):
        assert sum(y_q[i] * A_ge[i][j] for i in range(m)) <= 1
    dual_val = sum(y_q[i] * b_ge[i] for i in range(m))
    return math.ceil(dual_val)


def prove_5d_group(
    name: str,
    mul_g_tab,
    K3_bas,
    quot_bas,
    alg_gens,
    scheme_path: Path,
    td: Path,
    vs3_bin: str,
    vs3_sym_bin: str,
    enum_bin: str,
    workers: int,
    target_R5: int = 16,
    witness_rank: int | None = None,
):
    t0 = time.time()
    assert all(mul_g_tab[i][j] == mul_g_tab[j][i] for i in range(8) for j in range(8)), "Expected abelian group"
    T8 = [[[1 if mul_g_tab[i][j] == k else 0 for k in range(8)] for j in range(8)] for i in range(8)]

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

    # Verify K3 is a 3D two-sided ideal!
    _, K3 = span_set(K3_bas)
    K3_set = set(K3)
    assert len(K3) == 8
    for a in K3:
        for j in range(8):
            assert mul8(1 << j, a) in K3_set and mul8(a, 1 << j) in K3_set

    # Verify all algebra automorphism generators preserve multiplication AND K3!
    for g in alg_gens:
        assert len(span_set(list(g))[0]) == 8
        for i in range(8):
            for j in range(8):
                assert mul8(g[i], g[j]) == g[mul_g_tab[i][j]]
        for a in K3:
            assert apply_lin(g, a) in K3_set

    inv8 = {}
    for u in range(256):
        if u.bit_count() & 1:
            p = u
            while mul8(u, p) != 1:
                p = mul8(p, u)
            inv8[u] = p
    assert len(inv8) == 128

    # Collapse ALL 4,096 normalized 5D complements of K3 under <L_u, alg_gens>
    K3_list = sorted(K3)
    q1, q2, q3, q4 = quot_bas
    all_V5 = sorted({
        canon_sub([1, q1 ^ k1, q2 ^ k2, q3 ^ k3, q4 ^ k4])
        for k1 in K3_list for k2 in K3_list for k3 in K3_list for k4 in K3_list
    })
    assert len(all_V5) == 4096

    id_lin = tuple(1 << i for i in range(8))
    L_mats = {u: tuple(mul8(u, 1 << i) for i in range(8)) for u in inv8}
    unvisited = set(all_V5)
    v5_orbits = []
    v5_to_orb = {}
    while unvisited:
        rep = min(unvisited)
        orb_map = {rep: id_lin}
        orb_pair = {rep: (1, id_lin)}
        schreier_pairs = set()
        unvisited.remove(rep)
        q = [rep]
        while q:
            cur = q.pop(0)
            M = orb_map[cur]
            u_cur, phi_cur = orb_pair[cur]
            _, cur_set = span_set(cur)
            for u in cur_set:
                if u.bit_count() & 1:
                    iu = inv8[u]
                    nxt = canon_sub([mul8(iu, v) for v in cur])
                    u_new, phi_new = mul8(iu, u_cur), phi_cur
                    if nxt in unvisited:
                        unvisited.remove(nxt)
                        orb_map[nxt] = compose_lin(L_mats[iu], M)
                        orb_pair[nxt] = (u_new, phi_new)
                        q.append(nxt)
                    elif nxt in orb_pair:
                        u_old, phi_old = orb_pair[nxt]
                        inv_old = inv_lin8(phi_old)
                        phi_st = compose_lin(inv_old, phi_new)
                        u_st = apply_lin(inv_old, mul8(inv8[u_old], u_new))
                        schreier_pairs.add((u_st, phi_st))
            for im in alg_gens:
                nxt = canon_sub([apply_lin(im, v) for v in cur])
                u_new, phi_new = apply_lin(im, u_cur), compose_lin(im, phi_cur)
                if nxt in unvisited:
                    unvisited.remove(nxt)
                    orb_map[nxt] = compose_lin(im, M)
                    orb_pair[nxt] = (u_new, phi_new)
                    q.append(nxt)
                elif nxt in orb_pair:
                    u_old, phi_old = orb_pair[nxt]
                    inv_old = inv_lin8(phi_old)
                    phi_st = compose_lin(inv_old, phi_new)
                    u_st = apply_lin(inv_old, mul8(inv8[u_old], u_new))
                    schreier_pairs.add((u_st, phi_st))
        oid = len(v5_orbits)
        for c, M in orb_map.items():
            v5_to_orb[c] = (oid, M)
        v5_orbits.append({"oid": oid, "rep_canon": rep, "size": len(orb_map), "schreier_pairs": sorted(schreier_pairs)})
    assert sum(o["size"] for o in v5_orbits) == 4096
    print(f"[{name}] 4,096 normalized 5D complements of K3 -> {len(v5_orbits)} orbits, sizes={[o['size'] for o in v5_orbits]} ({time.time()-t0:.2f}s)", flush=True)

    # Build 128 right-unit associativity isotopies (I, R_r^T, R_{r^-1})
    units = sorted(inv8.keys())
    b_maps, c_maps = [], []
    for r in units:
        ir = inv8[r]
        cols = [mul8(1 << j, r) for j in range(8)]
        b_maps.append([sum((1 << j) for j in range(8) if bin(val & cols[j]).count("1") & 1) for val in range(256)])
        c_maps.append([mul8(val, ir) for val in range(256)])
    sym_file = td / f"sym128_{name}.txt"
    with open(sym_file, "w", encoding="utf-8") as sf:
        sf.write("128\n")
        for ri in range(128):
            sf.write(" ".join(map(str, b_maps[ri])) + "\n")
            sf.write(" ".join(map(str, c_maps[ri])) + "\n")

    # Positive control from verified UB scheme!
    sdata = json.loads(scheme_path.read_text(encoding="utf-8"))
    ub_rank = sdata["rank"]
    U_ub, V_ub, W_ub = sdata["u"], sdata["v"], sdata["w"]
    for i in range(8):
        for j in range(8):
            for k in range(8):
                val = 0
                for t in range(ub_rank):
                    val ^= (U_ub[t][i] & V_ub[t][j] & W_ub[t][k])
                assert val == T8[i][j][k]
    u_ub_m = [sum((U_ub[t][i] << i) for i in range(8)) for t in range(ub_rank)]
    cur_bas = [1 << i for i in range(8)]
    cur_terms = list(range(ub_rank))
    for _ in range(3):
        _, cur_set = span_set(cur_bas)
        z_cur = next(v for v in cur_set if v != 0 and v in K3_set)
        t_el = next(t for t in cur_terms if bin(u_ub_m[t] & z_cur).count("1") & 1)
        cur_terms.remove(t_el)
        cur_bas, _ = span_set([v for v in cur_set if (bin(u_ub_m[t_el] & v).count("1") & 1) == 0])
    assert len(cur_bas) == 5 and len(cur_terms) == ub_rank - 3
    _, elim_set = span_set(cur_bas)
    u_el = next(v for v in elim_set if v.bit_count() & 1)
    iu_el = inv8[u_el]
    W_elim = canon_sub([mul8(iu_el, v) for v in cur_bas])
    pos_oid, M_to_elim_0 = v5_to_orb[W_elim]
    M_to_elim = compose_lin(L_mats[u_el], M_to_elim_0)

    dot5 = [[bin(a & u).count("1") & 1 for u in range(32)] for a in range(32)]
    dot3 = [[bin(a & u).count("1") & 1 for u in range(8)] for a in range(8)]
    unit_gens = [1 << i for i in range(1, 8)]
    L_gens = [tuple(mul8(u, 1 << i) for i in range(8)) for u in unit_gens]
    all_lin_gens = list(alg_gens) + L_gens

    orb_certs = []
    tot_raw_all = tot_kept_all = tot_unsat_all = tot_nodes_all = 0
    for od5 in v5_orbits:
        oid = od5["oid"]
        V5 = list(od5["rep_canon"])
        def vec_in_V5(a, _V5=V5):
            el = 0
            for bi in range(5):
                if (a >> bi) & 1:
                    el ^= _V5[bi]
            return el

        tf5 = td / f"v5_{name}_{oid}.txt"
        T5_masks = [[mul8(V5[bi], 1 << j) for j in range(8)] for bi in range(5)]
        tf5.write_text("5 8 8\n" + "\n".join(" ".join(map(str, row)) for row in T5_masks) + "\n", encoding="utf-8")

        pos_ok = None
        if oid == pos_oid:
            img_V5 = [apply_lin(M_to_elim, b) for b in V5]
            pos_u = sorted(sum((1 << bi) for bi in range(5) if bin(u_ub_m[t] & img_V5[bi]).count("1") & 1) for t in cur_terms)
            pos_cf = td / f"pos_{name}_{oid}.txt"
            pos_cf.write_text(" ".join(map(str, pos_u)) + "\n", encoding="utf-8")
            pv = subprocess.run([vs3_bin, "--maxnodes", "500000", str(tf5), str(pos_cf)], capture_output=True, text=True)
            ps = subprocess.run([vs3_sym_bin, "--sym", str(sym_file), "--maxnodes", "500000", str(tf5), str(pos_cf)], capture_output=True, text=True)
            sv, _, abv, _ = parse_vs3(pv.stderr)
            ss, _, abs_, _ = parse_vs3(ps.stderr)
            assert ss == 1, f"Positive control failed on {name} orb {oid}: vs3={(sv,abv)}, vs3_sym={(ss,abs_)}"
            sat_obj = json.loads([ln for ln in ps.stdout.splitlines() if '"SAT"' in ln][0])
            Us, Vs, Ws = sat_obj["u"], sat_obj["v"], sat_obj["w"]
            for ri in range(128):
                bm, cm = b_maps[ri], c_maps[ri]
                for a in range(5):
                    for j in range(8):
                        acc = 0
                        for t in range(len(Us)):
                            if ((Us[t] >> a) & 1) and ((bm[Vs[t]] >> j) & 1):
                                acc ^= cm[Ws[t]]
                        assert acc == T5_masks[a][j]
            pos_ok = {"mapped_rank": len(pos_u), "vs3_sat": sv == 1, "vs3_sym_sat": ss == 1, "all_128_right_units_verified": True}
            print(f"  [{name} orb {oid}] Positive control rank={len(pos_u)} SAT in vs3_sym (128/128 isotopies verified)!", flush=True)

        # Solve all 155 3D subspaces of V5
        _, cuts5 = build_2d_cuts_f2(V5, mul8)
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
                bas3, sp = [], {0}
                for a in ker:
                    if a not in sp:
                        bas3.append(a); sp = sp | {s ^ a for s in sp}
                        if len(bas3) == 3:
                            break
                elems3 = [vec_in_V5(a) for a in bas3]
                proj = [sum((1 << bi) for bi in range(3) if dot5[bas3[bi]][u5]) for u5 in range(32)]
                subs3.append((tri, canon_sub(elems3), elems3, proj))
        assert len(subs3) == 155

        orb_info, orbs3 = {}, []
        for tri, cs, elems3, proj in subs3:
            if cs in orb_info:
                o3id, M = orb_info[cs]
                orbs3[o3id]["members"].append((tri, elems3, proj, M))
                continue
            o3id = len(orbs3)
            omap = {cs: id_lin}
            q = [cs]
            while q:
                cur = q.pop(0); M = omap[cur]
                for G in all_lin_gens:
                    nxt = canon_sub([apply_lin(G, v) for v in cur])
                    if nxt not in omap:
                        omap[nxt] = compose_lin(G, M); q.append(nxt)
            for c, M in omap.items():
                orb_info[c] = (o3id, M)
            orbs3.append({"rep": elems3, "members": [(tri, elems3, proj, id_lin)]})

        n_3d_aborts_total = 0
        for oi, od3 in enumerate(orbs3):
            B3 = od3["rep"]
            rks3 = {a: rk8((B3[0] if (a & 1) else 0) ^ (B3[1] if ((a >> 1) & 1) else 0) ^ (B3[2] if ((a >> 2) & 1) else 0)) for a in range(1, 8)}
            _, c3 = build_2d_cuts_f2(B3, mul8)
            A3_ge = [[dot3[a][u] for u in range(1, 8)] for a in range(1, 8)]
            b3_ge = [rks3[a] for a in range(1, 8)]
            for p1, p2, rk2 in c3:
                A3_ge.append([1 if (dot3[p1][u] or dot3[p2][u]) else 0 for u in range(1, 8)])
                b3_ge.append(rk2)
            rk_exact = certified_lp_lb_int(A3_ge, b3_ge)
            tf3 = td / f"o3_{name}_{oid}_{oi}.txt"
            tf3.write_text("3 8 8\n" + "\n".join(" ".join(str(mul8(B3[bi], 1 << j)) for j in range(8)) for bi in range(3)) + "\n")
            while True:
                codes = [
                    t for t in combinations_with_replacement(range(1, 8), rk_exact)
                    if all(sum(dot3[a][u] for u in t) >= rks3[a] for a in range(1, 8))
                    and all(sum(1 for u in t if (dot3[p1][u] or dot3[p2][u])) >= rk2 for p1, p2, rk2 in c3)
                ]
                if not codes:
                    rk_exact += 1; continue
                cf3 = td / f"c3_{name}_{oid}_{oi}_{rk_exact}.txt"
                cf3.write_text("\n".join(" ".join(map(str, t)) for t in codes) + "\n")
                n_sh3 = min(workers, len(codes)) if len(codes) >= 8 else 1
                s = ab = 0
                hits_all = []
                if n_sh3 == 1:
                    _, s, _, ab, _, hits_all = run_vs3_3d_shard((vs3_sym_bin, str(sym_file), 0, 1, 300000, str(tf3), str(cf3)))
                else:
                    with ProcessPoolExecutor(max_workers=n_sh3) as ex:
                        for fut in as_completed([ex.submit(run_vs3_3d_shard, (vs3_sym_bin, str(sym_file), k, n_sh3, 300000, str(tf3), str(cf3))) for k in range(n_sh3)]):
                            _, sk, _, abk, _, hk = fut.result()
                            s += sk; ab += abk; hits_all.extend(hk)
                if s > 0 or ab > 0:
                    n_3d_aborts_total += ab
                    sat_set = {tuple(sorted(json.loads(ln)["u"])) for ln in hits_all if '"SAT"' in ln}
                    for ln in hits_all:
                        if '"ABORT"' in ln:
                            sat_set.add(codes[json.loads(ln)["id"]])
                    break
                rk_exact += 1
            od3["exact_rk"] = rk_exact
            od3["sat_min"] = sat_set
        print(f"  [{name} orb {oid}] Finished {len(orbs3)} 3D orbits (rks={sorted(o['exact_rk'] for o in orbs3)}, 3d_aborts={n_3d_aborts_total}) in {time.time()-t0:.1f}s", flush=True)

        exact_3d, checks_155 = {}, []
        for od3 in orbs3:
            B3_rep, rk_ex, sat_min = od3["rep"], od3["exact_rk"], od3["sat_min"]
            for tri, elems3, proj, M in od3["members"]:
                exact_3d[tri] = rk_ex
                img = [apply_lin(M, b) for b in B3_rep]
                combo_to_vec = {(elems3[0] if (c & 1) else 0) ^ (elems3[1] if (c & 2) else 0) ^ (elems3[2] if (c & 4) else 0): c for c in range(8)}
                A_rows3 = [combo_to_vec[v] for v in img]
                pull = [sum((1 << bi) for bi in range(3) if bin(uh & A_rows3[bi]).count("1") & 1) for uh in range(8)]
                pp = [pull[proj[u5]] for u5 in range(32)]
                assert pp[tri[0]] == 0 and pp[tri[1]] == 0 and pp[tri[2]] == 0
                checks_155.append((tri, rk_ex, pp, sat_min))

        # 4D hyperplane exact Fraction Farkas LP lower bounds
        lb_4d = [0] * 32
        max_c = [0] * 32
        for h in range(1, 32):
            ker = [a for a in range(1, 32) if dot5[a][h] == 0]
            reps, u_to_col = [], {}
            for u in range(1, 32):
                if u == h: continue
                r = min(u, u ^ h)
                if r not in u_to_col:
                    u_to_col[r] = u_to_col[r ^ h] = len(reps); reps.append(r)
            A4_ge, b4_ge = [], []
            for a in ker:
                A4_ge.append([1 if dot5[a][r] else 0 for r in reps]); b4_ge.append(rk8(vec_in_V5(a)))
            for p1, p2, rk2 in cuts5:
                if dot5[p1][h] == 0 and dot5[p2][h] == 0:
                    A4_ge.append([1 if (dot5[p1][r] or dot5[p2][r]) else 0 for r in reps]); b4_ge.append(rk2)
            for c_idx, r in enumerate(reps):
                tri = tuple(sorted((h, r, r ^ h)))
                row = [1] * 15; row[c_idx] = 0
                A4_ge.append(row); b4_ge.append(exact_3d[tri])
            lb_4d[h] = certified_lp_lb_int(A4_ge, b4_ge)
            max_c[h] = max(0, target_R5 - lb_4d[h])

        # C enumerator + 155x conservative 3D-SAT filter
        cuts_c = [(sum((1 << u) for u in range(1, 32) if dot5[a][u]), rk8(vec_in_V5(a))) for a in range(1, 32)]
        cuts_c += [(sum((1 << u) for u in range(1, 32) if dot5[p1][u] or dot5[p2][u]), rk2) for p1, p2, rk2 in cuts5]
        tri_cuts = [(tri[0], tri[1], tri[2], max(0, target_R5 - rk_ex)) for tri, rk_ex, _, _ in checks_155]
        cuts_file = td / f"cuts_{name}_{oid}.txt"
        raw_file = td / f"raw_{name}_{oid}.txt"
        clines = [f"{len(cuts_c)} {len(tri_cuts)}"]
        clines += [f"{m} {req}" for m, req in cuts_c]
        clines += [f"{a} {b} {c} {lim}" for a, b, c, lim in tri_cuts]
        clines.append(" ".join(str(max_c[u]) for u in range(1, 32)))
        cuts_file.write_text("\n".join(clines) + "\n", encoding="utf-8")

        subprocess.run([enum_bin, str(target_R5), str(cuts_file), str(raw_file)], capture_output=True, text=True, check=True)
        raw_lines = raw_file.read_text(encoding="utf-8").splitlines()
        n_raw = len(raw_lines)
        kept = []
        for ln in raw_lines:
            us = tuple(int(x) for x in ln.split())
            c32 = [0] * 32
            for u in us: c32[u] += 1
            ok = True
            for tri, rk_ex, pp, sat_min in checks_155:
                if target_R5 - (c32[tri[0]] + c32[tri[1]] + c32[tri[2]]) == rk_ex:
                    if tuple(sorted(pp[u] for u in us if u not in tri)) not in sat_min:
                        ok = False; break
            if ok:
                kept.append(us)
        n_kept = len(kept)
        # Extract & directly verify full Stab(V5) isotopies from Schreier generators on T5_masks!
        v5_to_mask = {vec_in_V5(a): a for a in range(32)}
        V5_canon = canon_sub(V5)
        stab_gens_raw = []
        for u, phi in od5["schreier_pairs"]:
            cand = [mul8(u, apply_lin(phi, b)) for b in V5]
            assert canon_sub(cand) == V5_canon
            M_u = tuple(v5_to_mask[c] for c in cand)
            # Verify full tensor isotopy on T5_masks:
            # (L_u o phi)(V5[i]) * phi(e_j) = (L_u o phi)(V5[i] * e_j)!
            for bi in range(5):
                lhs_v = vec_in_V5(M_u[bi])
                for j in range(8):
                    assert mul8(lhs_v, phi[j]) == mul8(u, apply_lin(phi, T5_masks[bi][j]))
            stab_gens_raw.append(M_u)
        def mul5(A, B):
            res = []
            for i in range(5):
                v = 0
                for j in range(5):
                    if (B[i] >> j) & 1: v ^= A[j]
                res.append(v)
            return tuple(res)
        id5 = (1, 2, 4, 8, 16)
        stab_grp = {id5}; sq = [id5]
        while sq:
            cur = sq.pop()
            for g in stab_gens_raw:
                nxt = mul5(g, cur)
                if nxt not in stab_grp:
                    stab_grp.add(nxt); sq.append(nxt)
        # Precompute dual pull-back maps on u5 in 0..31: u'[i] = <u, M[i]>
        stab_umaps = [
            [sum((1 << bi) for bi in range(5) if bin(u5 & M[bi]).count("1") & 1) for u5 in range(32)]
            for M in sorted(stab_grp)
        ]
        # Canonicalize kept codes under verified Stab(V5)!
        kept_canon_set = set()
        for us in kept:
            best = min(tuple(sorted(um[u] for u in us)) for um in stab_umaps)
            kept_canon_set.add(best)
        kept_canon = sorted(kept_canon_set)
        n_canon = len(kept_canon)
        print(f"  [{name} orb {oid} (sz={od5['size']})] 3D_orbs={len(orbs3)}, |Stab(V5)|={len(stab_umaps)}, raw@{target_R5}={n_raw:,} -> 3D-SAT={n_kept:,} -> Stab-canon={n_canon:,}", flush=True)

        t_solve = time.time()
        tot_s = tot_u = tot_ab = tot_nd = 0
        van_check = {"checked": 0, "sat": 0, "unsat": 0, "abort": 0}
        if n_canon > 0:
            kept_file = td / f"kept_{name}_{oid}.txt"
            kept_file.write_text("\n".join(" ".join(map(str, t)) for t in kept_canon) + "\n", encoding="utf-8")
            # Parallel vanilla cross-check up to 60 canonical codes
            step = max(1, n_canon // 60)
            scodes = kept_canon[::step][:60]
            sf = td / f"van_{name}_{oid}.txt"
            sf.write_text("\n".join(" ".join(map(str, t)) for t in scodes) + "\n", encoding="utf-8")
            nv_sh = min(workers, len(scodes))
            sv = uv = abv = 0
            with ProcessPoolExecutor(max_workers=nv_sh) as ex:
                for fut in as_completed([ex.submit(run_vs3_shard, (vs3_bin, None, k, nv_sh, 20000000, str(tf5), str(sf))) for k in range(nv_sh)]):
                    _, sk, uk, abk, _ = fut.result()
                    sv += sk; uv += uk; abv += abk
            assert sv == 0 and abv == 0, f"Vanilla cross-check incomplete: SAT={sv}, ABORT={abv}"
            van_check = {"checked": len(scodes), "sat": sv, "unsat": uv, "abort": abv}

            n_shards = min(workers, n_canon)
            with ProcessPoolExecutor(max_workers=n_shards) as ex:
                futs = [
                    ex.submit(run_vs3_shard, (vs3_sym_bin, str(sym_file), k, n_shards, 2000000, str(tf5), str(kept_file)))
                    for k in range(n_shards)
                ]
                for fut in as_completed(futs):
                    _, s, u, ab, nd = fut.result()
                    tot_s += s; tot_u += u; tot_ab += ab; tot_nd += nd
        solve_sec = round(time.time() - t_solve, 2)
        assert tot_s == 0 and tot_ab == 0 and tot_u == n_canon, f"FAIL {name} orb {oid}: S={tot_s} U={tot_u} AB={tot_ab}"
        print(f"  [{name} orb {oid}] ALL {tot_u:,}/{n_canon:,} Stab-canon UNSAT (0 SAT, 0 ABORT, {tot_nd:,} nodes, {solve_sec}s; vanilla {van_check['unsat']}/{van_check['checked']} UNSAT)!", flush=True)
        tot_raw_all += n_raw; tot_kept_all += n_kept; tot_unsat_all += tot_u; tot_nodes_all += tot_nd
        sharp_wit = None
        if witness_rank is not None:
            # Construct & directly verify an explicit rank-`witness_rank` scheme on V5
            max_cw = [max(0, witness_rank - lb_4d[u]) for u in range(32)]
            tri_cw = [(tri[0], tri[1], tri[2], max(0, witness_rank - rk_ex)) for tri, rk_ex, _, _ in checks_155]
            w_cuts_f = td / f"wcuts_{name}_{oid}.txt"
            w_raw_f = td / f"wraw_{name}_{oid}.txt"
            wlines = [f"{len(cuts_c)} {len(tri_cw)}"]
            wlines += [f"{m} {req}" for m, req in cuts_c]
            wlines += [f"{a} {b} {c} {lim}" for a, b, c, lim in tri_cw]
            wlines.append(" ".join(str(max_cw[u]) for u in range(1, 32)))
            w_cuts_f.write_text("\n".join(wlines) + "\n", encoding="utf-8")
            subprocess.run([enum_bin, str(witness_rank), str(w_cuts_f), str(w_raw_f)], capture_output=True, text=True, check=True)
            w_canon = set()
            for ln in w_raw_f.read_text(encoding="utf-8").splitlines():
                us = tuple(int(x) for x in ln.split())
                c32 = [0] * 32
                for u in us: c32[u] += 1
                ok = True
                for tri, rk_ex, pp, sat_min in checks_155:
                    if witness_rank - (c32[tri[0]] + c32[tri[1]] + c32[tri[2]]) == rk_ex:
                        if tuple(sorted(pp[u] for u in us if u not in tri)) not in sat_min:
                            ok = False; break
                if ok:
                    w_canon.add(min(tuple(sorted(um[u] for u in us)) for um in stab_umaps))
            w_list = sorted(w_canon)
            w_cf = td / f"wcodes_{name}_{oid}.txt"
            w_cf.write_text("\n".join(" ".join(map(str, t)) for t in w_list) + "\n", encoding="utf-8")
            sat_lines = []
            nw_sh = min(workers, len(w_list)) if len(w_list) > 0 else 1
            with ProcessPoolExecutor(max_workers=nw_sh) as ex:
                for fut in as_completed([ex.submit(run_vs3_3d_shard, (vs3_sym_bin, str(sym_file), k, nw_sh, 200000, str(tf5), str(w_cf))) for k in range(nw_sh)]):
                    _, _, _, _, _, hk = fut.result()
                    sat_lines.extend([ln for ln in hk if '"SAT"' in ln])
            assert sat_lines, f"Expected sharpness witness at rank {witness_rank} on {name} orb {oid} (checked {len(w_list)} canon codes)"
            wobj = json.loads(sat_lines[0])
            Wu, Wv, Ww = wobj["u"], wobj["v"], wobj["w"]
            assert len(Wu) == len(Wv) == len(Ww) == witness_rank
            for a in range(5):
                for j in range(8):
                    acc = 0
                    for t in range(witness_rank):
                        if ((Wu[t] >> a) & 1) and ((Wv[t] >> j) & 1):
                            acc ^= Ww[t]
                    assert acc == T5_masks[a][j]
            sharp_wit = {
                "rank": witness_rank,
                "u_masks": Wu,
                "v_masks": Wv,
                "w_masks": Ww,
                "all_5x8x8_verified": True,
            }
            print(f"  [{name} orb {oid}] Verified sharpness witness on V5 at rank={witness_rank} (5x8x8 exact match)!", flush=True)

        orb_certs.append({
            "orbit_id": oid,
            "orbit_size": od5["size"],
            "rep_basis_masks": V5,
            "stab_v5_order": len(stab_umaps),
            "n_3d_orbits": len(orbs3),
            "n_3d_aborts": n_3d_aborts_total,
            "raw_codes": n_raw,
            "kept_after_3dsat": n_kept,
            "stab_canon_codes": n_canon,
            "unsat": tot_u,
            "sat": tot_s,
            "abort": tot_ab,
            "nodes": tot_nd,
            "solve_sec": solve_sec,
            "vanilla_crosscheck": van_check,
            "positive_control": pos_ok,
            "sharpness_witness_v5": sharp_wit,
        })

    return {
        "problem": f"Group_{name}_F2",
        "field": 2,
        "dims": [8, 8, 8],
        "proved_lb": 3 + target_R5 + 1,
        "verified_ub": ub_rank,
        "status": "exact" if (3 + target_R5 + 1 == ub_rank) else "open",
        "K3_dim": 3,
        "K3_basis_masks": K3_bas,
        "verified_aut_generators": len(alg_gens),
        "total_normalized_5d_complements": 4096,
        "n_5d_orbits": len(v5_orbits),
        "target_5d_unsat_rank": target_R5,
        "total_raw_codes": tot_raw_all,
        "total_after_3dsat": tot_kept_all,
        "total_unsat": tot_unsat_all,
        "total_sat": 0,
        "total_abort": 0,
        "total_nodes": tot_nodes_all,
        "elapsed_sec": round(time.time() - t0, 2),
        "orbits": orb_certs,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=min(28, os.cpu_count() or 8))
    ap.add_argument("--out", type=str, default=str(HERE / "cert_f2_abelian_ord8.json"))
    ap.add_argument("--c4c2-scheme", type=str, default=str(REPO / "schemes" / "tensors" / "Group_C4xC2_F2_r21.json"))
    ap.add_argument("--c23-scheme", type=str, default=str(REPO / "schemes" / "tensors" / "Group_C2xC2xC2_F2_r21.json"))
    args = ap.parse_args()

    with tempfile.TemporaryDirectory() as td_str:
        td = Path(td_str)
        vs3_bin, vs3_sym_bin, enum_bin = compile_tools(td)

        # 1. F_2[C_4 x C_2]: mul(a+4b, c+4d) = (a+c)%4 + 4*(b^d)
        mul_c4c2 = [[((i % 4) + (j % 4)) % 4 + 4 * ((i // 4) ^ (j // 4)) for j in range(8)] for i in range(8)]
        def amul_c4c2(a, b):
            res = 0
            for i in range(8):
                if (a >> i) & 1:
                    for j in range(8):
                        if (b >> j) & 1:
                            res ^= 1 << mul_c4c2[i][j]
            return res
        x, y = 3, 17
        x2 = amul_c4c2(x, x); x3 = amul_c4c2(x2, x)
        xy = amul_c4c2(x, y); x2y = amul_c4c2(x2, y); x3y = amul_c4c2(x3, y)
        def c4c2_aut(X, Y):
            uX, uY = 1 ^ X, 1 ^ Y
            pows = [1, uX, amul_c4c2(uX, uX), amul_c4c2(amul_c4c2(uX, uX), uX)]
            return tuple(pows + [amul_c4c2(p, uY) for p in pows])
        gens_c4c2 = [c4c2_aut(X, Y) for (X, Y) in [
            (x ^ x2, y), (x ^ x3, y), (x ^ y, y), (x ^ xy, y), (x ^ x2y, y), (x ^ x3y, y),
            (x, y ^ x2), (x, y ^ x3), (x, y ^ xy), (x, y ^ x2y), (x, y ^ x3y),
        ]]
        cert_c4c2 = prove_5d_group(
            "C4xC2", mul_c4c2, [x3, x2y, x3y], [x, x2, y, xy], gens_c4c2,
            Path(args.c4c2_scheme), td, vs3_bin, vs3_sym_bin, enum_bin, args.workers, target_R5=16,
        )

        # 2. F_2[C_2^3]: mul(i, j) = i ^ j
        mul_c23 = [[i ^ j for j in range(8)] for i in range(8)]
        def amul_c23(a, b):
            res = 0
            for i in range(8):
                if (a >> i) & 1:
                    for j in range(8):
                        if (b >> j) & 1:
                            res ^= 1 << (i ^ j)
            return res
        xx, yy, zz = 3, 5, 17
        xxy = amul_c23(xx, yy); xxz = amul_c23(xx, zz); yyz = amul_c23(yy, zz); xxyz = amul_c23(xxy, zz)
        def c23_aut(X, Y, Z):
            uX, uY, uZ = 1 ^ X, 1 ^ Y, 1 ^ Z
            cols = []
            for m in range(8):
                v = 1
                if m & 1: v = amul_c23(v, uX)
                if m & 2: v = amul_c23(v, uY)
                if m & 4: v = amul_c23(v, uZ)
                cols.append(v)
            return tuple(cols)
        gens_c23 = [c23_aut(X, Y, Z) for (X, Y, Z) in [
            (yy, xx, zz), (xx ^ yy, yy, zz),
            (xx ^ zz, yy, zz), (xx, yy ^ zz, zz),
            (xx ^ xxy, yy, zz), (xx ^ xxz, yy, zz), (xx ^ yyz, yy, zz), (xx ^ xxyz, yy, zz),
            (xx, yy ^ xxy, zz), (xx, yy ^ xxz, zz), (xx, yy ^ yyz, zz), (xx, yy ^ xxyz, zz),
            (xx, yy, zz ^ xxy), (xx, yy, zz ^ xxz), (xx, yy, zz ^ yyz), (xx, yy, zz ^ xxyz),
        ]]
        cert_c23 = prove_5d_group(
            "C2xC2xC2", mul_c23, [xxz, yyz, xxyz], [xx, yy, zz, xxy], gens_c23,
            Path(args.c23_scheme), td, vs3_bin, vs3_sym_bin, enum_bin, args.workers, target_R5=15, witness_rank=16,
        )

        out = {
            "Group_C4xC2_F2": cert_c4c2,
            "Group_C2xC2xC2_F2": cert_c23,
        }
        Path(args.out).write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
        print(f"\n>>> PROVED Group_C4xC2_F2 >= {cert_c4c2['proved_lb']} (UB {cert_c4c2['verified_ub']}) AND Group_C2xC2xC2_F2 >= {cert_c23['proved_lb']} (UB {cert_c23['verified_ub']})! Saved {args.out} <<<")


if __name__ == "__main__":
    main()
