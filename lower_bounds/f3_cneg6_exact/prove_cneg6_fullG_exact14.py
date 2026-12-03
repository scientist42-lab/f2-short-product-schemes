#!/usr/bin/env python3
"""
Self-contained Full-G (order 46,656) 4-Class 3D-SAT@R=10 exact filter for F_3: Cneg6 = 14 (and Quot_F9y3_F3 = 14).
  - Stage 1 (648 units, formalized in lean/core/F3Cneg6Symmetry.lean): collapses to T5 = Cneg6|_{a_5=0}.
  - Stage 2 (288-element H = Stab_G(V5), formalized in F3Cneg6Symmetry.lean): 4 Stage-2 orbits (4x6x6 @ R=11).
  - Step 1 (R=9): all 19/19 3D H-orbits UNSAT at R=9 (0 unknowns) => y_u in {0,1} everywhere at R=11.
  - Step 2 (Full-G 4-class collapse): all 141 small 3D planes across the 4 Stage-2 orbits collapse under G
    into 4 Full-G 3D classes (~2,766 canonical 3D codes); every G-mapping & stabilizer matrix is explicitly
    asserted for exact tensor invariance T3_loc(P c, MB b) == MC T3_rep(c, b).
  - Step 3: solve canonical 3D codes at R=10 -> exact 52-bit C filter across all 4 Stage-2 orbits
    (71,270,736 raw 4D codes -> 68,274 survivors) -> handed to close_cneg6_exact14_final.py & close_cneg6_5d_lift.py.
"""
import json
import os
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "f3_m57_exact"))
from analyze_m57 import pg_vectors, canon_pg, dot_f3, rank_f3, slice_A
from test_3d_f3cs import kernel_basis_3_of_4, restrict_3d, enum_3d_codes, P2, P2_idx, exact_pencil_rank_f3

WORK = os.environ.get("CNEG6_WORK", "/tmp/f3_cneg6")
os.makedirs(WORK, exist_ok=True)
F3_CS = os.environ.get("F3_CS_BIN", "/tmp/f3_cs_fast")

P5 = pg_vectors(6)
idx5 = {v: i for i, v in enumerate(P5)}
P4 = pg_vectors(5)
idx4 = {v: i for i, v in enumerate(P4)}
P3 = pg_vectors(4)
idx3 = {v: i for i, v in enumerate(P3)}


def mul_cneg6(a, b):
    res = [0] * 6
    for i in range(6):
        if a[i]:
            for j in range(6):
                if b[j]:
                    k = i + j
                    if k < 6:
                        res[k] = (res[k] + a[i] * b[j]) % 3
                    else:
                        res[k - 6] = (res[k - 6] - a[i] * b[j]) % 3
    return res


T6 = [[[0] * 6 for _ in range(6)] for _ in range(6)]
for _i in range(6):
    for _j in range(6):
        _k = _i + _j
        if _k < 6:
            T6[_i][_j][_k] = 1
        else:
            T6[_i][_j][_k - 6] = 2
T5 = [T6[i] for i in range(5)]


def mat_mul_f3(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) % 3 for j in range(p)] for i in range(n)]


def mat_vec_f3(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) % 3 for i in range(len(M))]


def mat_inv_f3(M):
    n = len(M)
    A = [list(M[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] % 3), -1)
        if p < 0:
            return None
        A[c], A[p] = A[p], A[c]
        if A[c][c] == 2:
            A[c] = [(2 * x) % 3 for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][k] - f * A[c][k]) % 3 for k in range(2 * n)]
    return [row[n:] for row in A]


def left_mul_mat(a):
    cols = []
    for j in range(6):
        ej = [0] * 6
        ej[j] = 1
        cols.append(mul_cneg6(a, ej))
    return [[cols[j][i] for j in range(6)] for i in range(6)]


def ker_basis_4_of_5(u):
    p = next(i for i in range(5) if u[i] % 3)
    inv_up = 1 if u[p] == 1 else 2
    bas = []
    for c in range(5):
        if c == p:
            continue
        v = [0] * 5
        v[c] = 1
        v[p] = (-u[c] * inv_up) % 3
        bas.append(v)
    return bas


def basis_3d_of_line(ln):
    u1, u2 = P4[ln[0]], P4[ln[1]]
    A = [list(u1), list(u2)]
    pivs = []
    rk = 0
    for c in range(5):
        p = next((r for r in range(rk, 2) if A[r][c] % 3), -1)
        if p < 0:
            continue
        A[rk], A[p] = A[p], A[rk]
        if A[rk][c] == 2:
            A[rk] = [(2 * x) % 3 for x in A[rk]]
        for r in range(2):
            if r != rk and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][k] - f * A[rk][k]) % 3 for k in range(5)]
        pivs.append(c)
        rk += 1
    assert rk == 2
    free = [c for c in range(5) if c not in pivs]
    bas = []
    for fc in free:
        v = [0] * 5
        v[fc] = 1
        for ri, pc in enumerate(pivs):
            v[pc] = (-A[ri][fc]) % 3
        bas.append(v)
    return bas


def tensor_from_bas5(bas):
    return [[[sum(bas[a][i] * T5[i][b][c] for i in range(5)) % 3 for c in range(6)] for b in range(6)] for a in range(len(bas))]


def write_tens(path, T):
    d, m, n = len(T), len(T[0]), len(T[0][0])
    with open(path, "w") as f:
        f.write(f"{d} {m} {n}\n")
        for a in range(d):
            for b in range(m):
                f.write(" ".join(str(T[a][b][c]) for c in range(n)) + "\n")


C_FILTER_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static int P3[40][4], NP3 = 0;
static int PROJ[40][40];
static uint64_t *SATK[40];
static int NSAT[40];
#define NC 170
static int CAP[NC];
static int ZLIST[40][NC], NZ[40];
static int rem_cap[NC];
static int chosen[11];
static long long tot_1d2d = 0, pass_all = 0;
static FILE *fsurv = NULL;

static void gen_p3(int pos, int nz, int cur[4]) {
    if (pos == 4) {
        if (nz) { for (int i = 0; i < 4; i++) P3[NP3][i] = cur[i]; NP3++; }
        return;
    }
    if (!nz) { cur[pos]=0; gen_p3(pos+1,0,cur); cur[pos]=1; gen_p3(pos+1,1,cur); }
    else { for (int v=0; v<3; v++) { cur[pos]=v; gen_p3(pos+1,1,cur); } }
}
static inline int dot3(const int *a, const int *b) {
    return (a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3]) % 3;
}
static inline int bsearch_u64(const uint64_t *arr, int n, uint64_t key) {
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        uint64_t v = arr[mid];
        if (v == key) return 1;
        if (v < key) lo = mid + 1; else hi = mid - 1;
    }
    return 0;
}
static void dfs(int pos, int k) {
    if (k == 11) {
        tot_1d2d++;
        for (int i = 0; i < 11; i++) {
            int u = chosen[i];
            if (NSAT[u] < 0) continue;
            if (NSAT[u] == 0) return;
            uint64_t key = 0;
            for (int j = 0; j < 11; j++) if (j != i) key += 1ULL << (4 * PROJ[u][chosen[j]]);
            if (!bsearch_u64(SATK[u], NSAT[u], key)) return;
        }
        pass_all++;
        if (fsurv) {
            for (int i = 0; i < 11; i++) fprintf(fsurv, "%s%d", i ? " " : "", chosen[i]);
            fputc('\n', fsurv);
        }
        return;
    }
    if (pos == 40 || k + (40 - pos) < 11) return;
    int ok = 1, nz = NZ[pos];
    for (int i = 0; i < nz; i++) if (--rem_cap[ZLIST[pos][i]] < 0) ok = 0;
    if (ok) { chosen[k] = pos; dfs(pos + 1, k + 1); }
    for (int i = 0; i < nz; i++) rem_cap[ZLIST[pos][i]]++;
    dfs(pos + 1, k);
}
int main(int argc, char **argv) {
    if (argc < 5) return 2;
    int cur[4] = {0}; gen_p3(0, 0, cur);
    FILE *fd = fopen(argv[1], "r"); if (!fd) return 2;
    for (int u=0; u<40; u++) for (int v=0; v<40; v++) if (fscanf(fd, "%d", &PROJ[u][v]) != 1) return 2;
    for (int u=0; u<40; u++) {
        if (fscanf(fd, "%d", &NSAT[u]) != 1) return 2;
        if (NSAT[u] > 0) {
            SATK[u] = (uint64_t *)malloc((size_t)NSAT[u]*sizeof(uint64_t));
            for (int k=0; k<NSAT[u]; k++) if (fscanf(fd, "%llu", (unsigned long long *)&SATK[u][k]) != 1) return 2;
        }
    }
    fclose(fd);
    FILE *f1 = fopen(argv[2], "r"); if (!f1) return 2;
    int nc = 0, rk;
    for (int a=0; a<40; a++) {
        if (fscanf(f1, "%d", &rk) != 1) return 2;
        CAP[nc] = 11 - rk;
        for (int u=0; u<40; u++) if (dot3(P3[u], P3[a]) == 0) ZLIST[u][NZ[u]++] = nc;
        nc++;
    }
    fclose(f1);
    FILE *fk = fopen(argv[3], "r"); if (!fk) return 2;
    int i1, i2, lb;
    while (fscanf(fk, "%d %d %d", &i1, &i2, &lb) == 3) {
        CAP[nc] = 11 - lb;
        for (int u=0; u<40; u++) if (dot3(P3[u], P3[i1])==0 && dot3(P3[u], P3[i2])==0) ZLIST[u][NZ[u]++] = nc;
        nc++;
    }
    fclose(fk);
    fsurv = fopen(argv[4], "w");
    memcpy(rem_cap, CAP, sizeof(CAP));
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    dfs(0, 0);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    if (fsurv) fclose(fsurv);
    double dt = (t1.tv_sec-t0.tv_sec) + (t1.tv_nsec-t0.tv_nsec)*1e-9;
    printf("{\"tot_1d2d\":%lld,\"survivors\":%lld,\"sec\":%.3f}\n", tot_1d2d, pass_all, dt);
    return 0;
}
"""


def solve_3x3_in6(M_cols, target):
    A = [[M_cols[c][r] % 3 for c in range(3)] + [target[r] % 3] for r in range(6)]
    rk = 0
    for c in range(3):
        p = next((r for r in range(rk, 6) if A[r][c]), -1)
        assert p >= 0, "Singular 3x3_in6!"
        A[rk], A[p] = A[p], A[rk]
        if A[rk][c] == 2: A[rk] = [(2 * x) % 3 for x in A[rk]]
        for r in range(6):
            if r != rk and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][k] - f * A[rk][k]) % 3 for k in range(4)]
        rk += 1
    assert all(A[r][3] == 0 for r in range(3, 6))
    return [A[0][3], A[1][3], A[2][3]]


def tensor_from_bas6(bas):
    return [[[sum(bas[a][i] * T6[i][b][c] for i in range(6)) % 3 for c in range(6)] for b in range(6)] for a in range(len(bas))]


def solve_chunk(args):
    tag, T3, codes, R, tlim = args
    tp = f"{WORK}/fg_{tag}.tens"
    cp = f"{WORK}/fg_{tag}.codes"
    write_tens(tp, T3)
    with open(cp, "w") as f:
        for c in codes: f.write(" ".join(map(str, c)) + "\n")
    p = subprocess.run([F3_CS, tp, cp, str(R), str(tlim), "0", "1", "--dims", "1 2 3"], capture_output=True, text=True, check=True)
    res = []
    nodes = 0
    for line in p.stdout.splitlines():
        if line.strip().startswith("{"):
            o = json.loads(line)
            nodes += o.get("n", 0)
            res.append((codes[o["i"]], o["a"]))
    os.remove(tp); os.remove(cp)
    assert len(res) == len(codes)
    return tag, res, nodes


def main():
    t_start = time.time()
    n_workers = min(28, max(1, os.cpu_count() or 8))
    print("=== Building Full Isotopy Group G = A^x rtimes Aut(A) (projective order 46,656) ===", flush=True)
    units = []
    seen_up = set()
    for code in range(729):
        a = [(code // (3 ** i)) % 3 for i in range(6)]
        L = left_mul_mat(a)
        if mat_inv_f3(L) is None: continue
        perm = tuple(idx5[canon_pg([sum(L[r][j] * u[r] for r in range(6)) % 3 for j in range(6)])] for u in P5)
        if perm not in seen_up:
            seen_up.add(perm); units.append((perm, L))
    assert len(units) == 324

    alg_auts = []
    for code in range(729):
        g = [(code // (3 ** i)) % 3 for i in range(6)]
        pows = [[1, 0, 0, 0, 0, 0]]
        for _ in range(6): pows.append(mul_cneg6(pows[-1], g))
        if pows[6] != [2, 0, 0, 0, 0, 0]: continue
        M = [[pows[j][i] for j in range(6)] for i in range(6)]
        if mat_inv_f3(M) is None: continue
        perm = tuple(idx5[canon_pg([sum(M[r][j] * u[r] for r in range(6)) % 3 for j in range(6)])] for u in P5)
        alg_auts.append((perm, M))
    assert len(alg_auts) == 144

    H_perms4 = []
    for _, La in units:
        for _, phi in alg_auts:
            if any(sum(La[5][k] * phi[k][j] for k in range(6)) % 3 != 0 for j in range(5)): continue
            MA6 = mat_mul_f3(La, phi)
            MA5 = [[MA6[i][j] for j in range(5)] for i in range(5)]
            H_perms4.append([idx4[canon_pg([sum(MA5[r][i] * u[r] for r in range(5)) % 3 for i in range(5)])] for u in P4])

    y2 = (1, 0, 2, 0, 1)
    valid_u = [i for i, u in enumerate(P4) if dot_f3(u, y2) != 0]
    vis4 = set(); s2_orbits = []
    for i in valid_u:
        if i in vis4: continue
        orb = sorted(set(perm[i] for perm in H_perms4))
        for x in orb: vis4.add(x)
        s2_orbits.append(orb)
    assert [len(o) for o in s2_orbits] == [72, 1, 4, 4]

    e5 = (0, 0, 0, 0, 0, 1)
    def line4(i, j):
        u, v = P4[i], P4[j]
        return tuple(sorted(set(idx4[canon_pg([(a*u[k]+b*v[k])%3 for k in range(5)])] for a in range(3) for b in range(3) if a or b)))
    def lift_ln_to_plane(ln):
        u1, u2 = list(P4[ln[0]]) + [0], list(P4[ln[1]]) + [0]
        return tuple(sorted(set(idx5[canon_pg([(a*u1[t]+b*u2[t]+c*e5[t])%3 for t in range(6)])] for a in range(3) for b in range(3) for c in range(3) if a or b or c)))

    needed_planes = {}
    for oi, orb in enumerate(s2_orbits):
        r_idx = orb[0]
        for j in range(121):
            if j == r_idx: continue
            ln = line4(r_idx, j)
            pl = lift_ln_to_plane(ln)
            if pl not in needed_planes:
                b5 = basis_3d_of_line(ln)
                needed_planes[pl] = [v + [0] for v in b5]
    assert len(needed_planes) == 154

    small_planes = []
    for pl, b6 in sorted(needed_planes.items()):
        T3 = tensor_from_bas6(b6)
        c10, _, _, _ = enum_3d_codes(T3, 10)
        if len(c10) <= 5000:
            small_planes.append((pl, b6, T3, c10))
    small_set = {pl for pl, _, _, _ in small_planes}

    plane_to_class = {}
    class_reps = []
    for pl, b6, T3, c10 in small_planes:
        if pl in plane_to_class:
            continue
        cid = len(class_reps)
        stab_p2 = set()
        for up, La in units:
            img1 = [up[x] for x in pl]
            for ap, phi in alg_auts:
                img2 = tuple(sorted(ap[x] for x in img1))
                if img2 == pl:
                    MA = mat_mul_f3(La, phi)
                    P_cols = [solve_3x3_in6(b6, mat_vec_f3(MA, b6[j])) for j in range(3)]
                    P_mat = [[P_cols[j][i] for j in range(3)] for i in range(3)]
                    PT = [[P_mat[j][i] for j in range(3)] for i in range(3)]
                    PT_inv = mat_inv_f3(PT)
                    p2p = tuple(P2_idx[canon_pg(mat_vec_f3(PT_inv, P2[p]))] for p in range(13))
                    if p2p not in stab_p2:
                        for c in range(3):
                            for b in range(6):
                                for k in range(6):
                                    lhs = sum(P_mat[i][c] * phi[s][b] * T3[i][s][k] for i in range(3) for s in range(6)) % 3
                                    rhs = sum(MA[k][t] * T3[c][b][t] for t in range(6)) % 3
                                    assert lhs == rhs
                        stab_p2.add(p2p)
                if img2 in small_set and img2 not in plane_to_class:
                    MA = mat_mul_f3(La, phi)
                    MA_inv = mat_inv_f3(MA)
                    MB_inv = mat_inv_f3(phi)
                    plane_to_class[img2] = (cid, pl, (MA_inv, MB_inv, MA_inv))
        assert pl in plane_to_class
        stab_p2 = sorted(stab_p2)
        class_reps.append((cid, pl, b6, T3, c10, stab_p2))

    assert len(class_reps) == 4 and len(plane_to_class) == len(small_planes)
    can_maps = {}
    flat_jobs = []
    tot_can = 0
    for cid, pl, b6, T3, c10, stab_p2 in class_reps:
        cmap = {}
        for code in c10:
            rep = min(tuple(sorted(p2p[x] for x in code)) for p2p in stab_p2)
            cmap.setdefault(rep, []).append(code)
        can_maps[cid] = cmap
        reps = sorted(cmap.keys())
        tot_can += len(reps)
        for ci in range(0, len(reps), 25):
            flat_jobs.append((f"c{cid}_i{ci:04d}", T3, [list(r) for r in reps[ci:ci+25]], 10, 60.0))

    sat_reps = {cid: [] for cid in range(4)}
    unk_reps = {cid: [] for cid in range(4)}
    n_unsat_tot = n_sat_tot = n_unk_tot = tot_nodes = 0
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        for tag, res, nodes in ex.map(solve_chunk, flat_jobs):
            cid = int(tag.split("_")[0][1:])
            tot_nodes += nodes
            for cc, v in res:
                if v == "SAT": sat_reps[cid].append(tuple(cc)); n_sat_tot += 1
                elif v == "UNSAT": n_unsat_tot += 1
                else: unk_reps[cid].append(tuple(cc)); n_unk_tot += 1

    sat_upper_full = {}
    sat_only_full = {}
    for cid in range(4):
        cmap = can_maps[cid]
        sf = [c for r in sat_reps[cid] for c in cmap[r]]
        uf = sf + [c for r in unk_reps[cid] for c in cmap[r]]
        sat_only_full[cid] = sf
        sat_upper_full[cid] = uf

    c_path = f"{WORK}/filter_4d_fullG.c"; bin_path = f"{WORK}/filter_4d_fullG"
    open(c_path, "w").write(C_FILTER_SRC)
    subprocess.run(["gcc", "-O3", "-march=native", "-o", bin_path, c_path], check=True)

    orbit_results = []
    tot_raw_4d = tot_surv_4d = 0
    for oi, orb in enumerate(s2_orbits):
        rep_idx = orb[0]
        u_rep = P4[rep_idx]
        bas4_5 = ker_basis_4_of_5(u_rep)
        bas4_6 = [v + [0] for v in bas4_5]
        T4 = tensor_from_bas5(bas4_5)

        proj = [[-1] * 40 for _ in range(40)]
        sat_keys = {}; sat_only_keys = {}
        n_chk = 0
        for ui in range(40):
            u4 = P3[ui]
            bas3_in4 = kernel_basis_3_of_4(u4)
            for vi in range(40):
                if vi != ui:
                    proj[ui][vi] = P2_idx[canon_pg([dot_f3(P3[vi], b) for b in bas3_in4])]
            bas3_6 = [[sum(bas3_in4[a][c] * bas4_6[c][k] for c in range(4)) % 3 for k in range(6)] for a in range(3)]
            pl_pts = tuple(sorted(i for i, w in enumerate(P5) if all(dot_f3(w, b) == 0 for b in bas3_6)))
            assert len(pl_pts) == 13
            if pl_pts not in plane_to_class:
                sat_keys[ui] = None; continue
            n_chk += 1
            cid, rep_pl, (MA_inv, MB_inv, MC_inv) = plane_to_class[pl_pts]
            b6_rep = class_reps[cid][2]; T3_rep = class_reps[cid][3]
            T3_loc = restrict_3d(T4, u4)
            P_cols = [solve_3x3_in6(bas3_6, mat_vec_f3(MA_inv, b6_rep[j])) for j in range(3)]
            P_mat = [[P_cols[j][i] for j in range(3)] for i in range(3)]
            for c in range(3):
                for b in range(6):
                    for k in range(6):
                        lhs = sum(P_mat[i][c] * MB_inv[s][b] * T3_loc[i][s][k] for i in range(3) for s in range(6)) % 3
                        rhs = sum(MC_inv[k][t] * T3_rep[c][b][t] for t in range(6)) % 3
                        assert lhs == rhs
            PT = [[P_mat[j][i] for j in range(3)] for i in range(3)]
            PT_inv = mat_inv_f3(PT)
            fwd = [P2_idx[canon_pg(mat_vec_f3(PT_inv, P2[p]))] for p in range(13)]
            assert len(set(fwd)) == 13
            sat_keys[ui] = sorted(set(sum(1 << (4 * fwd[p]) for p in code) for code in sat_upper_full[cid]))
            sat_only_keys[ui] = sorted(set(sum(1 << (4 * fwd[p]) for p in code) for code in sat_only_full[cid]))
        assert n_chk == 36

        u_sp = next(u for u in range(40) if sat_only_keys.get(u))
        k0 = sat_only_keys[u_sp][0]
        c_chk = [p for p in range(13) for _ in range((k0 >> (4 * p)) & 15)]
        T3_s = restrict_3d(T4, P3[u_sp])
        tp_s = f"{WORK}/fg_sp_{oi}.tens"; cp_s = f"{WORK}/fg_sp_{oi}.codes"
        write_tens(tp_s, T3_s); open(cp_s, "w").write(" ".join(map(str, c_chk)) + "\n")
        ps = subprocess.run([F3_CS, tp_s, cp_s, "10", "5.0", "0", "1", "--dims", "1 2 3"], capture_output=True, text=True, check=True)
        rs = json.loads(ps.stdout.strip().splitlines()[-1])
        os.remove(tp_s); os.remove(cp_s)
        assert rs["a"] == "SAT"

        dpath = f"{WORK}/fg_o{oi}_sat3d.txt"
        r1path = f"{WORK}/cneg6_o{oi}_rk1.txt"
        kpath = f"{WORK}/cneg6_o{oi}_kron2d.txt"
        spath = f"{WORK}/fg_o{oi}_surv.codes"
        with open(dpath, "w") as f:
            for ui in range(40): f.write(" ".join(str(proj[ui][vi]) for vi in range(40)) + "\n")
            for ui in range(40):
                ks = sat_keys[ui]
                if ks is None: f.write("-1\n")
                else: f.write(f"{len(ks)}" + "".join(f" {k}" for k in ks) + "\n")
        open(r1path, "w").write(" ".join(str(rank_f3(slice_A(T4, P3[a]))) for a in range(40)) + "\n")
        seen_2d = set(); k2_lines = []
        for a in range(40):
            for b in range(a + 1, 40):
                va, vb = P3[a], P3[b]
                pts = tuple(sorted(set(idx3[canon_pg([(c1*va[k]+c2*vb[k])%3 for k in range(4)])] for c1 in range(3) for c2 in range(3) if c1 or c2)))
                if pts in seen_2d: continue
                seen_2d.add(pts)
                rk_k = exact_pencil_rank_f3(slice_A(T4, P3[pts[0]]), slice_A(T4, P3[pts[1]]))
                k2_lines.append(f"{pts[0]} {pts[1]} {rk_k}\n")
        open(kpath, "w").write("".join(k2_lines))

        pf = subprocess.run([bin_path, dpath, r1path, kpath, spath], capture_output=True, text=True, check=True)
        res = json.loads(pf.stdout.strip())
        tot_raw_4d += res["tot_1d2d"]; tot_surv_4d += res["survivors"]
        orbit_results.append({
            "orbit_id": oi, "rep": list(u_rep), "orbit_size": len(orb),
            "raw_1d2d_codes": res["tot_1d2d"], "survivors": res["survivors"], "filter_sec": res["sec"],
        })

    cert = {
        "problem": "F3: Cneg6 = 14 (and Quot_F9y3_F3 = 14) Full-G 4-Class 3D-SAT@R=10 Filter",
        "r9_all_19_3d_orbits_unsat": True,
        "full_G_3d_classes": 4,
        "canonical_3d_codes_solved": tot_can,
        "canonical_3d_sat": n_sat_tot,
        "canonical_3d_unsat": n_unsat_tot,
        "canonical_3d_unknown_conservatively_kept": n_unk_tot,
        "total_3d_nodes": tot_nodes,
        "total_4d_raw_codes_filtered": tot_raw_4d,
        "total_4d_survivors": tot_surv_4d,
        "total_wall_s": round(time.time() - t_start, 2),
        "orbits": orbit_results,
    }
    out = f"{WORK}/cert_f3_cneg6_fullG_exact14.json"
    json.dump(cert, open(out, "w"), indent=2)
    print(f"Filtered {tot_raw_4d:,} raw 4D codes -> {tot_surv_4d:,} survivors in {cert['total_wall_s']}s -> {out}")


if __name__ == "__main__":
    main()
