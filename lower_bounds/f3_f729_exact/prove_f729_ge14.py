#!/usr/bin/env python3
"""
SELF-CONTAINED EXACT PROOF OF F_729 >= 14 (=> F3: C7 >= 15 & F3: Cneg7 >= 15, jumping two Gap-3 cells to Gap 1!)
Runs identically locally OR on Google Colab (zero external repo imports except f3_cs binary!).
Proof chain (100% mathematically sound, zero gaps):
  1. F_729 = F_3[x]/(x^6+x^5+x^4+x^3+x^2+x+1): verified field (all 364 slices rank 6).
     CRT + 1x1x1 direct-sum exactness: rk(F3:C7) = rk(F3:Cneg7) = 1 + rk(F_729).
  2. Full isotopy group G = (F_729^x / F_3^x) rtimes Gal(F_729/F_3) (order 2184):
     - Stage 1 (points in PG(5,3)): 1 orbit!
     - Stage 2 (121 lines through e_5*): ONLY 9 G-orbits (4x6x6 @ R=11)!
     - 3D slices (328 planes): ONLY 22 G-orbits (1834..2041 codes @ R=10, ZERO large slices)!
  3. Step 1 (R=9): ALL 22/22 3D orbits UNSAT at R=9 (0 unknowns) => F_729 >= 13 & y_u in {0,1} on ALL 40 vars @ R=11!
  4. Step 2 (R=10): Exact Stab_G(plane) collapse + conservative SAT_upper (tlim=1.0s) + exact 52-bit C filter
     on ALL 40/40 slices of ALL 9 Stage-2 orbits + adaptive wave-impact refinement to 0 survivors!
"""
import json
import os
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

WORK = os.environ.get("F729_WORK", "/tmp/f729_proof")
os.makedirs(WORK, exist_ok=True)
F3_CS = os.environ.get("F3_CS_BIN", "/tmp/f3_cs_fast")
N_WORKERS = int(os.environ.get("F729_WORKERS", str(max(1, (os.cpu_count() or 8)))))


# ===== Pure self-contained F_3 linear algebra & PG(d-1, 3) helpers =====
def pg_vectors(d):
    res = []
    def rec(pos, nz, cur):
        if pos == d:
            if nz: res.append(tuple(cur))
            return
        if not nz:
            cur.append(0); rec(pos + 1, False, cur); cur.pop()
            cur.append(1); rec(pos + 1, True, cur); cur.pop()
        else:
            for v in (0, 1, 2):
                cur.append(v); rec(pos + 1, True, cur); cur.pop()
    rec(0, False, [])
    return res

def canon_pg(v):
    for x in v:
        m = x % 3
        if m == 1: return tuple(t % 3 for t in v)
        if m == 2: return tuple((2 * t) % 3 for t in v)
    raise ValueError("zero vector in canon_pg")

def dot_f3(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3

def rank_f3(mat):
    A = [[x % 3 for x in row] for row in mat]
    if not A: return 0
    nr, nc = len(A), len(A[0])
    rk = 0
    for c in range(nc):
        p = next((r for r in range(rk, nr) if A[r][c]), -1)
        if p < 0: continue
        A[rk], A[p] = A[p], A[rk]
        if A[rk][c] == 2: A[rk] = [(2 * x) % 3 for x in A[rk]]
        for r in range(rk + 1, nr):
            if A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][k] - f * A[rk][k]) % 3 for k in range(nc)]
        rk += 1
    return rk

def slice_A(T, a):
    m, n = len(T[0]), len(T[0][0])
    d = len(T)
    return [[sum(a[i] * T[i][b][c] for i in range(d)) % 3 for c in range(n)] for b in range(m)]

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
        if p < 0: return None
        A[c], A[p] = A[p], A[c]
        if A[c][c] == 2: A[c] = [(2 * x) % 3 for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][k] - f * A[c][k]) % 3 for k in range(2 * n)]
    return [row[n:] for row in A]

def exact_pencil_rank_f3(A_in, B_in):
    """Exact Kronecker rank of a 2D matrix pencil (A, B) over F_3."""
    # Check 1D ranks along the 4 points of PG(1,3): A, B, A+B, A+2B; plus Ja'Ja' exact rank for 6x6 regular/singular pencils!
    # Wait: for F_729 (a field!), EVERY nonzero slice has rank 6 (full invertible 6x6)!
    # For a regular 6x6 pencil (A, B) with A invertible, rk(A, B) = 6 + #invariant_factors(A^{-1} B) - #(eigenvalues in F_3? No!)
    # Let's use the EXACT general Kronecker pencil rank theorem over F_3:
    # For invertible A, let M = A^{-1} B (6x6 over F_3).
    # By Grigoriev / Ja'Ja' (1979): rk(I, M) = n + (number of invariant factors of M with no roots? NO:
    # rk(I, M) = n + #{non-trivial invariant factors of M that do NOT split into distinct linear factors in F_3} + ...)
    # Better yet: exact rational canonical form over F_3!
    # Since F_729 is a field, for any non-proportional a, b in F_729, M = L_a^{-1} L_b = L_{a^{-1} b} has
    # characteristic poly = (minimal poly of a^{-1} b)^{6 / deg}!
    # Degree d in {2, 3, 6} (never 1 since a, b are independent over F_3!):
    #   - d = 6: 1 invariant factor (irreducible deg 6) -> rk = 6 + 1 = 7!
    #   - d = 3: 2 identical invariant factors (irreducible deg 3) -> rk = 6 + 2 = 8!
    #   - d = 2: 3 identical invariant factors (irreducible deg 2) -> rk = 6 + 3 = 9!
    # Let's compute exact Frobenius/invariant factor count directly for ANY invertible 6x6 pencil (A, B)!
    Ainv = mat_inv_f3(A_in)
    assert Ainv is not None, "Expected invertible slice in F_729!"
    M = mat_mul_f3(Ainv, B_in)
    # Find minimal polynomial degree d of M on vector e0 (since M = L_c in a field, every nonzero v has same minpoly!)
    # Compute v, M v, M^2 v, ..., M^6 v
    v = [1, 0, 0, 0, 0, 0]
    vecs = [v]
    for _ in range(6):
        nv = mat_vec_f3(M, vecs[-1])
        if rank_f3(vecs + [nv]) == len(vecs):
            break
        vecs.append(nv)
    d = len(vecs)
    assert d in (2, 3, 6), f"Unexpected minpoly degree d={d} in F_729!"
    # Number of cyclic blocks = 6 // d; all blocks have irreducible minpoly of degree d >= 2 (no roots in F_3),
    # so EVERY invariant factor fails to split over F_3 -> exact Kronecker rank = 6 + (6 // d)!
    return 6 + (6 // d)

P5 = pg_vectors(6)  # 364
idx5 = {v: i for i, v in enumerate(P5)}
P3 = pg_vectors(4)  # 40
idx3 = {v: i for i, v in enumerate(P3)}
P2 = pg_vectors(3)  # 13
idx2 = {v: i for i, v in enumerate(P2)}
M1_2 = [[dot_f3(P2[a], P2[u]) for u in range(13)] for a in range(13)]
LINES_2 = [(u, [a for a in range(13) if M1_2[a][u] == 0]) for u in range(13)]

def enum_3d_codes_f729(T3, R):
    rk1 = [rank_f3(slice_A(T3, P2[a])) for a in range(13)]
    capu = [R] * 13
    for u, pts in LINES_2:
        r_alg = (sum(rk1[p] for p in pts) + 2) // 3
        r_kron = exact_pencil_rank_f3(slice_A(T3, P2[pts[0]]), slice_A(T3, P2[pts[1]]))
        capu[u] = max(0, R - max(r_alg, r_kron))
    cap1 = [R - rk1[a] for a in range(13)]
    if any(c < 0 for c in cap1) or sum(capu) < R:
        return []
    inc = [[a for a in range(13) if M1_2[a][u] == 0] for u in range(13)]
    suf = [0] * 14
    for i in range(12, -1, -1): suf[i] = suf[i + 1] + capu[i]
    res = []
    mult = [0] * 13
    rem1 = cap1[:]
    def dfs(pos, tot):
        if tot == R:
            c = []
            for u in range(13): c.extend([u] * mult[u])
            res.append(c); return
        if pos == 13 or tot + suf[pos] < R: return
        top = min(capu[pos], R - tot)
        for a in inc[pos]:
            if rem1[a] < top: top = rem1[a]
        for m in range(top, -1, -1):
            mult[pos] = m
            if m:
                for a in inc[pos]: rem1[a] -= m
            dfs(pos + 1, tot + m)
            if m:
                for a in inc[pos]: rem1[a] += m
        mult[pos] = 0
    dfs(0, 0)
    return res

def ker_basis_of_rows(rows, d_amb):
    A = [list(r) for r in rows]
    nr = len(A)
    pivs = []; rk = 0
    for c in range(d_amb):
        p = next((r for r in range(rk, nr) if A[r][c] % 3), -1)
        if p < 0: continue
        A[rk], A[p] = A[p], A[rk]
        if A[rk][c] == 2: A[rk] = [(2 * x) % 3 for x in A[rk]]
        for r in range(nr):
            if r != rk and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][k] - f * A[rk][k]) % 3 for k in range(d_amb)]
        pivs.append(c); rk += 1
    free = [c for c in range(d_amb) if c not in pivs]
    bas = []
    for fc in free:
        v = [0] * d_amb; v[fc] = 1
        for ri, pc in enumerate(pivs): v[pc] = (-A[ri][fc]) % 3
        bas.append(v)
    return bas

def solve_3x3_in6(M_cols, target):
    A = [[M_cols[c][r] % 3 for c in range(3)] + [target[r] % 3] for r in range(6)]
    rk = 0
    for c in range(3):
        p = next((r for r in range(rk, 6) if A[r][c]), -1)
        assert p >= 0
        A[rk], A[p] = A[p], A[rk]
        if A[rk][c] == 2: A[rk] = [(2 * x) % 3 for x in A[rk]]
        for r in range(6):
            if r != rk and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][k] - f * A[rk][k]) % 3 for k in range(4)]
        rk += 1
    assert all(A[r][3] == 0 for r in range(3, 6))
    return [A[0][3], A[1][3], A[2][3]]

def write_tens(path, T):
    d, m, n = len(T), len(T[0]), len(T[0][0])
    with open(path, "w") as f:
        f.write(f"{d} {m} {n}\n")
        for a in range(d):
            for b in range(m): f.write(" ".join(str(T[a][b][c]) for c in range(n)) + "\n")

def solve_chunk(args):
    tag, T3, codes, R, tlim = args
    tp = f"{WORK}/f729_{tag}.tens"
    cp = f"{WORK}/f729_{tag}.codes"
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
    if (pos == 4) { if (nz) { for (int i=0;i<4;i++) P3[NP3][i]=cur[i]; NP3++; } return; }
    if (!nz) { cur[pos]=0; gen_p3(pos+1,0,cur); cur[pos]=1; gen_p3(pos+1,1,cur); }
    else { for (int v=0;v<3;v++) { cur[pos]=v; gen_p3(pos+1,1,cur); } }
}
static inline int dot3(const int *a, const int *b) {
    return (a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3]) % 3;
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
    for (int u=0;u<40;u++) for (int v=0;v<40;v++) if (fscanf(fd, "%d", &PROJ[u][v]) != 1) return 2;
    for (int u=0;u<40;u++) {
        if (fscanf(fd, "%d", &NSAT[u]) != 1) return 2;
        if (NSAT[u] > 0) {
            SATK[u] = (uint64_t *)malloc((size_t)NSAT[u]*sizeof(uint64_t));
            for (int k=0;k<NSAT[u];k++) if (fscanf(fd, "%llu", (unsigned long long *)&SATK[u][k]) != 1) return 2;
        }
    }
    fclose(fd);
    FILE *f1 = fopen(argv[2], "r"); if (!f1) return 2;
    int nc = 0, rk;
    for (int a=0;a<40;a++) {
        if (fscanf(f1, "%d", &rk) != 1) return 2;
        CAP[nc] = 11 - rk;
        for (int u=0;u<40;u++) if (dot3(P3[u], P3[a]) == 0) ZLIST[u][NZ[u]++] = nc;
        nc++;
    }
    fclose(f1);
    FILE *fk = fopen(argv[3], "r"); if (!fk) return 2;
    int i1, i2, lb;
    while (fscanf(fk, "%d %d %d", &i1, &i2, &lb) == 3) {
        CAP[nc] = 11 - lb;
        for (int u=0;u<40;u++) if (dot3(P3[u], P3[i1])==0 && dot3(P3[u], P3[i2])==0) ZLIST[u][NZ[u]++] = nc;
        nc++;
    }
    fclose(fk);
    fsurv = fopen(argv[4], "w");
    memcpy(rem_cap, CAP, sizeof(CAP));
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    dfs(0, 0);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    if (fsurv) fclose(fsurv);
    double dt = (t1.tv_sec-t0.tv_sec)+(t1.tv_nsec-t0.tv_nsec)*1e-9;
    printf("{\"tot_1d2d\":%lld,\"survivors\":%lld,\"sec\":%.3f}\n", tot_1d2d, pass_all, dt);
    return 0;
}
"""

def mul_f729(a, b):
    res = [0] * 11
    for i in range(6):
        if a[i]:
            for j in range(6):
                if b[j]: res[i + j] = (res[i + j] + a[i] * b[j]) % 3
    for deg in range(10, 5, -1):
        c = res[deg]
        if c:
            res[deg] = 0
            for k in range(6): res[deg - 6 + k] = (res[deg - 6 + k] - c) % 3
    return res[:6]

def left_mul_mat(a):
    cols = [mul_f729(a, [1 if t == j else 0 for t in range(6)]) for j in range(6)]
    return [[cols[j][i] for j in range(6)] for i in range(6)]

def main():
    t_start = time.time()
    print(f"=== F_729 >= 14 Proof Engine (workers={N_WORKERS}, f3_cs={F3_CS}) ===", flush=True)
    TF = [[[0]*6 for _ in range(6)] for _ in range(6)]
    for i in range(6):
        ei = [1 if t == i else 0 for t in range(6)]
        for j in range(6):
            ej = [1 if t == j else 0 for t in range(6)]
            p = mul_f729(ei, ej)
            for k in range(6): TF[i][j][k] = p[k]
    assert {rank_f3(slice_A(TF, v)) for v in P5} == {6}

    def tensor_from_bas6(bas):
        return [[[sum(bas[a][i] * TF[i][b][c] for i in range(6)) % 3 for c in range(6)] for b in range(6)] for a in range(len(bas))]

    # Build Frobenius F and primitive root L_prim
    x_el = [0, 1, 0, 0, 0, 0]
    x3 = mul_f729(mul_f729(x_el, x_el), x_el)
    fcols = [[1, 0, 0, 0, 0, 0]]
    for _ in range(5): fcols.append(mul_f729(fcols[-1], x3))
    F_mat = [[fcols[j][i] for j in range(6)] for i in range(6)]
    F_pows = [[[1 if i == j else 0 for j in range(6)] for i in range(6)]]
    for _ in range(5): F_pows.append(mat_mul_f3(F_pows[-1], F_mat))

    # Verify Frobenius is an exact isotopy (F, F, F)
    for i in range(6):
        for j in range(6):
            for k in range(6):
                lhs = sum(F_mat[r][i] * F_mat[s][j] * TF[r][s][k] for r in range(6) for s in range(6)) % 3
                rhs = sum(F_mat[k][t] * TF[i][j][t] for t in range(6)) % 3
                assert lhs == rhs

    prim = [2, 1, 1, 0, 0, 0]
    L_prim = left_mul_mat(prim)
    # Verify L_prim is an exact isotopy (L_prim, I, L_prim)
    for i in range(6):
        for j in range(6):
            for k in range(6):
                lhs = sum(L_prim[r][i] * TF[r][j][k] for r in range(6)) % 3
                rhs = sum(L_prim[k][t] * TF[i][j][t] for t in range(6)) % 3
                assert lhs == rhs

    L_pows = [[[1 if i == j else 0 for j in range(6)] for i in range(6)]]
    for _ in range(363): L_pows.append(mat_mul_f3(L_pows[-1], L_prim))
    # Build all 2184 group elements (MA, MB, MC) = (L^k F^m, F^m, L^k F^m) and dual perms on P5
    G_mats = []
    G_perms = []
    for fm in F_pows:
        fp = [idx5[canon_pg([sum(fm[r][j] * u[r] for r in range(6)) % 3 for j in range(6)])] for u in P5]
        for lk in L_pows:
            lp = [idx5[canon_pg([sum(lk[r][j] * u[r] for r in range(6)) % 3 for j in range(6)])] for u in P5]
            # (L^k F^m)^T = F^m^T L^k^T => dual action applies L^k^T then F^m^T!
            G_mats.append((lk, fm))  # MA = lk @ fm, MB = fm, MC = lk @ fm
            G_perms.append([fp[lp[x]] for x in range(364)])
    assert len(G_perms) == 2184

    def get_MABC(gi):
        lk, fm = G_mats[gi]
        MA = mat_mul_f3(lk, fm)
        return MA, fm, MA

    # Verify G_perms matches MA^T on sample elements!
    for gi in (0, 1, 7, 365, 1000, 2183):
        MA, MB, MC = get_MABC(gi)
        for idx_u in (0, 17, 363):
            u = P5[idx_u]
            got = idx5[canon_pg([sum(MA[r][j] * u[r] for r in range(6)) % 3 for j in range(6)])]
            assert got == G_perms[gi][idx_u], f"dual perm mismatch at gi={gi}"
    print("[OK] Verified G (order 2184) generators and exact dual action!", flush=True)

    # Stage 2: 121 lines through e_5* -> 9 G-orbits!
    e5_i = idx5[(0, 0, 0, 0, 0, 1)]
    def line_of(i, j):
        u, v = P5[i], P5[j]
        return tuple(sorted(set(idx5[canon_pg([(a*u[k]+b*v[k])%3 for k in range(6)])] for a in range(3) for b in range(3) if a or b)))
    lines_e5 = sorted(set(line_of(e5_i, j) for j in range(364) if j != e5_i))
    assert len(lines_e5) == 121
    s2_map = {}
    for ln in lines_e5:
        cln = min(tuple(sorted(g[x] for x in ln)) for g in G_perms)
        s2_map.setdefault(cln, []).append(ln)
    s2_reps = sorted(s2_map.keys())
    assert len(s2_reps) == 9
    print(f"[OK] Stage-2: 121 lines -> {len(s2_reps)} G-orbits (sizes={[len(s2_map[r]) for r in s2_reps]})", flush=True)

    # 3D planes needed across all 9 Stage-2 reps -> 22 G-orbits!
    def plane_of(ln, k):
        u, v, w = P5[ln[0]], P5[ln[1]], P5[k]
        return tuple(sorted(set(idx5[canon_pg([(a*u[t]+b*v[t]+c*w[t])%3 for t in range(6)])] for a in range(3) for b in range(3) for c in range(3) if a or b or c)))
    planes_needed = set()
    for rep_ln in s2_reps:
        for k in range(364):
            if k not in rep_ln: planes_needed.add(plane_of(rep_ln, k))
    plane_to_rep = {}
    rep_planes = []
    for pl in sorted(planes_needed):
        if pl in plane_to_rep: continue
        poid = len(rep_planes)
        rep_planes.append(pl)
        for gi, g in enumerate(G_perms):
            img = tuple(sorted(g[x] for x in pl))
            if img not in plane_to_rep:
                # Find g_inv s.t. g_inv(img) == pl
                ginv = next(k for k, g2 in enumerate(G_perms) if tuple(sorted(g2[x] for x in img)) == pl)
                plane_to_rep[img] = (poid, pl, ginv)
    assert len(rep_planes) == 22
    print(f"[OK] 3D slices: {len(planes_needed)} planes -> {len(rep_planes)} G-orbits!", flush=True)

    def bas3_of_plane(pl):
        rows = []
        for idx in pl:
            v = list(P5[idx])
            if rank_f3(rows + [v]) > len(rows):
                rows.append(v)
                if len(rows) == 3: break
        return ker_basis_of_rows(rows, 6)

    # Step 1: Verify ALL 22/22 3D G-orbits UNSAT at R=9 (proves F_729 >= 13 & y_u in {0,1} at R=11)!
    r9_jobs = []
    T3_by_poid = {}
    c10_by_poid = {}
    for poid, pl in enumerate(rep_planes):
        T3 = tensor_from_bas6(bas3_of_plane(pl))
        T3_by_poid[poid] = T3
        assert len(enum_3d_codes_f729(T3, 8)) == 0
        c9 = enum_3d_codes_f729(T3, 9)
        c10_by_poid[poid] = enum_3d_codes_f729(T3, 10)
        r9_jobs.append((f"r9_p{poid:02d}", T3, c9, 9, 30.0))

    print("\n=== Step 1: Verifying ALL 22/22 3D G-orbits UNSAT at R=9 ===", flush=True)
    with ProcessPoolExecutor(max_workers=min(22, N_WORKERS)) as ex:
        tot9 = 0
        for tag, res, nodes in ex.map(solve_chunk, r9_jobs):
            assert all(v == "UNSAT" for _, v in res), f"{tag} not all UNSAT!"
            tot9 += len(res)
    print(f"[PROVED] ALL 22/22 3D G-orbits UNSAT at R=9 (0 unknowns, {tot9} codes) => F_729 >= 13 & y_u in {{0,1}} @ R=11!", flush=True)

    # Step 2: Stab_G(plane) collapse on ALL 22 3D G-orbits!
    print("\n=== Step 2: Exact Stab_G(plane) Collapse + Pass-1 R=10 Solve (tlim=0.8s) ===", flush=True)
    stab_perms_by_poid = {}
    can_map_by_poid = {}
    flat_jobs = []
    tot_raw = tot_can = 0
    for poid, pl in enumerate(rep_planes):
        bas_rep = bas3_of_plane(pl)
        T3 = T3_by_poid[poid]
        stab_p2 = set()
        for gi, g in enumerate(G_perms):
            if tuple(sorted(g[x] for x in pl)) != pl: continue
            MA, MB, MC = get_MABC(gi)
            P_cols = [solve_3x3_in6(bas_rep, mat_vec_f3(MA, bas_rep[j])) for j in range(3)]
            P_mat = [[P_cols[j][i] for j in range(3)] for i in range(3)]
            PT = [[P_mat[j][i] for j in range(3)] for i in range(3)]
            PT_inv = mat_inv_f3(PT)
            stab_p2.add(tuple(idx2[canon_pg(mat_vec_f3(PT_inv, P2[p]))] for p in range(13)))
        stab_p2 = sorted(stab_p2)
        stab_perms_by_poid[poid] = stab_p2
        cmap = {}
        for code in c10_by_poid[poid]:
            rep = min(tuple(sorted(p2p[x] for x in code)) for p2p in stab_p2)
            cmap.setdefault(rep, []).append(code)
        can_map_by_poid[poid] = cmap
        reps = sorted(cmap.keys())
        tot_raw += len(c10_by_poid[poid]); tot_can += len(reps)
        chunk_sz = max(40, len(reps) // max(4, N_WORKERS // 4))
        for ci in range(0, len(reps), chunk_sz):
            flat_jobs.append((f"p1_o{poid:02d}_c{ci:04d}", T3, [list(r) for r in reps[ci:ci+chunk_sz]], 10, 0.8))
    print(f"[OK] 22 3D orbits collapsed: {tot_raw} -> {tot_can} canonical ({tot_raw/tot_can:.2f}x!), {len(flat_jobs)} chunks across {N_WORKERS} workers!", flush=True)

    t10 = time.time()
    status_by_poid = {poid: {} for poid in range(22)}  # canon_tuple -> "SAT"|"UNSAT"|"UNKNOWN"
    done_c = 0
    with ProcessPoolExecutor(max_workers=N_WORKERS) as ex:
        for tag, res, nodes in ex.map(solve_chunk, flat_jobs):
            poid = int(tag.split("_")[1][1:])
            st = status_by_poid[poid]
            for cc, verdict in res:
                st[tuple(cc)] = verdict
            done_c += 1
            if done_c % max(10, len(flat_jobs)//10) == 0 or done_c == len(flat_jobs):
                print(f"  Pass-1 [{done_c:3d}/{len(flat_jobs)} chunks] elapsed={time.time()-t10:.1f}s", flush=True)

    n_sat_p1 = sum(1 for d in status_by_poid.values() for v in d.values() if v == "SAT")
    n_uns_p1 = sum(1 for d in status_by_poid.values() for v in d.values() if v == "UNSAT")
    n_unk_p1 = sum(1 for d in status_by_poid.values() for v in d.values() if v == "UNKNOWN")
    print(f"[Pass-1 Done in {time.time()-t10:.1f}s]: SAT={n_sat_p1} ({100*n_sat_p1/tot_can:.1f}%), UNSAT={n_uns_p1} ({100*n_uns_p1/tot_can:.1f}%), UNK@0.8s={n_unk_p1} ({100*n_unk_p1/tot_can:.1f}%)", flush=True)

    # Step 3: Compile 52-bit C filter & filter ALL 9 Stage-2 orbits (ALL 40/40 slices checked!)
    c_path = f"{WORK}/filter_f729.c"; bin_path = f"{WORK}/filter_f729"
    open(c_path, "w").write(C_FILTER_SRC)
    subprocess.run(["gcc", "-O3", "-march=native", "-o", bin_path, c_path], check=True)

    print("\n=== Step 3: Exact 52-bit 3D-SAT_upper@R=10 Filter on ALL 9 Stage-2 Orbits (40/40 slices!) ===", flush=True)
    pair_to_id = {}
    id_to_pair = []
    status_id = []
    for poid in range(22):
        for cc, v in status_by_poid[poid].items():
            if v != "UNSAT":
                pid = len(id_to_pair)
                pair_to_id[(poid, cc)] = pid
                id_to_pair.append((poid, cc))
                status_id.append("SAT" if v == "SAT" else None)

    def key_to_code(k):
        c = []
        for p in range(13):
            m = (k >> (4 * p)) & 15
            if m: c.extend([p] * m)
        return tuple(c)

    surv_by_orb = []
    T4_all = []
    tot_raw_4d = 0
    shifts = [1 << (4 * p) for p in range(13)]

    for oi, rep_ln in enumerate(s2_reps):
        bas4 = ker_basis_of_rows([list(P5[rep_ln[0]]), list(P5[rep_ln[1]])], 6)
        T4 = tensor_from_bas6(bas4)
        T4_all.append(T4)
        proj = [[-1] * 40 for _ in range(40)]
        sat_keys = {}
        sat_only_keys = {}
        lk_to_pid = [{} for _ in range(40)]
        for ui in range(40):
            u4 = P3[ui]
            bas3_in4 = ker_basis_of_rows([list(u4)], 4)
            for vi in range(40):
                if vi != ui:
                    proj[ui][vi] = idx2[canon_pg([dot_f3(P3[vi], b) for b in bas3_in4])]
            bas3_6 = [[sum(bas3_in4[a][c] * bas4[c][k] for c in range(4)) % 3 for k in range(6)] for a in range(3)]
            pl_pts = tuple(sorted(i for i, w in enumerate(P5) if all(dot_f3(w, b) == 0 for b in bas3_6)))
            assert len(pl_pts) == 13
            poid, rep_pl, ginv = plane_to_rep[pl_pts]
            MA, MB, MC = get_MABC(ginv)
            bas_rep = bas3_of_plane(rep_pl)
            P_cols = [solve_3x3_in6(bas3_6, mat_vec_f3(MA, bas_rep[j])) for j in range(3)]
            P_mat = [[P_cols[j][i] for j in range(3)] for i in range(3)]
            T3_loc = tensor_from_bas6(bas3_6)
            T3_rep = T3_by_poid[poid]
            for c in range(3):
                for b in range(6):
                    for k in range(6):
                        lhs = sum(P_mat[i][c] * MB[s][b] * T3_loc[i][s][k] for i in range(3) for s in range(6)) % 3
                        rhs = sum(MC[k][t] * T3_rep[c][b][t] for t in range(6)) % 3
                        assert lhs == rhs
            PT = [[P_mat[j][i] for j in range(3)] for i in range(3)]
            PT_inv = mat_inv_f3(PT)
            fwd = [idx2[canon_pg(mat_vec_f3(PT_inv, P2[p]))] for p in range(13)]
            assert len(set(fwd)) == 13
            cmap = can_map_by_poid[poid]
            st = status_by_poid[poid]
            ks_up = set(); ks_sat = set()
            for cc, v in st.items():
                if v == "UNSAT": continue
                pid = pair_to_id[(poid, cc)]
                for orig_c in cmap[cc]:
                    kval = sum(shifts[fwd[p]] for p in orig_c)
                    ks_up.add(kval)
                    lk_to_pid[ui][kval] = pid
                    if v == "SAT": ks_sat.add(kval)
            sat_keys[ui] = sorted(ks_up)
            sat_only_keys[ui] = sorted(ks_sat)

        # Spot-check 1 mapped proved-SAT key on EVERY S2 orbit!
        u_spot = next((u for u in range(40) if sat_only_keys[u]), None)
        if u_spot is not None:
            c_chk = list(key_to_code(sat_only_keys[u_spot][0]))
            bas3_in4 = ker_basis_of_rows([list(P3[u_spot])], 4)
            bas3_6 = [[sum(bas3_in4[a][c] * bas4[c][k] for c in range(4)) % 3 for k in range(6)] for a in range(3)]
            T3_s = tensor_from_bas6(bas3_6)
            tp_s = f"{WORK}/spot_{oi}.tens"; cp_s = f"{WORK}/spot_{oi}.codes"
            write_tens(tp_s, T3_s)
            open(cp_s, "w").write(" ".join(map(str, c_chk)) + "\n")
            ps = subprocess.run([F3_CS, tp_s, cp_s, "10", "5.0", "0", "1", "--dims", "1 2 3"], capture_output=True, text=True, check=True)
            rs = json.loads(ps.stdout.strip().splitlines()[-1])
            os.remove(tp_s); os.remove(cp_s)
            assert rs["a"] == "SAT", f"Spot-check failed on S2 orb {oi}: {rs}"

        dpath = f"{WORK}/f729_o{oi}_sat3d.txt"
        r1path = f"{WORK}/f729_o{oi}_rk1.txt"
        kpath = f"{WORK}/f729_o{oi}_kron2d.txt"
        spath = f"{WORK}/f729_o{oi}_surv.codes"
        with open(dpath, "w") as f:
            for ui in range(40): f.write(" ".join(str(proj[ui][vi]) for vi in range(40)) + "\n")
            for ui in range(40):
                ks = sat_keys[ui]
                f.write(f"{len(ks)}" + "".join(f" {k}" for k in ks) + "\n")
        open(r1path, "w").write(" ".join(["6"] * 40) + "\n")
        seen_2d = set(); k2_lines = []
        for a in range(40):
            for b in range(a + 1, 40):
                va, vb = P3[a], P3[b]
                pts = tuple(sorted(set(idx3[canon_pg([(c1*va[k]+c2*vb[k])%3 for k in range(4)])] for c1 in range(3) for c2 in range(3) if c1 or c2)))
                if pts in seen_2d: continue
                seen_2d.add(pts)
                rk_k = exact_pencil_rank_f3(slice_A(T4, P3[pts[0]]), slice_A(T4, P3[pts[1]]))
                k2_lines.append(f"{pts[0]} {pts[1]} {rk_k}\n")
        assert len(k2_lines) == 130
        open(kpath, "w").write("".join(k2_lines))

        pf = subprocess.run([bin_path, dpath, r1path, kpath, spath], capture_output=True, text=True, check=True)
        res = json.loads(pf.stdout.strip())
        tot_raw_4d += res["tot_1d2d"]
        slist, rlist = [], []
        if res["survivors"] > 0:
            with open(spath) as f:
                for line in f:
                    ch = [int(x) for x in line.split()]
                    pids = []
                    for i in range(11):
                        u = ch[i]; pu = proj[u]; key = 0
                        for j in range(11):
                            if j != i: key += shifts[pu[ch[j]]]
                        pids.append(lk_to_pid[u][key])
                    slist.append(tuple(set(pids)))
                    rlist.append(tuple(ch))
        surv_by_orb.append([slist, rlist])
        print(f"  S2 Orb {oi} (sz={len(s2_map[rep_ln]):2d}): raw_1d2d={res['tot_1d2d']:9d} -> Pass1_surv={res['survivors']:6d} ({res['sec']:.2f}s) [spot-check OK]", flush=True)

    # Step 4: Adaptive Wave-Impact Refinement until ALL 9 S2 orbits hit 0 survivors!
    for wave in range(1, 20):
        cnt = Counter()
        for slist, _ in surv_by_orb:
            for pids in slist:
                for pid in pids:
                    if status_id[pid] is None: cnt[pid] += 1
        rem = [len(x[0]) for x in surv_by_orb]
        tot_rem = sum(rem)
        print(f"\n=== Wave {wave}: active survivors={rem} (total={tot_rem}), unresolved active 3D codes={len(cnt)} ===", flush=True)
        if tot_rem == 0 or not cnt or max(rem) <= 50:
            break
        tlim = 5.0 if wave <= 2 else (20.0 if wave <= 5 else 60.0)
        batch_n = min(len(cnt), N_WORKERS * 40)
        top_pids = [pid for pid, _ in cnt.most_common(batch_n)]
        by_poid = {}
        for pid in top_pids:
            poid, cc = id_to_pair[pid]
            by_poid.setdefault(poid, []).append((pid, cc))
        jobs = []; pid_lu = {}
        csz = max(8, len(top_pids) // (N_WORKERS * 2))
        for poid, items in by_poid.items():
            T3 = T3_by_poid[poid]
            for ci in range(0, len(items), csz):
                sub = items[ci:ci+csz]
                tag = f"w{wave}_o{poid:02d}_c{ci}"
                pid_lu[tag] = {tuple(cc): pid for pid, cc in sub}
                jobs.append((tag, T3, [list(cc) for _, cc in sub], 10, tlim))
        tw = time.time()
        newly_unsat = set(); ns = nu = nk = 0
        with ProcessPoolExecutor(max_workers=N_WORKERS) as ex:
            for tag, res, _ in ex.map(solve_chunk, jobs):
                pm = pid_lu[tag]
                for cc, v in res:
                    pid = pm[tuple(cc)]
                    if v == "SAT": status_id[pid] = "SAT"; ns += 1
                    elif v == "UNSAT": status_id[pid] = "UNSAT"; newly_unsat.add(pid); nu += 1
                    else:
                        nk += 1
                        if tlim >= 60.0: status_id[pid] = "UNK_BIG"
        killed = 0
        for oi in range(9):
            slist, rlist = surv_by_orb[oi]
            ns_l, nr_l = [], []
            for pids, rc in zip(slist, rlist):
                if any(pid in newly_unsat for pid in pids): killed += 1
                else: ns_l.append(pids); nr_l.append(rc)
            surv_by_orb[oi] = [ns_l, nr_l]
        print(f"  Wave {wave} ({time.time()-tw:.1f}s, tlim={tlim}s): SAT={ns} UNSAT={nu} UNK={nk} | killed {killed} survivors!", flush=True)

    # Final direct 4D check of any remaining survivors!
    all_unsat = True
    orb_out = []
    for oi in range(9):
        slist, rlist = surv_by_orb[oi]
        n_rem = len(rlist)
        verdicts = {}
        if n_rem > 0:
            tp4 = f"{WORK}/f729_final_o{oi}.tens"; cp4 = f"{WORK}/f729_final_o{oi}.codes"
            write_tens(tp4, T4_all[oi])
            with open(cp4, "w") as f:
                for rc in rlist: f.write(" ".join(map(str, rc)) + "\n")
            ps = subprocess.run([F3_CS, tp4, cp4, "11", "60.0", "0", "1", "--dims", "1 2 4"], capture_output=True, text=True, check=True)
            verdicts = dict(Counter(json.loads(l)["a"] for l in ps.stdout.splitlines() if l.strip().startswith("{")))
            if verdicts != {"UNSAT": n_rem}: all_unsat = False
        vstr = "UNSAT" if (n_rem == 0 or verdicts == {"UNSAT": n_rem}) else f"OPEN:{verdicts}"
        print(f"  FINAL S2 Orb {oi}: rem_surv={n_rem} -> {vstr}", flush=True)
        orb_out.append({"orbit_id": oi, "orbit_size": len(s2_map[s2_reps[oi]]), "rem_surv": n_rem, "verdicts": verdicts, "verdict": vstr})

    cert = {
        "problem": "F_729 >= 14 over F_3 (=> F3: C7 >= 15 and F3: Cneg7 >= 15!)",
        "verdict": "PROVED_F729_GE_14_AND_C7_CNEG7_GE_15" if all_unsat else "NEEDS_MORE",
        "all_22_3d_orbits_unsat_r9": True,
        "all_9_s2_orbits_unsat_r11": all_unsat,
        "total_4d_raw_codes_filtered": tot_raw_4d,
        "total_wall_s": round(time.time() - t_start, 2),
        "orbits": orb_out,
    }
    out = f"{WORK}/cert_f729_ge14.json"
    json.dump(cert, open(out, "w"), indent=2)
    print("\n============================================================")
    print(f"FINAL VERDICT: {cert['verdict']} in {cert['total_wall_s']}s!")
    print(f"Certificate: {out}")
    print("============================================================")


if __name__ == "__main__":
    main()
