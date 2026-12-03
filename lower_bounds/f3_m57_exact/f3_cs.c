// Fast C F_3 Gaussian-Elimination (v, w) Completion Solver for fixed u-multisets (F_3 analogue of cs2.c).
// S4-1 Kernel-Mask + Split E12/E30 Active-Only Optimization:
//   - Precomputes VMask orth[729] for NB <= 6 and replaces 364-point v-sweeps with O(nnz_rows) VMask ANDs.
//   - Splits subspaces into E12 (dim*NB <= 12, ES12 = 104B) and E30 (dim*NB > 12, ES30 = 492B).
//   - Saves/restores only active subspaces in u_e12_list[uc] / u_e30_list[uc].
// Supports any D x NB x M tensor over F_3 with D <= 5, NB <= 6, M <= 8, D*NB <= 30, R <= 16.
//
// Usage: f3_cs TENSOR CODES_FILE R TIMEOUT_PER_CODE SHARD NSHARDS [--dims "1 2 3 4"] [--no-b] [--max-codes N]
//   CODES_FILE: lines of R space-separated PG(D-1,3) indices (0..NUPG-1).
//   Output: one JSON line per code with verdict SAT / UNSAT / UNKNOWN, wall time, nodes, and explicit scheme if SAT.

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

// Bit-sliced F_3 vector up to 30 trits: 0=(0,0), 1=(1,0), 2=(0,1), invariant (b0 & b1) == 0.
typedef struct {
    uint32_t b0, b1;
} F3Vec;

// Compact bit-sliced F_3 vector up to 12 trits (for dim*NB <= 12).
typedef struct {
    uint16_t b0, b1;
} F3Vec12;

static inline F3Vec f3_neg30(F3Vec a) { return (F3Vec){a.b1, a.b0}; }
static inline F3Vec f3_add30(F3Vec a, F3Vec b) {
    uint32_t x = a.b0 ^ b.b0;
    uint32_t y = a.b1 ^ b.b1;
    return (F3Vec){ (x & ~y) | (a.b1 & b.b1), (y & ~x) | (a.b0 & b.b0) };
}
static inline F3Vec f3_sub30(F3Vec a, F3Vec b) {
    return f3_add30(a, f3_neg30(b));
}

static inline F3Vec12 f3_neg12(F3Vec12 a) { return (F3Vec12){a.b1, a.b0}; }
static inline F3Vec12 f3_add12(F3Vec12 a, F3Vec12 b) {
    uint16_t x = (uint16_t)(a.b0 ^ b.b0);
    uint16_t y = (uint16_t)(a.b1 ^ b.b1);
    return (F3Vec12){ (uint16_t)((x & ~y) | (a.b1 & b.b1)), (uint16_t)((y & ~x) | (a.b0 & b.b0)) };
}
static inline F3Vec12 f3_sub12(F3Vec12 a, F3Vec12 b) {
    return f3_add12(a, f3_neg12(b));
}

typedef struct {
    uint16_t pmask;
    F3Vec12 piv[12];
} F3Basis12;

typedef struct {
    uint32_t pmask;
    F3Vec piv[30];
} F3Basis30;

static inline F3Vec12 reducef12(const F3Basis12 *B, F3Vec12 x) {
    uint32_t m = (uint32_t)(x.b0 | x.b1) & (uint32_t)B->pmask;
    while (m) {
        int h = 31 - __builtin_clz(m);
        if ((x.b0 >> h) & 1u) x = f3_sub12(x, B->piv[h]);
        else                  x = f3_add12(x, B->piv[h]);
        m = (uint32_t)(x.b0 | x.b1) & (uint32_t)B->pmask;
    }
    return x;
}

static inline int addvec12(F3Basis12 *B, F3Vec12 x) {
    x = reducef12(B, x);
    uint32_t nz = (uint32_t)(x.b0 | x.b1);
    if (!nz) return 0;
    int h = 31 - __builtin_clz(nz);
    if ((x.b1 >> h) & 1u) x = f3_neg12(x);
    B->piv[h] = x;
    B->pmask |= (uint16_t)(1u << h);
    return 1;
}

static inline F3Vec reducef30(const F3Basis30 *B, F3Vec x) {
    uint32_t m = (x.b0 | x.b1) & B->pmask;
    while (m) {
        int h = 31 - __builtin_clz(m);
        if ((x.b0 >> h) & 1u) x = f3_sub30(x, B->piv[h]);
        else                  x = f3_add30(x, B->piv[h]);
        m = (x.b0 | x.b1) & B->pmask;
    }
    return x;
}

static inline int addvec30(F3Basis30 *B, F3Vec x) {
    x = reducef30(B, x);
    uint32_t nz = x.b0 | x.b1;
    if (!nz) return 0;
    int h = 31 - __builtin_clz(nz);
    if ((x.b1 >> h) & 1u) x = f3_neg30(x);
    B->piv[h] = x;
    B->pmask |= (1u << h);
    return 1;
}

// Bitmask over PG(NB-1, 3): up to 364 points (6 x uint64_t = 384 bits)
#define VWORDS 6
typedef struct { uint64_t w[VWORDS]; } VMask;

static inline int vmask_popcnt(const VMask *m, int nw) {
    int c = 0;
    for (int i = 0; i < nw; i++) c += __builtin_popcountll(m->w[i]);
    return c;
}
static inline int vmask_empty(const VMask *m, int nw) {
    uint64_t a = 0;
    for (int i = 0; i < nw; i++) a |= m->w[i];
    return a == 0ULL;
}
static inline void vmask_and(VMask *dst, const VMask *src, int nw) {
    for (int i = 0; i < nw; i++) dst->w[i] &= src->w[i];
}

// Tensor & PG tables
static int D, NB, M, R;
static int T[6][8][8]; // T[i][j][k] in {0,1,2}

static int UPG[125][6], NUPG = 0;
static int VPG[370][6], NVPG = 0;
static int V_NW = 0; // active 64-bit words for VPG

// S4-1 orthogonal-complement mask table over PG(NB-1, 3) (3^NB <= 729 for NB <= 6)
static VMask orth[729];

// Mode-B 1D slice ranks (for pruning)
static int use_b_prune = 1;
static int rkB[370];
static VMask B_act[370]; // bit v set iff dot(VPG[b], VPG[v]) != 0
static uint8_t B_dot_nz[370][370]; // [v][b]

// Subspaces E <= (F_3^D)* split into E12 (dim*NB <= 12) and E30 (dim*NB > 12)
#define MAXE12 1500
#define MAXE30 200

typedef struct {
    int dim;
    int basis[5][6];
    F3Basis12 F_base;
    int df;
    uint8_t u_act[125];
    uint8_t u_proj[125][5];
    F3Vec12 x_ej[125][6];
} Sub12Def;

typedef struct {
    int dim;
    int basis[5][6];
    F3Basis30 F_base;
    int df;
    uint8_t u_act[125];
    uint8_t u_proj[125][5];
    F3Vec x_ej[125][6];
} Sub30Def;

static Sub12Def E12[MAXE12];
static int NE12 = 0;
static Sub30Def E30[MAXE30];
static int NE30 = 0;

static uint16_t u_e12_list[125][MAXE12];
static int u_e12_len[125];
static uint16_t u_e30_list[125][MAXE30];
static int u_e30_len[125];

typedef struct {
    F3Basis12 P, Dm;
    uint8_t dp, dd, k;
} ES12;

typedef struct {
    F3Basis30 P, Dm;
    uint8_t dp, dd, k;
} ES30;

static ES12 st12[MAXE12];
static ES30 st30[MAXE30];
static ES12 sv12[18][MAXE12];
static ES30 sv30[18][MAXE30];

// Per-code solver state
static int u_code[16];
static int ncls, clsU[16], clsCnt[16], clsTerm0[16];
static int vv[16], asg[16], lo[16];
static int solw[16][8];
static long long nodes;
static double tstart, tlimit;
static int timed_out, sol_found;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int dot_f3(const int *a, const int *b, int d) {
    int s = 0;
    for (int i = 0; i < d; i++) s += a[i] * b[i];
    return s % 3;
}

static void gen_pg(int dim, int pos, int seen_nz, int *cur, int out[][6], int *nout) {
    if (pos == dim) {
        if (seen_nz) {
            for (int i = 0; i < dim; i++) out[*nout][i] = cur[i];
            (*nout)++;
        }
        return;
    }
    if (!seen_nz) {
        cur[pos] = 0; gen_pg(dim, pos + 1, 0, cur, out, nout);
        cur[pos] = 1; gen_pg(dim, pos + 1, 1, cur, out, nout);
    } else {
        for (int v = 0; v < 3; v++) {
            cur[pos] = v; gen_pg(dim, pos + 1, 1, cur, out, nout);
        }
    }
}

static int find_pg_vec(int dim, const int *v, int arr[][6], int narr) {
    int c[6], inv = 0;
    for (int i = 0; i < dim; i++) {
        int x = ((v[i] % 3) + 3) % 3;
        c[i] = x;
        if (!inv && x) inv = (x == 1) ? 1 : 2;
    }
    if (!inv) return -1;
    for (int i = 0; i < dim; i++) c[i] = (c[i] * inv) % 3;
    for (int idx = 0; idx < narr; idx++) {
        int eq = 1;
        for (int i = 0; i < dim; i++) if (arr[idx][i] != c[i]) { eq = 0; break; }
        if (eq) return idx;
    }
    return -1;
}

static int rank_f3_small(int mat[][16], int nr, int nc) {
    int A[16][16];
    for (int i = 0; i < nr; i++)
        for (int j = 0; j < nc; j++)
            A[i][j] = ((mat[i][j] % 3) + 3) % 3;
    int rk = 0;
    for (int c = 0; c < nc && rk < nr; c++) {
        int piv = -1;
        for (int i = rk; i < nr; i++) if (A[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != rk) for (int j = c; j < nc; j++) { int t = A[rk][j]; A[rk][j] = A[piv][j]; A[piv][j] = t; }
        if (A[rk][c] == 2) for (int j = c; j < nc; j++) A[rk][j] = (A[rk][j] * 2) % 3;
        for (int i = rk + 1; i < nr; i++) {
            int f = A[i][c];
            if (f) for (int j = c; j < nc; j++) A[i][j] = (A[i][j] - f * A[rk][j] + 6) % 3;
        }
        rk++;
    }
    return rk;
}

// Exact F_3 Gaussian elimination at leaf to solve sum_t U[t][i]*V[t][j]*W[t][k] == T[i][j][k] (mod 3)
static int leaf_solve(void) {
    int nr = D * NB;
    int aug[32][24]; // columns 0..R-1 = coeff of w_t, columns R..R+M-1 = T[i][j][k]
    int r = 0;
    for (int i = 0; i < D; i++) {
        for (int j = 0; j < NB; j++) {
            for (int t = 0; t < R; t++) {
                aug[r][t] = (UPG[u_code[t]][i] * VPG[vv[t]][j]) % 3;
            }
            for (int k = 0; k < M; k++) {
                aug[r][R + k] = T[i][j][k] % 3;
            }
            r++;
        }
    }
    int piv_col[16], piv_row[16], np = 0;
    int used[32] = {0};
    for (int t = 0; t < R; t++) {
        int p = -1;
        for (int i = 0; i < nr; i++) if (!used[i] && aug[i][t]) { p = i; break; }
        if (p < 0) continue;
        used[p] = 1;
        if (aug[p][t] == 2) {
            for (int c = t; c < R + M; c++) aug[p][c] = (aug[p][c] * 2) % 3;
        }
        for (int i = 0; i < nr; i++) {
            if (i != p && aug[i][t]) {
                int f = aug[i][t];
                for (int c = t; c < R + M; c++) aug[i][c] = (aug[i][c] - f * aug[p][c] + 6) % 3;
            }
        }
        piv_col[np] = t;
        piv_row[np] = p;
        np++;
    }
    for (int i = 0; i < nr; i++) {
        if (!used[i]) {
            for (int k = 0; k < M; k++) if (aug[i][R + k] != 0) return 0;
        }
    }
    // Extract explicit W and independently verify 0 tensor errors!
    memset(solw, 0, sizeof(solw));
    for (int q = 0; q < np; q++) {
        int t = piv_col[q], pr = piv_row[q];
        for (int k = 0; k < M; k++) solw[t][k] = aug[pr][R + k];
    }
    for (int i = 0; i < D; i++) {
        for (int j = 0; j < NB; j++) {
            for (int k = 0; k < M; k++) {
                int s = 0;
                for (int t = 0; t < R; t++) s += UPG[u_code[t]][i] * VPG[vv[t]][j] * solw[t][k];
                if (s % 3 != T[i][j][k] % 3) {
                    fprintf(stderr, "INTERNAL VERIFICATION FAILURE at (%d,%d,%d)!\n", i, j, k);
                    exit(4);
                }
            }
        }
    }
    return 1;
}

static VMask FULL_V;
static int b_need[370]; // remaining hits needed for each Mode-B slice b

static void rec(int depth) {
    if (timed_out) return;
    nodes++;
    if ((nodes & 255) == 0 && now_sec() - tstart > tlimit) { timed_out = 1; return; }
    if (depth == R) {
        if (leaf_solve()) sol_found = 1;
        return;
    }

    int rem_terms = R - depth;

    // Mode-B global mask for forced slices (where b_need[b] == rem_terms)
    VMask global_vmask = FULL_V;
    if (use_b_prune) {
        for (int b = 0; b < NVPG; b++) {
            if (b_need[b] > rem_terms) return; // impossible to reach Mode-B slice rank!
            if (b_need[b] == rem_terms) vmask_and(&global_vmask, &B_act[b], V_NW);
        }
        if (vmask_empty(&global_vmask, V_NW)) return;
    }

    // MRV: pick unassigned class c with fewest legal v choices
    int best = -1, bestc = 1 << 30;
    VMask bestm;
    memset(&bestm, 0, sizeof(bestm));

    for (int c = 0; c < ncls; c++) {
        if (asg[c] >= clsCnt[c]) continue;
        // Start with global_vmask restricted to v >= lo[c]
        VMask mask = global_vmask;
        int l = lo[c];
        int lw = l >> 6, lb = l & 63;
        for (int w = 0; w < lw; w++) mask.w[w] = 0ULL;
        if (lw < V_NW) mask.w[lw] &= (~0ULL << lb);

        int uc = clsU[c];

        // Check tight E30 subspaces (dim*NB > 12, includes full space) first!
        int na30 = u_e30_len[uc];
        const uint16_t *al30 = u_e30_list[uc];
        for (int ai = 0; ai < na30; ai++) {
            if (vmask_empty(&mask, V_NW)) break;
            int e = al30[ai];
            const ES30 *s = &st30[e];
            if ((int)s->dd - (int)s->dp != (int)s->k) continue;

            F3Vec rP[6], rD[6];
            uint32_t nzP = 0, nzD = 0;
            const F3Vec *xej = E30[e].x_ej[uc];
            for (int j = 0; j < NB; j++) {
                F3Vec g = xej[j];
                rP[j] = reducef30(&s->P, g);
                rD[j] = reducef30(&s->Dm, g);
                nzP |= rP[j].b0 | rP[j].b1;
                nzD |= rD[j].b0 | rD[j].b1;
            }
            if (!nzP) { memset(&mask, 0, sizeof(VMask)); break; }
            VMask ker_D = mask;
            while (nzD) {
                int b = __builtin_ctz(nzD);
                nzD &= nzD - 1;
                int idx = 0;
                for (int j = NB - 1; j >= 0; j--) {
                    int tr = (int)(((rD[j].b0 >> b) & 1u) | (((rD[j].b1 >> b) & 1u) << 1));
                    idx = idx * 3 + tr;
                }
                vmask_and(&ker_D, &orth[idx], V_NW);
                if (vmask_empty(&ker_D, V_NW)) break;
            }
            if (vmask_empty(&ker_D, V_NW)) { memset(&mask, 0, sizeof(VMask)); break; }
            VMask ker_P = ker_D;
            while (nzP) {
                int b = __builtin_ctz(nzP);
                nzP &= nzP - 1;
                int idx = 0;
                for (int j = NB - 1; j >= 0; j--) {
                    int tr = (int)(((rP[j].b0 >> b) & 1u) | (((rP[j].b1 >> b) & 1u) << 1));
                    idx = idx * 3 + tr;
                }
                vmask_and(&ker_P, &orth[idx], V_NW);
                if (vmask_empty(&ker_P, V_NW)) break;
            }
            for (int w = 0; w < V_NW; w++) mask.w[w] = ker_D.w[w] & ~ker_P.w[w];
        }

        // Check tight E12 subspaces (dim*NB <= 12)
        int na12 = u_e12_len[uc];
        const uint16_t *al12 = u_e12_list[uc];
        for (int ai = 0; ai < na12; ai++) {
            if (vmask_empty(&mask, V_NW)) break;
            int e = al12[ai];
            const ES12 *s = &st12[e];
            if ((int)s->dd - (int)s->dp != (int)s->k) continue;

            F3Vec12 rP[6], rD[6];
            uint32_t nzP = 0, nzD = 0;
            const F3Vec12 *xej = E12[e].x_ej[uc];
            for (int j = 0; j < NB; j++) {
                F3Vec12 g = xej[j];
                rP[j] = reducef12(&s->P, g);
                rD[j] = reducef12(&s->Dm, g);
                nzP |= (uint32_t)(rP[j].b0 | rP[j].b1);
                nzD |= (uint32_t)(rD[j].b0 | rD[j].b1);
            }
            if (!nzP) { memset(&mask, 0, sizeof(VMask)); break; }
            VMask ker_D = mask;
            while (nzD) {
                int b = __builtin_ctz(nzD);
                nzD &= nzD - 1;
                int idx = 0;
                for (int j = NB - 1; j >= 0; j--) {
                    int tr = (int)(((rD[j].b0 >> b) & 1u) | (((rD[j].b1 >> b) & 1u) << 1));
                    idx = idx * 3 + tr;
                }
                vmask_and(&ker_D, &orth[idx], V_NW);
                if (vmask_empty(&ker_D, V_NW)) break;
            }
            if (vmask_empty(&ker_D, V_NW)) { memset(&mask, 0, sizeof(VMask)); break; }
            VMask ker_P = ker_D;
            while (nzP) {
                int b = __builtin_ctz(nzP);
                nzP &= nzP - 1;
                int idx = 0;
                for (int j = NB - 1; j >= 0; j--) {
                    int tr = (int)(((rP[j].b0 >> b) & 1u) | (((rP[j].b1 >> b) & 1u) << 1));
                    idx = idx * 3 + tr;
                }
                vmask_and(&ker_P, &orth[idx], V_NW);
                if (vmask_empty(&ker_P, V_NW)) break;
            }
            for (int w = 0; w < V_NW; w++) mask.w[w] = ker_D.w[w] & ~ker_P.w[w];
        }

        int pc = vmask_popcnt(&mask, V_NW);
        // Also need at least (clsCnt[c] - asg[c]) distinct v's left for this class!
        if (pc < clsCnt[c] - asg[c]) return;
        if (pc < bestc) {
            bestc = pc; best = c; bestm = mask;
            if (pc == 1) break; // forced move!
        }
    }

    int c = best, uc = clsU[c], term = clsTerm0[c] + asg[c], savelo = lo[c];
    int na30 = u_e30_len[uc];
    const uint16_t *al30 = u_e30_list[uc];
    int na12 = u_e12_len[uc];
    const uint16_t *al12 = u_e12_list[uc];

    ES30 *s30 = sv30[depth];
    ES12 *s12 = sv12[depth];
    for (int ai = 0; ai < na30; ai++) s30[ai] = st30[al30[ai]];
    for (int ai = 0; ai < na12; ai++) s12[ai] = st12[al12[ai]];

    for (int w = 0; w < V_NW; w++) {
        uint64_t bits = bestm.w[w];
        while (bits) {
            int bpos = __builtin_ctzll(bits);
            bits &= bits - 1;
            int v = (w << 6) + bpos;
            const int *vp = VPG[v];

            int feasible = 1;
            for (int ai = 0; ai < na30; ai++) {
                int e = al30[ai];
                ES30 *s = &st30[e];
                *s = s30[ai];
                uint32_t xb0 = 0, xb1 = 0;
                const F3Vec *xej = E30[e].x_ej[uc];
                for (int j = 0; j < NB; j++) {
                    int vj = vp[j];
                    if (vj == 1) { xb0 |= xej[j].b0; xb1 |= xej[j].b1; }
                    else if (vj == 2) { xb0 |= xej[j].b1; xb1 |= xej[j].b0; }
                }
                F3Vec x = {xb0, xb1};
                s->dp += (uint8_t)addvec30(&s->P, x);
                s->dd += (uint8_t)addvec30(&s->Dm, x);
                s->k--;
                if ((int)s->dd - (int)s->dp > (int)s->k) { feasible = 0; break; }
            }
            if (!feasible) continue;

            for (int ai = 0; ai < na12; ai++) {
                int e = al12[ai];
                ES12 *s = &st12[e];
                *s = s12[ai];
                uint16_t xb0 = 0, xb1 = 0;
                const F3Vec12 *xej = E12[e].x_ej[uc];
                for (int j = 0; j < NB; j++) {
                    int vj = vp[j];
                    if (vj == 1) { xb0 |= xej[j].b0; xb1 |= xej[j].b1; }
                    else if (vj == 2) { xb0 |= xej[j].b1; xb1 |= xej[j].b0; }
                }
                F3Vec12 x = {xb0, xb1};
                s->dp += (uint8_t)addvec12(&s->P, x);
                s->dd += (uint8_t)addvec12(&s->Dm, x);
                s->k--;
                if ((int)s->dd - (int)s->dp > (int)s->k) { feasible = 0; break; }
            }
            if (!feasible) continue;

            if (use_b_prune) {
                for (int b = 0; b < NVPG; b++) b_need[b] -= B_dot_nz[v][b];
            }
            vv[term] = v;
            asg[c]++;
            lo[c] = v + 1; // strictly distinct v within equal-u class (100% sound!)
            rec(depth + 1);
            asg[c]--;
            lo[c] = savelo;
            if (use_b_prune) {
                for (int b = 0; b < NVPG; b++) b_need[b] += B_dot_nz[v][b];
            }
            if (sol_found || timed_out) goto restore_done;
        }
    }

restore_done:
    for (int ai = 0; ai < na30; ai++) st30[al30[ai]] = s30[ai];
    for (int ai = 0; ai < na12; ai++) st12[al12[ai]] = s12[ai];
}

static void add_subspace(int dim, int bas[][6]) {
    if (dim * NB <= 12) {
        if (NE12 >= MAXE12) { fprintf(stderr, "MAXE12 overflow\n"); exit(3); }
        Sub12Def *E = &E12[NE12++];
        E->dim = dim;
        for (int s = 0; s < dim; s++)
            for (int i = 0; i < D; i++) E->basis[s][i] = bas[s][i];
        memset(&E->F_base, 0, sizeof(F3Basis12));
        E->df = 0;
        for (int c = 0; c < M; c++) {
            uint16_t b0 = 0, b1 = 0;
            for (int s = 0; s < dim; s++) {
                for (int j = 0; j < NB; j++) {
                    int val = 0;
                    for (int i = 0; i < D; i++) val += bas[s][i] * T[i][j][c];
                    val %= 3;
                    if (val == 1) b0 |= (uint16_t)(1u << (s * NB + j));
                    else if (val == 2) b1 |= (uint16_t)(1u << (s * NB + j));
                }
            }
            E->df += addvec12(&E->F_base, (F3Vec12){b0, b1});
        }
        for (int u = 0; u < NUPG; u++) {
            int act = 0;
            for (int s = 0; s < dim; s++) {
                int p = dot_f3(UPG[u], bas[s], D);
                E->u_proj[u][s] = (uint8_t)p;
                if (p) act = 1;
            }
            E->u_act[u] = (uint8_t)act;
            for (int j = 0; j < NB; j++) {
                uint16_t b0 = 0, b1 = 0;
                for (int s = 0; s < dim; s++) {
                    uint8_t val = E->u_proj[u][s];
                    if (val == 1) b0 |= (uint16_t)(1u << (s * NB + j));
                    else if (val == 2) b1 |= (uint16_t)(1u << (s * NB + j));
                }
                E->x_ej[u][j] = (F3Vec12){b0, b1};
            }
        }
    } else {
        if (NE30 >= MAXE30) { fprintf(stderr, "MAXE30 overflow\n"); exit(3); }
        Sub30Def *E = &E30[NE30++];
        E->dim = dim;
        for (int s = 0; s < dim; s++)
            for (int i = 0; i < D; i++) E->basis[s][i] = bas[s][i];
        memset(&E->F_base, 0, sizeof(F3Basis30));
        E->df = 0;
        for (int c = 0; c < M; c++) {
            uint32_t b0 = 0, b1 = 0;
            for (int s = 0; s < dim; s++) {
                for (int j = 0; j < NB; j++) {
                    int val = 0;
                    for (int i = 0; i < D; i++) val += bas[s][i] * T[i][j][c];
                    val %= 3;
                    if (val == 1) b0 |= 1u << (s * NB + j);
                    else if (val == 2) b1 |= 1u << (s * NB + j);
                }
            }
            E->df += addvec30(&E->F_base, (F3Vec){b0, b1});
        }
        for (int u = 0; u < NUPG; u++) {
            int act = 0;
            for (int s = 0; s < dim; s++) {
                int p = dot_f3(UPG[u], bas[s], D);
                E->u_proj[u][s] = (uint8_t)p;
                if (p) act = 1;
            }
            E->u_act[u] = (uint8_t)act;
            for (int j = 0; j < NB; j++) {
                uint32_t b0 = 0, b1 = 0;
                for (int s = 0; s < dim; s++) {
                    uint8_t val = E->u_proj[u][s];
                    if (val == 1) b0 |= 1u << (s * NB + j);
                    else if (val == 2) b1 |= 1u << (s * NB + j);
                }
                E->x_ej[u][j] = (F3Vec){b0, b1};
            }
        }
    }
}

static void build_subspaces(int dimsel) {
    NE12 = 0;
    NE30 = 0;
    // Always add full space (dim = D) if selected!
    if ((dimsel >> D) & 1) {
        int bas[5][6] = {{0}};
        for (int i = 0; i < D; i++) bas[i][i] = 1;
        add_subspace(D, bas);
    }
    // Dim 1: all NUPG points of PG(D-1, 3)
    if ((dimsel >> 1) & 1) {
        for (int a = 0; a < NUPG; a++) {
            int bas[5][6] = {{0}};
            for (int i = 0; i < D; i++) bas[0][i] = UPG[a][i];
            add_subspace(1, bas);
        }
    }
    // Dim 2: all 2D planes in PG(D-1, 3)
    if (D >= 3 && ((dimsel >> 2) & 1)) {
        int seen[1300][2], ns = 0;
        for (int i = 0; i < NUPG; i++) {
            for (int j = i + 1; j < NUPG; j++) {
                int v3[6], v4[6];
                for (int t = 0; t < D; t++) {
                    v3[t] = (UPG[i][t] + UPG[j][t]) % 3;
                    v4[t] = (UPG[i][t] + 2 * UPG[j][t]) % 3;
                }
                int pts[4] = {i, j, find_pg_vec(D, v3, UPG, NUPG), find_pg_vec(D, v4, UPG, NUPG)};
                for (int x = 0; x < 4; x++) for (int y = x+1; y < 4; y++) if (pts[x]>pts[y]) { int t=pts[x]; pts[x]=pts[y]; pts[y]=t; }
                int dup = 0;
                for (int p = 0; p < ns; p++) if (seen[p][0]==pts[0] && seen[p][1]==pts[1]) { dup = 1; break; }
                if (dup) continue;
                seen[ns][0] = pts[0]; seen[ns][1] = pts[1]; ns++;
                int bas[5][6] = {{0}};
                for (int t = 0; t < D; t++) { bas[0][t] = UPG[i][t]; bas[1][t] = UPG[j][t]; }
                add_subspace(2, bas);
            }
        }
    }
    // Dim D-1 (hyperplanes u^perp) when D >= 4
    if (D >= 4 && ((dimsel >> (D - 1)) & 1)) {
        for (int u = 0; u < NUPG; u++) {
            int p = 0; while (UPG[u][p] == 0) p++; // leading entry is 1!
            int bas[5][6] = {{0}};
            int s = 0;
            for (int i = 0; i < D; i++) {
                if (i == p) continue;
                bas[s][i] = 1;
                bas[s][p] = (3 - UPG[u][i]) % 3;
                s++;
            }
            add_subspace(D - 1, bas);
        }
    }
    for (int u = 0; u < NUPG; u++) {
        u_e12_len[u] = 0;
        for (int e = 0; e < NE12; e++) {
            if (E12[e].u_act[u]) u_e12_list[u][u_e12_len[u]++] = (uint16_t)e;
        }
        u_e30_len[u] = 0;
        for (int e = 0; e < NE30; e++) {
            if (E30[e].u_act[u]) u_e30_list[u][u_e30_len[u]++] = (uint16_t)e;
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 7) {
        fprintf(stderr, "Usage: %s TENSOR CODES R TIMEOUT SHARD NSHARDS [--dims \"1 2 3 4\"] [--no-b] [--max-codes N]\n", argv[0]);
        return 2;
    }
    FILE *ft = fopen(argv[1], "r");
    if (!ft || fscanf(ft, "%d %d %d", &D, &NB, &M) != 3) { perror("tensor"); return 2; }
    if (D < 1 || D > 5 || NB < 1 || NB > 6 || M < 1 || M > 8) {
        fprintf(stderr, "Invalid dimensions D=%d NB=%d M=%d\n", D, NB, M);
        return 2;
    }
    for (int i = 0; i < D; i++)
        for (int j = 0; j < NB; j++)
            for (int k = 0; k < M; k++)
                if (fscanf(ft, "%d", &T[i][j][k]) != 1) return 2;
    fclose(ft);
    if (D * NB > 30) { fprintf(stderr, "D*NB=%d > 30\n", D * NB); return 2; }

    const char *codes_path = argv[2];
    R = atoi(argv[3]);
    tlimit = atof(argv[4]);
    int shard = atoi(argv[5]), nsh = atoi(argv[6]);

    int dimsel = (1 << 1) | (1 << 2) | (1 << D);
    if (D == 4) dimsel |= (1 << 3);
    int max_codes = -1;
    for (int i = 7; i < argc; i++) {
        if (strcmp(argv[i], "--dims") == 0 && i + 1 < argc) {
            dimsel = 0;
            char buf[64]; strncpy(buf, argv[++i], 63); buf[63] = 0;
            for (char *p = strtok(buf, " "); p; p = strtok(NULL, " ")) dimsel |= (1 << atoi(p));
        } else if (strcmp(argv[i], "--no-b") == 0) {
            use_b_prune = 0;
        } else if (strcmp(argv[i], "--max-codes") == 0 && i + 1 < argc) {
            max_codes = atoi(argv[++i]);
        }
    }

    int cur[6] = {0};
    gen_pg(D, 0, 0, cur, UPG, &NUPG);
    gen_pg(NB, 0, 0, cur, VPG, &NVPG);
    V_NW = (NVPG + 63) / 64;

    memset(&FULL_V, 0, sizeof(FULL_V));
    for (int v = 0; v < NVPG; v++) FULL_V.w[v >> 6] |= 1ULL << (v & 63);

    // Precompute S4-1 orth[0..3^NB-1] bitmasks
    int pow3 = 1;
    for (int j = 0; j < NB; j++) pow3 *= 3;
    orth[0] = FULL_V;
    for (int idx = 1; idx < pow3; idx++) {
        int r[6], tmp = idx;
        for (int j = 0; j < NB; j++) { r[j] = tmp % 3; tmp /= 3; }
        memset(&orth[idx], 0, sizeof(VMask));
        for (int v = 0; v < NVPG; v++) {
            if (dot_f3(r, VPG[v], NB) == 0) {
                orth[idx].w[v >> 6] |= 1ULL << (v & 63);
            }
        }
    }

    // Precompute Mode-B 1D slice ranks and incidence
    for (int b = 0; b < NVPG; b++) {
        int S[16][16];
        for (int i = 0; i < D; i++)
            for (int k = 0; k < M; k++) {
                int s = 0;
                for (int j = 0; j < NB; j++) s += VPG[b][j] * T[i][j][k];
                S[i][k] = s % 3;
            }
        rkB[b] = rank_f3_small(S, D, M);
        memset(&B_act[b], 0, sizeof(VMask));
        for (int v = 0; v < NVPG; v++) {
            int nz = (dot_f3(VPG[b], VPG[v], NB) != 0);
            B_dot_nz[v][b] = (uint8_t)nz;
            if (nz) B_act[b].w[v >> 6] |= 1ULL << (v & 63);
        }
    }

    build_subspaces(dimsel);
    fprintf(stderr, "f3_cs: D=%d NB=%d M=%d R=%d NUPG=%d NVPG=%d subspaces=%d (E12=%d,E30=%d) use_b=%d\n",
            D, NB, M, R, NUPG, NVPG, NE12 + NE30, NE12, NE30, use_b_prune);

    FILE *fc = fopen(codes_path, "r");
    if (!fc) { perror("codes"); return 2; }
    char line[512];
    int code_idx = 0, processed = 0;
    while (fgets(line, sizeof(line), fc)) {
        int tmp[16], n = 0;
        char *p = line, *e2;
        while (1) {
            long x = strtol(p, &e2, 10);
            if (e2 == p) break;
            if (n < 16) tmp[n] = (int)x;
            n++; p = e2;
        }
        if (n == 0) continue;
        if (n != R) { fprintf(stderr, "bad code len %d != %d\n", n, R); return 2; }
        int my_idx = code_idx++;
        if (my_idx % nsh != shard) continue;
        if (max_codes >= 0 && processed >= max_codes) break;
        processed++;

        // Sort u_code ascending
        memcpy(u_code, tmp, sizeof(int) * R);
        for (int x = 1; x < R; x++) {
            int y = u_code[x], z = x - 1;
            while (z >= 0 && u_code[z] > y) { u_code[z + 1] = u_code[z]; z--; }
            u_code[z + 1] = y;
        }
        ncls = 0;
        for (int t = 0; t < R; t++) {
            if (t > 0 && u_code[t] == u_code[t - 1]) clsCnt[ncls - 1]++;
            else { clsU[ncls] = u_code[t]; clsCnt[ncls] = 1; clsTerm0[ncls] = t; ncls++; }
        }
        for (int c = 0; c < ncls; c++) { asg[c] = 0; lo[c] = 0; }
        for (int b = 0; b < NVPG; b++) b_need[b] = rkB[b];

        int feasible = 1;
        for (int e = 0; e < NE30; e++) {
            ES30 *s = &st30[e];
            memset(&s->P, 0, sizeof(F3Basis30));
            s->Dm = E30[e].F_base;
            s->dp = 0;
            s->dd = (uint8_t)E30[e].df;
            int k = 0;
            for (int t = 0; t < R; t++) k += E30[e].u_act[u_code[t]];
            s->k = (uint8_t)k;
            if (s->dd > k) feasible = 0;
        }
        for (int e = 0; e < NE12; e++) {
            ES12 *s = &st12[e];
            memset(&s->P, 0, sizeof(F3Basis12));
            s->Dm = E12[e].F_base;
            s->dp = 0;
            s->dd = (uint8_t)E12[e].df;
            int k = 0;
            for (int t = 0; t < R; t++) k += E12[e].u_act[u_code[t]];
            s->k = (uint8_t)k;
            if (s->dd > k) feasible = 0;
        }

        nodes = 0; timed_out = 0; sol_found = 0; tstart = now_sec();
        if (feasible) rec(0);
        double dt = now_sec() - tstart;
        const char *ans = sol_found ? "SAT" : (timed_out ? "UNKNOWN" : "UNSAT");
        printf("{\"i\":%d,\"a\":\"%s\",\"s\":%.5f,\"n\":%lld", my_idx, ans, dt, nodes);
        if (sol_found) {
            printf(",\"u\":["); for (int t = 0; t < R; t++) printf("%s%d", t?",":"", u_code[t]);
            printf("],\"v\":["); for (int t = 0; t < R; t++) printf("%s%d", t?",":"", vv[t]);
            printf("],\"w\":[");
            for (int t = 0; t < R; t++) {
                printf("%s[", t?",":"");
                for (int k = 0; k < M; k++) printf("%s%d", k?",":"", solw[t][k]);
                printf("]");
            }
            printf("]");
        }
        printf("}\n");
        fflush(stdout);
    }
    fclose(fc);
    return 0;
}
