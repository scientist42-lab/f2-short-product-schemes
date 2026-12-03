// High-speed OpenMP Fused F_3 u-Enumerator + Gaussian-Elimination (v, w) Completion Solver.
// Combines exact 1D + 2D_kron + k=3 + 3D(capu) u-multiset enumeration with an L1-cache-optimized
// bit-sliced F_3 completion solver (analogue of cs2.c over F_3).
//
// Usage:
//   Mode 1 (full orbit refutation / search):
//     solve_f3_orbit TENSOR R [--kron FILE] [--capu FILE] [--sym-file FILE] [--no-k3] [--no-2d] [--no-b]
//                             [--threads N] [--code-timeout SEC] [--wall-timeout SEC]
//                             [--enum-only] [--stop-on-sat] [--log-unknown FILE]
//   Mode 2 (explicit codes file — for mandatory positive/negative controls & single-code tests):
//     solve_f3_orbit TENSOR R --codes FILE [--no-b] [--code-timeout SEC] [--threads N]

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>

typedef struct { uint32_t b0, b1; } F3Vec;
typedef struct { uint16_t b0, b1; } F3Vec12;

static inline F3Vec f3_neg(F3Vec a) { return (F3Vec){a.b1, a.b0}; }
static inline F3Vec f3_add(F3Vec a, F3Vec b) {
    uint32_t x = a.b0 ^ b.b0, y = a.b1 ^ b.b1;
    return (F3Vec){ (x & ~y) | (a.b1 & b.b1), (y & ~x) | (a.b0 & b.b0) };
}
static inline F3Vec f3_sub(F3Vec a, F3Vec b) { return f3_add(a, f3_neg(b)); }

static inline F3Vec12 f3_neg12(F3Vec12 a) { return (F3Vec12){a.b1, a.b0}; }
static inline F3Vec12 f3_add12(F3Vec12 a, F3Vec12 b) {
    uint16_t x = (uint16_t)(a.b0 ^ b.b0), y = (uint16_t)(a.b1 ^ b.b1);
    return (F3Vec12){ (uint16_t)((x & ~y) | (a.b1 & b.b1)), (uint16_t)((y & ~x) | (a.b0 & b.b0)) };
}
static inline F3Vec12 f3_sub12(F3Vec12 a, F3Vec12 b) { return f3_add12(a, f3_neg12(b)); }

// Compact F_3 basis for up to 12 trits (dim 1 and dim 2 on NB <= 6: 50 bytes!)
typedef struct {
    uint16_t pmask;
    F3Vec12 piv[12];
} F3Basis10;

// General F_3 basis for up to 30 trits (full space D*NB <= 30)
typedef struct {
    uint32_t pmask;
    F3Vec piv[30];
} F3Basis30;

static inline F3Vec12 reducef10(const F3Basis10 *B, F3Vec12 x) {
    uint32_t m = (uint32_t)(x.b0 | x.b1) & (uint32_t)B->pmask;
    while (m) {
        int h = 31 - __builtin_clz(m);
        if ((x.b0 >> h) & 1u) x = f3_sub12(x, B->piv[h]);
        else                  x = f3_add12(x, B->piv[h]);
        m = (uint32_t)(x.b0 | x.b1) & (uint32_t)B->pmask;
    }
    return x;
}

static inline int addvec10(F3Basis10 *B, F3Vec12 x) {
    x = reducef10(B, x);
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
        if ((x.b0 >> h) & 1u) x = f3_sub(x, B->piv[h]);
        else                  x = f3_add(x, B->piv[h]);
        m = (x.b0 | x.b1) & B->pmask;
    }
    return x;
}

static inline int addvec30(F3Basis30 *B, F3Vec x) {
    x = reducef30(B, x);
    uint32_t nz = x.b0 | x.b1;
    if (!nz) return 0;
    int h = 31 - __builtin_clz(nz);
    if ((x.b1 >> h) & 1u) x = f3_neg(x);
    B->piv[h] = x;
    B->pmask |= (1u << h);
    return 1;
}

// Bitmask for VPG (up to 364 points = 6 x uint64_t; for NB=5, V_NW=2 -> 128 bits!)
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

// Global read-only tensor & projective tables
static int D, NB, M, R_target;
static int T[6][8][8];
static int UPG[125][6], NUPG = 0;
static int VPG[370][6], NVPG = 0, V_NW = 0;
static VMask FULL_V;
static VMask orth[729];

static int M1[125][125];
static int rk1[125];
static int ann[125][8][8], ann_len[125];

static int use_b_prune = 1;
static int rkB[370], max_rkB = 0;
static VMask B_act[370];
static uint8_t B_dot_nz[370][370];

// Compact subspaces (dim 1 and dim 2, d*NB <= 12 for NB<=6) + full subspace (dim D)
#define MAXE10 180
typedef struct {
    int dim;
    int basis[2][6];
    F3Basis10 F_base;
    int df;
    uint8_t maxd;
    uint8_t u_act[125];
    uint8_t u_proj[125][2];
    // Precomputed xvec_ej[uc][j] for super-fast inner loop!
    F3Vec12 x_ej[125][6];
} Sub10Def;

typedef struct {
    int dim;
    int basis[5][6];
    F3Basis30 F_base;
    int df;
    uint8_t u_act[125];
    uint8_t u_proj[125][5];
    F3Vec x_ej[125][6];
} SubFullDef;

static Sub10Def E10[MAXE10];
static int NE10 = 0;
static SubFullDef Efull;
static int use_full = 1;

// Active list per u: which E10 indices are active for a given u!
static uint16_t u_e10_list[125][MAXE10];
static int u_e10_len[125];

typedef struct {
    F3Basis10 P, Dm;
    uint8_t dp, dd, k;
} ES10;

typedef struct {
    F3Basis30 P, Dm;
    uint8_t dp, dd, k;
} ESFull;

// Enumeration structures (for D == 4)
typedef struct {
    int i1, i2, pts[4], lb;
    int orth[16], north;
} Plane;
static Plane planes[1300];
static int nplanes = 0;

typedef struct {
    int cap;
    int nw2, nw1;
    int w2[4];
    int w1[12];
} K3Cut;
static K3Cut k3cuts[12000];
static int nk3 = 0;
static int k3_by_w2[40][1024];
static int k3_by_w2_len[40];

#define MAXSYM 64
static int sym_perms[MAXSYM][40];
static int n_sym = 0;

typedef struct {
    int cap, nv, vs[16];
} ECut;
static ECut ecuts[200];
static int necuts = 0;
static int inc_e[40][64], inc_elen[40];
static int capu[40], order[40], suffix[41];

static int use_k3 = 1, use_2d = 1, enum_only = 0, stop_on_sat = 0;
static double code_tlimit = 5.0, wall_tlimit = 300.0, g_tstart = 0.0;
static volatile int g_stop = 0;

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
        if (seen_nz) { for (int i = 0; i < dim; i++) out[*nout][i] = cur[i]; (*nout)++; }
        return;
    }
    if (!seen_nz) { cur[pos] = 0; gen_pg(dim, pos + 1, 0, cur, out, nout); cur[pos] = 1; gen_pg(dim, pos + 1, 1, cur, out, nout); }
    else { for (int v = 0; v < 3; v++) { cur[pos] = v; gen_pg(dim, pos + 1, 1, cur, out, nout); } }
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

static int rank_f3_mat(int mat[][16], int nr, int nc) {
    int A[20][16];
    for (int i = 0; i < nr; i++) for (int j = 0; j < nc; j++) A[i][j] = ((mat[i][j] % 3) + 3) % 3;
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

static int nullspace_f3(int mat[][16], int nr, int nc, int basis[][8]) {
    int A[20][16];
    for (int i = 0; i < nr; i++) for (int j = 0; j < nc; j++) A[i][j] = ((mat[i][j] % 3) + 3) % 3;
    int piv_col[16], is_piv[16] = {0}, rk = 0;
    for (int c = 0; c < nc && rk < nr; c++) {
        int piv = -1;
        for (int i = rk; i < nr; i++) if (A[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != rk) for (int j = c; j < nc; j++) { int t = A[rk][j]; A[rk][j] = A[piv][j]; A[piv][j] = t; }
        if (A[rk][c] == 2) for (int j = c; j < nc; j++) A[rk][j] = (A[rk][j] * 2) % 3;
        for (int i = 0; i < nr; i++) {
            if (i != rk && A[i][c]) {
                int f = A[i][c];
                for (int j = c; j < nc; j++) A[i][j] = (A[i][j] - f * A[rk][j] + 6) % 3;
            }
        }
        piv_col[rk] = c; is_piv[c] = 1; rk++;
    }
    int nb_out = 0;
    for (int fc = 0; fc < nc; fc++) {
        if (is_piv[fc]) continue;
        for (int j = 0; j < nc; j++) basis[nb_out][j] = 0;
        basis[nb_out][fc] = 1;
        for (int r = 0; r < rk; r++) basis[nb_out][piv_col[r]] = (3 - A[r][fc]) % 3;
        nb_out++;
    }
    return nb_out;
}

static void get_slice_A(int a_idx, int S[][16]) {
    for (int j = 0; j < NB; j++)
        for (int k = 0; k < M; k++) {
            int s = 0;
            for (int i = 0; i < D; i++) s += UPG[a_idx][i] * T[i][j][k];
            S[j][k] = s % 3;
        }
}

static void init_subspaces(void) {
    NE10 = 0;
    // Dim 1 subspaces (only if 1*NB <= 12)
    if (NB <= 12) {
        for (int a = 0; a < NUPG; a++) {
            Sub10Def *E = &E10[NE10++];
            E->dim = 1;
            E->maxd = (uint8_t)NB;
            for (int i = 0; i < D; i++) E->basis[0][i] = UPG[a][i];
            memset(&E->F_base, 0, sizeof(F3Basis10));
            E->df = 0;
            for (int c = 0; c < M; c++) {
                uint16_t b0 = 0, b1 = 0;
                for (int j = 0; j < NB; j++) {
                    int val = 0;
                    for (int i = 0; i < D; i++) val += UPG[a][i] * T[i][j][c];
                    val %= 3;
                    if (val == 1) b0 |= (uint16_t)(1u << j);
                    else if (val == 2) b1 |= (uint16_t)(1u << j);
                }
                E->df += addvec10(&E->F_base, (F3Vec12){b0, b1});
            }
            for (int u = 0; u < NUPG; u++) {
                int p = dot_f3(UPG[u], UPG[a], D);
                E->u_proj[u][0] = (uint8_t)p;
                E->u_act[u] = (uint8_t)(p != 0);
                for (int j = 0; j < NB; j++) {
                    E->x_ej[u][j] = (p == 1) ? (F3Vec12){(uint16_t)(1u << j), 0}
                                             : ((p == 2) ? (F3Vec12){0, (uint16_t)(1u << j)} : (F3Vec12){0, 0});
                }
            }
        }
    }
    // Dim 2 subspaces (when D >= 3 and 2*NB <= 12, e.g. NB <= 6)
    if (D >= 3 && 2 * NB <= 12) {
        for (int p = 0; p < nplanes && NE10 < MAXE10; p++) {
            Sub10Def *E = &E10[NE10++];
            E->dim = 2;
            E->maxd = (uint8_t)(2 * NB);
            int i1 = planes[p].i1, i2 = planes[p].i2;
            for (int i = 0; i < D; i++) { E->basis[0][i] = UPG[i1][i]; E->basis[1][i] = UPG[i2][i]; }
            memset(&E->F_base, 0, sizeof(F3Basis10));
            E->df = 0;
            for (int c = 0; c < M; c++) {
                uint16_t b0 = 0, b1 = 0;
                for (int s = 0; s < 2; s++) {
                    for (int j = 0; j < NB; j++) {
                        int val = 0;
                        for (int i = 0; i < D; i++) val += E->basis[s][i] * T[i][j][c];
                        val %= 3;
                        if (val == 1) b0 |= (uint16_t)(1u << (s * NB + j));
                        else if (val == 2) b1 |= (uint16_t)(1u << (s * NB + j));
                    }
                }
                E->df += addvec10(&E->F_base, (F3Vec12){b0, b1});
            }
            for (int u = 0; u < NUPG; u++) {
                int p0 = dot_f3(UPG[u], E->basis[0], D);
                int p1 = dot_f3(UPG[u], E->basis[1], D);
                E->u_proj[u][0] = (uint8_t)p0;
                E->u_proj[u][1] = (uint8_t)p1;
                E->u_act[u] = (uint8_t)(p0 != 0 || p1 != 0);
                for (int j = 0; j < NB; j++) {
                    uint16_t b0 = 0, b1 = 0;
                    if (p0 == 1) b0 |= (uint16_t)(1u << j); else if (p0 == 2) b1 |= (uint16_t)(1u << j);
                    if (p1 == 1) b0 |= (uint16_t)(1u << (NB + j)); else if (p1 == 2) b1 |= (uint16_t)(1u << (NB + j));
                    E->x_ej[u][j] = (F3Vec12){b0, b1};
                }
            }
        }
    }
    // Build per-u active E10 index lists
    for (int u = 0; u < NUPG; u++) {
        u_e10_len[u] = 0;
        for (int e = 0; e < NE10; e++) {
            if (E10[e].u_act[u]) u_e10_list[u][u_e10_len[u]++] = (uint16_t)e;
        }
    }
    // Full subspace (dim D)
    Efull.dim = D;
    memset(Efull.basis, 0, sizeof(Efull.basis));
    for (int i = 0; i < D; i++) Efull.basis[i][i] = 1;
    memset(&Efull.F_base, 0, sizeof(F3Basis30));
    Efull.df = 0;
    for (int c = 0; c < M; c++) {
        uint32_t b0 = 0, b1 = 0;
        for (int i = 0; i < D; i++)
            for (int j = 0; j < NB; j++) {
                int val = T[i][j][c] % 3;
                if (val == 1) b0 |= 1u << (i * NB + j);
                else if (val == 2) b1 |= 1u << (i * NB + j);
            }
        Efull.df += addvec30(&Efull.F_base, (F3Vec){b0, b1});
    }
    for (int u = 0; u < NUPG; u++) {
        Efull.u_act[u] = 1;
        for (int i = 0; i < D; i++) Efull.u_proj[u][i] = (uint8_t)UPG[u][i];
        for (int j = 0; j < NB; j++) {
            uint32_t b0 = 0, b1 = 0;
            for (int i = 0; i < D; i++) {
                int p = UPG[u][i];
                if (p == 1) b0 |= 1u << (i * NB + j);
                else if (p == 2) b1 |= 1u << (i * NB + j);
            }
            Efull.x_ej[u][j] = (F3Vec){b0, b1};
        }
    }
}

// Thread-local completion solver context (S4-1 active-only save/restore)
typedef struct {
    ES10 st10[MAXE10];
    ES10 saved10[18][MAXE10];
    ESFull stfull;
    ESFull savedfull[18];
    int u_code[16];
    int ncls, clsU[16], clsCnt[16], clsTerm0[16];
    int vv[16], asg[16], lo[16];
    int8_t b_need[370];
    int solw[16][8];
    long long nodes;
    double tstart;
    int timed_out, sol_found;
} CSContext;

static int leaf_solve_ctx(CSContext *ctx) {
    int nr = D * NB;
    int aug[32][24];
    int r = 0;
    for (int i = 0; i < D; i++)
        for (int j = 0; j < NB; j++) {
            for (int t = 0; t < R_target; t++)
                aug[r][t] = (UPG[ctx->u_code[t]][i] * VPG[ctx->vv[t]][j]) % 3;
            for (int k = 0; k < M; k++)
                aug[r][R_target + k] = T[i][j][k] % 3;
            r++;
        }
    int piv_col[16], piv_row[16], np = 0, used[32] = {0};
    for (int t = 0; t < R_target; t++) {
        int p = -1;
        for (int i = 0; i < nr; i++) if (!used[i] && aug[i][t]) { p = i; break; }
        if (p < 0) continue;
        used[p] = 1;
        if (aug[p][t] == 2) for (int c = t; c < R_target + M; c++) aug[p][c] = (aug[p][c] * 2) % 3;
        for (int i = 0; i < nr; i++) {
            if (i != p && aug[i][t]) {
                int f = aug[i][t];
                for (int c = t; c < R_target + M; c++) aug[i][c] = (aug[i][c] - f * aug[p][c] + 6) % 3;
            }
        }
        piv_col[np] = t; piv_row[np] = p; np++;
    }
    for (int i = 0; i < nr; i++)
        if (!used[i])
            for (int k = 0; k < M; k++) if (aug[i][R_target + k] != 0) return 0;

    memset(ctx->solw, 0, sizeof(ctx->solw));
    for (int q = 0; q < np; q++)
        for (int k = 0; k < M; k++) ctx->solw[piv_col[q]][k] = aug[piv_row[q]][R_target + k];

    // Independent 0-error tensor verification!
    for (int i = 0; i < D; i++)
        for (int j = 0; j < NB; j++)
            for (int k = 0; k < M; k++) {
                int s = 0;
                for (int t = 0; t < R_target; t++) s += UPG[ctx->u_code[t]][i] * VPG[ctx->vv[t]][j] * ctx->solw[t][k];
                if (s % 3 != T[i][j][k] % 3) { fprintf(stderr, "INTERNAL VERIFY FAIL!\n"); exit(4); }
            }
    return 1;
}

static void rec_cs(CSContext *ctx, int depth) {
    if (ctx->timed_out || ctx->sol_found) return;
    ctx->nodes++;
    if ((ctx->nodes & 511) == 0 && now_sec() - ctx->tstart > code_tlimit) {
        ctx->timed_out = 1;
        return;
    }
    if (depth == R_target) {
        if (leaf_solve_ctx(ctx)) ctx->sol_found = 1;
        return;
    }

    int rem_terms = R_target - depth;

    VMask global_vmask = FULL_V;
    if (use_b_prune && rem_terms <= max_rkB) {
        for (int b = 0; b < NVPG; b++) {
            if (ctx->b_need[b] > rem_terms) return;
            if (ctx->b_need[b] == rem_terms) {
                for (int w = 0; w < V_NW; w++) global_vmask.w[w] &= B_act[b].w[w];
            }
        }
        if (vmask_empty(&global_vmask, V_NW)) return;
    }

    int best = -1, bestc = 1 << 30;
    VMask bestm;
    memset(&bestm, 0, sizeof(bestm));
    const ESFull *sf = &ctx->stfull;
    int full_tight = (use_full && ((int)sf->dd - (int)sf->dp == (int)sf->k));

    for (int c = 0; c < ctx->ncls; c++) {
        if (ctx->asg[c] >= ctx->clsCnt[c]) continue;
        VMask mask = global_vmask;
        int l = ctx->lo[c];
        int lw = l >> 6, lb = l & 63;
        for (int w = 0; w < lw; w++) mask.w[w] = 0ULL;
        if (lw < V_NW) mask.w[lw] &= (~0ULL << lb);

        int uc = ctx->clsU[c];

        // Check full space first if tight (S4-1 orth[729] row-ANDing)!
        if (full_tight && !vmask_empty(&mask, V_NW)) {
            F3Vec rP[6], rD[6];
            uint32_t nzP = 0, nzD = 0;
            const F3Vec *xej = Efull.x_ej[uc];
            for (int j = 0; j < NB; j++) {
                F3Vec g = xej[j];
                rP[j] = reducef30(&sf->P, g);
                rD[j] = reducef30(&sf->Dm, g);
                nzP |= rP[j].b0 | rP[j].b1;
                nzD |= rD[j].b0 | rD[j].b1;
            }
            if (!nzP) {
                memset(&mask, 0, sizeof(VMask));
            } else {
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
                if (vmask_empty(&ker_D, V_NW)) {
                    memset(&mask, 0, sizeof(VMask));
                } else {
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
            }
        }

        // Check tight dim-1 and dim-2 subspaces active on uc (S4-1 orth[729] row-ANDing)
        int elen = u_e10_len[uc];
        const uint16_t *elist = u_e10_list[uc];
        for (int idx = 0; idx < elen; idx++) {
            if (vmask_empty(&mask, V_NW)) break;
            int e = elist[idx];
            const ES10 *s = &ctx->st10[e];
            if ((int)s->dd - (int)s->dp != (int)s->k) continue;

            F3Vec12 rP[6], rD[6];
            uint32_t nzP = 0, nzD = 0;
            const F3Vec12 *xej = E10[e].x_ej[uc];
            if (s->dd == E10[e].maxd) {
                for (int j = 0; j < NB; j++) {
                    rP[j] = reducef10(&s->P, xej[j]);
                    nzP |= (uint32_t)(rP[j].b0 | rP[j].b1);
                }
            } else {
                for (int j = 0; j < NB; j++) {
                    F3Vec12 g = xej[j];
                    rP[j] = reducef10(&s->P, g);
                    rD[j] = reducef10(&s->Dm, g);
                    nzP |= (uint32_t)(rP[j].b0 | rP[j].b1);
                    nzD |= (uint32_t)(rD[j].b0 | rD[j].b1);
                }
            }
            if (!nzP) { memset(&mask, 0, sizeof(VMask)); break; }
            VMask ker_D = mask;
            while (nzD) {
                int b = __builtin_ctz(nzD);
                nzD &= nzD - 1;
                int oidx = 0;
                for (int j = NB - 1; j >= 0; j--) {
                    int tr = (int)(((rD[j].b0 >> b) & 1u) | (((rD[j].b1 >> b) & 1u) << 1));
                    oidx = oidx * 3 + tr;
                }
                vmask_and(&ker_D, &orth[oidx], V_NW);
                if (vmask_empty(&ker_D, V_NW)) break;
            }
            if (vmask_empty(&ker_D, V_NW)) { memset(&mask, 0, sizeof(VMask)); break; }
            VMask ker_P = ker_D;
            while (nzP) {
                int b = __builtin_ctz(nzP);
                nzP &= nzP - 1;
                int oidx = 0;
                for (int j = NB - 1; j >= 0; j--) {
                    int tr = (int)(((rP[j].b0 >> b) & 1u) | (((rP[j].b1 >> b) & 1u) << 1));
                    oidx = oidx * 3 + tr;
                }
                vmask_and(&ker_P, &orth[oidx], V_NW);
                if (vmask_empty(&ker_P, V_NW)) break;
            }
            for (int w = 0; w < V_NW; w++) mask.w[w] = ker_D.w[w] & ~ker_P.w[w];
        }

        int pc = vmask_popcnt(&mask, V_NW);
        if (pc < ctx->clsCnt[c] - ctx->asg[c]) return;
        if (pc < bestc) {
            bestc = pc; best = c; bestm = mask;
            if (pc == 1) break;
        }
    }

    int c = best, uc = ctx->clsU[c], term = ctx->clsTerm0[c] + ctx->asg[c], savelo = ctx->lo[c];
    int elen = u_e10_len[uc];
    const uint16_t *elist = u_e10_list[uc];
    ES10 *sv10 = ctx->saved10[depth];
    if (use_full) ctx->savedfull[depth] = ctx->stfull;
    for (int idx = 0; idx < elen; idx++) sv10[idx] = ctx->st10[elist[idx]];

    for (int w = 0; w < V_NW; w++) {
        uint64_t bits = bestm.w[w];
        while (bits) {
            int bpos = __builtin_ctzll(bits);
            bits &= bits - 1;
            int v = (w << 6) + bpos;
            const int *vp = VPG[v];

            // Update full subspace first (quick reject!)
            if (use_full) {
                ESFull *nsf = &ctx->stfull;
                *nsf = ctx->savedfull[depth];
                uint32_t xb0 = 0, xb1 = 0;
                const F3Vec *xej = Efull.x_ej[uc];
                for (int j = 0; j < NB; j++) {
                    int vj = vp[j];
                    if (vj == 1) { xb0 |= xej[j].b0; xb1 |= xej[j].b1; }
                    else if (vj == 2) { xb0 |= xej[j].b1; xb1 |= xej[j].b0; }
                }
                F3Vec xf = {xb0, xb1};
                nsf->dp += (uint8_t)addvec30(&nsf->P, xf);
                nsf->dd += (uint8_t)addvec30(&nsf->Dm, xf);
                nsf->k--;
                if ((int)nsf->dd - (int)nsf->dp > (int)nsf->k) continue;
            }

            int feasible = 1;
            for (int idx = 0; idx < elen; idx++) {
                int e = elist[idx];
                ES10 *s = &ctx->st10[e];
                *s = sv10[idx];
                uint16_t xb0 = 0, xb1 = 0;
                const F3Vec12 *xej = E10[e].x_ej[uc];
                for (int j = 0; j < NB; j++) {
                    int vj = vp[j];
                    if (vj == 1) { xb0 |= xej[j].b0; xb1 |= xej[j].b1; }
                    else if (vj == 2) { xb0 |= xej[j].b1; xb1 |= xej[j].b0; }
                }
                F3Vec12 x = {xb0, xb1};
                s->dp += (uint8_t)addvec10(&s->P, x);
                if (s->dd < E10[e].maxd) s->dd += (uint8_t)addvec10(&s->Dm, x);
                s->k--;
                if ((int)s->dd - (int)s->dp > (int)s->k) { feasible = 0; break; }
            }
            if (!feasible) continue;

            if (use_b_prune && depth + 1 < R_target) {
                for (int b = 0; b < NVPG; b++) ctx->b_need[b] -= (int8_t)B_dot_nz[v][b];
            }
            ctx->vv[term] = v;
            ctx->asg[c]++;
            ctx->lo[c] = v + 1;
            rec_cs(ctx, depth + 1);
            ctx->asg[c]--;
            ctx->lo[c] = savelo;
            if (use_b_prune && depth + 1 < R_target) {
                for (int b = 0; b < NVPG; b++) ctx->b_need[b] += (int8_t)B_dot_nz[v][b];
            }
            if (ctx->sol_found || ctx->timed_out) goto restore_done;
        }
    }

restore_done:
    if (use_full) ctx->stfull = ctx->savedfull[depth];
    for (int idx = 0; idx < elen; idx++) ctx->st10[elist[idx]] = sv10[idx];
}

// Solve a single sorted u_code[0..R_target-1] in ctx. Returns 1=SAT, 0=UNSAT, -1=UNKNOWN.
static int solve_one_code(CSContext *ctx, const int *u_sorted) {
    memcpy(ctx->u_code, u_sorted, sizeof(int) * R_target);
    ctx->ncls = 0;
    for (int t = 0; t < R_target; t++) {
        if (t > 0 && u_sorted[t] == u_sorted[t - 1]) ctx->clsCnt[ctx->ncls - 1]++;
        else { ctx->clsU[ctx->ncls] = u_sorted[t]; ctx->clsCnt[ctx->ncls] = 1; ctx->clsTerm0[ctx->ncls] = t; ctx->ncls++; }
    }
    for (int c = 0; c < ctx->ncls; c++) { ctx->asg[c] = 0; ctx->lo[c] = 0; }
    if (use_b_prune) for (int b = 0; b < NVPG; b++) ctx->b_need[b] = (int8_t)rkB[b];

    int feasible = 1;
    if (use_full) {
        ESFull *sf = &ctx->stfull;
        memset(&sf->P, 0, sizeof(F3Basis30));
        sf->Dm = Efull.F_base;
        sf->dp = 0; sf->dd = (uint8_t)Efull.df; sf->k = (uint8_t)R_target;
        if (sf->dd > sf->k) feasible = 0;
    }
    for (int e = 0; e < NE10 && feasible; e++) {
        ES10 *s = &ctx->st10[e];
        memset(&s->P, 0, sizeof(F3Basis10));
        s->Dm = E10[e].F_base;
        s->dp = 0; s->dd = (uint8_t)E10[e].df;
        int k = 0;
        for (int t = 0; t < R_target; t++) k += E10[e].u_act[u_sorted[t]];
        s->k = (uint8_t)k;
        if (s->dd > k) feasible = 0;
    }

    ctx->nodes = 0; ctx->timed_out = 0; ctx->sol_found = 0; ctx->tstart = now_sec();
    if (feasible) rec_cs(ctx, 0);
    if (ctx->sol_found) return 1;
    if (ctx->timed_out) return -1;
    return 0;
}

// --- Enumerator + Inline CS Worker (for D == 4) ---
static inline int check_k3_leaf(const uint8_t *mult) {
    if (!use_k3 || nk3 == 0) return 1;
    for (int u = 0; u < NUPG; u++) {
        if (!mult[u]) continue;
        int len = k3_by_w2_len[u];
        const int *lst = k3_by_w2[u];
        for (int idx = 0; idx < len; idx++) {
            const K3Cut *kc = &k3cuts[lst[idx]];
            int s = 2 * mult[u];
            for (int t = 0; t < kc->nw1; t++) s += mult[kc->w1[t]];
            if (s > kc->cap) return 0;
        }
    }
    for (int i = 0; i < nk3; i++) {
        const K3Cut *kc = &k3cuts[i];
        if (kc->nw2 == 1 && mult[kc->w2[0]] > 0) continue;
        int s = 0;
        for (int t = 0; t < kc->nw2; t++) s += 2 * mult[kc->w2[t]];
        for (int t = 0; t < kc->nw1; t++) s += mult[kc->w1[t]];
        if (s > kc->cap) return 0;
    }
    return 1;
}

typedef struct {
    int8_t rem[200];
    uint8_t mult[40];
    long long enum_nodes, pass12, passk3;
    long long cs_sat, cs_unsat, cs_unk, cs_nodes, max_cs_nodes;
    double max_cs_sec;
    CSContext *cs;
    FILE *f_unk;
} Worker;

static inline int is_canon_mult(const uint8_t *mult) {
    if (n_sym <= 0) return 1;
    for (int g = 0; g < n_sym; g++) {
        uint8_t mg[40] = {0};
        const int *pm = sym_perms[g];
        for (int u = 0; u < NUPG; u++) {
            if (mult[u]) mg[pm[u]] = mult[u];
        }
        for (int u = 0; u < NUPG; u++) {
            if (mult[u] != mg[u]) {
                if (mult[u] < mg[u]) return 0; // g(S) < S lexicographically!
                break;
            }
        }
    }
    return 1;
}

static void dfs_fused(Worker *w, int pos, int total) {
    w->enum_nodes++;
    if ((w->enum_nodes & 4095) == 0) {
        if (now_sec() - g_tstart > wall_tlimit) g_stop = 1;
    }
    if (g_stop) return;
    if (total == R_target) {
        if (!is_canon_mult(w->mult)) return;
        w->pass12++;
        if ((w->pass12 & 255) == 0 && now_sec() - g_tstart > wall_tlimit) { g_stop = 1; return; }
        if (!check_k3_leaf(w->mult)) return;
        w->passk3++;
        if (enum_only) return;

        int u_sorted[16], idx = 0;
        for (int u = 0; u < NUPG; u++)
            for (int c = 0; c < w->mult[u]; c++) u_sorted[idx++] = u;

        double t0 = now_sec();
        int res = solve_one_code(w->cs, u_sorted);
        double dt = now_sec() - t0;
        w->cs_nodes += w->cs->nodes;
        if (w->cs->nodes > w->max_cs_nodes) w->max_cs_nodes = w->cs->nodes;
        if (dt > w->max_cs_sec) w->max_cs_sec = dt;

        if (res == 1) {
            w->cs_sat++;
            if (stop_on_sat) g_stop = 1;
            #pragma omp critical
            {
                fprintf(stderr, "SAT FOUND! u=");
                for (int t = 0; t < R_target; t++) fprintf(stderr, "%d%s", u_sorted[t], t+1<R_target?" ":"\n");
            }
        } else if (res == 0) {
            w->cs_unsat++;
        } else {
            w->cs_unk++;
            if (w->f_unk) {
                #pragma omp critical
                {
                    for (int t = 0; t < R_target; t++) fprintf(w->f_unk, "%d%s", u_sorted[t], t+1<R_target?" ":"\n");
                    fflush(w->f_unk);
                }
            }
        }
        return;
    }
    if (pos == NUPG || total + suffix[pos] < R_target) return;
    int u = order[pos];
    int top = capu[u];
    int rleft = R_target - total;
    if (rleft < top) top = rleft;
    int el = inc_elen[u];
    const int *ie = inc_e[u];
    for (int k = 0; k < el; k++) {
        int av = w->rem[ie[k]];
        if (av < top) { top = av; if (top == 0) break; }
    }
    if (top < 0) return;
    for (int c = top; c >= 0; c--) {
        w->mult[u] = (uint8_t)c;
        if (c > 0) for (int k = 0; k < el; k++) w->rem[ie[k]] -= (int8_t)c;
        dfs_fused(w, pos + 1, total + c);
        if (c > 0) for (int k = 0; k < el; k++) w->rem[ie[k]] += (int8_t)c;
        if (g_stop) break;
    }
    w->mult[u] = 0;
}

typedef struct {
    int pos, total;
    int8_t rem[200];
    uint8_t mult[40];
} Task;
static Task *tasks = NULL;
static int ntasks = 0, cap_tasks = 0;

static void collect_tasks(int8_t *rem, uint8_t *mult, int pos, int total, int split_depth) {
    if (total == R_target || pos == split_depth || pos == NUPG || total + suffix[pos] < R_target) {
        if (total < R_target && (pos == NUPG || total + suffix[pos] < R_target)) return;
        if (ntasks >= cap_tasks) { cap_tasks = cap_tasks ? cap_tasks * 2 : 1024; tasks = realloc(tasks, sizeof(Task) * cap_tasks); }
        tasks[ntasks].pos = pos; tasks[ntasks].total = total;
        memcpy(tasks[ntasks].rem, rem, necuts);
        memcpy(tasks[ntasks].mult, mult, NUPG);
        ntasks++;
        return;
    }
    int u = order[pos];
    int top = capu[u];
    int rleft = R_target - total;
    if (rleft < top) top = rleft;
    int el = inc_elen[u];
    const int *ie = inc_e[u];
    for (int k = 0; k < el; k++) {
        int av = rem[ie[k]];
        if (av < top) { top = av; if (top == 0) break; }
    }
    if (top < 0) return;
    for (int c = top; c >= 0; c--) {
        mult[u] = (uint8_t)c;
        if (c > 0) for (int k = 0; k < el; k++) rem[ie[k]] -= (int8_t)c;
        collect_tasks(rem, mult, pos + 1, total + c, split_depth);
        if (c > 0) for (int k = 0; k < el; k++) rem[ie[k]] += (int8_t)c;
    }
    mult[u] = 0;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s TENSOR R [--kron F] [--capu F] [--codes F] [--threads N] ...\n", argv[0]);
        return 2;
    }
    FILE *ft = fopen(argv[1], "r");
    if (!ft || fscanf(ft, "%d %d %d", &D, &NB, &M) != 3) { perror("tensor"); return 2; }
    for (int i = 0; i < D; i++)
        for (int j = 0; j < NB; j++)
            for (int k = 0; k < M; k++)
                if (fscanf(ft, "%d", &T[i][j][k]) != 1) return 2;
    fclose(ft);
    R_target = atoi(argv[2]);

    const char *kron_file = NULL, *capu_file = NULL, *codes_file = NULL, *unk_file = NULL, *sym_file = NULL;
    int nthreads = 24, k3_min_rhs = 14, split_depth = 10;
    for (int i = 3; i < argc; i++) {
        if (strcmp(argv[i], "--kron") == 0 && i + 1 < argc) kron_file = argv[++i];
        else if (strcmp(argv[i], "--capu") == 0 && i + 1 < argc) capu_file = argv[++i];
        else if (strcmp(argv[i], "--codes") == 0 && i + 1 < argc) codes_file = argv[++i];
        else if (strcmp(argv[i], "--sym-file") == 0 && i + 1 < argc) sym_file = argv[++i];
        else if (strcmp(argv[i], "--log-unknown") == 0 && i + 1 < argc) unk_file = argv[++i];
        else if (strcmp(argv[i], "--no-k3") == 0) use_k3 = 0;
        else if (strcmp(argv[i], "--no-2d") == 0) use_2d = 0;
        else if (strcmp(argv[i], "--no-b") == 0) use_b_prune = 0;
        else if (strcmp(argv[i], "--enum-only") == 0) enum_only = 1;
        else if (strcmp(argv[i], "--stop-on-sat") == 0) stop_on_sat = 1;
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) nthreads = atoi(argv[++i]);
        else if (strcmp(argv[i], "--code-timeout") == 0 && i + 1 < argc) code_tlimit = atof(argv[++i]);
        else if (strcmp(argv[i], "--wall-timeout") == 0 && i + 1 < argc) wall_tlimit = atof(argv[++i]);
        else if (strcmp(argv[i], "--split-depth") == 0 && i + 1 < argc) split_depth = atoi(argv[++i]);
        else if (strcmp(argv[i], "--k3-min-rhs") == 0 && i + 1 < argc) k3_min_rhs = atoi(argv[++i]);
    }
    omp_set_num_threads(nthreads);

    int cur[6] = {0};
    gen_pg(D, 0, 0, cur, UPG, &NUPG);
    gen_pg(NB, 0, 0, cur, VPG, &NVPG);
    V_NW = (NVPG + 63) / 64;
    memset(&FULL_V, 0, sizeof(FULL_V));
    for (int v = 0; v < NVPG; v++) FULL_V.w[v >> 6] |= 1ULL << (v & 63);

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

    for (int a = 0; a < NUPG; a++) {
        for (int u = 0; u < NUPG; u++) M1[a][u] = (dot_f3(UPG[a], UPG[u], D) != 0);
        int S[8][16]; get_slice_A(a, S);
        rk1[a] = rank_f3_mat(S, NB, M);
        ann_len[a] = nullspace_f3(S, NB, M, ann[a]);
    }
    max_rkB = 0;
    for (int b = 0; b < NVPG; b++) {
        int S[16][16];
        for (int i = 0; i < D; i++)
            for (int k = 0; k < M; k++) {
                int s = 0;
                for (int j = 0; j < NB; j++) s += VPG[b][j] * T[i][j][k];
                S[i][k] = s % 3;
            }
        rkB[b] = rank_f3_mat(S, D, M);
        if (rkB[b] > max_rkB) max_rkB = rkB[b];
        memset(&B_act[b], 0, sizeof(VMask));
        for (int v = 0; v < NVPG; v++) {
            int nz = (dot_f3(VPG[b], VPG[v], NB) != 0);
            B_dot_nz[v][b] = (uint8_t)nz;
            if (nz) B_act[b].w[v >> 6] |= 1ULL << (v & 63);
        }
    }

    // Build 2D planes (for D >= 3)
    nplanes = 0;
    if (D >= 3) {
        int (*seen_pl)[2] = malloc(sizeof(int[2]) * 1300);
        for (int i = 0; i < NUPG; i++) {
            for (int j = i + 1; j < NUPG; j++) {
                int v3[6], v4[6];
                for (int t = 0; t < D; t++) { v3[t] = (UPG[i][t] + UPG[j][t]) % 3; v4[t] = (UPG[i][t] + 2*UPG[j][t]) % 3; }
                int pts[4] = {i, j, find_pg_vec(D, v3, UPG, NUPG), find_pg_vec(D, v4, UPG, NUPG)};
                for (int x = 0; x < 4; x++) for (int y = x+1; y < 4; y++) if (pts[x]>pts[y]) { int t=pts[x]; pts[x]=pts[y]; pts[y]=t; }
                int dup = 0;
                for (int p = 0; p < nplanes; p++) if (seen_pl[p][0]==pts[0] && seen_pl[p][1]==pts[1]) { dup = 1; break; }
                if (dup) continue;
                seen_pl[nplanes][0] = pts[0]; seen_pl[nplanes][1] = pts[1];
                Plane *pl = &planes[nplanes++];
                pl->i1 = i; pl->i2 = j; memcpy(pl->pts, pts, sizeof(pts));
                int s_rk = rk1[pts[0]] + rk1[pts[1]] + rk1[pts[2]] + rk1[pts[3]];
                int lb_alg = (s_rk + 2) / 3;
                int S1[8][16], S2[8][16], Sc[16][16], Sb[8][16];
                get_slice_A(i, S1); get_slice_A(j, S2);
                for (int r = 0; r < NB; r++) {
                    for (int k = 0; k < M; k++) { Sc[r][k] = S1[r][k]; Sc[NB+r][k] = S2[r][k]; }
                    for (int k = 0; k < M; k++) { Sb[r][k] = S1[r][k]; Sb[r][M+k] = S2[r][k]; }
                }
                int rc = rank_f3_mat(Sc, 2*NB, M), rb = rank_f3_mat(Sb, NB, 2*M);
                int lb_flat = (rc > rb) ? rc : rb;
                pl->lb = (lb_alg > lb_flat) ? lb_alg : lb_flat;
                pl->north = 0;
                for (int u = 0; u < NUPG; u++) if (!M1[i][u] && !M1[j][u]) pl->orth[pl->north++] = u;
            }
        }
        free(seen_pl);
    }

    init_subspaces();

    // Mode 2: explicit codes file
    if (codes_file) {
        FILE *fc = fopen(codes_file, "r");
        if (!fc) { perror("codes"); return 2; }
        int (*codes)[16] = NULL, nc = 0, cap = 1024;
        codes = malloc(sizeof(int[16]) * cap);
        char line[512];
        while (fgets(line, sizeof(line), fc)) {
            int tmp[16], n = 0; char *p = line, *e2;
            while (1) { long x = strtol(p, &e2, 10); if (e2 == p) break; if (n < 16) tmp[n] = (int)x; n++; p = e2; }
            if (n == 0) continue;
            if (n != R_target) { fprintf(stderr, "bad code len %d\n", n); return 2; }
            for (int x = 1; x < R_target; x++) { int y = tmp[x], z = x - 1; while (z >= 0 && tmp[z] > y) { tmp[z+1] = tmp[z]; z--; } tmp[z+1] = y; }
            if (nc >= cap) { cap *= 2; codes = realloc(codes, sizeof(int[16]) * cap); }
            memcpy(codes[nc++], tmp, sizeof(int) * R_target);
        }
        fclose(fc);
        long long sat = 0, unsat = 0, unk = 0, tot_nodes = 0;
        double t0 = now_sec();
        #pragma omp parallel reduction(+:sat, unsat, unk, tot_nodes)
        {
            CSContext *ctx = calloc(1, sizeof(CSContext));
            #pragma omp for schedule(dynamic, 16)
            for (int i = 0; i < nc; i++) {
                int r = solve_one_code(ctx, codes[i]);
                tot_nodes += ctx->nodes;
                if (r == 1) sat++; else if (r == 0) unsat++; else unk++;
            }
            free(ctx);
        }
        double dt = now_sec() - t0;
        printf("{\"mode\":\"codes\",\"R\":%d,\"ncodes\":%d,\"sat\":%lld,\"unsat\":%lld,\"unknown\":%lld,\"nodes\":%lld,\"s\":%.5f,\"codes_per_sec\":%.1f}\n",
               R_target, nc, sat, unsat, unk, tot_nodes, dt, nc / (dt > 1e-9 ? dt : 1e-9));
        free(codes);
        return 0;
    }

    if (D != 4) { fprintf(stderr, "Fused enumeration currently expects D=4\n"); return 2; }

    n_sym = 0;
    if (sym_file) {
        FILE *fs = fopen(sym_file, "r");
        if (!fs) { perror("sym-file"); return 2; }
        char sline[1024];
        while (fgets(sline, sizeof(sline), fs)) {
            char *p = sline;
            while (*p == ' ' || *p == '\t') p++;
            if (*p == '\0' || *p == '\n' || *p == '#') continue;
            if (n_sym >= MAXSYM) { fprintf(stderr, "ERROR: too many syms\n"); return 2; }
            int cnt = 0, seen_u[40] = {0};
            char *e2;
            while (1) {
                long x = strtol(p, &e2, 10);
                if (e2 == p) break;
                if (cnt >= NUPG || x < 0 || x >= NUPG || seen_u[x]) {
                    fprintf(stderr, "ERROR: invalid sym perm entry\n");
                    return 2;
                }
                seen_u[x] = 1;
                sym_perms[n_sym][cnt++] = (int)x;
                p = e2;
            }
            if (cnt != NUPG) { fprintf(stderr, "ERROR: sym perm len %d != %d\n", cnt, NUPG); return 2; }
            n_sym++;
        }
        fclose(fs);
    }

    if (kron_file) {
        FILE *fk = fopen(kron_file, "r");
        if (!fk) { perror("kron"); return 2; }
        int i1, i2, lb;
        while (fscanf(fk, "%d %d %d", &i1, &i2, &lb) == 3) {
            for (int p = 0; p < nplanes; p++)
                if ((planes[p].i1==i1 && planes[p].i2==i2) || (planes[p].i1==i2 && planes[p].i2==i1)) {
                    if (lb > planes[p].lb) planes[p].lb = lb;
                    break;
                }
        }
        fclose(fk);
    }

    // Build k=3 cuts
    nk3 = 0;
    memset(k3_by_w2_len, 0, sizeof(k3_by_w2_len));
    if (use_k3) {
        for (int a1 = 0; a1 < NUPG; a1++)
            for (int a2 = a1 + 1; a2 < NUPG; a2++)
                for (int a3 = a2 + 1; a3 < NUPG; a3++) {
                    int mat[20][16], nr = 0;
                    for (int r = 0; r < ann_len[a1]; r++) { for (int k = 0; k < M; k++) mat[nr][k] = ann[a1][r][k]; nr++; }
                    for (int r = 0; r < ann_len[a2]; r++) { for (int k = 0; k < M; k++) mat[nr][k] = ann[a2][r][k]; nr++; }
                    for (int r = 0; r < ann_len[a3]; r++) { for (int k = 0; k < M; k++) mat[nr][k] = ann[a3][r][k]; nr++; }
                    int idim = M - rank_f3_mat(mat, nr, M);
                    int rhs = rk1[a1] + rk1[a2] + rk1[a3] - idim;
                    if (rhs < k3_min_rhs) continue;
                    K3Cut kc;
                    kc.cap = 2 * R_target - rhs;
                    kc.nw2 = 0; kc.nw1 = 0;
                    for (int u = 0; u < NUPG; u++) {
                        int c = M1[a1][u] + M1[a2][u] + M1[a3][u] - (M1[a1][u] & M1[a2][u] & M1[a3][u]);
                        int d = 2 - c;
                        if (d == 2) kc.w2[kc.nw2++] = u;
                        else if (d == 1) kc.w1[kc.nw1++] = u;
                    }
                    if (kc.nw2 == 4 && kc.nw1 == 0) continue;
                    if (nk3 >= 12000) { fprintf(stderr, "ERROR: nk3 overflow (%d)\n", nk3); return 2; }
                    int idx = nk3++;
                    k3cuts[idx] = kc;
                    if (kc.nw2 == 1) {
                        if (k3_by_w2_len[kc.w2[0]] >= 1024) { fprintf(stderr, "ERROR: k3_by_w2 overflow\n"); return 2; }
                        k3_by_w2[kc.w2[0]][k3_by_w2_len[kc.w2[0]]++] = idx;
                    }
                }
    }

    for (int u = 0; u < NUPG; u++) {
        int s1 = 0;
        for (int a = 0; a < NUPG; a++) if (!M1[a][u]) s1 += rk1[a];
        int lb3 = (s1 + 8) / 9;
        if (use_2d) {
            int s2 = 0;
            for (int p = 0; p < nplanes; p++) if (!M1[planes[p].i1][u] && !M1[planes[p].i2][u]) s2 += planes[p].lb;
            int lb3_2 = (s2 + 11) / 12;
            if (lb3_2 > lb3) lb3 = lb3_2;
        }
        capu[u] = R_target - lb3;
        if (capu[u] < 0) capu[u] = 0;
    }
    if (capu_file) {
        FILE *fc = fopen(capu_file, "r");
        if (!fc) { perror("capu"); return 2; }
        for (int u = 0; u < NUPG; u++) {
            int c;
            if (fscanf(fc, "%d", &c) == 1 && c < capu[u]) capu[u] = c;
            if (capu[u] < 0) capu[u] = 0;
        }
        fclose(fc);
    }

    necuts = 0;
    for (int a = 0; a < NUPG; a++) {
        ECut *ec = &ecuts[necuts++];
        ec->cap = R_target - rk1[a];
        ec->nv = 0;
        for (int u = 0; u < NUPG; u++) if (!M1[a][u]) ec->vs[ec->nv++] = u;
    }
    if (use_2d) {
        for (int p = 0; p < nplanes; p++) {
            ECut *ec = &ecuts[necuts++];
            ec->cap = R_target - planes[p].lb;
            ec->nv = planes[p].north;
            memcpy(ec->vs, planes[p].orth, sizeof(int) * ec->nv);
        }
    }
    memset(inc_elen, 0, sizeof(inc_elen));
    for (int e = 0; e < necuts; e++)
        for (int t = 0; t < ecuts[e].nv; t++) inc_e[ecuts[e].vs[t]][inc_elen[ecuts[e].vs[t]]++] = e;

    int score[40] = {0};
    for (int e = 0; e < necuts; e++) {
        int sc = (ecuts[e].cap <= 2) ? 100 : ((ecuts[e].cap <= 3) ? 10 : 1);
        for (int t = 0; t < ecuts[e].nv; t++) score[ecuts[e].vs[t]] += sc;
    }
    for (int i = 0; i < NUPG; i++) order[i] = i;
    for (int i = 0; i < NUPG; i++)
        for (int j = i + 1; j < NUPG; j++) {
            int a = order[i], b = order[j];
            int sw = (capu[a] != capu[b]) ? (capu[a] > capu[b]) : ((score[a] != score[b]) ? (score[a] < score[b]) : (a > b));
            if (sw) { order[i] = b; order[j] = a; }
        }
    suffix[NUPG] = 0;
    for (int i = NUPG - 1; i >= 0; i--) suffix[i] = suffix[i + 1] + capu[order[i]];

    int8_t init_rem[200]; uint8_t init_mult[40] = {0};
    int infeasible = 0;
    for (int e = 0; e < necuts; e++) {
        init_rem[e] = (int8_t)ecuts[e].cap;
        if (ecuts[e].cap < 0) infeasible = 1;
    }

    FILE *f_unk = unk_file ? fopen(unk_file, "w") : NULL;
    g_tstart = now_sec();
    long long tot_enodes = 0, tot_p12 = 0, tot_pk3 = 0;
    long long tot_sat = 0, tot_unsat = 0, tot_unk = 0, tot_cs_nodes = 0, g_max_nodes = 0;
    double g_max_sec = 0.0;

    if (!infeasible && suffix[0] >= R_target) {
        collect_tasks(init_rem, init_mult, 0, 0, split_depth);
        #pragma omp parallel reduction(+:tot_enodes, tot_p12, tot_pk3, tot_sat, tot_unsat, tot_unk, tot_cs_nodes) reduction(max:g_max_nodes, g_max_sec)
        {
            Worker w;
            memset(&w, 0, sizeof(w));
            w.cs = calloc(1, sizeof(CSContext));
            w.f_unk = f_unk;
            #pragma omp for schedule(dynamic, 1)
            for (int ti = 0; ti < ntasks; ti++) {
                if (g_stop) continue;
                memcpy(w.rem, tasks[ti].rem, necuts);
                memcpy(w.mult, tasks[ti].mult, NUPG);
                dfs_fused(&w, tasks[ti].pos, tasks[ti].total);
            }
            tot_enodes += w.enum_nodes;
            tot_p12 += w.pass12;
            tot_pk3 += w.passk3;
            tot_sat += w.cs_sat;
            tot_unsat += w.cs_unsat;
            tot_unk += w.cs_unk;
            tot_cs_nodes += w.cs_nodes;
            if (w.max_cs_nodes > g_max_nodes) g_max_nodes = w.max_cs_nodes;
            if (w.max_cs_sec > g_max_sec) g_max_sec = w.max_cs_sec;
            free(w.cs);
        }
    }
    double dt = now_sec() - g_tstart;
    if (f_unk) fclose(f_unk);

    const char *verdict = tot_sat > 0 ? "SAT" : ((g_stop || tot_unk > 0) ? "INCOMPLETE" : "UNSAT");
    printf("{\"verdict\":\"%s\",\"R\":%d,\"threads\":%d,\"ntasks\":%d,\"nk3\":%d,\"pass_1d2d\":%lld,\"pass_k3\":%lld,\"sat\":%lld,\"unsat\":%lld,\"unknown\":%lld,\"cs_nodes\":%lld,\"max_cs_nodes\":%lld,\"max_cs_sec\":%.5f,\"enum_nodes\":%lld,\"timed_out\":%d,\"s\":%.4f,\"codes_per_sec\":%.1f}\n",
           verdict, R_target, nthreads, ntasks, nk3, tot_p12, tot_pk3, tot_sat, tot_unsat, tot_unk,
           tot_cs_nodes, g_max_nodes, g_max_sec, tot_enodes, (int)g_stop, dt, tot_pk3 / (dt > 1e-9 ? dt : 1e-9));
    return 0;
}
