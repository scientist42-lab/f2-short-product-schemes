// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Scientist42
//
// flip_sparse_f3.c — Sparsity-Guided F_3 Flip-Graph & Aut(MatMul) Sandwich Optimizer.
//
// Given any verified F_3 bilinear scheme (u, v, w) of rank r, explores the rank-r
// (and potentially rank-(r-1)) equivalence class via:
//   1. Exact F_3 2->2 flips minimizing total nnz(U) + nnz(V) + nnz(W)
//   2. Atomic 2->3 Plus-Transitions + fast 2->2 walk + Gaussian reduction back to <= r
//      to escape 0-pair local minima (the exact bottleneck diagnosed on M5_6, M6_7, MatMul)
//   3. For MatMul <m, n, p>: exact SL_m(F_3) x SL_n(F_3) x SL_p(F_3) sandwiching
//      (A -> P A Q^{-1}, B -> Q B R^{-1}, C -> P C R^{-1}) to un-scramble dense orbits
//      back to canonical sparse / Z-liftable representatives!
//   4. Saves a diverse pool of top-K sparsest verified distinct F_3 schemes as JSON
//      for downstream support-preserving Hensel lifting to Z / Z[1/2] / Q.

#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint32_t u32;
typedef uint64_t u64;

#define MAXR 96
#define MAXD 24
#define POOL_CAP 48

typedef struct {
    u32 b0, b1;
} F3;

static inline F3 f3_zero(void) { return (F3){0u, 0u}; }
static inline int f3_is_zero(F3 a) { return (a.b0 | a.b1) == 0u; }
static inline int f3_eq(F3 a, F3 b) { return a.b0 == b.b0 && a.b1 == b.b1; }
static inline F3 f3_neg(F3 a) { return (F3){a.b1, a.b0}; }
static inline F3 f3_scale(F3 a, int s) { return s == 1 ? a : (s == 2 ? f3_neg(a) : f3_zero()); }
static inline F3 f3_add(F3 a, F3 b) {
    u32 x = a.b0 ^ b.b0;
    u32 y = a.b1 ^ b.b1;
    return (F3){(x & ~y) | (a.b1 & b.b1), (y & ~x) | (a.b0 & b.b0)};
}
static inline F3 f3_sub(F3 a, F3 b) { return f3_add(a, f3_neg(b)); }
static inline int f3_nnz(F3 a) { return __builtin_popcount(a.b0 | a.b1); }
static inline int f3_get(F3 a, int i) {
    if ((a.b0 >> i) & 1u) return 1;
    if ((a.b1 >> i) & 1u) return 2;
    return 0;
}
static inline F3 f3_set(F3 a, int i, int v) {
    u32 m = 1u << i;
    a.b0 &= ~m;
    a.b1 &= ~m;
    if (v == 1) a.b0 |= m;
    else if (v == 2) a.b1 |= m;
    return a;
}
static inline int f3_canon(F3 *a) {
    u32 nz = a->b0 | a->b1;
    if (!nz) return 0;
    int p = __builtin_ctz(nz);
    if ((a->b1 >> p) & 1u) {
        *a = f3_neg(*a);
        return 2;
    }
    return 1;
}

typedef struct {
    int r;
    F3 u[MAXR], v[MAXR], w[MAXR];
} Scheme;

static int DA = 0, DB = 0, DC = 0;
static int IS_MATMUL = 0, MM_M = 0, MM_N = 0, MM_P = 0;
static uint8_t T_TARGET[MAXD][MAXD][MAXD];

static inline u64 splitmix64(u64 x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static inline u64 xorshift64(u64 *s) {
    u64 x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return (*s = x);
}
static inline u32 rng_u32(u64 *s, u32 b) { return (u32)(xorshift64(s) % b); }

static inline int scheme_nnz(const Scheme *st) {
    int tot = 0;
    for (int t = 0; t < st->r; t++) {
        tot += f3_nnz(st->u[t]) + f3_nnz(st->v[t]) + f3_nnz(st->w[t]);
    }
    return tot;
}

static inline void canon_term(Scheme *st, int t) {
    int su = f3_canon(&st->u[t]);
    int sv = f3_canon(&st->v[t]);
    if (su == 0 || sv == 0 || f3_is_zero(st->w[t])) {
        st->u[t] = f3_zero();
        st->v[t] = f3_zero();
        st->w[t] = f3_zero();
        return;
    }
    if ((su == 2) ^ (sv == 2)) st->w[t] = f3_neg(st->w[t]);
}

static u64 scheme_hash(const Scheme *st) {
    u64 h1 = 0, h2 = 0;
    for (int t = 0; t < st->r; t++) {
        u64 x = ((u64)st->u[t].b0 << 32) | st->u[t].b1;
        u64 y = ((u64)st->v[t].b0 << 32) | st->v[t].b1;
        u64 z = ((u64)st->w[t].b0 << 32) | st->w[t].b1;
        u64 m = splitmix64(x ^ splitmix64(y ^ splitmix64(z)));
        h1 += m;
        h2 ^= splitmix64(m + 0x517cc1b727220a95ULL);
    }
    return h1 ^ (h2 << 1);
}

static int verify_scheme(const Scheme *st) {
    uint8_t acc[MAXD][MAXD][MAXD];
    memset(acc, 0, sizeof(acc));
    for (int t = 0; t < st->r; t++) {
        for (int i = 0; i < DA; i++) {
            int ui = f3_get(st->u[t], i);
            if (!ui) continue;
            for (int j = 0; j < DB; j++) {
                int vj = f3_get(st->v[t], j);
                if (!vj) continue;
                int uij = (ui * vj) % 3;
                for (int k = 0; k < DC; k++) {
                    int wk = f3_get(st->w[t], k);
                    if (wk) acc[i][j][k] = (uint8_t)((acc[i][j][k] + uij * wk) % 3);
                }
            }
        }
    }
    for (int i = 0; i < DA; i++)
        for (int j = 0; j < DB; j++)
            for (int k = 0; k < DC; k++)
                if (acc[i][j][k] != T_TARGET[i][j][k]) return 0;
    return 1;
}

static int f3_collinear(F3 a, F3 b) {
    if (f3_eq(a, b)) return 1;
    if (f3_eq(a, f3_neg(b))) return 2;
    return 0;
}

// Drop zero terms and merge any pairs matching on 2 of 3 axes.
static void reduce_scheme(Scheme *st) {
    int changed = 1;
    while (changed) {
        changed = 0;
        // Drop zeros
        for (int t = 0; t < st->r; ) {
            canon_term(st, t);
            if (f3_is_zero(st->w[t])) {
                st->r--;
                st->u[t] = st->u[st->r];
                st->v[t] = st->v[st->r];
                st->w[t] = st->w[st->r];
                changed = 1;
            } else {
                t++;
            }
        }
        // Merge terms agreeing on (u,v), (u,w), or (v,w)
        for (int i = 0; i < st->r && !changed; i++) {
            for (int j = i + 1; j < st->r && !changed; j++) {
                int cu = f3_collinear(st->u[i], st->u[j]);
                int cv = f3_collinear(st->v[i], st->v[j]);
                int cw = f3_collinear(st->w[i], st->w[j]);
                if (cu && cv) {
                    int s = (cu * cv) % 3;
                    st->w[i] = f3_add(st->w[i], f3_scale(st->w[j], s));
                    st->w[j] = f3_zero();
                    changed = 1;
                } else if (cu && cw) {
                    int s = (cu * cw) % 3;
                    st->v[i] = f3_add(st->v[i], f3_scale(st->v[j], s));
                    st->w[j] = f3_zero();
                    changed = 1;
                } else if (cv && cw) {
                    int s = (cv * cw) % 3;
                    st->u[i] = f3_add(st->u[i], f3_scale(st->u[j], s));
                    st->w[j] = f3_zero();
                    changed = 1;
                }
            }
        }
    }
}

// Exact SL_m x SL_n x SL_p elementary sandwich action on MatMul <m, n, p> over F_3!
// For A (m x n), B (n x p), C (m x p) with C = A*B:
//   Tr(C^T A B) = sum_{i,j,k} U_{i,j} A_{i,j} * V_{j,k} B_{j,k} * W_{i,k} C_{i,k}
//   In dual coordinates (U in M_{m,n}, V in M_{n,p}, W in M_{m,p}):
//   A' = P A Q^{-1}, B' = Q B R^{-1}, C' = P C R^{-1} corresponds to:
//     U' = P^{-T} U Q^T,  V' = Q^{-T} V R^T,  W' = P^{-T} W R^T ?
//   Wait: check scalar product <U, A> = sum U_{ij} A_{ij} = Tr(U^T A).
//   If A = P^{-1} A' Q, B = Q^{-1} B' R, C = P^{-1} C' R:
//     sum_t <U_t, A> <V_t, B> W_t = C  =>  P C R^{-1} = sum_t <U_t, P^{-1} A' Q> <V_t, Q^{-1} B' R> (P W_t R^{-1})
//     <U_t, P^{-1} A' Q> = Tr(U_t^T P^{-1} A' Q) = Tr((P^{-T} U_t Q^T)^T A') = <P^{-T} U_t Q^T, A'>!
//     <V_t, Q^{-1} B' R> = Tr((Q^{-T} V_t R^T)^T B') = <Q^{-T} V_t R^T, B'>!
//     W'_t = P W_t R^{-1}!
//   Let's check for elementary matrices E_{ab}(s) (s in {1, 2}):
//     1) P = I + s E_{ab} (a != b in 0..m-1):
//        - P^{-T} = I - s E_{ba}: on U (m x n), row b of U -= s * row a of U!
//        - P on W (m x p): row a of W += s * row b of W!
//        Check invariance: sum_i U'_{ij} W'_{ik} = (U_{aj} W_{ak} + s U_{aj} W_{bk}) + (U_{bj} - s U_{aj}) W_{bk} = U_{aj} W_{ak} + U_{bj} W_{bk}! EXACT!
//     2) Q = I + s E_{ab} (a != b in 0..n-1):
//        - U Q^T: col a of U += s * col b of U!
//        - Q^{-T} V: row b of V -= s * row a of V!
//        Check: U'_{ia} V'_{ak} + U'_{ib} V'_{bk} = (U_{ia} + s U_{ib}) V_{ak} + U_{ib} (V_{bk} - s V_{ak}) = EXACT!
//     3) R = I + s E_{ab} (a != b in 0..p-1):
//        - V R^T: col a of V += s * col b of V!
//        - W R^{-1}: col b of W -= s * col a of W!
//        Check: V'_{ja} W'_{ia} + V'_{jb} W'_{ib} = (V_{ja} + s V_{jb}) W_{ia} + V_{jb} (W_{ib} - s W_{ia}) = EXACT!
static int apply_matmul_sandwich(Scheme *st, int kind, int a, int b, int s, int dry_run) {
    // kind 0: P (a,b in 0..m-1), kind 1: Q (a,b in 0..n-1), kind 2: R (a,b in 0..p-1)
    int delta = 0;
    for (int t = 0; t < st->r; t++) {
        if (kind == 0) {
            F3 nu = st->u[t], nw = st->w[t];
            for (int j = 0; j < MM_N; j++) {
                int ua = f3_get(nu, a * MM_N + j);
                if (ua) {
                    int ub = f3_get(nu, b * MM_N + j);
                    nu = f3_set(nu, b * MM_N + j, (ub - s * ua + 9) % 3);
                }
            }
            for (int k = 0; k < MM_P; k++) {
                int wb = f3_get(nw, b * MM_P + k);
                if (wb) {
                    int wa = f3_get(nw, a * MM_P + k);
                    nw = f3_set(nw, a * MM_P + k, (wa + s * wb) % 3);
                }
            }
            delta += (f3_nnz(nu) - f3_nnz(st->u[t])) + (f3_nnz(nw) - f3_nnz(st->w[t]));
            if (!dry_run) { st->u[t] = nu; st->w[t] = nw; }
        } else if (kind == 1) {
            F3 nu = st->u[t], nv = st->v[t];
            for (int i = 0; i < MM_M; i++) {
                int ub = f3_get(nu, i * MM_N + b);
                if (ub) {
                    int ua = f3_get(nu, i * MM_N + a);
                    nu = f3_set(nu, i * MM_N + a, (ua + s * ub) % 3);
                }
            }
            for (int k = 0; k < MM_P; k++) {
                int va = f3_get(nv, a * MM_P + k);
                if (va) {
                    int vb = f3_get(nv, b * MM_P + k);
                    nv = f3_set(nv, b * MM_P + k, (vb - s * va + 9) % 3);
                }
            }
            delta += (f3_nnz(nu) - f3_nnz(st->u[t])) + (f3_nnz(nv) - f3_nnz(st->v[t]));
            if (!dry_run) { st->u[t] = nu; st->v[t] = nv; }
        } else {
            F3 nv = st->v[t], nw = st->w[t];
            for (int j = 0; j < MM_N; j++) {
                int vb = f3_get(nv, j * MM_P + b);
                if (vb) {
                    int va = f3_get(nv, j * MM_P + a);
                    nv = f3_set(nv, j * MM_P + a, (va + s * vb) % 3);
                }
            }
            for (int i = 0; i < MM_M; i++) {
                int wa = f3_get(nw, i * MM_P + a);
                if (wa) {
                    int wb = f3_get(nw, i * MM_P + b);
                    nw = f3_set(nw, i * MM_P + b, (wb - s * wa + 9) % 3);
                }
            }
            delta += (f3_nnz(nv) - f3_nnz(st->v[t])) + (f3_nnz(nw) - f3_nnz(st->w[t]));
            if (!dry_run) { st->v[t] = nv; st->w[t] = nw; }
        }
    }
    if (!dry_run) {
        for (int t = 0; t < st->r; t++) canon_term(st, t);
    }
    return delta;
}

static void greedy_sandwich(Scheme *st) {
    if (!IS_MATMUL) return;
    int dims[3] = {MM_M, MM_N, MM_P};
    for (int iter = 0; iter < 40; iter++) {
        int best_d = 0, bk = -1, ba = 0, bb = 0, bs = 1;
        for (int k = 0; k < 3; k++) {
            int D = dims[k];
            for (int a = 0; a < D; a++) {
                for (int b = 0; b < D; b++) {
                    if (a == b) continue;
                    for (int s = 1; s <= 2; s++) {
                        int d = apply_matmul_sandwich(st, k, a, b, s, 1);
                        if (d < best_d) {
                            best_d = d; bk = k; ba = a; bb = b; bs = s;
                        }
                    }
                }
            }
        }
        if (bk < 0) break;
        apply_matmul_sandwich(st, bk, ba, bb, bs, 0);
    }
}

// Single atomic 2->3 Plus-Transition over F_3:
// a1*b1*c1 + a2*b2*c2 = a1*b1*(c1 - al*c2) + a1*(al*b1 - be*b2)*c2 + (be*a1 + a2)*b2*c2
static int do_plus_transition(Scheme *st, u64 *rng) {
    if (st->r >= MAXR - 1 || st->r < 2) return 0;
    int i = (int)rng_u32(rng, (u32)st->r);
    int j = (int)rng_u32(rng, (u32)(st->r - 1));
    if (j >= i) j++;
    int perm = (int)rng_u32(rng, 6);
    int al = 1 + (int)rng_u32(rng, 2);
    int be = 1 + (int)rng_u32(rng, 2);
    static const int P[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    F3 *axes[3] = {st->u, st->v, st->w};
    F3 *A = axes[P[perm][0]], *B = axes[P[perm][1]], *C = axes[P[perm][2]];
    F3 a1 = A[i], a2 = A[j];
    F3 b1 = B[i], b2 = B[j];
    F3 c1 = C[i], c2 = C[j];
    int k = st->r++;
    A[i] = a1; B[i] = b1; C[i] = f3_sub(c1, f3_scale(c2, al));
    A[j] = a1; B[j] = f3_sub(f3_scale(b1, al), f3_scale(b2, be)); C[j] = c2;
    A[k] = f3_add(f3_scale(a1, be), a2); B[k] = b2; C[k] = c2;
    canon_term(st, i);
    canon_term(st, j);
    canon_term(st, k);
    reduce_scheme(st);
    return 1;
}

typedef struct {
    int mode, i, j, c;
} FlipCand;

static int collect_flips(const Scheme *st, FlipCand *buf, int cap) {
    int n = 0;
    const F3 *axes[3] = {st->u, st->v, st->w};
    for (int mode = 0; mode < 3; mode++) {
        const F3 *M = axes[mode];
        for (int i = 0; i < st->r; i++) {
            for (int j = i + 1; j < st->r; j++) {
                int c = f3_collinear(M[i], M[j]);
                if (c && n < cap) {
                    buf[n++] = (FlipCand){mode, i, j, c};
                }
            }
        }
    }
    return n;
}

// Execute one 2->2 flip: M[i] == c*M[j] => A[i] += al*A[j], B[j] -= c*al*B[i]
static int try_best_flip(Scheme *st, u64 *rng, int allow_worsen) {
    FlipCand cands[1024];
    int nc = collect_flips(st, cands, 1024);
    if (nc == 0) return 0;
    F3 *axes[3] = {st->u, st->v, st->w};
    int best_delta = 1000000;
    int bmA = 0, bmB = 0, bi = 0, bj = 0;
    F3 bAi = f3_zero(), bBj = f3_zero();
    int sample = nc < 64 ? nc : 64;
    for (int s = 0; s < sample; s++) {
        int idx = (nc <= 64) ? s : (int)rng_u32(rng, (u32)nc);
        FlipCand fc = cands[idx];
        int o0 = (fc.mode + 1) % 3, o1 = (fc.mode + 2) % 3;
        int pairs[2][2] = {{o0, o1}, {o1, o0}};
        for (int p = 0; p < 2; p++) {
            int mA = pairs[p][0], mB = pairs[p][1];
            F3 *A = axes[mA], *B = axes[mB];
            for (int al = 1; al <= 2; al++) {
                F3 Ai_new = f3_add(A[fc.i], f3_scale(A[fc.j], al));
                int ca = (fc.c * al) % 3;
                F3 Bj_new = f3_sub(B[fc.j], f3_scale(B[fc.i], ca));
                int d = (f3_nnz(Ai_new) - f3_nnz(A[fc.i])) + (f3_nnz(Bj_new) - f3_nnz(B[fc.j]));
                if (d < best_delta || (d == best_delta && (rng_u32(rng, 3) == 0))) {
                    best_delta = d; bmA = mA; bmB = mB; bi = fc.i; bj = fc.j;
                    bAi = Ai_new; bBj = Bj_new;
                }
            }
        }
    }
    if (best_delta <= allow_worsen) {
        axes[bmA][bi] = bAi;
        axes[bmB][bj] = bBj;
        canon_term(st, bi);
        canon_term(st, bj);
        reduce_scheme(st);
        return 1;
    }
    return 0;
}

static void random_flip(Scheme *st, u64 *rng) {
    FlipCand cands[1024];
    int nc = collect_flips(st, cands, 1024);
    if (nc == 0) return;
    FlipCand fc = cands[rng_u32(rng, (u32)nc)];
    F3 *axes[3] = {st->u, st->v, st->w};
    int o0 = (fc.mode + 1) % 3, o1 = (fc.mode + 2) % 3;
    int mA = (rng_u32(rng, 2) == 0) ? o0 : o1;
    int mB = (mA == o0) ? o1 : o0;
    int al = 1 + (int)rng_u32(rng, 2);
    int ca = (fc.c * al) % 3;
    axes[mA][fc.i] = f3_add(axes[mA][fc.i], f3_scale(axes[mA][fc.j], al));
    axes[mB][fc.j] = f3_sub(axes[mB][fc.j], f3_scale(axes[mB][fc.i], ca));
    canon_term(st, fc.i);
    canon_term(st, fc.j);
    reduce_scheme(st);
}

typedef struct {
    Scheme st;
    int nnz;
    u64 hash;
} PoolEntry;

static pthread_mutex_t POOL_MTX = PTHREAD_MUTEX_INITIALIZER;
static PoolEntry POOL[POOL_CAP];
static int POOL_LEN = 0;
static int INIT_RANK = 0;
static Scheme INIT_SCHEME;
static double TIME_BUDGET = 4.0;
static int NUM_THREADS = 16;

static void pool_submit(const Scheme *st) {
    if (st->r > INIT_RANK) return;
    int nnz = scheme_nnz(st);
    u64 h = scheme_hash(st);
    pthread_mutex_lock(&POOL_MTX);
    for (int i = 0; i < POOL_LEN; i++) {
        if (POOL[i].hash == h && POOL[i].st.r == st->r && POOL[i].nnz == nnz) {
            pthread_mutex_unlock(&POOL_MTX);
            return;
        }
    }
    // Check if strictly better than worst in pool (prioritize smaller rank, then smaller nnz)
    if (POOL_LEN < POOL_CAP) {
        POOL[POOL_LEN++] = (PoolEntry){*st, nnz, h};
    } else {
        int worst = 0;
        for (int i = 1; i < POOL_LEN; i++) {
            if (POOL[i].st.r > POOL[worst].st.r ||
                (POOL[i].st.r == POOL[worst].st.r && POOL[i].nnz > POOL[worst].nnz)) {
                worst = i;
            }
        }
        if (st->r < POOL[worst].st.r ||
            (st->r == POOL[worst].st.r && nnz < POOL[worst].nnz)) {
            POOL[worst] = (PoolEntry){*st, nnz, h};
        }
    }
    pthread_mutex_unlock(&POOL_MTX);
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static void *worker_fn(void *arg) {
    int tid = *(int *)arg;
    u64 rng = splitmix64((u64)(tid + 1) * 0x9e3779b97f4a7c15ULL ^ (u64)time(NULL));
    double t_end = now_sec() + TIME_BUDGET;

    Scheme cur = INIT_SCHEME;
    greedy_sandwich(&cur);
    pool_submit(&cur);

    while (now_sec() < t_end) {
        // Greedy 2->2 descent to local nnz minimum
        for (int g = 0; g < 120; g++) {
            if (!try_best_flip(&cur, &rng, 0)) break;
        }
        if (IS_MATMUL) greedy_sandwich(&cur);
        if (cur.r <= INIT_RANK) pool_submit(&cur);

        // Escape: either random SL sandwich + 2->2 walk, OR atomic 2->3 Plus -> walk -> reduce!
        if (IS_MATMUL && (rng_u32(&rng, 4) == 0)) {
            int dims[3] = {MM_M, MM_N, MM_P};
            int k = (int)rng_u32(&rng, 3);
            if (dims[k] >= 2) {
                int a = (int)rng_u32(&rng, (u32)dims[k]);
                int b = (int)rng_u32(&rng, (u32)(dims[k] - 1));
                if (b >= a) b++;
                int s = 1 + (int)rng_u32(&rng, 2);
                apply_matmul_sandwich(&cur, k, a, b, s, 0);
            }
            for (int w = 0; w < 12; w++) random_flip(&cur, &rng);
        } else if (cur.r <= INIT_RANK) {
            // Try atomic 2->3 plus-transition, walk to find a reduction back to <= INIT_RANK!
            Scheme probe = cur;
            do_plus_transition(&probe, &rng);
            int reduced = (probe.r <= INIT_RANK);
            for (int w = 0; w < 220 && !reduced; w++) {
                if (w % 15 == 0) {
                    if (!try_best_flip(&probe, &rng, 2)) random_flip(&probe, &rng);
                } else {
                    random_flip(&probe, &rng);
                }
                if (probe.r <= INIT_RANK) {
                    reduced = 1;
                    break;
                }
            }
            if (reduced) {
                for (int g = 0; g < 80; g++) {
                    if (!try_best_flip(&probe, &rng, 0)) break;
                }
                if (IS_MATMUL) greedy_sandwich(&probe);
                if (probe.r <= INIT_RANK) {
                    pool_submit(&probe);
                    // Accept probe into cur with high prob if sparse enough
                    if (probe.r < cur.r || scheme_nnz(&probe) <= scheme_nnz(&cur) + 12 || rng_u32(&rng, 4) == 0) {
                        cur = probe;
                    }
                }
            } else {
                // Occasionally reseed from elite pool to keep exploring diverse branches
                if (rng_u32(&rng, 3) == 0) {
                    pthread_mutex_lock(&POOL_MTX);
                    if (POOL_LEN > 0) cur = POOL[rng_u32(&rng, (u32)POOL_LEN)].st;
                    pthread_mutex_unlock(&POOL_MTX);
                } else {
                    for (int w = 0; w < 15; w++) random_flip(&cur, &rng);
                }
            }
        }
    }
    return NULL;
}

// Simple JSON loader for {"u": [[...]], "v": [[...]], "w": [[...]]}
static const char *skip_ws(const char *p) {
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static const char *parse_matrix(const char *p, F3 *dst, int *out_rows, int *out_cols) {
    p = skip_ws(p);
    if (*p != '[') return NULL;
    p++;
    int r = 0, cols = 0;
    while (1) {
        p = skip_ws(p);
        if (*p == ']') { p++; break; }
        if (*p == ',') { p++; continue; }
        if (*p != '[') return NULL;
        p++;
        F3 vec = f3_zero();
        int c = 0;
        while (1) {
            p = skip_ws(p);
            if (*p == ']') { p++; break; }
            if (*p == ',') { p++; continue; }
            char *endp = NULL;
            long val = strtol(p, &endp, 10);
            if (endp == p) return NULL;
            int v3 = (int)(((val % 3) + 3) % 3);
            vec = f3_set(vec, c, v3);
            c++;
            p = endp;
        }
        if (r < MAXR) dst[r] = vec;
        if (c > cols) cols = c;
        r++;
    }
    *out_rows = r;
    *out_cols = cols;
    return p;
}

static int load_scheme_json(const char *path, Scheme *st) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0;
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(fp); return 0; }
    size_t nr = fread(buf, 1, (size_t)sz, fp);
    buf[nr] = '\0';
    fclose(fp);

    int ru = 0, rv = 0, rw = 0;
    const char *pu = strstr(buf, "\"u\"");
    const char *pv = strstr(buf, "\"v\"");
    const char *pw = strstr(buf, "\"w\"");
    if (!pu || !pv || !pw) { free(buf); return 0; }
    pu = strchr(pu, ':'); pv = strchr(pv, ':'); pw = strchr(pw, ':');
    if (!pu || !pv || !pw) { free(buf); return 0; }
    if (!parse_matrix(pu + 1, st->u, &ru, &DA)) { free(buf); return 0; }
    if (!parse_matrix(pv + 1, st->v, &rv, &DB)) { free(buf); return 0; }
    if (!parse_matrix(pw + 1, st->w, &rw, &DC)) { free(buf); return 0; }
    if (ru != rv || ru != rw || ru > MAXR || DA > MAXD || DB > MAXD || DC > MAXD) {
        free(buf);
        return 0;
    }
    st->r = ru;

    // Detect matmul metadata if present
    const char *pm = strstr(buf, "\"matmul\"");
    if (pm) {
        const char *km = strstr(pm, "\"m\"");
        const char *kn = strstr(pm, "\"n\"");
        const char *kp = strstr(pm, "\"p\"");
        if (km && kn && kp) {
            MM_M = (int)strtol(strchr(km, ':') + 1, NULL, 10);
            MM_N = (int)strtol(strchr(kn, ':') + 1, NULL, 10);
            MM_P = (int)strtol(strchr(kp, ':') + 1, NULL, 10);
            if (MM_M * MM_N == DA && MM_N * MM_P == DB && MM_M * MM_P == DC) {
                IS_MATMUL = 1;
            }
        }
    }
    free(buf);

    // Reconstruct exact target tensor T_TARGET from verified input scheme!
    memset(T_TARGET, 0, sizeof(T_TARGET));
    for (int t = 0; t < st->r; t++) {
        canon_term(st, t);
        for (int i = 0; i < DA; i++) {
            int ui = f3_get(st->u[t], i);
            if (!ui) continue;
            for (int j = 0; j < DB; j++) {
                int vj = f3_get(st->v[t], j);
                if (!vj) continue;
                int uij = (ui * vj) % 3;
                for (int k = 0; k < DC; k++) {
                    int wk = f3_get(st->w[t], k);
                    if (wk) T_TARGET[i][j][k] = (uint8_t)((T_TARGET[i][j][k] + uij * wk) % 3);
                }
            }
        }
    }
    return 1;
}

static int cmp_pool(const void *a, const void *b) {
    const PoolEntry *pa = (const PoolEntry *)a;
    const PoolEntry *pb = (const PoolEntry *)b;
    if (pa->st.r != pb->st.r) return pa->st.r - pb->st.r;
    return pa->nnz - pb->nnz;
}

static void write_mat(FILE *fp, const F3 *M, int r, int d) {
    fputc('[', fp);
    for (int t = 0; t < r; t++) {
        if (t) fputc(',', fp);
        fputc('[', fp);
        for (int i = 0; i < d; i++) {
            if (i) fputc(',', fp);
            int v = f3_get(M[t], i);
            fprintf(fp, "%d", v == 2 ? -1 : v);
        }
        fputc(']', fp);
    }
    fputc(']', fp);
}

int main(int argc, char **argv) {
    const char *in_path = NULL;
    const char *out_path = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--in") == 0 && i + 1 < argc) in_path = argv[++i];
        else if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) out_path = argv[++i];
        else if (strcmp(argv[i], "--sec") == 0 && i + 1 < argc) TIME_BUDGET = atof(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) NUM_THREADS = atoi(argv[++i]);
    }
    if (!in_path || !out_path) {
        fprintf(stderr, "Usage: %s --in <scheme.json> --out <pool.json> [--sec 3.0] [--threads 16]\n", argv[0]);
        return 2;
    }
    if (!load_scheme_json(in_path, &INIT_SCHEME)) {
        fprintf(stderr, "Failed to load %s\n", in_path);
        return 1;
    }
    INIT_RANK = INIT_SCHEME.r;
    int init_nnz = scheme_nnz(&INIT_SCHEME);
    pool_submit(&INIT_SCHEME);

    pthread_t th[64];
    int tids[64];
    if (NUM_THREADS > 64) NUM_THREADS = 64;
    for (int i = 0; i < NUM_THREADS; i++) {
        tids[i] = i;
        pthread_create(&th[i], NULL, worker_fn, &tids[i]);
    }
    for (int i = 0; i < NUM_THREADS; i++) pthread_join(th[i], NULL);

    qsort(POOL, (size_t)POOL_LEN, sizeof(PoolEntry), cmp_pool);
    // Self-verify every saved scheme before writing!
    for (int i = 0; i < POOL_LEN; i++) {
        if (!verify_scheme(&POOL[i].st)) {
            fprintf(stderr, "BUG: pool entry %d failed self-verification!\n", i);
            return 3;
        }
    }

    FILE *fp = fopen(out_path, "wb");
    if (!fp) return 1;
    fprintf(fp, "{\"init_rank\":%d,\"init_nnz\":%d,\"is_matmul\":%d,\"pool\":[\n",
            INIT_RANK, init_nnz, IS_MATMUL);
    for (int i = 0; i < POOL_LEN; i++) {
        if (i) fprintf(fp, ",\n");
        fprintf(fp, "  {\"rank\":%d,\"nnz\":%d,\"u\":", POOL[i].st.r, POOL[i].nnz);
        write_mat(fp, POOL[i].st.u, POOL[i].st.r, DA);
        fprintf(fp, ",\"v\":");
        write_mat(fp, POOL[i].st.v, POOL[i].st.r, DB);
        fprintf(fp, ",\"w\":");
        write_mat(fp, POOL[i].st.w, POOL[i].st.r, DC);
        fprintf(fp, "}");
    }
    fprintf(fp, "\n]}\n");
    fclose(fp);
    printf("DONE %s: init=(r=%d,nnz=%d) -> best=(r=%d,nnz=%d), pool=%d (matmul=%d)\n",
           in_path, INIT_RANK, init_nnz, POOL[0].st.r, POOL[0].nnz, POOL_LEN, IS_MATMUL);
    return 0;
}
