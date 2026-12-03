// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Scientist42
//
// Multi-Threaded F_3 Ternary Flip-Graph Searcher with:
//   1. Exact F_3 Flips with scalars lambda in {1, 2}
//   2. Atomic 2->3 Plus-Transitions over F_3:
//      a1*b1*c1 + a2*b2*c2 = a1*b1*(c1 - alpha*c2) + a1*(alpha*b1 - beta*b2)*c2 + (beta*a1 + a2)*b2*c2
//      with alpha, beta in {1, 2} and all 6 axis permutations
//   3. Projective normalization of u and v (first nonzero trit = 1, signs folded into w)
//   4. Full F_3 Gaussian Reduction (k -> k-1 along any shared projective u, v, or w)
//   5. 3-Word SplitMix64 State Hash, 512 KiB Bloom Counter, Dynamic MoveBuf & Elite Pool
//   6. Native --problem, Auto-Detected JSON/Text --init, Atomic JSON --out, and
//      Exact Tensor Self-Verification before accepting or saving any scheme.

#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef uint32_t u32;
typedef uint64_t u64;

#define MAXR 96
#define MAXD 24
#define BLOOM_BITS 22
#define BLOOM_WORDS (1u << (BLOOM_BITS - 6))
#define BLOOM_MASK ((1u << BLOOM_BITS) - 1u)

// Bit-sliced F_3 vector up to 32 trits: 0=(0,0), 1=(1,0), 2=(0,1).
typedef struct {
    u32 b0, b1;
} F3;

static inline F3 f3_zero(void) { return (F3){0u, 0u}; }
static inline int f3_is_zero(F3 a) { return (a.b0 | a.b1) == 0u; }
static inline int f3_eq(F3 a, F3 b) { return a.b0 == b.b0 && a.b1 == b.b1; }
static inline F3 f3_neg(F3 a) { return (F3){a.b1, a.b0}; }
static inline F3 f3_scale(F3 a, int s) {
    if (s == 1) return a;
    if (s == 2) return f3_neg(a);
    return f3_zero();
}
static inline F3 f3_add(F3 a, F3 b) {
    u32 x = a.b0 ^ b.b0;
    u32 y = a.b1 ^ b.b1;
    return (F3){(x & ~y) | (a.b1 & b.b1), (y & ~x) | (a.b0 & b.b0)};
}
static inline F3 f3_sub(F3 a, F3 b) { return f3_add(a, f3_neg(b)); }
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
// Normalize so lowest nonzero trit is 1; returns 1 or 2 (sign multiplier applied), or 0 if zero.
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

static int DA = 0, DB = 0, DC = 0;
static uint8_t T_TARGET[MAXD][MAXD][MAXD]; // in {0,1,2}

static int META_HAS_PROBLEM = 0;
static char META_PROBLEM[64] = "tensor";
static char META_FAMILY[16] = "tensor";
static int META_N = 0;
static int META_HAS_L = 0;
static int META_L = 0;

typedef struct {
    int r;
    F3 u[MAXR], v[MAXR], w[MAXR];
} Scheme;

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
static inline u32 rng_u32(u64 *s, u32 bound) { return (u32)(xorshift64(s) % bound); }

static inline void canon_term(Scheme *st, int t) {
    int su = f3_canon(&st->u[t]);
    int sv = f3_canon(&st->v[t]);
    if (su == 0 || sv == 0) {
        st->w[t] = f3_zero();
        return;
    }
    if ((su == 2) ^ (sv == 2)) st->w[t] = f3_neg(st->w[t]);
}

static inline u64 scheme_hash(const Scheme *st) {
    u64 h = 0;
    for (int i = 0; i < st->r; i++) {
        u64 k1 = ((u64)st->u[i].b0 << 32) | st->u[i].b1;
        u64 k2 = ((u64)st->v[i].b0 << 32) | st->v[i].b1;
        u64 k3 = ((u64)st->w[i].b0 << 32) | st->w[i].b1;
        h += splitmix64(k1 ^ splitmix64(k2 ^ splitmix64(k3)));
    }
    return h ^ ((u64)st->r * 0x517cc1b727220a95ULL);
}

static int verify_scheme(const Scheme *st) {
    if (st->r < 0 || st->r > MAXR) return 0;
    for (int t = 0; t < st->r; t++) {
        if (f3_is_zero(st->u[t]) || f3_is_zero(st->v[t]) || f3_is_zero(st->w[t])) return 0;
    }
    for (int i = 0; i < DA; i++) {
        for (int j = 0; j < DB; j++) {
            for (int k = 0; k < DC; k++) {
                int s = 0;
                for (int t = 0; t < st->r; t++) {
                    int ui = f3_get(st->u[t], i);
                    if (!ui) continue;
                    int vj = f3_get(st->v[t], j);
                    if (!vj) continue;
                    int wk = f3_get(st->w[t], k);
                    if (!wk) continue;
                    s += ui * vj * wk;
                }
                if ((s % 3) != T_TARGET[i][j][k]) return 0;
            }
        }
    }
    return 1;
}

// Find F_3 linear dependence among vecs[0..k-1].
// If found: vecs[dep] = sum_{m != dep} coeff[m] * vecs[m] (mod 3).
static int find_f3_dep(const F3 *vecs, int k, int *dep_idx, int coeff[MAXR]) {
    F3 bas[32];
    int bpos[32];
    int bcomb[32][MAXR];
    int nb = 0;
    if (k > MAXR) k = MAXR;
    for (int i = 0; i < k; i++) {
        F3 x = vecs[i];
        int c[MAXR] = {0};
        c[i] = 1;
        for (int b = 0; b < nb; b++) {
            int val = f3_get(x, bpos[b]);
            if (val == 1) {
                x = f3_sub(x, bas[b]);
                for (int m = 0; m < k; m++) c[m] = (c[m] + 2 * bcomb[b][m]) % 3;
            } else if (val == 2) {
                x = f3_add(x, bas[b]);
                for (int m = 0; m < k; m++) c[m] = (c[m] + bcomb[b][m]) % 3;
            }
        }
        u32 nz = x.b0 | x.b1;
        if (!nz) {
            *dep_idx = i;
            for (int m = 0; m < k; m++) coeff[m] = (m == i) ? 0 : ((3 - c[m]) % 3);
            return 1;
        }
        if (nb >= 32) continue;
        int p = __builtin_ctz(nz);
        if ((x.b1 >> p) & 1u) {
            x = f3_neg(x);
            for (int m = 0; m < k; m++) c[m] = (3 - c[m]) % 3;
        }
        bas[nb] = x;
        bpos[nb] = p;
        for (int m = 0; m < k; m++) bcomb[nb][m] = c[m];
        nb++;
    }
    return 0;
}

static void reduce_scheme(Scheme *st) {
    for (int t = 0; t < st->r; t++) canon_term(st, t);
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < st->r; ) {
            if (f3_is_zero(st->u[i]) || f3_is_zero(st->v[i]) || f3_is_zero(st->w[i])) {
                st->r--;
                st->u[i] = st->u[st->r];
                st->v[i] = st->v[st->r];
                st->w[i] = st->w[st->r];
                changed = 1;
            } else {
                i++;
            }
        }
        for (int ax = 0; ax < 3; ax++) {
            F3 *A = (ax == 0) ? st->u : ((ax == 1) ? st->v : st->w);
            F3 *B = (ax == 0) ? st->v : ((ax == 1) ? st->u : st->u);
            F3 *C = (ax == 0) ? st->w : ((ax == 1) ? st->w : st->v);
            F3 Acan[MAXR];
            int Asgn[MAXR];
            for (int i = 0; i < st->r; i++) {
                Acan[i] = A[i];
                Asgn[i] = f3_canon(&Acan[i]);
            }
            uint8_t seen[MAXR] = {0};
            for (int i = 0; i < st->r; i++) {
                if (seen[i]) continue;
                int idxs[MAXR], k = 0;
                F3 bv[MAXR], cv[MAXR];
                for (int j = i; j < st->r; j++) {
                    if (f3_eq(Acan[j], Acan[i])) {
                        seen[j] = 1;
                        idxs[k] = j;
                        bv[k] = f3_scale(B[j], Asgn[j]);
                        cv[k] = C[j];
                        k++;
                    }
                }
                if (k < 2) continue;
                int dep, coeff[MAXR];
                if (find_f3_dep(bv, k, &dep, coeff)) {
                    F3 cdep = C[idxs[dep]];
                    for (int m = 0; m < k; m++) {
                        if (coeff[m] == 1) C[idxs[m]] = f3_add(C[idxs[m]], cdep);
                        else if (coeff[m] == 2) C[idxs[m]] = f3_sub(C[idxs[m]], cdep);
                    }
                    C[idxs[dep]] = f3_zero();
                    for (int m = 0; m < k; m++) canon_term(st, idxs[m]);
                    changed = 1;
                    goto restart;
                }
                for (int m = 0; m < k; m++) cv[m] = f3_scale(C[idxs[m]], Asgn[idxs[m]]);
                if (find_f3_dep(cv, k, &dep, coeff)) {
                    F3 bdep = B[idxs[dep]];
                    for (int m = 0; m < k; m++) {
                        if (coeff[m] == 1) B[idxs[m]] = f3_add(B[idxs[m]], bdep);
                        else if (coeff[m] == 2) B[idxs[m]] = f3_sub(B[idxs[m]], bdep);
                    }
                    B[idxs[dep]] = f3_zero();
                    for (int m = 0; m < k; m++) canon_term(st, idxs[m]);
                    changed = 1;
                    goto restart;
                }
            }
        }
        restart:;
    }
}

// Atomic 2 -> 3 Plus-Transition over F_3
static int atomic_plus(Scheme *st, u64 *rng) {
    if (st->r < 2 || st->r >= MAXR) return 0;
    int i = -1, j = -1;
    for (int tries = 0; tries < 12; tries++) {
        int a = (int)rng_u32(rng, (u32)st->r);
        int b = (int)rng_u32(rng, (u32)(st->r - 1));
        if (b >= a) b++;
        F3 wa = st->w[a], wb = st->w[b];
        f3_canon(&wa);
        f3_canon(&wb);
        if (!f3_eq(st->u[a], st->u[b]) && !f3_eq(st->v[a], st->v[b]) && !f3_eq(wa, wb)) {
            i = a;
            j = b;
            break;
        }
    }
    if (i < 0) return 0;
    int perm = (int)rng_u32(rng, 6);
    F3 *A, *B, *C;
    switch (perm) {
        case 0: A = st->u; B = st->v; C = st->w; break;
        case 1: A = st->u; B = st->w; C = st->v; break;
        case 2: A = st->v; B = st->u; C = st->w; break;
        case 3: A = st->v; B = st->w; C = st->u; break;
        case 4: A = st->w; B = st->u; C = st->v; break;
        default: A = st->w; B = st->v; C = st->u; break;
    }
    int alpha = 1 + (int)rng_u32(rng, 2);
    int beta  = 1 + (int)rng_u32(rng, 2);
    F3 a1 = A[i], b1 = B[i], c1 = C[i];
    F3 a2 = A[j], b2 = B[j], c2 = C[j];
    int k = st->r++;
    A[i] = a1;                             B[i] = b1;                                            C[i] = f3_sub(c1, f3_scale(c2, alpha));
    A[j] = a1;                             B[j] = f3_sub(f3_scale(b1, alpha), f3_scale(b2, beta)); C[j] = c2;
    A[k] = f3_add(f3_scale(a1, beta), a2); B[k] = b2;                                            C[k] = c2;
    reduce_scheme(st);
    return 1;
}

typedef struct {
    uint8_t ax;
    uint16_t i, j;
} Move;

typedef struct {
    Move *data;
    int cap;
} MoveBuf;

static void movebuf_init(MoveBuf *mb, int cap) {
    mb->cap = (cap > 0) ? cap : 4096;
    mb->data = (Move *)malloc((size_t)mb->cap * sizeof(Move));
    if (!mb->data) { perror("malloc MoveBuf"); exit(1); }
}

static void movebuf_free(MoveBuf *mb) {
    free(mb->data);
    mb->data = NULL;
    mb->cap = 0;
}

static inline void movebuf_push(MoveBuf *mb, int *nm, Move m) {
    if (*nm >= mb->cap) {
        int ncap = mb->cap * 2;
        Move *nd = (Move *)realloc(mb->data, (size_t)ncap * sizeof(Move));
        if (!nd) { perror("realloc MoveBuf"); exit(1); }
        mb->data = nd;
        mb->cap = ncap;
    }
    mb->data[(*nm)++] = m;
}

static int collect_moves(const Scheme *st, MoveBuf *mb) {
    int nm = 0;
    F3 wcan[MAXR];
    for (int i = 0; i < st->r; i++) {
        wcan[i] = st->w[i];
        f3_canon(&wcan[i]);
    }
    for (int i = 0; i < st->r; i++) {
        for (int j = i + 1; j < st->r; j++) {
            if (f3_eq(st->u[i], st->u[j])) movebuf_push(mb, &nm, (Move){0, (uint16_t)i, (uint16_t)j});
            if (f3_eq(st->v[i], st->v[j])) movebuf_push(mb, &nm, (Move){1, (uint16_t)i, (uint16_t)j});
            if (f3_eq(wcan[i], wcan[j]))   movebuf_push(mb, &nm, (Move){2, (uint16_t)i, (uint16_t)j});
        }
    }
    return nm;
}

static void apply_flip(Scheme *st, Move m, u64 *rng) {
    int i = m.i, j = m.j;
    if (rng_u32(rng, 2)) { int t = i; i = j; j = t; }
    int dir = (int)rng_u32(rng, 2);
    int lam = 1 + (int)rng_u32(rng, 2);
    if (m.ax == 0) {
        if (dir == 0) {
            st->v[i] = f3_add(st->v[i], f3_scale(st->v[j], lam));
            st->w[j] = f3_sub(st->w[j], f3_scale(st->w[i], lam));
        } else {
            st->w[i] = f3_add(st->w[i], f3_scale(st->w[j], lam));
            st->v[j] = f3_sub(st->v[j], f3_scale(st->v[i], lam));
        }
    } else if (m.ax == 1) {
        if (dir == 0) {
            st->u[i] = f3_add(st->u[i], f3_scale(st->u[j], lam));
            st->w[j] = f3_sub(st->w[j], f3_scale(st->w[i], lam));
        } else {
            st->w[i] = f3_add(st->w[i], f3_scale(st->w[j], lam));
            st->u[j] = f3_sub(st->u[j], f3_scale(st->u[i], lam));
        }
    } else {
        int s = f3_eq(st->w[i], st->w[j]) ? 1 : 2;
        F3 ui = f3_scale(st->u[i], s), uj = st->u[j];
        F3 vi = st->v[i], vj = st->v[j];
        if (dir == 0) {
            ui = f3_add(ui, f3_scale(uj, lam));
            vj = f3_sub(vj, f3_scale(vi, lam));
        } else {
            vi = f3_add(vi, f3_scale(vj, lam));
            uj = f3_sub(uj, f3_scale(ui, lam));
        }
        st->u[i] = ui; st->v[i] = vi; st->w[i] = st->w[j];
        st->u[j] = uj; st->v[j] = vj;
    }
    reduce_scheme(st);
}

static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static Scheme g_best;
static int g_best_r = 999, g_init_r = 999;
static Scheme g_pool[64];
static u64 g_pool_h[64];
static int g_pool_n = 0;
static const char *g_out_path = NULL;
static double g_deadline = 0.0;
static int g_max_plus = 2, g_plateau = 200000, g_stop_r = 0;
static u64 g_base_seed = 987654321ULL;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int ends_with_json(const char *path) {
    if (!path) return 0;
    size_t len = strlen(path);
    return len >= 5 && strcmp(path + len - 5, ".json") == 0;
}

static void save_scheme(const char *path, const Scheme *st) {
    if (!path) return;
    size_t plen = strlen(path);
    char *tmp = (char *)malloc(plen + 32);
    if (!tmp) return;
    snprintf(tmp, plen + 32, "%s.tmp.%ld", path, (long)getpid());
    FILE *f = fopen(tmp, "w");
    if (!f) { free(tmp); return; }

    if (ends_with_json(path)) {
        fprintf(f, "{\n");
        fprintf(f, " \"field\": 3,\n");
        if (META_HAS_PROBLEM) {
            fprintf(f, " \"problem\": \"%s\",\n", META_PROBLEM);
            fprintf(f, " \"family\": \"%s\",\n", META_FAMILY);
            fprintf(f, " \"n\": %d,\n", META_N);
            if (META_HAS_L) fprintf(f, " \"l\": %d,\n", META_L);
            else fprintf(f, " \"l\": null,\n");
        } else {
            fprintf(f, " \"problem\": \"tensor\",\n");
            fprintf(f, " \"family\": \"tensor\",\n");
            fprintf(f, " \"n\": %d,\n", DA);
            fprintf(f, " \"l\": %d,\n", DC);
        }
        fprintf(f, " \"rank\": %d,\n", st->r);
        fprintf(f, " \"u\": [\n");
        for (int t = 0; t < st->r; t++) {
            fprintf(f, "  [");
            for (int i = 0; i < DA; i++) fprintf(f, "%s%d", i ? ", " : "", f3_get(st->u[t], i));
            fprintf(f, "]%s\n", t + 1 < st->r ? "," : "");
        }
        fprintf(f, " ],\n \"v\": [\n");
        for (int t = 0; t < st->r; t++) {
            fprintf(f, "  [");
            for (int j = 0; j < DB; j++) fprintf(f, "%s%d", j ? ", " : "", f3_get(st->v[t], j));
            fprintf(f, "]%s\n", t + 1 < st->r ? "," : "");
        }
        fprintf(f, " ],\n \"w\": [\n");
        for (int t = 0; t < st->r; t++) {
            fprintf(f, "  [");
            for (int k = 0; k < DC; k++) fprintf(f, "%s%d", k ? ", " : "", f3_get(st->w[t], k));
            fprintf(f, "]%s\n", t + 1 < st->r ? "," : "");
        }
        fprintf(f, " ]\n}\n");
    } else {
        fprintf(f, "%d %d %d %d\n", st->r, DA, DB, DC);
        for (int t = 0; t < st->r; t++) {
            for (int i = 0; i < DA; i++) fprintf(f, "%d ", f3_get(st->u[t], i));
            fprintf(f, "| ");
            for (int j = 0; j < DB; j++) fprintf(f, "%d ", f3_get(st->v[t], j));
            fprintf(f, "| ");
            for (int k = 0; k < DC; k++) fprintf(f, "%d%s", f3_get(st->w[t], k), k + 1 == DC ? "\n" : " ");
        }
    }
    if (fflush(f) != 0 || fclose(f) != 0) {
        remove(tmp);
        free(tmp);
        return;
    }
    if (rename(tmp, path) != 0) {
        remove(tmp);
    }
    free(tmp);
}

// ---------- Problem Builder ----------

static int parse_problem(const char *prob) {
    if (!prob || !*prob) return 0;
    char fam[16] = {0};
    int n = 0, l = 0, has_l = 0;
    if (strncmp(prob, "Cneg", 4) == 0) {
        char *end = NULL;
        long nv = strtol(prob + 4, &end, 10);
        if (!prob[4] || (end && *end) || nv < 1 || nv > MAXD) return 0;
        snprintf(fam, sizeof(fam), "Cneg");
        n = (int)nv;
    } else if (prob[0] == 'P' || prob[0] == 'T' || prob[0] == 'C') {
        char *end = NULL;
        long nv = strtol(prob + 1, &end, 10);
        if (!prob[1] || (end && *end) || nv < 1 || nv > MAXD) return 0;
        fam[0] = prob[0]; fam[1] = '\0';
        n = (int)nv;
    } else if (prob[0] == 'M') {
        const char *us = strchr(prob + 1, '_');
        if (!us || us == prob + 1 || !us[1]) return 0;
        char *end1 = NULL, *end2 = NULL;
        long nv = strtol(prob + 1, &end1, 10);
        long lv = strtol(us + 1, &end2, 10);
        if (end1 != us || (end2 && *end2) || nv < 1 || nv > MAXD || lv < 1 || lv > MAXD) return 0;
        snprintf(fam, sizeof(fam), "M");
        n = (int)nv;
        l = (int)lv;
        has_l = 1;
    } else {
        return 0;
    }
    int dc = (strcmp(fam, "P") == 0) ? (2 * n - 1) : (strcmp(fam, "M") == 0 ? l : n);
    if (dc < 1 || dc > MAXD) return 0;

    DA = DB = n;
    DC = dc;
    memset(T_TARGET, 0, sizeof(T_TARGET));
    for (int i = 0; i < DA; i++) {
        for (int j = 0; j < DB; j++) {
            int k = i + j;
            if (strcmp(fam, "P") == 0 || strcmp(fam, "T") == 0 || strcmp(fam, "M") == 0) {
                if (k < DC) T_TARGET[i][j][k] = 1;
            } else if (strcmp(fam, "C") == 0) {
                T_TARGET[i][j][k % n] = 1;
            } else { // Cneg over F_3: q - 1 = 2
                T_TARGET[i][j][k % n] = (k < n) ? 1 : 2;
            }
        }
    }
    META_HAS_PROBLEM = 1;
    snprintf(META_PROBLEM, sizeof(META_PROBLEM), "%s", prob);
    snprintf(META_FAMILY, sizeof(META_FAMILY), "%s", fam);
    META_N = n;
    META_HAS_L = has_l;
    META_L = l;
    return 1;
}

static int init_schoolbook(Scheme *st) {
    st->r = 0;
    for (int i = 0; i < DA; i++) {
        for (int j = 0; j < DB; j++) {
            for (int k = 0; k < DC; k++) {
                uint8_t val = T_TARGET[i][j][k];
                if (val) {
                    if (st->r >= MAXR) {
                        fprintf(stderr, "ERROR: schoolbook rank exceeds MAXR=%d\n", MAXR);
                        return 0;
                    }
                    st->u[st->r] = f3_set(f3_zero(), i, 1);
                    st->v[st->r] = f3_set(f3_zero(), j, 1);
                    st->w[st->r] = f3_set(f3_zero(), k, (int)val);
                    st->r++;
                }
            }
        }
    }
    return 1;
}

// ---------- Lightweight Strict JSON Parser ----------

static const char *skip_ws(const char *p) {
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static int parse_json_str(const char **pp, char *buf, size_t cap) {
    const char *p = skip_ws(*pp);
    if (*p != '"') return 0;
    p++;
    size_t len = 0;
    while (*p && *p != '"') {
        if (*p == '\\') {
            p++;
            if (!*p) return 0;
        }
        if (len + 1 < cap) buf[len++] = *p;
        p++;
    }
    if (*p != '"') return 0;
    buf[len] = '\0';
    *pp = p + 1;
    return 1;
}

static int parse_json_int(const char **pp, int *out) {
    const char *p = skip_ws(*pp);
    if (*p != '-' && !isdigit((unsigned char)*p)) return 0;
    char *end = NULL;
    long v = strtol(p, &end, 10);
    if (end == p) return 0;
    *out = (int)v;
    *pp = end;
    return 1;
}

static int skip_json_val(const char **pp) {
    const char *p = skip_ws(*pp);
    if (*p == '"') {
        char tmp[8];
        return parse_json_str(&p, tmp, sizeof(tmp)) && ((*pp = p), 1);
    }
    if (*p == '{') {
        p = skip_ws(p + 1);
        if (*p == '}') { *pp = p + 1; return 1; }
        while (*p) {
            char kbuf[8];
            if (!parse_json_str(&p, kbuf, sizeof(kbuf))) return 0;
            p = skip_ws(p);
            if (*p != ':') return 0;
            p++;
            if (!skip_json_val(&p)) return 0;
            p = skip_ws(p);
            if (*p == ',') { p++; continue; }
            if (*p == '}') { *pp = p + 1; return 1; }
            return 0;
        }
        return 0;
    }
    if (*p == '[') {
        p = skip_ws(p + 1);
        if (*p == ']') { *pp = p + 1; return 1; }
        while (*p) {
            if (!skip_json_val(&p)) return 0;
            p = skip_ws(p);
            if (*p == ',') { p++; continue; }
            if (*p == ']') { *pp = p + 1; return 1; }
            return 0;
        }
        return 0;
    }
    if (strncmp(p, "true", 4) == 0) { *pp = p + 4; return 1; }
    if (strncmp(p, "false", 5) == 0) { *pp = p + 5; return 1; }
    if (strncmp(p, "null", 4) == 0) { *pp = p + 4; return 1; }
    char *end = NULL;
    strtod(p, &end);
    if (end == p) return 0;
    *pp = end;
    return 1;
}

static int parse_json_2d(const char **pp, F3 arr[MAXR], int *out_rows, int *out_cols) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p = skip_ws(p + 1);
    int r = 0, cols = -1;
    if (*p == ']') { *out_rows = 0; *out_cols = 0; *pp = p + 1; return 1; }
    while (*p) {
        p = skip_ws(p);
        if (*p != '[') return 0;
        p = skip_ws(p + 1);
        if (r >= MAXR) return 0;
        F3 vec = f3_zero();
        int c = 0;
        if (*p != ']') {
            while (*p) {
                int v = 0;
                if (!parse_json_int(&p, &v)) return 0;
                if (v < 0 || v > 2 || c >= MAXD) return 0;
                if (v) vec = f3_set(vec, c, v);
                c++;
                p = skip_ws(p);
                if (*p == ',') { p++; continue; }
                if (*p == ']') { p++; break; }
                return 0;
            }
        } else {
            p++;
        }
        if (cols < 0) cols = c;
        else if (c != cols) return 0;
        arr[r++] = vec;
        p = skip_ws(p);
        if (*p == ',') { p++; continue; }
        if (*p == ']') { *pp = p + 1; *out_rows = r; *out_cols = cols; return 1; }
        return 0;
    }
    return 0;
}

static int load_scheme_json(const char *text, Scheme *st, int target_ready) {
    const char *p = skip_ws(text);
    if (*p != '{') return 0;
    p = skip_ws(p + 1);

    int has_field = 0, field = 0;
    int has_rank = 0, rank = 0;
    int has_prob = 0;
    char jprob[64] = {0};
    int has_u = 0, has_v = 0, has_w = 0;
    int ur = 0, uc = 0, vr = 0, vc = 0, wr = 0, wc = 0;
    F3 u[MAXR], v[MAXR], w[MAXR];
    for (int i = 0; i < MAXR; i++) u[i] = v[i] = w[i] = f3_zero();

    if (*p != '}') {
        while (*p) {
            char key[64];
            if (!parse_json_str(&p, key, sizeof(key))) return 0;
            p = skip_ws(p);
            if (*p != ':') return 0;
            p++;
            if (strcmp(key, "field") == 0) {
                if (!parse_json_int(&p, &field)) return 0;
                has_field = 1;
            } else if (strcmp(key, "problem") == 0) {
                if (!parse_json_str(&p, jprob, sizeof(jprob))) return 0;
                has_prob = 1;
            } else if (strcmp(key, "rank") == 0) {
                if (!parse_json_int(&p, &rank)) return 0;
                has_rank = 1;
            } else if (strcmp(key, "u") == 0) {
                if (!parse_json_2d(&p, u, &ur, &uc)) return 0;
                has_u = 1;
            } else if (strcmp(key, "v") == 0) {
                if (!parse_json_2d(&p, v, &vr, &vc)) return 0;
                has_v = 1;
            } else if (strcmp(key, "w") == 0) {
                if (!parse_json_2d(&p, w, &wr, &wc)) return 0;
                has_w = 1;
            } else {
                if (!skip_json_val(&p)) return 0;
            }
            p = skip_ws(p);
            if (*p == ',') { p++; continue; }
            if (*p == '}') { p++; break; }
            return 0;
        }
    }
    if (!has_rank || !has_u || !has_v || !has_w) return 0;
    if (has_field && field != 3) {
        fprintf(stderr, "ERROR: JSON field=%d, expected 3\n", field);
        return 0;
    }
    if (!target_ready) {
        if (!has_prob || !parse_problem(jprob)) {
            fprintf(stderr, "ERROR: need --problem or --tensor (or valid JSON 'problem')\n");
            return 0;
        }
    }
    if (rank < 1 || rank > MAXR) return 0;
    if (ur != rank || vr != rank || wr != rank) return 0;
    if (uc != DA || vc != DB || wc != DC) {
        fprintf(stderr, "ERROR: JSON dimensions (%d,%d,%d) != target (%d,%d,%d)\n",
                uc, vc, wc, DA, DB, DC);
        return 0;
    }
    st->r = rank;
    for (int t = 0; t < rank; t++) {
        st->u[t] = u[t];
        st->v[t] = v[t];
        st->w[t] = w[t];
    }
    return 1;
}

static int next_trit_token(const char **pp, int *out) {
    const char *p = *pp;
    while (*p && (isspace((unsigned char)*p) || *p == '|')) p++;
    if (!*p) return 0;
    char *end = NULL;
    long v = strtol(p, &end, 10);
    if (end == p) return 0;
    *out = (int)((v % 3 + 3) % 3);
    *pp = end;
    return 1;
}

static int load_init_file(const char *path, Scheme *st, int target_ready) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("init"); return 0; }
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 0; }
    long sz = ftell(f);
    if (sz < 0 || sz > 16L * 1024L * 1024L) { fclose(f); return 0; }
    rewind(f);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return 0; }
    size_t nr = fread(buf, 1, (size_t)sz, f);
    fclose(f);
    buf[nr] = '\0';

    const char *p = skip_ws(buf);
    int ok = 0;
    if (*p == '{') {
        ok = load_scheme_json(buf, st, target_ready);
    } else {
        if (!target_ready) {
            fprintf(stderr, "ERROR: legacy text --init requires --problem or --tensor\n");
            free(buf);
            return 0;
        }
        // Parse header line: either `r` or `r DA DB DC`
        const char *nl = strchr(p, '\n');
        int hdr[4] = {0}, nh = 0;
        const char *hp = p;
        while (nh < 4 && (!nl || hp < nl)) {
            while (*hp && (isspace((unsigned char)*hp) && *hp != '\n')) hp++;
            if (!*hp || (nl && hp >= nl)) break;
            char *end = NULL;
            long val = strtol(hp, &end, 10);
            if (end == hp) break;
            hdr[nh++] = (int)val;
            hp = end;
        }
        if (nh >= 1 && hdr[0] >= 1 && hdr[0] <= MAXR) {
            int r = hdr[0];
            ok = 1;
            if (nh == 4 && (hdr[1] != DA || hdr[2] != DB || hdr[3] != DC)) ok = 0;
            const char *cur = nl ? (nl + 1) : hp;
            st->r = r;
            for (int t = 0; t < r && ok; t++) {
                st->u[t] = st->v[t] = st->w[t] = f3_zero();
                int x = 0;
                for (int i = 0; i < DA && ok; i++) {
                    if (!next_trit_token(&cur, &x)) ok = 0;
                    else st->u[t] = f3_set(st->u[t], i, x);
                }
                for (int j = 0; j < DB && ok; j++) {
                    if (!next_trit_token(&cur, &x)) ok = 0;
                    else st->v[t] = f3_set(st->v[t], j, x);
                }
                for (int k = 0; k < DC && ok; k++) {
                    if (!next_trit_token(&cur, &x)) ok = 0;
                    else st->w[t] = f3_set(st->w[t], k, x);
                }
            }
        }
    }
    free(buf);
    return ok;
}

typedef struct {
    int tid;
    u64 steps, flips, pluses, distinct, reductions;
    u64 r_hist[MAXR];
} WorkerStats;

static void *worker_fn(void *arg) {
    WorkerStats *ws = (WorkerStats *)arg;
    u64 rng = splitmix64(g_base_seed + (u64)(ws->tid + 1) * 0x9e3779b97f4a7c15ULL);
    u64 *bloom = (u64 *)calloc(BLOOM_WORDS, sizeof(u64));
    if (!bloom) { perror("calloc bloom"); exit(1); }

    Scheme cur;
    int local_best;
    pthread_mutex_lock(&g_mtx);
    cur = g_best;
    local_best = g_best_r;
    pthread_mutex_unlock(&g_mtx);

    int my_max_plus = (ws->tid % 3 == 0) ? 1 : g_max_plus;
    int my_plus_prob = (ws->tid % 4 == 0) ? 20 : ((ws->tid % 4 == 1) ? 5 : 2);
    int since_best = 0;
    MoveBuf mb;
    movebuf_init(&mb, 4096);

    while (1) {
        if ((ws->steps & 4095ULL) == 0ULL) {
            if (now_sec() >= g_deadline) break;
            if (g_stop_r > 0 && __atomic_load_n(&g_best_r, __ATOMIC_RELAXED) <= g_stop_r) break;
        }
        ws->steps++;
        int nm = collect_moves(&cur, &mb);
        int do_plus = 0;
        if (nm == 0) do_plus = 1;
        else if (cur.r < local_best + my_max_plus) {
            int prob = (cur.r == local_best) ? my_plus_prob : 1;
            if ((int)rng_u32(&rng, 1000) < prob) do_plus = 1;
        }
        int prev_r = cur.r;
        if (do_plus && cur.r < local_best + my_max_plus) {
            if (atomic_plus(&cur, &rng)) ws->pluses++;
        } else if (nm > 0) {
            apply_flip(&cur, mb.data[rng_u32(&rng, (u32)nm)], &rng);
            ws->flips++;
        } else {
            since_best = g_plateau;
        }
        if (cur.r < prev_r) ws->reductions++;
        if (cur.r >= 0 && cur.r < MAXR) ws->r_hist[cur.r]++;

        u64 h = scheme_hash(&cur);
        if (h == 0) h = 1;
        u32 b1 = (u32)(h & BLOOM_MASK);
        u32 b2 = (u32)((h >> BLOOM_BITS) & BLOOM_MASK);
        u64 m1 = 1ULL << (b1 & 63u);
        u64 m2 = 1ULL << (b2 & 63u);
        if (((bloom[b1 >> 6] & m1) == 0ULL) || ((bloom[b2 >> 6] & m2) == 0ULL)) {
            bloom[b1 >> 6] |= m1;
            bloom[b2 >> 6] |= m2;
            ws->distinct++;
        }

        if (cur.r < local_best) {
            if (!verify_scheme(&cur)) {
                fprintf(stderr, "FATAL: F3 verify failed T%d!\n", ws->tid);
                abort();
            }
            pthread_mutex_lock(&g_mtx);
            if (cur.r < g_best_r) {
                g_best = cur;
                __atomic_store_n(&g_best_r, cur.r, __ATOMIC_RELAXED);
                g_pool_n = 1;
                g_pool[0] = cur;
                g_pool_h[0] = h;
                save_scheme(g_out_path, &cur);
                fprintf(stderr, "[NEW BEST F3] r=%d (from %d) T%d step=%llu distinct=%llu VERIFIED!\n",
                        cur.r, g_init_r, ws->tid, (unsigned long long)ws->steps, (unsigned long long)ws->distinct);
                fflush(stderr);
            }
            local_best = g_best_r;
            pthread_mutex_unlock(&g_mtx);
            since_best = 0;
        } else if (cur.r == local_best) {
            if ((ws->steps & 127ULL) == 0ULL) {
                pthread_mutex_lock(&g_mtx);
                if (local_best > g_best_r) {
                    local_best = g_best_r;
                    cur = g_best;
                    since_best = 0;
                } else if (cur.r == g_best_r && g_pool_n < 64) {
                    int dup = 0;
                    for (int p = 0; p < g_pool_n; p++) if (g_pool_h[p] == h) { dup = 1; break; }
                    if (!dup) {
                        g_pool[g_pool_n] = cur;
                        g_pool_h[g_pool_n] = h;
                        g_pool_n++;
                    }
                }
                pthread_mutex_unlock(&g_mtx);
            }
            since_best++;
        } else {
            since_best++;
        }

        if (since_best >= g_plateau) {
            pthread_mutex_lock(&g_mtx);
            local_best = g_best_r;
            int idx = (g_pool_n > 0) ? (int)rng_u32(&rng, (u32)g_pool_n) : 0;
            cur = (g_pool_n > 0) ? g_pool[idx] : g_best;
            pthread_mutex_unlock(&g_mtx);
            since_best = 0;
        }
    }
    movebuf_free(&mb);
    free(bloom);
    return NULL;
}

static void print_usage(const char *prog) {
    fprintf(stderr,
            "Usage: %s [--problem P7|T8|M6_7|C6|Cneg6] [--tensor FILE] [--init FILE] [--out FILE]\n"
            "          [--threads N] [--sec S] [--maxplus P] [--plateau K] [--seed S] [--stop R]\n",
            prog);
}

int main(int argc, char **argv) {
    const char *prob_str = NULL, *tens_path = NULL, *init_path = NULL;
    int nthreads = 16;
    double secs = 30.0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--problem") && i + 1 < argc) prob_str = argv[++i];
        else if (!strcmp(argv[i], "--tensor") && i + 1 < argc) tens_path = argv[++i];
        else if (!strcmp(argv[i], "--init") && i + 1 < argc) init_path = argv[++i];
        else if (!strcmp(argv[i], "--out") && i + 1 < argc) g_out_path = argv[++i];
        else if (!strcmp(argv[i], "--threads") && i + 1 < argc) nthreads = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--sec") && i + 1 < argc) secs = atof(argv[++i]);
        else if (!strcmp(argv[i], "--maxplus") && i + 1 < argc) g_max_plus = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--plateau") && i + 1 < argc) g_plateau = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--seed") && i + 1 < argc) g_base_seed = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--stop") && i + 1 < argc) g_stop_r = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--help") || !strcmp(argv[i], "-h")) { print_usage(argv[0]); return 0; }
        else { fprintf(stderr, "Unknown argument: %s\n", argv[i]); print_usage(argv[0]); return 2; }
    }
    if ((!prob_str && !tens_path && !init_path) || nthreads < 1 || secs < 0.0 || g_max_plus < 0 || g_plateau < 1) {
        print_usage(argv[0]);
        return 2;
    }

    int target_ready = 0;
    if (prob_str) {
        if (!parse_problem(prob_str)) {
            fprintf(stderr, "ERROR: invalid --problem '%s' (or dims > MAXD=%d)\n", prob_str, MAXD);
            return 2;
        }
        target_ready = 1;
    } else if (tens_path) {
        FILE *ft = fopen(tens_path, "r");
        if (!ft || fscanf(ft, "%d %d %d", &DA, &DB, &DC) != 3) { perror("tensor"); if (ft) fclose(ft); return 2; }
        if (DA < 1 || DA > MAXD || DB < 1 || DB > MAXD || DC < 1 || DC > MAXD) {
            fprintf(stderr, "ERROR: tensor dims (%d,%d,%d) exceed MAXD=%d\n", DA, DB, DC, MAXD);
            fclose(ft);
            return 2;
        }
        for (int i = 0; i < DA; i++) {
            for (int j = 0; j < DB; j++) {
                for (int k = 0; k < DC; k++) {
                    int x;
                    if (fscanf(ft, "%d", &x) != 1) { fclose(ft); return 2; }
                    T_TARGET[i][j][k] = (uint8_t)((x % 3 + 3) % 3);
                }
            }
        }
        fclose(ft);
        target_ready = 1;
    }

    if (init_path) {
        if (!load_init_file(init_path, &g_best, target_ready)) {
            fprintf(stderr, "ERROR: failed to load F3 init '%s'\n", init_path);
            return 2;
        }
    } else {
        if (!target_ready) {
            fprintf(stderr, "ERROR: need --problem, --tensor, or JSON --init\n");
            return 2;
        }
        if (!init_schoolbook(&g_best)) return 2;
    }

    if (!verify_scheme(&g_best)) { fprintf(stderr, "F3 init FAILED verification!\n"); return 2; }
    int raw_r = g_best.r;
    reduce_scheme(&g_best);
    if (!verify_scheme(&g_best)) { fprintf(stderr, "F3 reduced init FAILED verification!\n"); return 2; }
    g_init_r = g_best.r;
    __atomic_store_n(&g_best_r, g_best.r, __ATOMIC_RELAXED);
    g_pool[0] = g_best;
    g_pool_h[0] = scheme_hash(&g_best);
    g_pool_n = 1;

    if (g_out_path && (!init_path || g_best.r < raw_r)) {
        save_scheme(g_out_path, &g_best);
    }

    MoveBuf mb0;
    movebuf_init(&mb0, 4096);
    int nm0 = collect_moves(&g_best, &mb0);
    movebuf_free(&mb0);

    double t0 = now_sec();
    g_deadline = t0 + secs;

    pthread_t *th = (pthread_t *)calloc((size_t)nthreads, sizeof(pthread_t));
    WorkerStats *ws = (WorkerStats *)calloc((size_t)nthreads, sizeof(WorkerStats));
    if (!th || !ws) { perror("calloc threads"); return 1; }
    for (int t = 0; t < nthreads; t++) {
        ws[t].tid = t;
        pthread_create(&th[t], NULL, worker_fn, &ws[t]);
    }
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    double dt = now_sec() - t0;

    u64 tot_steps = 0, tot_flips = 0, tot_plus = 0, tot_dist = 0, tot_red = 0;
    u64 hist[MAXR] = {0};
    for (int t = 0; t < nthreads; t++) {
        tot_steps += ws[t].steps;
        tot_flips += ws[t].flips;
        tot_plus += ws[t].pluses;
        tot_dist += ws[t].distinct;
        tot_red += ws[t].reductions;
        for (int r = 0; r < MAXR; r++) hist[r] += ws[t].r_hist[r];
    }
    printf("{\"init_r\":%d,\"init_pairs\":%d,\"best_r\":%d,\"pool\":%d,\"sec\":%.2f,"
           "\"steps\":%llu,\"flips\":%llu,\"plus\":%llu,\"red\":%llu,\"distinct_sum\":%llu,\"r_hist\":{",
           g_init_r, nm0, g_best_r, g_pool_n, dt,
           (unsigned long long)tot_steps, (unsigned long long)tot_flips,
           (unsigned long long)tot_plus, (unsigned long long)tot_red, (unsigned long long)tot_dist);
    int first = 1;
    for (int r = 0; r < MAXR; r++) if (hist[r]) {
        printf("%s\"%d\":%llu", first ? "" : ",", r, (unsigned long long)hist[r]);
        first = 0;
    }
    printf("}}\n");
    free(th);
    free(ws);
    return 0;
}
