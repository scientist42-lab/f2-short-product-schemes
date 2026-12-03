// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Scientist42
//
// Commutative-preconditioned GL_2(F_2) Flip-Graph + Non-Commutative Atomic 2->3 Plus
// and Full F_2 Gaussian Reduction.
// Supports T_n (truncated), P_n (full), C_n (cyclic), M_{n,l} (short product) over F_2 for n <= 20 (M <= 32).
// Usage: ./flip_comm <T|P|C|M> <n> [--l L] [--mode comm|nc|hybrid] [--steps N] [--sec S]
//                    [--threads T] [--init file] [--out best.json] [--seed S] [--plateau K]

#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <limits.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef uint32_t u32;
typedef uint64_t u64;

#define MAXR 256
#define MAXN 20
#define BLOOM_BITS 22
#define BLOOM_WORDS (1u << (BLOOM_BITS - 6))
#define BLOOM_MASK ((1u << BLOOM_BITS) - 1u)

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

static inline u32 rng_u32(u64 *s, u32 bound) {
    return (u32)(xorshift64(s) % bound);
}

typedef struct {
    u64 w[4];
} Mask256;

static inline Mask256 mask256_zero(void) { return (Mask256){{0ULL, 0ULL, 0ULL, 0ULL}}; }

static inline Mask256 mask256_bit(int idx) {
    Mask256 m = mask256_zero();
    m.w[idx >> 6] = 1ULL << (idx & 63);
    return m;
}

static inline Mask256 mask256_xor(Mask256 a, Mask256 b) {
    return (Mask256){{a.w[0] ^ b.w[0], a.w[1] ^ b.w[1], a.w[2] ^ b.w[2], a.w[3] ^ b.w[3]}};
}

static inline int mask256_test(Mask256 m, int idx) {
    return (int)((m.w[idx >> 6] >> (idx & 63)) & 1ULL);
}

static char FAMILY = 'T';
static int N = 6, M = 6, L_ARG = 0;
static u32 TARGET[MAXN][MAXN];

static void build_target(void) {
    memset(TARGET, 0, sizeof(TARGET));
    if (FAMILY == 'T') {
        M = N;
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++)
                if (i + j < N) TARGET[i][j] = 1u << (i + j);
    } else if (FAMILY == 'P') {
        M = 2 * N - 1;
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++)
                TARGET[i][j] = 1u << (i + j);
    } else if (FAMILY == 'C') {
        M = N;
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++)
                TARGET[i][j] = 1u << ((i + j) % N);
    } else if (FAMILY == 'M') {
        M = (L_ARG > 0) ? L_ARG : N;
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++)
                if (i + j < M) TARGET[i][j] = 1u << (i + j);
    }
}

// ---------- Canonical 2-plane Pi = {a, b, a^b} stored as (p0, p1) with p0 < p1 < p2 ----------
typedef struct { u32 p0, p1, w; } Pair;
typedef struct { u32 u, w; } Sym;

static inline void canon_plane(u32 a, u32 b, u32 *o0, u32 *o1) {
    u32 c = a ^ b;
    if (a > b) { u32 t = a; a = b; b = t; }
    if (b > c) { u32 t = b; b = c; c = t; }
    if (a > b) { u32 t = a; a = b; b = t; }
    *o0 = a; *o1 = b;
}

static inline int plane_contains(const Pair *p, u32 x) {
    return x == p->p0 || x == p->p1 || x == (p->p0 ^ p->p1);
}

static inline u32 plane_inter(const Pair *a, const Pair *b) {
    u32 a2 = a->p0 ^ a->p1;
    if (plane_contains(b, a->p0)) return a->p0;
    if (plane_contains(b, a->p1)) return a->p1;
    if (plane_contains(b, a2)) return a2;
    return 0;
}

typedef struct {
    Sym S[MAXR]; int ns;
    Pair P[MAXR]; int np;
} CommState;

static inline int comm_rank(const CommState *st) { return st->ns + 2 * st->np; }

static int verify_comm(const CommState *st) {
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) {
            u32 acc = 0;
            for (int t = 0; t < st->ns; t++) {
                if (((st->S[t].u >> i) & 1u) && ((st->S[t].u >> j) & 1u)) acc ^= st->S[t].w;
            }
            for (int t = 0; t < st->np; t++) {
                u32 u = st->P[t].p0, v = st->P[t].p1;
                int b1 = ((u >> i) & 1u) & ((v >> j) & 1u);
                int b2 = ((v >> i) & 1u) & ((u >> j) & 1u);
                if (b1 ^ b2) acc ^= st->P[t].w;
            }
            if (acc != TARGET[i][j]) return 0;
        }
    }
    return 1;
}

static void init_schoolbook_comm(CommState *st) {
    st->ns = 0;
    st->np = 0;
    for (int i = 0; i < N; i++) {
        if (TARGET[i][i]) {
            st->S[st->ns++] = (Sym){1u << i, TARGET[i][i]};
        }
        for (int j = i + 1; j < N; j++) {
            if (TARGET[i][j]) {
                u32 p0, p1;
                canon_plane(1u << i, 1u << j, &p0, &p1);
                st->P[st->np++] = (Pair){p0, p1, TARGET[i][j]};
            }
        }
    }
}

static void comm_reduce(CommState *st) {
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < st->ns; ) {
            if (st->S[i].u == 0 || st->S[i].w == 0) {
                st->S[i] = st->S[--st->ns];
                changed = 1;
            } else i++;
        }
        for (int i = 0; i < st->np; ) {
            if (st->P[i].p0 == 0 || st->P[i].p1 == 0 || st->P[i].p0 == st->P[i].p1 || st->P[i].w == 0) {
                st->P[i] = st->P[--st->np];
                changed = 1;
            } else {
                canon_plane(st->P[i].p0, st->P[i].p1, &st->P[i].p0, &st->P[i].p1);
                i++;
            }
        }
        for (int i = 0; i < st->ns; i++) {
            for (int j = i + 1; j < st->ns; j++) {
                if (st->S[i].u == st->S[j].u) {
                    st->S[i].w ^= st->S[j].w;
                    st->S[j] = st->S[--st->ns];
                    changed = 1;
                    goto next_iter;
                }
            }
        }
        for (int i = 0; i < st->np; i++) {
            for (int j = i + 1; j < st->np; j++) {
                if (st->P[i].p0 == st->P[j].p0 && st->P[i].p1 == st->P[j].p1) {
                    st->P[i].w ^= st->P[j].w;
                    st->P[j] = st->P[--st->np];
                    changed = 1;
                    goto next_iter;
                }
            }
        }
        for (int i = 0; i < st->np; i++) {
            for (int j = i + 1; j < st->np; j++) {
                if (st->P[i].w == st->P[j].w) {
                    u32 x = plane_inter(&st->P[i], &st->P[j]);
                    if (x) {
                        u32 y1 = (st->P[i].p0 == x) ? st->P[i].p1 : st->P[i].p0;
                        u32 y2 = (st->P[j].p0 == x) ? st->P[j].p1 : st->P[j].p0;
                        u32 y = y1 ^ y2;
                        if (y == 0 || y == x) {
                            st->P[j] = st->P[--st->np];
                            st->P[i] = st->P[--st->np];
                        } else {
                            u32 n0, n1;
                            canon_plane(x, y, &n0, &n1);
                            st->P[i].p0 = n0;
                            st->P[i].p1 = n1;
                            st->P[j] = st->P[--st->np];
                        }
                        changed = 1;
                        goto next_iter;
                    }
                }
            }
        }
        for (int i = 0; i < st->ns; i++) {
            for (int j = 0; j < st->np; j++) {
                if (st->S[i].w == st->P[j].w && plane_contains(&st->P[j], st->S[i].u)) {
                    u32 x = st->S[i].u;
                    u32 y = (st->P[j].p0 == x) ? st->P[j].p1 : st->P[j].p0;
                    u32 z = x ^ y;
                    u32 w = st->S[i].w;
                    st->P[j] = st->P[--st->np];
                    st->S[i] = (Sym){y, w};
                    if (st->ns < MAXR) st->S[st->ns++] = (Sym){z, w};
                    changed = 1;
                    goto next_iter;
                }
            }
        }
        for (int i = 0; i < st->ns; i++) {
            for (int j = i + 1; j < st->ns; j++) {
                if (st->S[i].w != st->S[j].w) continue;
                u32 z = st->S[i].u ^ st->S[j].u;
                for (int k = j + 1; k < st->ns; k++) {
                    if (st->S[k].w == st->S[i].w && st->S[k].u == z) {
                        u32 p0, p1;
                        canon_plane(st->S[i].u, st->S[j].u, &p0, &p1);
                        u32 w = st->S[i].w;
                        st->S[k] = st->S[--st->ns];
                        st->S[j] = st->S[--st->ns];
                        st->S[i] = st->S[--st->ns];
                        if (st->np < MAXR) st->P[st->np++] = (Pair){p0, p1, w};
                        changed = 1;
                        goto next_iter;
                    }
                }
            }
        }
        next_iter:;
    }
}

typedef struct {
    uint8_t kind;
    uint16_t a, b, c;
    u32 x;
} CMove;

typedef struct {
    CMove *data;
    int cap;
} CMoveBuf;

static void cmovebuf_init(CMoveBuf *mb, int cap) {
    mb->cap = (cap > 0) ? cap : 4096;
    mb->data = (CMove *)malloc((size_t)mb->cap * sizeof(CMove));
    if (!mb->data) { perror("malloc CMoveBuf"); exit(1); }
}

static inline void cmovebuf_push(CMoveBuf *mb, int *nm, CMove m) {
    if (*nm >= mb->cap) {
        int ncap = mb->cap * 2;
        CMove *nd = (CMove *)realloc(mb->data, (size_t)ncap * sizeof(CMove));
        if (!nd) { perror("realloc CMoveBuf"); exit(1); }
        mb->data = nd;
        mb->cap = ncap;
    }
    mb->data[(*nm)++] = m;
}

static int comm_step(CommState *st, u64 *rng, int allow_plus1, CMoveBuf *mb) {
    int nm = 0;
    for (int i = 0; i < st->np; i++) {
        for (int j = i + 1; j < st->np; j++) {
            u32 x = plane_inter(&st->P[i], &st->P[j]);
            if (x) {
                cmovebuf_push(mb, &nm, (CMove){0, (uint16_t)i, (uint16_t)j, 0, x});
            } else if (st->P[i].w == st->P[j].w) {
                cmovebuf_push(mb, &nm, (CMove){3, (uint16_t)i, (uint16_t)j, 0, 0});
            }
        }
    }
    for (int i = 0; i < st->ns; i++) {
        for (int j = 0; j < st->np; j++) {
            if (plane_contains(&st->P[j], st->S[i].u)) {
                cmovebuf_push(mb, &nm, (CMove){1, (uint16_t)i, (uint16_t)j, 0, st->S[i].u});
            }
        }
    }
    for (int i = 0; i < st->ns; i++) {
        for (int j = i + 1; j < st->ns; j++) {
            if (st->S[i].w != st->S[j].w) continue;
            u32 z = st->S[i].u ^ st->S[j].u;
            for (int k = 0; k < st->ns; k++) {
                if (k != i && k != j && st->S[k].u == z) {
                    cmovebuf_push(mb, &nm, (CMove){2, (uint16_t)i, (uint16_t)j, (uint16_t)k, z});
                }
            }
        }
    }

    if (nm == 0 || (allow_plus1 && rng_u32(rng, 100) < 6)) {
        if (st->np > 0 && st->ns + 3 <= MAXR && (st->ns < 2 || rng_u32(rng, 2) == 0)) {
            int j = (int)rng_u32(rng, (u32)st->np);
            u32 u = st->P[j].p0, v = st->P[j].p1, z = u ^ v, w = st->P[j].w;
            st->P[j] = st->P[--st->np];
            st->S[st->ns++] = (Sym){u, w};
            st->S[st->ns++] = (Sym){v, w};
            st->S[st->ns++] = (Sym){z, w};
            comm_reduce(st);
            return 1;
        } else if (st->ns >= 2 && st->np + 1 <= MAXR) {
            int i = (int)rng_u32(rng, (u32)st->ns);
            int j = (int)rng_u32(rng, (u32)(st->ns - 1));
            if (j >= i) j++;
            if (st->S[i].w == st->S[j].w) {
                u32 x = st->S[i].u, y = st->S[j].u, w = st->S[i].w;
                u32 p0, p1;
                canon_plane(x, y, &p0, &p1);
                if (i < j) { st->S[j] = st->S[--st->ns]; st->S[i] = st->S[--st->ns]; }
                else       { st->S[i] = st->S[--st->ns]; st->S[j] = st->S[--st->ns]; }
                st->S[st->ns++] = (Sym){x ^ y, w};
                st->P[st->np++] = (Pair){p0, p1, w};
                comm_reduce(st);
                return 1;
            } else {
                u32 w2 = st->S[j].w;
                st->S[i].w ^= w2;
                u32 x = st->S[i].u, y = st->S[j].u;
                u32 p0, p1;
                canon_plane(x, y, &p0, &p1);
                st->S[j].u = x ^ y;
                st->P[st->np++] = (Pair){p0, p1, w2};
                comm_reduce(st);
                return 1;
            }
        }
        return 0;
    }

    CMove m = mb->data[rng_u32(rng, (u32)nm)];
    if (m.kind == 0) {
        int i = m.a, j = m.b;
        if (rng_u32(rng, 2)) { int t = i; i = j; j = t; }
        u32 x = m.x;
        u32 a1 = (st->P[i].p0 == x) ? st->P[i].p1 : st->P[i].p0;
        u32 a2 = x ^ a1;
        u32 y1 = rng_u32(rng, 2) ? a1 : a2;
        u32 b1 = (st->P[j].p0 == x) ? st->P[j].p1 : st->P[j].p0;
        u32 b2 = x ^ b1;
        u32 y2 = rng_u32(rng, 2) ? b1 : b2;
        u32 ny = y1 ^ y2;
        if (ny != 0 && ny != x) {
            u32 n0, n1;
            canon_plane(x, ny, &n0, &n1);
            st->P[i].p0 = n0;
            st->P[i].p1 = n1;
            st->P[j].w ^= st->P[i].w;
        }
    } else if (m.kind == 1) {
        if (st->ns + 2 <= MAXR) {
            int i = m.a, j = m.b;
            u32 x = st->S[i].u, w1 = st->S[i].w, w2 = st->P[j].w;
            u32 y = (st->P[j].p0 == x) ? st->P[j].p1 : st->P[j].p0;
            u32 z = x ^ y;
            st->P[j] = st->P[--st->np];
            st->S[i].w = w1 ^ w2;
            st->S[st->ns++] = (Sym){y, w2};
            st->S[st->ns++] = (Sym){z, w2};
        }
    } else if (m.kind == 2) {
        if (st->np + 1 <= MAXR) {
            int i = m.a, j = m.b, k = m.c;
            u32 y = st->S[i].u, z = st->S[j].u, w2 = st->S[i].w;
            u32 p0, p1;
            canon_plane(y, z, &p0, &p1);
            st->S[k].w ^= w2;
            st->S[i].w = 0;
            st->S[j].w = 0;
            st->P[st->np++] = (Pair){p0, p1, w2};
        }
    } else if (m.kind == 3) {
        int i = m.a, j = m.b;
        u32 pi[3] = {st->P[i].p0, st->P[i].p1, st->P[i].p0 ^ st->P[i].p1};
        u32 pj[3] = {st->P[j].p0, st->P[j].p1, st->P[j].p0 ^ st->P[j].p1};
        int ia = (int)rng_u32(rng, 3), ib = (ia + 1 + (int)rng_u32(rng, 2)) % 3;
        int ic = (int)rng_u32(rng, 3), id = (ic + 1 + (int)rng_u32(rng, 2)) % 3;
        u32 a = pi[ia], b = pi[ib], c = pj[ic], d = pj[id];
        u32 bc = b ^ c, ad = a ^ d;
        if (bc != 0 && bc != a && ad != 0 && ad != c) {
            canon_plane(a, bc, &st->P[i].p0, &st->P[i].p1);
            canon_plane(ad, c, &st->P[j].p0, &st->P[j].p1);
        }
    }
    comm_reduce(st);
    return 1;
}

// ---------- General Non-Commutative Flip-Graph State ----------
typedef struct {
    u32 u[MAXR], v[MAXR], w[MAXR];
    int r;
} NCState;

static inline u64 nc_hash(const NCState *st) {
    u64 h = 0;
    for (int i = 0; i < st->r; i++) {
        u64 k1 = (u64)st->u[i];
        u64 k2 = (u64)st->v[i];
        u64 k3 = (u64)st->w[i];
        h += splitmix64(k1 ^ splitmix64(k2 ^ splitmix64(k3)));
    }
    return h ^ ((u64)st->r * 0x517cc1b727220a95ULL);
}

static inline u64 comm_hash(const CommState *c) {
    u64 h = 0;
    for (int i = 0; i < c->ns; i++) {
        u64 k1 = (u64)c->S[i].u;
        u64 k3 = (u64)c->S[i].w;
        h += splitmix64(k1 ^ splitmix64(k1 ^ splitmix64(k3)));
    }
    for (int i = 0; i < c->np; i++) {
        u64 k1 = (u64)c->P[i].p0;
        u64 k2 = (u64)c->P[i].p1;
        u64 k3 = (u64)c->P[i].w;
        h += splitmix64(k1 ^ splitmix64(k2 ^ splitmix64(k3)));
        h += splitmix64(k2 ^ splitmix64(k1 ^ splitmix64(k3)));
    }
    return h ^ ((u64)comm_rank(c) * 0x517cc1b727220a95ULL);
}

static int verify_nc(const NCState *st) {
    if (st->r < 0 || st->r > MAXR) return 0;
    for (int t = 0; t < st->r; t++) {
        if (!st->u[t] || !st->v[t] || !st->w[t]) return 0;
    }
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) {
            u32 acc = 0;
            for (int t = 0; t < st->r; t++) {
                if (((st->u[t] >> i) & 1u) && ((st->v[t] >> j) & 1u)) acc ^= st->w[t];
            }
            if (acc != TARGET[i][j]) return 0;
        }
    }
    return 1;
}

static void comm_to_nc(const CommState *c, NCState *nc) {
    nc->r = 0;
    for (int i = 0; i < c->ns && nc->r < MAXR; i++) {
        nc->u[nc->r] = c->S[i].u;
        nc->v[nc->r] = c->S[i].u;
        nc->w[nc->r] = c->S[i].w;
        nc->r++;
    }
    for (int i = 0; i < c->np && nc->r + 1 < MAXR; i++) {
        nc->u[nc->r] = c->P[i].p0;
        nc->v[nc->r] = c->P[i].p1;
        nc->w[nc->r] = c->P[i].w;
        nc->r++;
        nc->u[nc->r] = c->P[i].p1;
        nc->v[nc->r] = c->P[i].p0;
        nc->w[nc->r] = c->P[i].w;
        nc->r++;
    }
}

static int nc_to_comm(const NCState *nc, CommState *c) {
    c->ns = 0;
    c->np = 0;
    uint8_t used[MAXR] = {0};
    for (int i = 0; i < nc->r; i++) {
        if (used[i]) continue;
        if (nc->u[i] == nc->v[i]) {
            if (c->ns >= MAXR) return 0;
            c->S[c->ns++] = (Sym){nc->u[i], nc->w[i]};
            used[i] = 1;
            continue;
        }
        int found = -1;
        for (int j = i + 1; j < nc->r; j++) {
            if (!used[j] && nc->u[j] == nc->v[i] && nc->v[j] == nc->u[i] && nc->w[j] == nc->w[i]) {
                found = j;
                break;
            }
        }
        if (found < 0 || c->np >= MAXR) return 0;
        u32 p0, p1;
        canon_plane(nc->u[i], nc->v[i], &p0, &p1);
        c->P[c->np++] = (Pair){p0, p1, nc->w[i]};
        used[i] = 1;
        used[found] = 1;
    }
    comm_reduce(c);
    return verify_comm(c);
}

static void init_schoolbook_nc(NCState *nc) {
    nc->r = 0;
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) {
            if (TARGET[i][j]) {
                nc->u[nc->r] = 1u << i;
                nc->v[nc->r] = 1u << j;
                nc->w[nc->r] = TARGET[i][j];
                nc->r++;
            }
        }
    }
}

static int find_f2_dep(const u32 *vecs, int k, int *dep_idx, Mask256 *comb_mask) {
    u32 bas[32];
    Mask256 bmask[32];
    int nb = 0;
    if (k > MAXR) k = MAXR;
    for (int i = 0; i < k; i++) {
        u32 x = vecs[i];
        Mask256 m = mask256_bit(i);
        for (int b = 0; b < nb; b++) {
            if ((x ^ bas[b]) < x) {
                x ^= bas[b];
                m = mask256_xor(m, bmask[b]);
            }
        }
        if (x == 0) {
            *dep_idx = i;
            *comb_mask = mask256_xor(m, mask256_bit(i));
            return 1;
        }
        if (nb >= 32) continue;
        bas[nb] = x;
        bmask[nb] = m;
        for (int p = nb; p > 0 && bas[p] > bas[p - 1]; p--) {
            u32 tx = bas[p]; bas[p] = bas[p - 1]; bas[p - 1] = tx;
            Mask256 tm = bmask[p]; bmask[p] = bmask[p - 1]; bmask[p - 1] = tm;
        }
        nb++;
    }
    return 0;
}

static void nc_reduce(NCState *st) {
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < st->r; ) {
            if (!st->u[i] || !st->v[i] || !st->w[i]) {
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
            u32 *A = (ax == 0) ? st->u : ((ax == 1) ? st->v : st->w);
            u32 *B = (ax == 0) ? st->v : ((ax == 1) ? st->u : st->u);
            u32 *C = (ax == 0) ? st->w : ((ax == 1) ? st->w : st->v);
            uint8_t seen[MAXR] = {0};
            for (int i = 0; i < st->r; i++) {
                if (seen[i]) continue;
                int idxs[MAXR], k = 0;
                u32 bv[MAXR], cv[MAXR];
                for (int j = i; j < st->r; j++) {
                    if (A[j] == A[i]) {
                        seen[j] = 1;
                        idxs[k] = j;
                        bv[k] = B[j];
                        cv[k] = C[j];
                        k++;
                    }
                }
                if (k < 2) continue;
                int dep;
                Mask256 cm;
                if (find_f2_dep(bv, k, &dep, &cm)) {
                    u32 cdep = C[idxs[dep]];
                    for (int m = 0; m < k; m++) {
                        if (mask256_test(cm, m)) C[idxs[m]] ^= cdep;
                    }
                    C[idxs[dep]] = 0;
                    changed = 1;
                    goto nloop;
                }
                if (find_f2_dep(cv, k, &dep, &cm)) {
                    u32 bdep = B[idxs[dep]];
                    for (int m = 0; m < k; m++) {
                        if (mask256_test(cm, m)) B[idxs[m]] ^= bdep;
                    }
                    B[idxs[dep]] = 0;
                    changed = 1;
                    goto nloop;
                }
            }
        }
        nloop:;
    }
}

// Atomic 2 -> 3 Plus-Transition over F_2:
// a1*b1*c1 + a2*b2*c2 = a1*b1*(c1^c2) + a1*(b1^b2)*c2 + (a1^a2)*b2*c2
static int nc_atomic_plus(NCState *st, u64 *rng) {
    if (st->r < 2 || st->r >= MAXR) return 0;
    int i = -1, j = -1;
    for (int tries = 0; tries < 12; tries++) {
        int a = (int)rng_u32(rng, (u32)st->r);
        int b = (int)rng_u32(rng, (u32)(st->r - 1));
        if (b >= a) b++;
        if (st->u[a] != st->u[b] && st->v[a] != st->v[b] && st->w[a] != st->w[b]) {
            i = a;
            j = b;
            break;
        }
    }
    if (i < 0) return 0;
    int perm = (int)rng_u32(rng, 6);
    u32 *A, *B, *C;
    switch (perm) {
        case 0: A = st->u; B = st->v; C = st->w; break;
        case 1: A = st->u; B = st->w; C = st->v; break;
        case 2: A = st->v; B = st->u; C = st->w; break;
        case 3: A = st->v; B = st->w; C = st->u; break;
        case 4: A = st->w; B = st->u; C = st->v; break;
        default: A = st->w; B = st->v; C = st->u; break;
    }
    u32 a1 = A[i], b1 = B[i], c1 = C[i];
    u32 a2 = A[j], b2 = B[j], c2 = C[j];
    int k = st->r++;
    A[i] = a1;      B[i] = b1;      C[i] = c1 ^ c2;
    A[j] = a1;      B[j] = b1 ^ b2; C[j] = c2;
    A[k] = a1 ^ a2; B[k] = b2;      C[k] = c2;
    nc_reduce(st);
    return 1;
}

typedef struct {
    uint8_t axis;
    uint16_t i, j;
} NMove;

typedef struct {
    NMove *data;
    int cap;
} NMoveBuf;

static void nmovebuf_init(NMoveBuf *mb, int cap) {
    mb->cap = (cap > 0) ? cap : 4096;
    mb->data = (NMove *)malloc((size_t)mb->cap * sizeof(NMove));
    if (!mb->data) { perror("malloc NMoveBuf"); exit(1); }
}

static inline void nmovebuf_push(NMoveBuf *mb, int *nm, NMove m) {
    if (*nm >= mb->cap) {
        int ncap = mb->cap * 2;
        NMove *nd = (NMove *)realloc(mb->data, (size_t)ncap * sizeof(NMove));
        if (!nd) { perror("realloc NMoveBuf"); exit(1); }
        mb->data = nd;
        mb->cap = ncap;
    }
    mb->data[(*nm)++] = m;
}

static int nc_collect_moves(const NCState *st, NMoveBuf *mb) {
    int nm = 0;
    for (int i = 0; i < st->r; i++) {
        for (int j = i + 1; j < st->r; j++) {
            if (st->u[i] == st->u[j]) nmovebuf_push(mb, &nm, (NMove){0, (uint16_t)i, (uint16_t)j});
            if (st->v[i] == st->v[j]) nmovebuf_push(mb, &nm, (NMove){1, (uint16_t)i, (uint16_t)j});
            if (st->w[i] == st->w[j]) nmovebuf_push(mb, &nm, (NMove){2, (uint16_t)i, (uint16_t)j});
        }
    }
    return nm;
}

static void nc_apply_flip(NCState *st, NMove m, u64 *rng) {
    int i = m.i, j = m.j;
    if (rng_u32(rng, 2)) { int t = i; i = j; j = t; }
    int dir = (int)rng_u32(rng, 2);
    if (m.axis == 0) {
        if (dir == 0) { st->v[i] ^= st->v[j]; st->w[j] ^= st->w[i]; }
        else          { st->w[i] ^= st->w[j]; st->v[j] ^= st->v[i]; }
    } else if (m.axis == 1) {
        if (dir == 0) { st->u[i] ^= st->u[j]; st->w[j] ^= st->w[i]; }
        else          { st->w[i] ^= st->w[j]; st->u[j] ^= st->u[i]; }
    } else {
        if (dir == 0) { st->u[i] ^= st->u[j]; st->v[j] ^= st->v[i]; }
        else          { st->v[i] ^= st->v[j]; st->u[j] ^= st->u[i]; }
    }
    nc_reduce(st);
}

// ---------- Init Loaders (Text + JSON) ----------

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
        if (*p == '\\') { p++; if (!*p) return 0; }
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

static int parse_json_2d(const char **pp, u32 arr[MAXR], int *out_rows, int *out_cols, int max_cols) {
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
        u32 mask = 0;
        int c = 0;
        if (*p != ']') {
            while (*p) {
                int v = 0;
                if (!parse_json_int(&p, &v)) return 0;
                if (v < 0 || v > 1 || c >= max_cols) return 0;
                if (v) mask |= (1u << c);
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
        arr[r++] = mask;
        p = skip_ws(p);
        if (*p == ',') { p++; continue; }
        if (*p == ']') { *pp = p + 1; *out_rows = r; *out_cols = cols; return 1; }
        return 0;
    }
    return 0;
}

static int load_init_nc(const char *path, NCState *nc) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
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
        p = skip_ws(p + 1);
        int has_field = 0, field = 0, has_rank = 0, rank = 0;
        int has_u = 0, has_v = 0, has_w = 0;
        int ur = 0, uc = 0, vr = 0, vc = 0, wr = 0, wc = 0;
        u32 u[MAXR] = {0}, v[MAXR] = {0}, w[MAXR] = {0};
        ok = 1;
        if (*p != '}') {
            while (*p) {
                char key[64];
                if (!parse_json_str(&p, key, sizeof(key))) { ok = 0; break; }
                p = skip_ws(p);
                if (*p != ':') { ok = 0; break; }
                p++;
                if (strcmp(key, "field") == 0) {
                    if (!parse_json_int(&p, &field)) { ok = 0; break; }
                    has_field = 1;
                } else if (strcmp(key, "rank") == 0) {
                    if (!parse_json_int(&p, &rank)) { ok = 0; break; }
                    has_rank = 1;
                } else if (strcmp(key, "u") == 0) {
                    if (!parse_json_2d(&p, u, &ur, &uc, N)) { ok = 0; break; }
                    has_u = 1;
                } else if (strcmp(key, "v") == 0) {
                    if (!parse_json_2d(&p, v, &vr, &vc, N)) { ok = 0; break; }
                    has_v = 1;
                } else if (strcmp(key, "w") == 0) {
                    if (!parse_json_2d(&p, w, &wr, &wc, M)) { ok = 0; break; }
                    has_w = 1;
                } else {
                    if (!skip_json_val(&p)) { ok = 0; break; }
                }
                p = skip_ws(p);
                if (*p == ',') { p++; continue; }
                if (*p == '}') { p++; break; }
                ok = 0; break;
            }
        }
        if (ok && (!has_rank || !has_u || !has_v || !has_w || (has_field && field != 2))) ok = 0;
        if (ok && (rank < 1 || rank > MAXR || ur != rank || vr != rank || wr != rank || uc != N || vc != N || wc != M)) ok = 0;
        if (ok) {
            nc->r = rank;
            for (int t = 0; t < rank; t++) { nc->u[t] = u[t]; nc->v[t] = v[t]; nc->w[t] = w[t]; }
        }
    } else {
        char *cur = buf;
        long rv = strtol(cur, &cur, 10);
        if (rv >= 1 && rv <= MAXR) {
            nc->r = (int)rv;
            ok = 1;
            for (int i = 0; i < nc->r; i++) {
                char *e1 = NULL, *e2 = NULL, *e3 = NULL;
                unsigned long uv = strtoul(cur, &e1, 10);
                if (e1 == cur) { ok = 0; break; }
                unsigned long vv = strtoul(e1, &e2, 10);
                if (e2 == e1) { ok = 0; break; }
                unsigned long wv = strtoul(e2, &e3, 10);
                if (e3 == e2) { ok = 0; break; }
                cur = e3;
                nc->u[i] = (u32)uv;
                nc->v[i] = (u32)vv;
                nc->w[i] = (u32)wv;
            }
        }
    }
    free(buf);
    return ok && verify_nc(nc);
}

static void save_json(const char *path, const NCState *st) {
    if (!path) return;
    size_t plen = strlen(path);
    char *tmp = (char *)malloc(plen + 32);
    if (!tmp) return;
    snprintf(tmp, plen + 32, "%s.tmp.%ld", path, (long)getpid());
    FILE *f = fopen(tmp, "w");
    if (!f) { free(tmp); return; }

    char prob[32];
    if (FAMILY == 'M') snprintf(prob, sizeof(prob), "M%d_%d", N, M);
    else snprintf(prob, sizeof(prob), "%c%d", FAMILY, N);

    fprintf(f, "{\"field\":2,\"problem\":\"%s\",\"family\":\"%c\",\"n\":%d,", prob, FAMILY, N);
    if (FAMILY == 'M') fprintf(f, "\"l\":%d,", M);
    else fprintf(f, "\"l\":null,");
    fprintf(f, "\"rank\":%d,\n\"u\":[", st->r);
    for (int t = 0; t < st->r; t++) {
        if (t) fprintf(f, ",");
        fprintf(f, "[");
        for (int i = 0; i < N; i++) fprintf(f, "%s%u", i ? "," : "", (st->u[t] >> i) & 1u);
        fprintf(f, "]");
    }
    fprintf(f, "],\n\"v\":[");
    for (int t = 0; t < st->r; t++) {
        if (t) fprintf(f, ",");
        fprintf(f, "[");
        for (int i = 0; i < N; i++) fprintf(f, "%s%u", i ? "," : "", (st->v[t] >> i) & 1u);
        fprintf(f, "]");
    }
    fprintf(f, "],\n\"w\":[");
    for (int t = 0; t < st->r; t++) {
        if (t) fprintf(f, ",");
        fprintf(f, "[");
        for (int i = 0; i < M; i++) fprintf(f, "%s%u", i ? "," : "", (st->w[t] >> i) & 1u);
        fprintf(f, "]");
    }
    fprintf(f, "]}\n");
    if (fflush(f) != 0 || fclose(f) != 0) {
        remove(tmp);
        free(tmp);
        return;
    }
    if (rename(tmp, path) != 0) remove(tmp);
    free(tmp);
}

static char MODE[16] = "hybrid";
static long long MAX_STEPS = 200000;
static int HAS_STEPS_ARG = 0;
static double MAX_SEC = 10.0;
static int HAS_SEC_ARG = 0;
static int NTHR = 32;
static int PLATEAU = 100000;
static int MAX_PLUS = 2;
static u64 BASE_SEED = 20261127ULL;
static const char *INIT_PATH = NULL;
static const char *OUT_PATH = NULL;
static NCState INIT_NC;
static CommState INIT_COMM;
static int HAS_INIT = 0;
static int INIT_IS_COMM = 0;

static pthread_mutex_t BMTX = PTHREAD_MUTEX_INITIALIZER;
static NCState GLOBAL_BEST;
static int GLOBAL_BEST_R = 999999;
static NCState G_POOL[64];
static u64 G_POOL_H[64];
static int G_POOL_N = 0;
static double T_START = 0.0;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

typedef struct {
    int tid;
    int best_r;
    long long steps_done;
    u64 distinct;
} WRes;

static inline void bloom_record(u64 *bloom, u64 h, u64 *distinct) {
    if (h == 0) h = 1;
    u32 b1 = (u32)(h & BLOOM_MASK);
    u32 b2 = (u32)((h >> BLOOM_BITS) & BLOOM_MASK);
    u64 m1 = 1ULL << (b1 & 63u);
    u64 m2 = 1ULL << (b2 & 63u);
    if (((bloom[b1 >> 6] & m1) == 0ULL) || ((bloom[b2 >> 6] & m2) == 0ULL)) {
        bloom[b1 >> 6] |= m1;
        bloom[b2 >> 6] |= m2;
        (*distinct)++;
    }
}

static void update_global_best(const NCState *cand, u64 h) {
    if (cand->r < __atomic_load_n(&GLOBAL_BEST_R, __ATOMIC_RELAXED)) {
        if (!verify_nc(cand)) {
            fprintf(stderr, "FATAL: verification failed!\n");
            exit(4);
        }
        pthread_mutex_lock(&BMTX);
        if (cand->r < GLOBAL_BEST_R) {
            GLOBAL_BEST = *cand;
            __atomic_store_n(&GLOBAL_BEST_R, cand->r, __ATOMIC_RELAXED);
            G_POOL[0] = *cand;
            G_POOL_H[0] = h;
            G_POOL_N = 1;
            if (OUT_PATH) save_json(OUT_PATH, &GLOBAL_BEST);
        }
        pthread_mutex_unlock(&BMTX);
    }
}

static void run_nc_loop(WRes *wr, NCState nc, u64 *rng, u64 *bloom, NMoveBuf *nmb, long long step_limit) {
    nc_reduce(&nc);
    int local_best = nc.r;
    if (local_best < wr->best_r) wr->best_r = local_best;
    u64 h0 = nc_hash(&nc);
    update_global_best(&nc, h0);
    pthread_mutex_lock(&BMTX);
    if (GLOBAL_BEST_R < local_best) {
        local_best = GLOBAL_BEST_R;
        nc = GLOBAL_BEST;
    }
    pthread_mutex_unlock(&BMTX);

    int my_max_plus = (wr->tid % 3 == 0) ? 1 : MAX_PLUS;
    int my_plus_prob = (wr->tid % 4 == 0) ? 20 : ((wr->tid % 4 == 1) ? 5 : 2);
    int since_best = 0;

    for (long long s = 0; s < step_limit; s++) {
        if ((s & 4095LL) == 0LL && now_sec() - T_START >= MAX_SEC) break;
        wr->steps_done++;

        int nm = nc_collect_moves(&nc, nmb);
        int do_plus = 0;
        if (nm == 0) {
            do_plus = 1;
        } else if (nc.r < local_best + my_max_plus) {
            int prob = (nc.r == local_best) ? my_plus_prob : 1;
            if ((int)rng_u32(rng, 1000) < prob) do_plus = 1;
        }

        if (do_plus && nc.r < local_best + my_max_plus) {
            nc_atomic_plus(&nc, rng);
        } else if (nm > 0) {
            nc_apply_flip(&nc, nmb->data[rng_u32(rng, (u32)nm)], rng);
        } else {
            since_best = PLATEAU;
        }

        u64 h = nc_hash(&nc);
        bloom_record(bloom, h, &wr->distinct);

        if (nc.r < local_best) {
            if (nc.r < wr->best_r) wr->best_r = nc.r;
            update_global_best(&nc, h);
            pthread_mutex_lock(&BMTX);
            local_best = GLOBAL_BEST_R;
            pthread_mutex_unlock(&BMTX);
            since_best = 0;
        } else if (nc.r == local_best) {
            if ((s & 127LL) == 0LL) {
                pthread_mutex_lock(&BMTX);
                if (local_best > GLOBAL_BEST_R) {
                    local_best = GLOBAL_BEST_R;
                    nc = GLOBAL_BEST;
                    since_best = 0;
                } else if (nc.r == GLOBAL_BEST_R && G_POOL_N < 64) {
                    int dup = 0;
                    for (int p = 0; p < G_POOL_N; p++) {
                        if (G_POOL_H[p] == h) { dup = 1; break; }
                    }
                    if (!dup) {
                        G_POOL[G_POOL_N] = nc;
                        G_POOL_H[G_POOL_N] = h;
                        G_POOL_N++;
                    }
                }
                pthread_mutex_unlock(&BMTX);
            }
            since_best++;
        } else {
            since_best++;
        }

        if (since_best >= PLATEAU) {
            pthread_mutex_lock(&BMTX);
            local_best = GLOBAL_BEST_R;
            if (G_POOL_N > 0) {
                int idx = (int)rng_u32(rng, (u32)G_POOL_N);
                nc = G_POOL[idx];
            } else {
                nc = GLOBAL_BEST;
            }
            pthread_mutex_unlock(&BMTX);
            since_best = 0;
        }
    }
}

static void *worker_fn(void *arg) {
    WRes *wr = (WRes *)arg;
    u64 rng = splitmix64(BASE_SEED ^ ((u64)(wr->tid + 1) * 0x9e3779b97f4a7c15ULL));
    u64 *bloom = (u64 *)calloc(BLOOM_WORDS, sizeof(u64));
    if (!bloom) { perror("calloc bloom"); exit(1); }
    CMoveBuf cmb;
    NMoveBuf nmb;
    cmovebuf_init(&cmb, 4096);
    nmovebuf_init(&nmb, 4096);

    wr->best_r = 999999;
    wr->steps_done = 0;
    wr->distinct = 0;

    int is_comm = !strcmp(MODE, "comm");
    int is_nc = !strcmp(MODE, "nc");
    int is_hybrid = !strcmp(MODE, "hybrid");

    int do_comm_phase = 0;
    int comm_from_init = 0;
    if (is_comm) {
        do_comm_phase = 1;
        comm_from_init = (HAS_INIT && INIT_IS_COMM);
    } else if (is_hybrid) {
        if (!HAS_INIT) {
            do_comm_phase = 1;
        } else if (INIT_IS_COMM) {
            do_comm_phase = 1;
            comm_from_init = 1;
        } else {
            // Non-commutative init: half threads cold comm->nc, half warm nc
            if (NTHR == 1 || (wr->tid % 2) == 1) {
                do_comm_phase = 0;
            } else {
                do_comm_phase = 1;
                comm_from_init = 0;
            }
        }
    }

    if (do_comm_phase) {
        CommState st, best_c;
        if (comm_from_init) st = INIT_COMM;
        else init_schoolbook_comm(&st);
        comm_reduce(&st);
        best_c = st;
        int br = comm_rank(&st);
        long long comm_steps = is_comm ? MAX_STEPS : (MAX_STEPS / 2);
        int no_imp = 0;
        for (long long s = 0; s < comm_steps; s++) {
            if ((s & 4095LL) == 0LL && now_sec() - T_START >= (is_hybrid ? MAX_SEC * 0.45 : MAX_SEC)) break;
            int r_now = comm_rank(&st);
            int allow_p1 = (r_now <= br + 1) && (no_imp > 150);
            comm_step(&st, &rng, allow_p1, &cmb);
            wr->steps_done++;
            bloom_record(bloom, comm_hash(&st), &wr->distinct);
            int r2 = comm_rank(&st);
            if (r2 < br) {
                best_c = st;
                br = r2;
                no_imp = 0;
                NCState tmp;
                comm_to_nc(&best_c, &tmp);
                if (tmp.r < wr->best_r) wr->best_r = tmp.r;
                update_global_best(&tmp, nc_hash(&tmp));
            } else {
                no_imp++;
                if (r2 > br + 2 || no_imp > 2500) {
                    st = best_c;
                    no_imp = 0;
                }
            }
        }
        NCState tmp;
        comm_to_nc(&best_c, &tmp);
        if (tmp.r < wr->best_r) wr->best_r = tmp.r;
        update_global_best(&tmp, nc_hash(&tmp));

        if (is_hybrid) {
            run_nc_loop(wr, tmp, &rng, bloom, &nmb, MAX_STEPS);
        }
    } else if (is_nc || is_hybrid) {
        NCState nc;
        if (HAS_INIT) nc = INIT_NC;
        else init_schoolbook_nc(&nc);
        run_nc_loop(wr, nc, &rng, bloom, &nmb, MAX_STEPS);
    }

    free(cmb.data);
    free(nmb.data);
    free(bloom);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <T|P|C|M> <n> [--l L] [--mode comm|nc|hybrid] [--steps N] [--sec S] [--threads T] [--init file] [--out best.json] [--seed S] [--plateau K]\n", argv[0]);
        return 1;
    }
    int arg_idx = 1;
    if (argv[1][0] == 'M' && strchr(argv[1], '_') != NULL) {
        const char *us = strchr(argv[1], '_');
        FAMILY = 'M';
        N = atoi(argv[1] + 1);
        L_ARG = atoi(us + 1);
        arg_idx = 2;
    } else {
        if (argc < 3) {
            fprintf(stderr, "usage: %s <T|P|C|M> <n> [--l L] [--mode comm|nc|hybrid] [--steps N] [--sec S] [--threads T] [--init file] [--out best.json] [--seed S] [--plateau K]\n", argv[0]);
            return 1;
        }
        FAMILY = argv[1][0];
        N = atoi(argv[2]);
        arg_idx = 3;
    }

    for (int i = arg_idx; i < argc; i++) {
        if (!strcmp(argv[i], "--mode") && i + 1 < argc) { snprintf(MODE, sizeof(MODE), "%s", argv[++i]); }
        else if (!strcmp(argv[i], "--steps") && i + 1 < argc) { MAX_STEPS = atoll(argv[++i]); HAS_STEPS_ARG = 1; }
        else if (!strcmp(argv[i], "--sec") && i + 1 < argc) { MAX_SEC = atof(argv[++i]); HAS_SEC_ARG = 1; }
        else if (!strcmp(argv[i], "--threads") && i + 1 < argc) NTHR = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--init") && i + 1 < argc) INIT_PATH = argv[++i];
        else if (!strcmp(argv[i], "--out") && i + 1 < argc) OUT_PATH = argv[++i];
        else if (!strcmp(argv[i], "--seed") && i + 1 < argc) BASE_SEED = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--plateau") && i + 1 < argc) PLATEAU = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--maxplus") && i + 1 < argc) MAX_PLUS = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--l") && i + 1 < argc) L_ARG = atoi(argv[++i]);
    }
    if (!HAS_STEPS_ARG && HAS_SEC_ARG) {
        MAX_STEPS = LLONG_MAX / 2;
    }
    if (NTHR < 1) NTHR = 1;
    if (PLATEAU < 1) PLATEAU = 1;
    if (N < 1 || N > MAXN) {
        fprintf(stderr, "ERROR: n=%d out of range [1, %d]\n", N, MAXN);
        return 2;
    }
    build_target();
    if (M < 1 || M > 32) {
        fprintf(stderr, "ERROR: output dim m=%d out of range [1, 32]\n", M);
        return 2;
    }

    if (INIT_PATH) {
        if (!load_init_nc(INIT_PATH, &INIT_NC)) {
            fprintf(stderr, "ERROR: init scheme %s failed verification!\n", INIT_PATH);
            return 2;
        }
        HAS_INIT = 1;
        INIT_IS_COMM = nc_to_comm(&INIT_NC, &INIT_COMM);
        if (!strcmp(MODE, "hybrid") && !INIT_IS_COMM) {
            fprintf(stderr, "[hybrid+init] non-commutative init: half threads cold comm->nc, half warm nc+atomic_plus\n");
            fflush(stderr);
        }
    }

    T_START = now_sec();
    pthread_t *th = (pthread_t *)calloc((size_t)NTHR, sizeof(pthread_t));
    WRes *wr = (WRes *)calloc((size_t)NTHR, sizeof(WRes));
    if (!th || !wr) { perror("calloc threads"); return 1; }
    for (int t = 0; t < NTHR; t++) {
        wr[t].tid = t;
        pthread_create(&th[t], NULL, worker_fn, &wr[t]);
    }
    long long tot_steps = 0;
    u64 tot_dist = 0;
    double sum_r = 0.0;
    for (int t = 0; t < NTHR; t++) {
        pthread_join(th[t], NULL);
        tot_steps += wr[t].steps_done;
        tot_dist += wr[t].distinct;
        sum_r += wr[t].best_r;
    }
    double dt = now_sec() - T_START;
    int ok = verify_nc(&GLOBAL_BEST);
    printf("{\"target\":\"%c%d\",\"mode\":\"%s\",\"threads\":%d,\"min_r\":%d,\"avg_r\":%.2f,"
           "\"steps\":%lld,\"distinct_sum\":%llu,\"pool\":%d,\"sec\":%.3f,\"verified\":%d}\n",
           FAMILY, N, MODE, NTHR, GLOBAL_BEST_R, sum_r / NTHR, tot_steps,
           (unsigned long long)tot_dist, G_POOL_N, dt, ok);
    free(th);
    free(wr);
    if (!ok) return 4;
    return 0;
}
