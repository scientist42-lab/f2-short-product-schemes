// Fast, mathematically rigorous u-only prefilter suite for F_2 tensors (d<=5, nb<=6, m<=7, R<=16).
// Tests independently and cumulatively:
//   (1) k=3 image-intersection linear cuts (both C-side and B-side across all C(2^d-1, 3) triples)
//   (2) Quotient decoupling cuts (slack=0 and slack=1 on C_a and B_a)
//   (3) Forced-subspace preimage cuts: tight |I(E)| == f_E / g_E / b_E / c_E -> V_t, W_t intersections,
//       dead/multiplicity bounds (m_u <= dim V_u, dim W_u), and tight-subspace span containment
//   (4) Full tensor linear relaxation: T in span_t (u_t (x) V_t (x) W_t)
//   (5) Slack-1 probing across all subspaces with |I(E)| == c_E + 1 or b_E + 1 (propagating V_pre / W_pre)
//
// Usage: prefilter_m67 TENSOR CODES R [--out-keep FILE] [--mode all|k3|forced|lin|probe] [--max-cases N]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef uint32_t u32;
typedef uint64_t u64;

static int D, NB, M, R, NA;
static int T[6][8]; // T[i][j] is m-bit mask over c

typedef struct { u64 lo, hi; } u128; // up to 128 bits for W subsets (2^7 = 128)
static inline u128 u128_and(u128 a, u128 b) { return (u128){a.lo & b.lo, a.hi & b.hi}; }
static inline int u128_pop(u128 a) { return __builtin_popcountll(a.lo) + __builtin_popcountll(a.hi); }
static inline int u128_eq(u128 a, u128 b) { return a.lo == b.lo && a.hi == b.hi; }
static inline void u128_set(u128 *a, int bit) {
    if (bit < 64) a->lo |= 1ULL << bit; else a->hi |= 1ULL << (bit - 64);
}
static inline int u128_get(u128 a, int bit) {
    return (bit < 64) ? (int)((a.lo >> bit) & 1ULL) : (int)((a.hi >> (bit - 64)) & 1ULL);
}

static int gf2_rank_u32(u32 *rows, int n) {
    int r = 0;
    for (int b = 31; b >= 0 && r < n; b--) {
        int p = -1;
        for (int i = r; i < n; i++) if ((rows[i] >> b) & 1u) { p = i; break; }
        if (p < 0) continue;
        u32 t = rows[r]; rows[r] = rows[p]; rows[p] = t;
        for (int i = 0; i < n; i++) if (i != r && ((rows[i] >> b) & 1u)) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

static int gf2_basis_u32(const u32 *in, int n, u32 *out) {
    u32 tmp[64];
    int k = 0;
    for (int i = 0; i < n; i++) {
        u32 v = in[i];
        for (int j = 0; j < k; j++) if ((v ^ tmp[j]) < v) v ^= tmp[j];
        if (v) {
            tmp[k++] = v;
            // keep sorted descending by MSB
            for (int j = k - 1; j > 0 && tmp[j] > tmp[j - 1]; j--) {
                u32 t = tmp[j]; tmp[j] = tmp[j - 1]; tmp[j - 1] = t;
            }
        }
    }
    for (int i = 0; i < k; i++) out[i] = tmp[i];
    return k;
}

static u64 span_mask64(const u32 *bas, int k) {
    u64 m = 1ULL; // {0}
    for (int i = 0; i < k; i++) {
        u64 nm = m;
        int b = (int)bas[i];
        for (int x = 0; x < (1 << NB); x++) if ((m >> x) & 1ULL) nm |= 1ULL << (x ^ b);
        m = nm;
    }
    return m;
}

static u128 span_mask128(const u32 *bas, int k) {
    u128 m = {1ULL, 0ULL}; // {0}
    for (int i = 0; i < k; i++) {
        u128 nm = m;
        int b = (int)bas[i];
        for (int x = 0; x < (1 << M); x++) if (u128_get(m, x)) u128_set(&nm, x ^ b);
        m = nm;
    }
    return m;
}

static int basis_from_mask64(u64 m, int *bas) {
    int k = 0;
    u64 cur = 1ULL;
    for (int x = 1; x < (1 << NB); x++) {
        if (((m >> x) & 1ULL) && !((cur >> x) & 1ULL)) {
            bas[k++] = x;
            u64 nc = cur;
            for (int y = 0; y < (1 << NB); y++) if ((cur >> y) & 1ULL) nc |= 1ULL << (y ^ x);
            cur = nc;
        }
    }
    return k;
}

static int basis_from_mask128(u128 m, int *bas) {
    int k = 0;
    u128 cur = {1ULL, 0ULL};
    for (int x = 1; x < (1 << M); x++) {
        if (u128_get(m, x) && !u128_get(cur, x)) {
            bas[k++] = x;
            u128 nc = cur;
            for (int y = 0; y < (1 << M); y++) if (u128_get(cur, y)) u128_set(&nc, y ^ x);
            cur = nc;
        }
    }
    return k;
}

static inline int dim_from_pop(int pop) {
    return __builtin_ctz((unsigned)pop);
}

// Slice info for dim 1
static int slice_rk[32];
static u64 slice_Bmask[32];
static u128 slice_Cmask[32];

// k=3 image-intersection cuts
typedef struct {
    int a1, a2, a3;
    int rhs; // rk1 + rk2 + rk3 - min(dim(C1&C2&C3), dim(B1&B2&B3))
    int dcap;
} K3Cut;
static K3Cut k3cuts[5000];
static int nk3 = 0;

// Quotient decoupling data (for slack-0 on dim-1 slices)
// For each a0 in 1..NA: orthogonal complement of C_{a0} (dim m - rk) and B_{a0} (dim nb - rk)
// Store dim-1 slice ranks of Q_C(a0) = T mod C_{a0} and Q_B(a0) = T mod B_{a0}
static int qC_srk[32][32]; // [a0][a] = rank of (T_a mod C_{a0})
static int qB_srk[32][32]; // [a0][a] = rank of (T_a mod B_{a0})

// Subspace info (all proper + full subspaces of F_2^D)
#define MAXE 400
typedef struct {
    int dim;
    int basis[5];
    u32 active_u_mask; // bit u set if u not orth to E
    int dimB, dimC, dimF, dimG;
    u64 Bmask;
    u128 Cmask;
    u32 Fbas[8]; int nF;
    u64 Gbas[8]; int nG;
    u64 Vpre[32];   // for each u active on E: bitmask of v in F2^NB with (u|E)(x)v in F_E
    u128 Wpre[32];  // for each u active on E: bitmask of w in F2^M  with (u|E)(x)w in G_E
} SubInfo;

static SubInfo subs[MAXE];
static int NS = 0;

static u64 FULLV;
static u128 FULLW;

static int in_span_u32(const u32 *bas, int k, u32 x) {
    for (int i = 0; i < k; i++) if ((x ^ bas[i]) < x) x ^= bas[i];
    return x == 0;
}

static int in_span_u64(const u64 *bas, int k, u64 x) {
    for (int i = 0; i < k; i++) if ((x ^ bas[i]) < x) x ^= bas[i];
    return x == 0;
}

static int gf2_basis_u64(const u64 *in, int n, u64 *out) {
    u64 tmp[64];
    int k = 0;
    for (int i = 0; i < n; i++) {
        u64 v = in[i];
        for (int j = 0; j < k; j++) if ((v ^ tmp[j]) < v) v ^= tmp[j];
        if (v) {
            tmp[k++] = v;
            for (int j = k - 1; j > 0 && tmp[j] > tmp[j - 1]; j--) {
                u64 t = tmp[j]; tmp[j] = tmp[j - 1]; tmp[j - 1] = t;
            }
        }
    }
    for (int i = 0; i < k; i++) out[i] = tmp[i];
    return k;
}

static void init_tensor_structures(void) {
    NA = (1 << D) - 1;
    FULLV = (NB == 6) ? ~0ULL : ((1ULL << (1 << NB)) - 1ULL);
    FULLW.lo = ~0ULL;
    FULLW.hi = (M == 7) ? ~0ULL : ((M == 6) ? 0ULL : ((1ULL << (1 << M)) - 1ULL));
    if (M < 6) { FULLW.lo = (1ULL << (1 << M)) - 1ULL; FULLW.hi = 0ULL; }

    // 1. Dim-1 slices
    for (int a = 1; a <= NA; a++) {
        u32 crows[8], bcols[8];
        for (int j = 0; j < NB; j++) {
            u32 val = 0;
            for (int i = 0; i < D; i++) if ((a >> i) & 1) val ^= (u32)T[i][j];
            crows[j] = val;
        }
        for (int c = 0; c < M; c++) {
            u32 col = 0;
            for (int j = 0; j < NB; j++) if ((crows[j] >> c) & 1u) col |= 1u << j;
            bcols[c] = col;
        }
        u32 cb[8], bb[8];
        int rc = gf2_basis_u32(crows, NB, cb);
        int rb = gf2_basis_u32(bcols, M, bb);
        slice_rk[a] = rc;
        slice_Cmask[a] = span_mask128(cb, rc);
        slice_Bmask[a] = span_mask64(bb, rb);

        // Quotient slice ranks: T_b mod C_a (rank of [T_b; C_a] - dim C_a)
        for (int b = 1; b <= NA; b++) {
            u32 mat[16];
            int n = 0;
            for (int i = 0; i < rc; i++) mat[n++] = cb[i];
            for (int j = 0; j < NB; j++) {
                u32 val = 0;
                for (int i = 0; i < D; i++) if ((b >> i) & 1) val ^= (u32)T[i][j];
                mat[n++] = val;
            }
            qC_srk[a][b] = gf2_rank_u32(mat, n) - rc;

            n = 0;
            for (int i = 0; i < rb; i++) mat[n++] = bb[i];
            for (int c = 0; c < M; c++) {
                u32 col = 0;
                for (int j = 0; j < NB; j++) {
                    int bit = 0;
                    for (int i = 0; i < D; i++) if ((b >> i) & 1) bit ^= (T[i][j] >> c) & 1;
                    if (bit) col |= 1u << j;
                }
                mat[n++] = col;
            }
            qB_srk[a][b] = gf2_rank_u32(mat, n) - rb;
        }
    }

    // 2. All k=3 cuts (all unordered triples a1 < a2 < a3)
    nk3 = 0;
    for (int a1 = 1; a1 <= NA; a1++) {
        for (int a2 = a1 + 1; a2 <= NA; a2++) {
            for (int a3 = a2 + 1; a3 <= NA; a3++) {
                u128 ic = u128_and(u128_and(slice_Cmask[a1], slice_Cmask[a2]), slice_Cmask[a3]);
                u64 ib = slice_Bmask[a1] & slice_Bmask[a2] & slice_Bmask[a3];
                int dc = dim_from_pop(u128_pop(ic));
                int db = dim_from_pop(__builtin_popcountll(ib));
                int dcap = (dc < db) ? dc : db;
                int minrk = slice_rk[a1];
                if (slice_rk[a2] < minrk) minrk = slice_rk[a2];
                if (slice_rk[a3] < minrk) minrk = slice_rk[a3];
                if (dcap < minrk) {
                    k3cuts[nk3].a1 = a1;
                    k3cuts[nk3].a2 = a2;
                    k3cuts[nk3].a3 = a3;
                    k3cuts[nk3].dcap = dcap;
                    k3cuts[nk3].rhs = slice_rk[a1] + slice_rk[a2] + slice_rk[a3] - dcap;
                    nk3++;
                }
            }
        }
    }

    // 3. Enumerate all nonempty subspaces of F_2^D
    u32 keys[512];
    int bas[512][5];
    int dims[512];
    int nk = 0;
    keys[nk] = 1u; dims[nk] = 0; nk++;
    for (int q = 0; q < nk; q++) {
        if (dims[q] >= D) continue;
        for (int x = 1; x <= NA; x++) {
            if ((keys[q] >> x) & 1u) continue;
            u32 nk2 = keys[q];
            for (int y = 0; y <= NA; y++) if ((keys[q] >> y) & 1u) nk2 |= 1u << (x ^ y);
            int dup = 0;
            for (int z = 0; z < nk; z++) if (keys[z] == nk2) { dup = 1; break; }
            if (dup) continue;
            keys[nk] = nk2;
            memcpy(bas[nk], bas[q], sizeof(int) * 5);
            bas[nk][dims[q]] = x;
            dims[nk] = dims[q] + 1;
            nk++;
        }
    }

    NS = 0;
    for (int q = 1; q < nk; q++) {
        SubInfo *S = &subs[NS++];
        S->dim = dims[q];
        memcpy(S->basis, bas[q], sizeof(int) * 5);
        S->active_u_mask = 0;
        for (int u = 1; u <= NA; u++) {
            int act = 0;
            for (int s = 0; s < S->dim; s++) if (__builtin_parity(u & S->basis[s])) { act = 1; break; }
            if (act) S->active_u_mask |= 1u << u;
        }
        // Build restricted slices RT[s][j]
        int RT[5][8];
        for (int s = 0; s < S->dim; s++) {
            for (int j = 0; j < NB; j++) {
                int val = 0;
                for (int i = 0; i < D; i++) if ((S->basis[s] >> i) & 1) val ^= T[i][j];
                RT[s][j] = val;
            }
        }
        // B_E and C_E
        u32 crows[64], bcols[64];
        int nc = 0, nb_cnt = 0;
        for (int s = 0; s < S->dim; s++) {
            for (int j = 0; j < NB; j++) crows[nc++] = (u32)RT[s][j];
            for (int c = 0; c < M; c++) {
                u32 col = 0;
                for (int j = 0; j < NB; j++) if ((RT[s][j] >> c) & 1) col |= 1u << j;
                bcols[nb_cnt++] = col;
            }
        }
        u32 cb[8], bb[8];
        S->dimC = gf2_basis_u32(crows, nc, cb);
        S->dimB = gf2_basis_u32(bcols, nb_cnt, bb);
        S->Cmask = span_mask128(cb, S->dimC);
        S->Bmask = span_mask64(bb, S->dimB);

        // F_E (M vectors of dim*NB <= 30 bits)
        u32 fvecs[8];
        for (int c = 0; c < M; c++) {
            u32 vec = 0;
            for (int s = 0; s < S->dim; s++) {
                u32 col = 0;
                for (int j = 0; j < NB; j++) if ((RT[s][j] >> c) & 1) col |= 1u << j;
                vec |= col << (s * NB);
            }
            fvecs[c] = vec;
        }
        S->nF = gf2_basis_u32(fvecs, M, S->Fbas);
        S->dimF = S->nF;

        // G_E (NB vectors of dim*M <= 35 bits)
        u64 gvecs[8];
        for (int j = 0; j < NB; j++) {
            u64 vec = 0;
            for (int s = 0; s < S->dim; s++) vec |= ((u64)RT[s][j]) << (s * M);
            gvecs[j] = vec;
        }
        S->nG = gf2_basis_u64(gvecs, NB, S->Gbas);
        S->dimG = S->nG;

        // Precompute Vpre[u] and Wpre[u] for every u active on E
        for (int u = 1; u <= NA; u++) {
            if (!((S->active_u_mask >> u) & 1u)) {
                S->Vpre[u] = FULLV;
                S->Wpre[u] = FULLW;
                continue;
            }
            // u_E pattern
            int upat = 0;
            for (int s = 0; s < S->dim; s++) if (__builtin_parity(u & S->basis[s])) upat |= 1 << s;
            u64 vm = 1ULL; // 0 is always in preimage
            for (int v = 1; v < (1 << NB); v++) {
                u32 x = 0;
                for (int s = 0; s < S->dim; s++) if ((upat >> s) & 1) x |= ((u32)v) << (s * NB);
                if (in_span_u32(S->Fbas, S->nF, x)) vm |= 1ULL << v;
            }
            S->Vpre[u] = vm;

            u128 wm = {1ULL, 0ULL};
            for (int w = 1; w < (1 << M); w++) {
                u64 x = 0;
                for (int s = 0; s < S->dim; s++) if ((upat >> s) & 1) x |= ((u64)w) << (s * M);
                if (in_span_u64(S->Gbas, S->nG, x)) u128_set(&wm, w);
            }
            S->Wpre[u] = wm;
        }
    }
}

// 256-bit vector for full tensor linear relaxation (5*6*7 = 210 <= 256 bits)
typedef struct { u64 w[4]; } v256;
static inline void v256_xor(v256 *a, const v256 *b) {
    a->w[0] ^= b->w[0]; a->w[1] ^= b->w[1]; a->w[2] ^= b->w[2]; a->w[3] ^= b->w[3];
}
static inline int v256_msb(const v256 *a) {
    for (int i = 3; i >= 0; i--) if (a->w[i]) return i * 64 + (63 - __builtin_clzll(a->w[i]));
    return -1;
}
static inline void v256_set(v256 *a, int bit) { a->w[bit >> 6] |= 1ULL << (bit & 63); }

static v256 TGT_TENSOR;
static void init_target_tensor(void) {
    memset(&TGT_TENSOR, 0, sizeof(TGT_TENSOR));
    for (int i = 0; i < D; i++)
        for (int j = 0; j < NB; j++)
            for (int c = 0; c < M; c++)
                if ((T[i][j] >> c) & 1) v256_set(&TGT_TENSOR, (i * NB + j) * M + c);
}

static int check_linear(const int *clsU, int ncls, const u64 *V, const u128 *W) {
    v256 piv[256];
    uint8_t has[256];
    memset(has, 0, sizeof(has));

    for (int ci = 0; ci < ncls; ci++) {
        int u = clsU[ci];
        int vb[8], wb[8];
        int nv = basis_from_mask64(V[ci], vb);
        int nw = basis_from_mask128(W[ci], wb);
        for (int iv = 0; iv < nv; iv++) {
            int bv = vb[iv];
            for (int iw = 0; iw < nw; iw++) {
                int bw = wb[iw];
                v256 col;
                memset(&col, 0, sizeof(col));
                for (int i = 0; i < D; i++) {
                    if (!((u >> i) & 1)) continue;
                    for (int j = 0; j < NB; j++) {
                        if (!((bv >> j) & 1)) continue;
                        int base = (i * NB + j) * M;
                        for (int c = 0; c < M; c++)
                            if ((bw >> c) & 1) v256_set(&col, base + c);
                    }
                }
                int h;
                while ((h = v256_msb(&col)) >= 0) {
                    if (has[h]) v256_xor(&col, &piv[h]);
                    else { piv[h] = col; has[h] = 1; break; }
                }
            }
        }
    }
    v256 tgt = TGT_TENSOR;
    int h;
    while ((h = v256_msb(&tgt)) >= 0) {
        if (!has[h]) return 0;
        v256_xor(&tgt, &piv[h]);
    }
    return 1;
}

// Check if tight subspace E's F_E is contained in span_{u active} (u|E) (x) V[u]
// and G_E is contained in span_{u active} (u|E) (x) W[u]
static int check_tight_spans(const int *clsU, const int *clsCnt, int ncls, const u64 *V, const u128 *W, const int *kE) {
    for (int e = 0; e < NS; e++) {
        const SubInfo *S = &subs[e];
        if (kE[e] == S->dimF) {
            u32 piv[32]; int np = 0;
            for (int ci = 0; ci < ncls; ci++) {
                int u = clsU[ci];
                if (!((S->active_u_mask >> u) & 1u)) continue;
                int dimv = dim_from_pop(__builtin_popcountll(V[ci]));
                if (dimv < clsCnt[ci]) return 0; // multiplicity exceeds forced V-dim!
                int upat = 0;
                for (int s = 0; s < S->dim; s++) if (__builtin_parity(u & S->basis[s])) upat |= 1 << s;
                int vb[8]; int nv = basis_from_mask64(V[ci], vb);
                for (int iv = 0; iv < nv; iv++) {
                    u32 x = 0;
                    for (int s = 0; s < S->dim; s++) if ((upat >> s) & 1) x |= ((u32)vb[iv]) << (s * NB);
                    for (int j = 0; j < np; j++) if ((x ^ piv[j]) < x) x ^= piv[j];
                    if (x) {
                        piv[np++] = x;
                        for (int j = np - 1; j > 0 && piv[j] > piv[j - 1]; j--) { u32 t = piv[j]; piv[j] = piv[j - 1]; piv[j - 1] = t; }
                    }
                }
            }
            for (int f = 0; f < S->nF; f++) if (!in_span_u32(piv, np, S->Fbas[f])) return 0;
        }
        if (kE[e] == S->dimG) {
            u64 piv[40]; int np = 0;
            for (int ci = 0; ci < ncls; ci++) {
                int u = clsU[ci];
                if (!((S->active_u_mask >> u) & 1u)) continue;
                int dimw = dim_from_pop(u128_pop(W[ci]));
                if (dimw < clsCnt[ci]) return 0; // multiplicity exceeds forced W-dim!
                int upat = 0;
                for (int s = 0; s < S->dim; s++) if (__builtin_parity(u & S->basis[s])) upat |= 1 << s;
                int wb[8]; int nw = basis_from_mask128(W[ci], wb);
                for (int iw = 0; iw < nw; iw++) {
                    u64 x = 0;
                    for (int s = 0; s < S->dim; s++) if ((upat >> s) & 1) x |= ((u64)wb[iw]) << (s * M);
                    for (int j = 0; j < np; j++) if ((x ^ piv[j]) < x) x ^= piv[j];
                    if (x) {
                        piv[np++] = x;
                        for (int j = np - 1; j > 0 && piv[j] > piv[j - 1]; j--) { u64 t = piv[j]; piv[j] = piv[j - 1]; piv[j - 1] = t; }
                    }
                }
            }
            for (int g = 0; g < S->nG; g++) if (!in_span_u64(piv, np, S->Gbas[g])) return 0;
        }
    }
    return 1;
}

typedef struct {
    int kill_k3;
    int kill_quot;
    int kill_forced;
    int kill_lin;
    int kill_probe;
} Verdict;

static Verdict evaluate_case(const int *us, int run_lin, int run_probe) {
    Verdict res = {0, 0, 0, 0, 0};

    // Group distinct u classes
    int u_sorted[16];
    memcpy(u_sorted, us, sizeof(int) * R);
    for (int i = 1; i < R; i++) {
        int x = u_sorted[i], j = i - 1;
        while (j >= 0 && u_sorted[j] > x) { u_sorted[j + 1] = u_sorted[j]; j--; }
        u_sorted[j + 1] = x;
    }
    int clsU[16], clsCnt[16], ncls = 0;
    for (int t = 0; t < R; t++) {
        if (t > 0 && u_sorted[t] == u_sorted[t - 1]) clsCnt[ncls - 1]++;
        else { clsU[ncls] = u_sorted[t]; clsCnt[ncls] = 1; ncls++; }
    }

    // Active bitmasks over products 0..R-1 for each dim-1 slice a in 1..NA
    u32 act1[32];
    int N1[32];
    for (int a = 1; a <= NA; a++) {
        u32 m = 0;
        for (int t = 0; t < R; t++) if (__builtin_parity(u_sorted[t] & a)) m |= 1u << t;
        act1[a] = m;
        N1[a] = __builtin_popcount(m);
    }

    // (1) k=3 image-intersection cuts
    for (int i = 0; i < nk3; i++) {
        const K3Cut *c = &k3cuts[i];
        int s123 = __builtin_popcount(act1[c->a1] & act1[c->a2] & act1[c->a3]);
        if (N1[c->a1] + N1[c->a2] + N1[c->a3] - s123 < c->rhs) {
            res.kill_k3 = 1;
            break;
        }
    }

    // (2) Quotient decoupling cuts (slack=0 on C_a and B_a)
    for (int a0 = 1; a0 <= NA && !res.kill_quot; a0++) {
        if (N1[a0] != slice_rk[a0]) continue;
        u32 rem_mask = ((1u << R) - 1u) ^ act1[a0]; // terms with u_t(a0) = 0
        for (int b = 1; b <= NA; b++) {
            int nb_rem = __builtin_popcount(act1[b] & rem_mask);
            if (nb_rem < qC_srk[a0][b] || nb_rem < qB_srk[a0][b]) {
                res.kill_quot = 1;
                break;
            }
        }
    }

    // (3) Forced subspace intersections (V_pre, W_pre, B_E, C_E) + dead/multiplicity + tight-span
    int kE[MAXE];
    u64 V[16];
    u128 W[16];
    for (int ci = 0; ci < ncls; ci++) { V[ci] = FULLV; W[ci] = FULLW; }

    int tight_touched_V[16] = {0}, tight_touched_W[16] = {0};
    for (int e = 0; e < NS; e++) {
        const SubInfo *S = &subs[e];
        int k = 0;
        for (int ci = 0; ci < ncls; ci++) if ((S->active_u_mask >> clsU[ci]) & 1u) k += clsCnt[ci];
        kE[e] = k;
        if (k < S->dimF || k < S->dimG) { res.kill_forced = 1; return res; }
        if (k == S->dimF) {
            for (int ci = 0; ci < ncls; ci++) if ((S->active_u_mask >> clsU[ci]) & 1u) {
                V[ci] &= S->Vpre[clsU[ci]];
                tight_touched_V[ci] = 1;
            }
        }
        if (k == S->dimG) {
            for (int ci = 0; ci < ncls; ci++) if ((S->active_u_mask >> clsU[ci]) & 1u) {
                W[ci] = u128_and(W[ci], S->Wpre[clsU[ci]]);
                tight_touched_W[ci] = 1;
            }
        }
        if (k == S->dimB || k == S->dimC) {
            for (int ci = 0; ci < ncls; ci++) if ((S->active_u_mask >> clsU[ci]) & 1u) {
                V[ci] &= S->Bmask;
                W[ci] = u128_and(W[ci], S->Cmask);
                if (k == S->dimB) tight_touched_V[ci] = 1;
                if (k == S->dimC) tight_touched_W[ci] = 1;
            }
        }
    }
    for (int ci = 0; ci < ncls; ci++) {
        int dv = dim_from_pop(__builtin_popcountll(V[ci]));
        int dw = dim_from_pop(u128_pop(W[ci]));
        if (tight_touched_V[ci] && dv < clsCnt[ci]) { res.kill_forced = 1; return res; }
        if (tight_touched_W[ci] && dw < clsCnt[ci]) { res.kill_forced = 1; return res; }
        if (dv == 0 || dw == 0) {
            // Note: only if touched by a tight constraint can we forbid v=0 / w=0 directly,
            // EXCEPT if V[ci]=={0} it WAS touched (initially FULLV has dim NB>0)
            res.kill_forced = 1; return res;
        }
    }
    if (!check_tight_spans(clsU, clsCnt, ncls, V, W, kE)) {
        res.kill_forced = 1; return res;
    }

    if (!run_lin) return res;

    // (4) Full tensor linear relaxation
    if (!check_linear(clsU, ncls, V, W)) {
        res.kill_lin = 1;
        return res;
    }

    if (!run_probe) return res;

    // (5) Slack-1 probing across subspaces with kE == dimC + 1 or kE == dimB + 1
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int e = 0; e < NS; e++) {
            const SubInfo *S = &subs[e];
            // Case A: kE == dimC + 1 -> either all w in C_E OR all v in V_pre[E][u]
            if (kE[e] == S->dimC + 1) {
                // Only useful if it could actually shrink V or W
                int shrinkW = 0, shrinkV = 0;
                u64 Va[16]; u128 Wa[16];
                memcpy(Va, V, sizeof(u64) * ncls);
                memcpy(Wa, W, sizeof(u128) * ncls);
                for (int ci = 0; ci < ncls; ci++) if ((S->active_u_mask >> clsU[ci]) & 1u) {
                    Wa[ci] = u128_and(W[ci], S->Cmask);
                    if (!u128_eq(Wa[ci], W[ci])) shrinkW = 1;
                    Va[ci] = V[ci] & S->Vpre[clsU[ci]];
                    if (Va[ci] != V[ci]) shrinkV = 1;
                }
                if (shrinkW || shrinkV) {
                    int okW = 1, okV = 1;
                    if (shrinkW) {
                        for (int ci = 0; ci < ncls; ci++)
                            if (tight_touched_W[ci] && dim_from_pop(u128_pop(Wa[ci])) < clsCnt[ci]) { okW = 0; break; }
                        if (okW) okW = check_tight_spans(clsU, clsCnt, ncls, V, Wa, kE) && check_linear(clsU, ncls, V, Wa);
                    }
                    if (shrinkV) {
                        for (int ci = 0; ci < ncls; ci++)
                            if (tight_touched_V[ci] && dim_from_pop(__builtin_popcountll(Va[ci])) < clsCnt[ci]) { okV = 0; break; }
                        if (okV) okV = check_tight_spans(clsU, clsCnt, ncls, Va, W, kE) && check_linear(clsU, ncls, Va, W);
                    }
                    if (!okW && !okV) { res.kill_probe = 1; return res; }
                    if (okW && !okV && shrinkW) { memcpy(W, Wa, sizeof(u128) * ncls); changed = 1; }
                    if (okV && !okW && shrinkV) { memcpy(V, Va, sizeof(u64) * ncls); changed = 1; }
                }
            }
            // Case B: kE == dimB + 1 -> either all v in B_E OR all w in W_pre[E][u]
            if (kE[e] == S->dimB + 1) {
                int shrinkV = 0, shrinkW = 0;
                u64 Va[16]; u128 Wa[16];
                memcpy(Va, V, sizeof(u64) * ncls);
                memcpy(Wa, W, sizeof(u128) * ncls);
                for (int ci = 0; ci < ncls; ci++) if ((S->active_u_mask >> clsU[ci]) & 1u) {
                    Va[ci] = V[ci] & S->Bmask;
                    if (Va[ci] != V[ci]) shrinkV = 1;
                    Wa[ci] = u128_and(W[ci], S->Wpre[clsU[ci]]);
                    if (!u128_eq(Wa[ci], W[ci])) shrinkW = 1;
                }
                if (shrinkV || shrinkW) {
                    int okV = 1, okW = 1;
                    if (shrinkV) {
                        for (int ci = 0; ci < ncls; ci++)
                            if (tight_touched_V[ci] && dim_from_pop(__builtin_popcountll(Va[ci])) < clsCnt[ci]) { okV = 0; break; }
                        if (okV) okV = check_tight_spans(clsU, clsCnt, ncls, Va, W, kE) && check_linear(clsU, ncls, Va, W);
                    }
                    if (shrinkW) {
                        for (int ci = 0; ci < ncls; ci++)
                            if (tight_touched_W[ci] && dim_from_pop(u128_pop(Wa[ci])) < clsCnt[ci]) { okW = 0; break; }
                        if (okW) okW = check_tight_spans(clsU, clsCnt, ncls, V, Wa, kE) && check_linear(clsU, ncls, V, Wa);
                    }
                    if (!okV && !okW) { res.kill_probe = 1; return res; }
                    if (okV && !okW && shrinkV) { memcpy(V, Va, sizeof(u64) * ncls); changed = 1; }
                    if (okW && !okV && shrinkW) { memcpy(W, Wa, sizeof(u128) * ncls); changed = 1; }
                }
            }
        }
    }
    return res;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s TENSOR CODES R [--lin] [--probe] [--max N] [--out-keep FILE] [--shard S NSH]\n", argv[0]);
        return 2;
    }
    FILE *ft = fopen(argv[1], "r");
    if (!ft || fscanf(ft, "%d %d %d", &D, &NB, &M) != 3) return 2;
    for (int i = 0; i < D; i++)
        for (int j = 0; j < NB; j++)
            if (fscanf(ft, "%d", &T[i][j]) != 1) return 2;
    fclose(ft);
    R = atoi(argv[3]);

    int run_lin = 0, run_probe = 0;
    long long max_cases = -1;
    const char *out_keep = NULL;
    int shard = 0, nsh = 1;
    for (int i = 4; i < argc; i++) {
        if (strcmp(argv[i], "--lin") == 0) run_lin = 1;
        else if (strcmp(argv[i], "--probe") == 0) { run_lin = 1; run_probe = 1; }
        else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
            const char *m = argv[++i];
            if (strcmp(m, "fast") == 0 || strcmp(m, "forced") == 0) { run_lin = 0; run_probe = 0; }
            else if (strcmp(m, "lin") == 0) { run_lin = 1; run_probe = 0; }
            else if (strcmp(m, "probe") == 0 || strcmp(m, "all") == 0) { run_lin = 1; run_probe = 1; }
            else { fprintf(stderr, "Unknown --mode value: %s\n", m); return 2; }
        }
        else if (strcmp(argv[i], "--max") == 0 && i + 1 < argc) max_cases = atoll(argv[++i]);
        else if (strcmp(argv[i], "--out-keep") == 0 && i + 1 < argc) out_keep = argv[++i];
        else if (strcmp(argv[i], "--shard") == 0 && i + 2 < argc) { shard = atoi(argv[++i]); nsh = atoi(argv[++i]); }
        else { fprintf(stderr, "Unknown CLI argument: %s\n", argv[i]); return 2; }
    }

    init_tensor_structures();
    init_target_tensor();

    FILE *fc = fopen(argv[2], "r");
    if (!fc) { perror("fopen codes"); return 2; }
    FILE *fk = out_keep ? fopen(out_keep, "w") : NULL;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    long long total = 0, c_k3 = 0, c_quot = 0, c_forced = 0, c_lin = 0, c_probe = 0, c_any = 0, c_keep = 0;
    long long line_idx = 0;
    char line[512];
    int us[16];
    while (fgets(line, sizeof line, fc)) {
        int n = 0; char *p = line, *e2;
        while (1) {
            long x = strtol(p, &e2, 10);
            if (e2 == p) break;
            if (n < 16) us[n] = (int)x;
            n++; p = e2;
        }
        if (n == 0) continue;
        if (n != R) { fprintf(stderr, "bad line len %d != %d\n", n, R); return 2; }
        long long cur = line_idx++;
        if (max_cases >= 0 && cur >= max_cases) break;
        if (cur % nsh != shard) continue;

        total++;
        Verdict v = evaluate_case(us, run_lin, run_probe);
        if (v.kill_k3) c_k3++;
        if (v.kill_quot) c_quot++;
        if (v.kill_forced) c_forced++;
        if (v.kill_lin) c_lin++;
        if (v.kill_probe) c_probe++;
        int killed = v.kill_k3 || v.kill_quot || v.kill_forced || v.kill_lin || v.kill_probe;
        if (killed) c_any++;
        else {
            c_keep++;
            if (fk) fputs(line, fk);
        }
    }
    fclose(fc);
    if (fk) fclose(fk);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;

    printf("{\"tensor\":\"%s\",\"R\":%d,\"nk3_cuts\":%d,\"nsub\":%d,\"shard\":%d,\"nsh\":%d,\"total\":%lld,"
           "\"kill_k3\":%lld,\"kill_quot\":%lld,\"kill_forced\":%lld,\"kill_lin\":%lld,\"kill_probe\":%lld,"
           "\"kill_any\":%lld,\"keep\":%lld,\"s\":%.4f}\n",
           argv[1], R, nk3, NS, shard, nsh, total, c_k3, c_quot, c_forced, c_lin, c_probe, c_any, c_keep, dt);
    return 0;
}
