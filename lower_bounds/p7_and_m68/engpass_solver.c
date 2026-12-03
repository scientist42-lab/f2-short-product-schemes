// High-performance C Filter + Exact Completion Solver combining ALL winning Runde-11 mechanisms:
//   Stage 1 (Filter: --mode filter):
//     - Exact singleton + Rado (both W and V sides)
//     - Fixed-point peeling + span check + tight 2D relative quotient
//     - bimatrix_nash #1: non-tight slice projection (both W and V sides)
//     - deterministic_factoring_l34 #1: V <-> W ping-pong peeling on ALL slices!
//   Stage 2 (Exact v-Completion: --mode solve):
//     - integer_factorization #1 + discrete_logarithm #2: dynamic ancestor annihilator
//       projection P^T T(a) + dynamic W_t intersection + rank-1 residual forcing!
//     - discrete_logarithm #3: K_a kernel cancellation (delta_a = 0, delta_a = 1 pairing, general rk <= delta_a)!
//     - Exact leaf F2 linear solver for (w_1..w_r) + independent direct tensor verification on every SAT!
//
// Usage:
//   engpass_solver <tens_file> <cases_file> --mode filter|solve [--out-survivors <file>]
//                  [--maxnodes N] [--limit K] [--shard k/n] [--inject-bug 0|1|2] [--quiet]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef unsigned __int128 u128;

static inline int ctz128(u128 x) {
    u64 lo = (u64)x;
    return lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll((u64)(x >> 64)));
}
static inline int popcnt128(u128 x) {
    return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64));
}

static int D, NB, M, NA;
static u16 Tmat[8][8]; // Tmat[i][j] = M-bit mask in F2^M

typedef struct { u16 piv[16]; int dim; } Sub;
static inline void sub_zero(Sub *s) { memset(s, 0, sizeof(Sub)); }
static inline int par(int x) { return __builtin_parity(x); }

static inline int sub_add_rref(Sub *s, u16 v, int K) {
    for (int b = K - 1; b >= 0 && v; b--) if ((v >> b) & 1) {
        if (s->piv[b]) v ^= s->piv[b];
        else {
            for (int c = b - 1; c >= 0; c--) if (((v >> c) & 1) && s->piv[c]) v ^= s->piv[c];
            for (int c = b + 1; c < K; c++) if (s->piv[c] && ((s->piv[c] >> b) & 1)) s->piv[c] ^= v;
            s->piv[b] = v; s->dim++; return 1;
        }
    }
    return 0;
}
static inline int sub_add_ech(u16 *piv, u16 v) {
    while (v) { int b = 31 - __builtin_clz((u32)v); if (!piv[b]) { piv[b] = v; return 1; } v ^= piv[b]; }
    return 0;
}
static inline int sub_contains(const Sub *s, u16 v) {
    while (v) { int b = 31 - __builtin_clz((u32)v); if (!s->piv[b]) return 0; v ^= s->piv[b]; }
    return 1;
}
static inline int sub_merge_rref(Sub *dst, const Sub *src, int K) {
    int ch = 0;
    for (int b = 0; b < K; b++) if (src->piv[b]) ch |= sub_add_rref(dst, src->piv[b], K);
    return ch;
}
static void sub_ortho(const Sub *s, Sub *out, int K) {
    sub_zero(out);
    for (int f = 0; f < K; f++) {
        if (s->piv[f]) continue;
        u16 v = (u16)(1u << f);
        for (int p = 0; p < K; p++) if (s->piv[p] && ((s->piv[p] >> f) & 1)) v |= (u16)(1u << p);
        sub_add_rref(out, v, K);
    }
}
static int sub_primal_basis(const Sub *ann, u16 *vecs, int K) {
    int n = 0;
    for (int f = 0; f < K; f++) {
        if (ann->piv[f]) continue;
        u16 v = (u16)(1u << f);
        for (int p = 0; p < K; p++) if (ann->piv[p] && ((ann->piv[p] >> f) & 1)) v |= (u16)(1u << p);
        vecs[n++] = v;
    }
    return n;
}

// Per-slice precomputed data
static u16 sl_rows[256][8];   // sl_rows[a][j] in F2^M (row j of T(a), j=0..NB-1)
static u16 sl_cols[256][16];  // sl_cols[a][q] in F2^NB (col q of T(a), q=0..M-1)
static Sub sl_row[256], sl_row_ann[256]; // rowspace in F2^M and its annihilator
static Sub sl_col[256], sl_col_ann[256]; // colspace in F2^NB and its annihilator (= left kernel K_a!)
static int sl_rk[256];
static u16 sl_row_vecs[256][16], sl_col_vecs[256][16];
static u16 sl_Ka[256][8];     // left kernel basis K_a subset F2^NB (dim = NB - sl_rk[a])
static int sl_dKa[256];

static void precompute_slices(void) {
    NA = (1 << D) - 1;
    for (int a = 1; a <= NA; a++) {
        for (int j = 0; j < NB; j++) {
            u16 v = 0;
            for (int i = 0; i < D; i++) if ((a >> i) & 1) v ^= Tmat[i][j];
            sl_rows[a][j] = v;
        }
        sub_zero(&sl_row[a]);
        for (int j = 0; j < NB; j++) sub_add_rref(&sl_row[a], sl_rows[a][j], M);
        sl_rk[a] = sl_row[a].dim;
        sub_ortho(&sl_row[a], &sl_row_ann[a], M);
        int k = 0;
        for (int b = 0; b < M; b++) if (sl_row[a].piv[b]) sl_row_vecs[a][k++] = sl_row[a].piv[b];

        sub_zero(&sl_col[a]);
        for (int q = 0; q < M; q++) {
            u16 col = 0;
            for (int j = 0; j < NB; j++) if ((sl_rows[a][j] >> q) & 1) col |= (u16)(1u << j);
            sl_cols[a][q] = col;
            sub_add_rref(&sl_col[a], col, NB);
        }
        sub_ortho(&sl_col[a], &sl_col_ann[a], NB);
        k = 0;
        for (int b = 0; b < NB; b++) if (sl_col[a].piv[b]) sl_col_vecs[a][k++] = sl_col[a].piv[b];

        // K_a = sl_col_ann[a] (vectors b in F2^NB with b^T T(a) = 0!)
        sl_dKa[a] = 0;
        for (int b = 0; b < NB; b++) if (sl_col_ann[a].piv[b]) sl_Ka[a][sl_dKa[a]++] = sl_col_ann[a].piv[b];
    }
}

static inline u16 apply_Ta_left(int a, u16 p) {
    // p^T T(a) in F2^M
    u16 res = 0;
    for (int j = 0; j < NB; j++) if ((p >> j) & 1) res ^= sl_rows[a][j];
    return res;
}
static inline u16 apply_Ta_right(int a, u16 qvec) {
    // T(a) qvec in F2^NB
    u16 res = 0;
    for (int q = 0; q < M; q++) if ((qvec >> q) & 1) res ^= sl_cols[a][q];
    return res;
}

// ---- Stage 1: Unified Filter (exact + peel + bimatrix_nash #1 + V<->W ping-pong) ----
// Returns:
//   0 = survived (stores tightened wann[0..nu-1], vann[0..nu-1] and m_eff if pointers provided!)
//   1 = killed by singleton/rado (classic)
//   2 = killed by peel/span
//   3 = killed by bimatrix_nash #1 (non-tight projection)
//   4 = killed by V<->W ping-pong peeling!
static int filter_case(const int *uniq, const int *cnt_in, int nu, int inject_bug,
                       Sub *wann_out, Sub *vann_out) {
    int m[32];
    Sub wann[32], vann[32];
    for (int i = 0; i < nu; i++) { m[i] = cnt_in[i]; sub_zero(&wann[i]); sub_zero(&vann[i]); }

    // Pass 0: check basic 1D ranks and classic tight intersection
    int tight_init[256], ntight0 = 0;
    for (int a = 1; a <= NA; a++) {
        int act = 0;
        for (int i = 0; i < nu; i++) if (par(uniq[i] & a)) act += m[i];
        int rk = sl_rk[a];
        if (act < rk) return 1;
        int thresh = rk + (inject_bug == 2 ? 1 : 0);
        if (act == thresh) tight_init[ntight0++] = a;
    }
    for (int ti = 0; ti < ntight0; ti++) {
        int a = tight_init[ti];
        for (int i = 0; i < nu; i++) if (par(uniq[i] & a)) {
            sub_merge_rref(&wann[i], &sl_row_ann[a], M);
            sub_merge_rref(&vann[i], &sl_col_ann[a], NB);
        }
    }
    for (int i = 0; i < nu; i++) {
        int dw = M - wann[i].dim, dv = NB - vann[i].dim;
        int need = m[i] + (inject_bug == 1 ? 1 : 0);
        // Check on slices where i is tight
        for (int ti = 0; ti < ntight0; ti++) if (par(uniq[i] & tight_init[ti])) {
            if (dw < need || dv < need) return 1;
            break;
        }
    }
    // Classic Rado on initial tight slices
    u16 wb[32][16], vb[32][16]; int wdim[32], vdim[32];
    for (int i = 0; i < nu; i++) {
        wdim[i] = sub_primal_basis(&wann[i], wb[i], M);
        vdim[i] = sub_primal_basis(&vann[i], vb[i], NB);
    }
    for (int ti = 0; ti < ntight0; ti++) {
        int a = tight_init[ti];
        int Z[32], nz = 0;
        for (int i = 0; i < nu; i++) if (par(uniq[i] & a)) Z[nz++] = i;
        if (nz <= 10) {
            u32 lim = 1u << nz;
            for (u32 mask = 3; mask < lim; mask++) {
                if ((mask & (mask - 1)) == 0) continue;
                int req = 0, dw = 0, dv = 0; u16 pw[16] = {0}, pv[16] = {0};
                for (int j = 0; j < nz; j++) if ((mask >> j) & 1) {
                    int idx = Z[j]; req += m[idx];
                    for (int q = 0; q < wdim[idx]; q++) dw += sub_add_ech(pw, wb[idx][q]);
                    for (int q = 0; q < vdim[idx]; q++) dv += sub_add_ech(pv, vb[idx][q]);
                }
                if (dw < req || dv < req) return 1;
            }
        }
    }

    // Fixed-point loop combining:
    //  (A) Multiplicity capping + tight peeling + span check (both sides)
    //  (B) bimatrix_nash #1: non-tight slice projection (both W and V sides)
    //  (C) V <-> W ping-pong peeling (deterministic_factoring_l34 #1)
    int changed = 1, iter = 0;
    while (changed && iter < 20) {
        changed = 0; iter++;
        for (int i = 0; i < nu; i++) {
            wdim[i] = sub_primal_basis(&wann[i], wb[i], M);
            vdim[i] = sub_primal_basis(&vann[i], vb[i], NB);
            int cap = wdim[i] < vdim[i] ? wdim[i] : vdim[i];
            if (m[i] > cap) { m[i] = cap; changed = 1; }
        }

        // (A) Standard 1D tight + span + Rado
        for (int a = 1; a <= NA; a++) {
            int act = 0;
            for (int i = 0; i < nu; i++) if (m[i] > 0 && par(uniq[i] & a)) act += m[i];
            if (act < sl_rk[a]) return 2;
            if (act == sl_rk[a] + (inject_bug == 2 ? 1 : 0)) {
                for (int i = 0; i < nu; i++) if (m[i] > 0 && par(uniq[i] & a)) {
                    changed |= sub_merge_rref(&wann[i], &sl_row_ann[a], M);
                    changed |= sub_merge_rref(&vann[i], &sl_col_ann[a], NB);
                }
            }
            // Span check (both W and V)
            Sub wsum, vsum; sub_zero(&wsum); sub_zero(&vsum);
            for (int i = 0; i < nu; i++) if (m[i] > 0 && par(uniq[i] & a)) {
                for (int q = 0; q < wdim[i]; q++) sub_add_rref(&wsum, wb[i][q], M);
                for (int q = 0; q < vdim[i]; q++) sub_add_rref(&vsum, vb[i][q], NB);
            }
            for (int q = 0; q < sl_rk[a]; q++) {
                if (!sub_contains(&wsum, sl_row_vecs[a][q])) return 2;
                if (!sub_contains(&vsum, sl_col_vecs[a][q])) return 2;
            }
        }
        if (changed) continue;

        // (B) bimatrix_nash #1: Non-tight slice projection!
        // On EVERY slice a (even non-tight!), let F = {i in S_a : W_i is restricted (wdim[i] < M)}.
        // Actually take F = {i in S_a : dim(W_i + Im(T_a)) < M} or greedy subset F with smallest dim(W_i)!
        // Specifically: for ANY subset F subset S_a, let U_F = sum_{i in F} W_i.
        //   Required remaining products: req_rem = dim(Im(T_a) + U_F) - dim(U_F) = rk(T_a) - dim(Im(T_a) cap U_F).
        //   Available remaining capacity: cap_rem = sum_{i in S_a \ F} min(m[i], dim((W_i + U_F)/U_F))!
        //   Wait: EVEN SIMPLER AND EXACT:
        //   If F = {i in S_a : wdim[i] < M} (all constrained indices), compute U_F = sum_{i in F} W_i.
        //   Also try F = {i in S_a : W_i subset Im(T_a)}? No, even more general:
        //   Every single index i in F can contribute at most min(m[i], wdim[i]) to U_F, AND U_F has dim <= sum wdim[i].
        //   For ANY F subset S_a:
        //     Let U_F = sum_{i in F} W_i.
        //     Let Q_dim = dim(Im(T_a) + U_F) - dim(U_F).
        //     Let rem_cnt = sum_{i in S_a \ F} m[i].
        //     If rem_cnt < Q_dim => UNSAT (code 3)!
        //     If rem_cnt == Q_dim > 0 => for every i in S_a \ F, W_i <= Im(T_a) + U_F!!
        //   Test TWO natural choices of F on each slice a (both W-side and V-side):
        //     Choice 1: F = {i in S_a : wdim[i] < M} (if non-empty and dim(U_F) < M)
        //     Choice 2: Greedy growing F by smallest wdim[i] first (checks every prefix F_1 subset F_2 subset ...!)
        for (int a = 1; a <= NA; a++) {
            // W-side greedy prefix over active indices sorted by ascending wdim[i]
            int ord[32], nord = 0, tot_act = 0;
            for (int i = 0; i < nu; i++) if (m[i] > 0 && par(uniq[i] & a)) { ord[nord++] = i; tot_act += m[i]; }
            for (int i = 1; i < nord; i++) {
                int v = ord[i], j = i - 1;
                while (j >= 0 && wdim[ord[j]] > wdim[v]) { ord[j + 1] = ord[j]; j--; }
                ord[j + 1] = v;
            }
            Sub UF; sub_zero(&UF);
            int in_F = 0;
            for (int k = 0; k < nord; k++) {
                int idx = ord[k];
                if (wdim[idx] >= M) break;
                for (int q = 0; q < wdim[idx]; q++) sub_add_rref(&UF, wb[idx][q], M);
                in_F += m[idx];
                if (UF.dim >= M) break;
                int rem = tot_act - in_F;
                Sub sum_TU = UF;
                for (int q = 0; q < sl_rk[a]; q++) sub_add_rref(&sum_TU, sl_row_vecs[a][q], M);
                int qdim = sum_TU.dim - UF.dim;
                if (rem < qdim) return 3;
                if (rem == qdim && qdim > 0 && sum_TU.dim < M) {
                    Sub sum_ann; sub_ortho(&sum_TU, &sum_ann, M);
                    for (int k2 = k + 1; k2 < nord; k2++)
                        changed |= sub_merge_rref(&wann[ord[k2]], &sum_ann, M);
                }
            }
            // V-side greedy prefix over active indices sorted by ascending vdim[i]
            for (int i = 1; i < nord; i++) {
                int v = ord[i], j = i - 1;
                while (j >= 0 && vdim[ord[j]] > vdim[v]) { ord[j + 1] = ord[j]; j--; }
                ord[j + 1] = v;
            }
            Sub VF; sub_zero(&VF);
            in_F = 0;
            for (int k = 0; k < nord; k++) {
                int idx = ord[k];
                if (vdim[idx] >= NB) break;
                for (int q = 0; q < vdim[idx]; q++) sub_add_rref(&VF, vb[idx][q], NB);
                in_F += m[idx];
                if (VF.dim >= NB) break;
                int rem = tot_act - in_F;
                Sub sum_TV = VF;
                for (int q = 0; q < sl_rk[a]; q++) sub_add_rref(&sum_TV, sl_col_vecs[a][q], NB);
                int qdim = sum_TV.dim - VF.dim;
                if (rem < qdim) return 3;
                if (rem == qdim && qdim > 0 && sum_TV.dim < NB) {
                    Sub sum_ann; sub_ortho(&sum_TV, &sum_ann, NB);
                    for (int k2 = k + 1; k2 < nord; k2++)
                        changed |= sub_merge_rref(&vann[ord[k2]], &sum_ann, NB);
                }
            }
        }
        if (changed) continue;

        // (C) V <-> W Ping-Pong Peeling (deterministic_factoring_l34 #1)!
        for (int a = 1; a <= NA; a++) {
            int ord[32], nord = 0, tot_act = 0;
            for (int i = 0; i < nu; i++) if (m[i] > 0 && par(uniq[i] & a)) { ord[nord++] = i; tot_act += m[i]; }

            // V -> W: grow F by ascending vdim[i]; annihilator P_F = (sum_{i in F} V_i)^perp!
            for (int i = 1; i < nord; i++) {
                int v = ord[i], j = i - 1;
                while (j >= 0 && vdim[ord[j]] > vdim[v]) { ord[j + 1] = ord[j]; j--; }
                ord[j + 1] = v;
            }
            Sub VF; sub_zero(&VF); int in_F = 0;
            for (int k = 0; k < nord; k++) {
                int idx = ord[k];
                if (vdim[idx] >= NB) break;
                for (int q = 0; q < vdim[idx]; q++) sub_add_rref(&VF, vb[idx][q], NB);
                in_F += m[idx];
                if (VF.dim >= NB) break;
                Sub PF; sub_ortho(&VF, &PF, NB); // basis of P_F
                Sub Ma; sub_zero(&Ma);
                for (int b = 0; b < NB; b++) if (PF.piv[b]) sub_add_rref(&Ma, apply_Ta_left(a, PF.piv[b]), M);
                int rem = tot_act - in_F;
                if (rem < Ma.dim) return 4;
                if (rem == Ma.dim && Ma.dim > 0 && Ma.dim < M) {
                    Sub Ma_ann; sub_ortho(&Ma, &Ma_ann, M);
                    for (int k2 = k + 1; k2 < nord; k2++)
                        changed |= sub_merge_rref(&wann[ord[k2]], &Ma_ann, M);
                }
            }

            // W -> V: grow F by ascending wdim[i]; annihilator Q_F = (sum_{i in F} W_i)^perp!
            for (int i = 1; i < nord; i++) {
                int v = ord[i], j = i - 1;
                while (j >= 0 && wdim[ord[j]] > wdim[v]) { ord[j + 1] = ord[j]; j--; }
                ord[j + 1] = v;
            }
            Sub WF; sub_zero(&WF); in_F = 0;
            for (int k = 0; k < nord; k++) {
                int idx = ord[k];
                if (wdim[idx] >= M) break;
                for (int q = 0; q < wdim[idx]; q++) sub_add_rref(&WF, wb[idx][q], M);
                in_F += m[idx];
                if (WF.dim >= M) break;
                Sub QF; sub_ortho(&WF, &QF, M);
                Sub Na; sub_zero(&Na);
                for (int b = 0; b < M; b++) if (QF.piv[b]) sub_add_rref(&Na, apply_Ta_right(a, QF.piv[b]), NB);
                int rem = tot_act - in_F;
                if (rem < Na.dim) return 4;
                if (rem == Na.dim && Na.dim > 0 && Na.dim < NB) {
                    Sub Na_ann; sub_ortho(&Na, &Na_ann, NB);
                    for (int k2 = k + 1; k2 < nord; k2++)
                        changed |= sub_merge_rref(&vann[ord[k2]], &Na_ann, NB);
                }
            }
        }
    }

    if (wann_out) memcpy(wann_out, wann, (size_t)nu * sizeof(Sub));
    if (vann_out) memcpy(vann_out, vann, (size_t)nu * sizeof(Sub));
    return 0;
}

// ---- Stage 2: Exact v-DFS Solver with ann_im (P^T T(a)) + K_a Kernel Cancellation ----
// Expanded slots t = 0..R-1 (sorted u_0 <= u_1 <= ... <= u_{R-1}).
static int R_CUR;
static int U_SLOT[32];
static u32 SL_ACT_MASK[256]; // bitmask of t in 0..R-1 active on slice a
static int SL_ACT_CNT[256];
static long long DFS_NODES, DFS_MAXNODES;
static int DFS_ABORTED, DFS_FOUND;
static u16 SOL_V[32], SOL_W[32];

// Exact F2 Gaussian elimination at leaf: given v[0..R-1] (each nonzero in F2^NB),
// solve sum_t (u_t tensor v_t) w_t = T for w_t in F2^M!
// Equivalently for each output bit q in 0..M-1 independently, solve M_uv * w_col_q = T_col_q!
// Wait: M_uv has D*NB rows (<= 48!) and R columns (<= 32)!
static int solve_w_leaf(const u16 *v) {
    int nrows = D * NB;
    // Build augmented rows: bit 0..R-1 = coeff of w_t, bit R..R+M-1 = RHS T[i][j][q]!
    u64 mat[64];
    for (int i = 0; i < D; i++) {
        for (int j = 0; j < NB; j++) {
            u64 row = 0;
            for (int t = 0; t < R_CUR; t++) {
                if (((U_SLOT[t] >> i) & 1) && ((v[t] >> j) & 1)) row |= (1ULL << t);
            }
            row |= ((u64)Tmat[i][j]) << R_CUR;
            mat[i * NB + j] = row;
        }
    }
    int piv_row[32];
    for (int t = 0; t < R_CUR; t++) piv_row[t] = -1;
    int r = 0;
    for (int col = 0; col < R_CUR && r < nrows; col++) {
        int p = -1;
        for (int i = r; i < nrows; i++) if ((mat[i] >> col) & 1ULL) { p = i; break; }
        if (p < 0) continue;
        u64 tmp = mat[r]; mat[r] = mat[p]; mat[p] = tmp;
        for (int i = 0; i < nrows; i++) if (i != r && ((mat[i] >> col) & 1ULL)) mat[i] ^= mat[r];
        piv_row[col] = r;
        r++;
    }
    // Check consistency: any row >= r must have zero RHS!
    u64 rhs_mask = (((1ULL << M) - 1ULL) << R_CUR);
    for (int i = r; i < nrows; i++) if (mat[i] & rhs_mask) return 0;

    // Extract w_t and DIRECTLY verify tensor reconstruction!
    for (int t = 0; t < R_CUR; t++) {
        SOL_V[t] = v[t];
        if (piv_row[t] >= 0) SOL_W[t] = (u16)((mat[piv_row[t]] >> R_CUR) & ((1u << M) - 1u));
        else SOL_W[t] = 0;
    }
    // Direct independent tensor verification!
    for (int i = 0; i < D; i++) {
        for (int j = 0; j < NB; j++) {
            u16 acc = 0;
            for (int t = 0; t < R_CUR; t++)
                if (((U_SLOT[t] >> i) & 1) && ((SOL_V[t] >> j) & 1)) acc ^= SOL_W[t];
            if (acc != Tmat[i][j]) return 0; // should never fail!
        }
    }
    return 1;
}

typedef struct {
    u32 fix_mask;
    u16 v[32];
    Sub wann[32];
    u128 vdom[32]; // bitmask of allowed v in 1..(1<<NB)-1 (supports NB <= 7: 128 bits!)
} DfsState;

static inline int v_allowed_by_vann(u16 v, const Sub *vann) {
    for (int b = 0; b < NB; b++) if (vann->piv[b] && par(v & vann->piv[b])) return 0;
    return 1;
}

// Compute K_a projection of v into F2^{d_a}
static inline int proj_Ka(int a, u16 v) {
    int code = 0, dk = sl_dKa[a];
    for (int i = 0; i < dk; i++) if (par(v & sl_Ka[a][i])) code |= (1 << i);
    return code;
}

// Propagate ann_im (P^T T(a)) + rank-1 residual forcing + K_a kernel cancellation!
static int dfs_propagate(DfsState *st) {
    int changed = 1;
    while (changed) {
        changed = 0;
        // Check empty domains & unit propagation (|vdom[t]| == 1 -> assign!)
        for (int t = 0; t < R_CUR; t++) {
            if ((st->fix_mask >> t) & 1u) continue;
            if (st->vdom[t] == (u128)0) return 0;
            if ((st->vdom[t] & (st->vdom[t] - (u128)1)) == (u128)0) {
                st->v[t] = (u16)ctz128(st->vdom[t]);
                st->fix_mask |= (1u << t);
                changed = 1;
            }
        }
        // Symmetry breaking for equal U_SLOT[t-1] == U_SLOT[t]: v[t-1] <= v[t]
        for (int t = 1; t < R_CUR; t++) {
            if (U_SLOT[t] != U_SLOT[t - 1]) continue;
            if ((st->fix_mask >> (t - 1)) & 1u) {
                u16 vmin = st->v[t - 1];
                u128 mask = ~((((u128)1) << vmin) - (u128)1);
                if ((st->vdom[t] & mask) != st->vdom[t]) {
                    st->vdom[t] &= mask;
                    if (st->vdom[t] == (u128)0) return 0;
                    changed = 1;
                }
            }
            if ((st->fix_mask >> t) & 1u) {
                u16 vmax = st->v[t];
                u128 mask = (vmax >= 127) ? (~(u128)0) : ((((u128)1) << (vmax + 1)) - (u128)1);
                if ((st->vdom[t - 1] & mask) != st->vdom[t - 1]) {
                    st->vdom[t - 1] &= mask;
                    if (st->vdom[t - 1] == (u128)0) return 0;
                    changed = 1;
                }
            }
        }

        // For every slice a: ann_im + rank-1 residual + K_a kernel cancellation!
        for (int a = 1; a <= NA; a++) {
            u32 act = SL_ACT_MASK[a];
            u32 fix = act & st->fix_mask;
            u32 fre = act & ~st->fix_mask;
            int s_free = __builtin_popcount(fre);

            // (1) K_a kernel cancellation (discrete_logarithm #3) when sl_dKa[a] > 0!
            int dk = sl_dKa[a];
            int delta = SL_ACT_CNT[a] - sl_rk[a];
            if (dk > 0 && delta < dk) {
                u16 kpiv[8] = {0}; int kdim = 0;
                int nonzero_cnt = 0, last_nz_code = 0;
                u32 ftmp = fix;
                while (ftmp) {
                    int s = __builtin_ctz(ftmp); ftmp &= ftmp - 1;
                    int code = proj_Ka(a, st->v[s]);
                    if (code) { nonzero_cnt++; last_nz_code = code; kdim += sub_add_ech(kpiv, (u16)code); }
                }
                if (kdim > delta) return 0;
                if (kdim == delta && s_free > 0) {
                    Sub ksub; sub_zero(&ksub);
                    for (int b = 0; b < 8; b++) if (kpiv[b]) sub_add_rref(&ksub, kpiv[b], dk);
                    u32 fr2 = fre;
                    while (fr2) {
                        int t = __builtin_ctz(fr2); fr2 &= fr2 - 1;
                        u128 dom = st->vdom[t], ndom = 0;
                        while (dom) {
                            int cand = ctz128(dom); dom &= dom - (u128)1;
                            if (sub_contains(&ksub, (u16)proj_Ka(a, (u16)cand))) ndom |= (((u128)1) << cand);
                        }
                        if (ndom != st->vdom[t]) {
                            st->vdom[t] = ndom; if (!ndom) return 0; changed = 1;
                        }
                    }
                }
                if (delta == 1 && nonzero_cnt == 1) {
                    if (s_free == 0) return 0;
                    if (s_free == 1) {
                        int t = __builtin_ctz(fre);
                        u128 dom = st->vdom[t], ndom = 0;
                        while (dom) {
                            int cand = ctz128(dom); dom &= dom - (u128)1;
                            if (proj_Ka(a, (u16)cand) == last_nz_code) ndom |= (((u128)1) << cand);
                        }
                        if (ndom != st->vdom[t]) {
                            st->vdom[t] = ndom; if (!ndom) return 0; changed = 1;
                        }
                    }
                }
            }

            // (2) Dynamic ancestor annihilator projection P^T T(a) (integer_factorization #1 + discrete_log #2)
            Sub vspan; sub_zero(&vspan);
            u32 ftmp = fix;
            while (ftmp) {
                int s = __builtin_ctz(ftmp); ftmp &= ftmp - 1;
                sub_add_rref(&vspan, st->v[s], NB);
                if (vspan.dim == NB) break;
            }
            if (vspan.dim == NB) continue;
            Sub P; sub_ortho(&vspan, &P, NB);
            Sub Ma; sub_zero(&Ma);
            u16 pvecs[8], row_imgs[8]; int np = 0;
            for (int b = 0; b < NB; b++) if (P.piv[b]) {
                pvecs[np] = P.piv[b];
                row_imgs[np] = apply_Ta_left(a, pvecs[np]);
                sub_add_rref(&Ma, row_imgs[np], M);
                np++;
            }
            int q = Ma.dim;
            if (s_free < q) return 0;
            if (s_free == q && q > 0) {
                Sub Ma_ann; sub_ortho(&Ma, &Ma_ann, M);
                Sub wsum; sub_zero(&wsum);
                u32 fr2 = fre;
                while (fr2) {
                    int t = __builtin_ctz(fr2); fr2 &= fr2 - 1;
                    if (sub_merge_rref(&st->wann[t], &Ma_ann, M)) changed = 1;
                    if (st->wann[t].dim >= M) return 0;
                    u16 wb[16]; int wd = sub_primal_basis(&st->wann[t], wb, M);
                    for (int k = 0; k < wd; k++) sub_add_rref(&wsum, wb[k], M);
                }
                for (int b = 0; b < M; b++) if (Ma.piv[b] && !sub_contains(&wsum, Ma.piv[b])) return 0;

                if (q == 1) {
                    int t = __builtin_ctz(fre);
                    u128 dom = st->vdom[t], ndom = 0;
                    while (dom) {
                        int cand = ctz128(dom); dom &= dom - (u128)1;
                        int ok = 1;
                        for (int i = 0; i < np; i++) {
                            int want = (row_imgs[i] != 0) ? 1 : 0;
                            if (par(cand & pvecs[i]) != want) { ok = 0; break; }
                        }
                        if (ok) ndom |= (((u128)1) << cand);
                    }
                    if (ndom != st->vdom[t]) {
                        st->vdom[t] = ndom; if (!ndom) return 0; changed = 1;
                    }
                }
            }
        }
    }
    return 1;
}

static void dfs_search(DfsState st) {
    if (DFS_FOUND || DFS_ABORTED) return;
    DFS_NODES++;
    if (DFS_MAXNODES > 0 && DFS_NODES > DFS_MAXNODES) { DFS_ABORTED = 1; return; }
    if (!dfs_propagate(&st)) return;

    if (st.fix_mask == ((1u << R_CUR) - 1u)) {
        if (solve_w_leaf(st.v)) DFS_FOUND = 1;
        return;
    }

    int best_t = -1, best_sz = 1000, best_wd = 1000;
    for (int t = 0; t < R_CUR; t++) {
        if ((st.fix_mask >> t) & 1u) continue;
        int sz = popcnt128(st.vdom[t]);
        int wd = M - st.wann[t].dim;
        if (sz < best_sz || (sz == best_sz && wd < best_wd)) {
            best_sz = sz; best_wd = wd; best_t = t;
        }
    }
    u128 dom = st.vdom[best_t];
    while (dom) {
        int cand = ctz128(dom); dom &= dom - (u128)1;
        DfsState nxt = st;
        nxt.v[best_t] = (u16)cand;
        nxt.vdom[best_t] = (((u128)1) << cand);
        nxt.fix_mask |= (1u << best_t);
        dfs_search(nxt);
        if (DFS_FOUND || DFS_ABORTED) return;
    }
}

// Returns: 0=UNSAT, 1=SAT, 2=ABORT
static int solve_exact_case(const int *arr, int r, const Sub *wann_u, const Sub *vann_u,
                            const int *uniq, int nu, long long maxnodes) {
    if (NB > 7) { fprintf(stderr, "vdom bitmask requires NB <= 7 (got %d)\n", NB); exit(3); }
    R_CUR = r;
    for (int t = 0; t < r; t++) U_SLOT[t] = arr[t];
    for (int a = 1; a <= NA; a++) {
        u32 msk = 0; int cnt = 0;
        for (int t = 0; t < r; t++) if (par(arr[t] & a)) { msk |= (1u << t); cnt++; }
        SL_ACT_MASK[a] = msk; SL_ACT_CNT[a] = cnt;
    }
    DfsState st; memset(&st, 0, sizeof(st));
    u128 all_v = (NB == 7) ? (~(u128)1) : (((((u128)1) << (1 << NB)) - (u128)1) & ~(u128)1);
    for (int t = 0; t < r; t++) {
        int ui = 0; while (ui < nu && uniq[ui] != arr[t]) ui++;
        st.wann[t] = wann_u[ui];
        u128 dom = 0;
        for (int v = 1; v < (1 << NB); v++) if (v_allowed_by_vann((u16)v, &vann_u[ui])) dom |= (((u128)1) << v);
        st.vdom[t] = dom & all_v;
    }
    DFS_NODES = 0; DFS_MAXNODES = maxnodes; DFS_ABORTED = 0; DFS_FOUND = 0;
    dfs_search(st);
    if (DFS_FOUND) return 1;
    if (DFS_ABORTED) return 2;
    return 0;
}

static int load_tensor(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); return 0; }
    if (fscanf(f, "%d %d %d", &D, &NB, &M) != 3) { fclose(f); return 0; }
    for (int i = 0; i < D; i++)
        for (int j = 0; j < NB; j++) {
            unsigned int x;
            if (fscanf(f, "%u", &x) != 1) { fclose(f); return 0; }
            Tmat[i][j] = (u16)x;
        }
    fclose(f);
    precompute_slices();
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <tens> <cases> --mode filter|solve [--out-survivors F] [--maxnodes N] [--limit K] [--shard k/n] [--inject-bug 0|1|2] [--quiet]\n", argv[0]);
        return 2;
    }
    const char *tpath = argv[1], *cpath = argv[2], *outpath = NULL;
    int mode_solve = 0, inject_bug = 0, quiet = 0;
    long long maxnodes = 0, limit = -1;
    int shard_k = 0, shard_n = 1;
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "--mode") && i + 1 < argc) { mode_solve = !strcmp(argv[++i], "solve"); }
        else if (!strcmp(argv[i], "--out-survivors") && i + 1 < argc) outpath = argv[++i];
        else if (!strcmp(argv[i], "--maxnodes") && i + 1 < argc) maxnodes = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--limit") && i + 1 < argc) limit = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--shard") && i + 1 < argc) { sscanf(argv[++i], "%d/%d", &shard_k, &shard_n); }
        else if (!strcmp(argv[i], "--inject-bug") && i + 1 < argc) inject_bug = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--quiet")) quiet = 1;
    }
    if (!load_tensor(tpath)) return 2;
    FILE *fc = fopen(cpath, "r"); if (!fc) { perror(cpath); return 2; }
    FILE *fo = outpath ? fopen(outpath, "w") : NULL;

    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    long long cases = 0, k1 = 0, k2 = 0, k3 = 0, k4 = 0, surv = 0;
    long long sat = 0, unsat = 0, abrt = 0, tot_nodes = 0, line_idx = 0;
    char line[512];
    while (fgets(line, sizeof(line), fc)) {
        char *p = line;
        while (*p == ' ' || *p == '\t') p++;
        if (!*p || *p == '\n' || *p == '#') continue;
        // Skip optional 'tag:'
        char *col = strchr(p, ':'); if (col) p = col + 1;
        int arr[32], r = 0;
        while (*p) {
            while (*p == ' ' || *p == '\t') p++;
            if (!*p || *p == '\n') break;
            arr[r++] = (int)strtol(p, &p, 10);
        }
        if (r == 0) continue;
        if ((line_idx++ % shard_n) != shard_k) continue;
        if (limit >= 0 && cases >= limit) break;
        cases++;

        // Sort arr
        for (int i = 1; i < r; i++) {
            int v = arr[i], j = i - 1;
            while (j >= 0 && arr[j] > v) { arr[j + 1] = arr[j]; j--; }
            arr[j + 1] = v;
        }
        int uniq[32], cnt[32], nu = 0;
        for (int i = 0; i < r; i++) {
            if (nu > 0 && arr[i] == uniq[nu - 1]) cnt[nu - 1]++;
            else { uniq[nu] = arr[i]; cnt[nu] = 1; nu++; }
        }

        Sub wann[32], vann[32];
        int fv = filter_case(uniq, cnt, nu, inject_bug, wann, vann);
        if (fv == 1) { k1++; continue; }
        if (fv == 2) { k2++; continue; }
        if (fv == 3) { k3++; continue; }
        if (fv == 4) { k4++; continue; }
        surv++;
        if (fo) {
            for (int i = 0; i < r; i++) fprintf(fo, "%s%d", i ? " " : "", arr[i]);
            fprintf(fo, "\n");
        }
        if (mode_solve) {
            int sv = solve_exact_case(arr, r, wann, vann, uniq, nu, maxnodes);
            tot_nodes += DFS_NODES;
            if (sv == 1) { sat++; if (!quiet) printf("SAT case %lld nodes=%lld\n", cases, DFS_NODES); }
            else if (sv == 0) unsat++;
            else abrt++;
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    fclose(fc); if (fo) fclose(fo);
    printf("{\"tens\":\"%s\",\"cases\":%lld,\"k_exact\":%lld,\"k_peel\":%lld,\"k_nash\":%lld,\"k_pingpong\":%lld,\"surv_filter\":%lld,\"sat\":%lld,\"unsat\":%lld,\"abort\":%lld,\"nodes\":%lld,\"sec\":%.4f}\n",
           tpath, cases, k1, k2, k3, k4, surv, sat, unsat, abrt, tot_nodes, dt);
    return 0;
}
