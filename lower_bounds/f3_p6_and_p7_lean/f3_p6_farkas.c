// Exact unsigned-integer (Nat) cascading S_4-orbit Farkas B&B prover & exporter
// for F_3: P_6 >= 15 (no rank-14 scheme over F_3).
//
// Improvements over v1:
//  - Fixed A_PERM (uses G_R5, adjoint to G_R5T) and full 4-point S_4 plane canonicalization
//    in G_2D_PREF => minimal unique S_4-canonical 2D_rank witnesses for Lean-4 kernel!
//  - Greedy cover lifting for LB2 == S_LIM forced-zero variables + cutoff S_LIM + 0.15
//    + optional polishing branch when D would exceed D_SPLIT_THRESH => tiny MAX_D!
//  - Optimal orbit elimination order (killing large easy orbits early to accelerate cascade).
//  - 100% exact __int128 Farkas verification at every leaf before JSON export.
//
// Compile: gcc -O3 -march=native -Wall -Wextra -o f3_p6_farkas f3_p6_farkas.c -lm

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

typedef __int128 i128;

// ---------- F_3 vector & polynomial utilities ----------

static int POW3[12];

static void int_to_vec(int val, int n, int *v) {
    for (int i = 0; i < n; i++) { v[i] = val % 3; val /= 3; }
}
static int vec_to_int(const int *v, int n) {
    int s = 0;
    for (int i = 0; i < n; i++) s += (v[i] % 3) * POW3[i];
    return s;
}
static int canon_proj_vec(const int *v, int n) {
    int last = -1;
    for (int i = n - 1; i >= 0; i--) if (v[i] % 3) { last = i; break; }
    if (last < 0) return 0;
    int scale = ((v[last] % 3) == 2) ? 2 : 1;
    int s = 0;
    for (int i = 0; i < n; i++) s += ((v[i] * scale) % 3) * POW3[i];
    return s;
}
static int dot_f3_int(int a, int b, int n) {
    int s = 0;
    for (int i = 0; i < n; i++) { s += (a % 3) * (b % 3); a /= 3; b /= 3; }
    return s % 3;
}

static int poly_deg_vec(const int *p, int n) {
    for (int i = n - 1; i >= 0; i--) if (p[i] % 3) return i;
    return -1;
}
static void poly_divmod_f3(const int *a_in, int na, const int *b_in, int nb, int *q_out, int *r_out) {
    int a[12] = {0}, b[12] = {0};
    for (int i = 0; i < na; i++) a[i] = (a_in[i] % 3 + 3) % 3;
    for (int i = 0; i < nb; i++) b[i] = (b_in[i] % 3 + 3) % 3;
    int db = poly_deg_vec(b, nb);
    int inv_lc = (b[db] == 1) ? 1 : 2;
    memset(q_out, 0, sizeof(int) * 12);
    int da;
    while ((da = poly_deg_vec(a, na)) >= db) {
        int s = da - db;
        int c = (a[da] * inv_lc) % 3;
        q_out[s] = c;
        for (int i = 0; i <= db; i++) a[s + i] = (a[s + i] - c * b[i] + 9) % 3;
    }
    for (int i = 0; i < 12; i++) r_out[i] = a[i];
}
static int poly_gcd_deg_d1(int a_int, int b_int) {
    int a[12] = {0}, b[12] = {0}, q[12], r[12];
    int_to_vec(a_int, 6, a);
    int_to_vec(b_int, 6, b);
    int ga[12], gb[12];
    memcpy(ga, a, sizeof(a)); memcpy(gb, b, sizeof(b));
    while (poly_deg_vec(gb, 6) >= 0) {
        poly_divmod_f3(ga, 6, gb, 6, q, r);
        memcpy(ga, gb, sizeof(ga));
        memcpy(gb, r, sizeof(gb));
    }
    int q1[12], q2[12], rem[12];
    poly_divmod_f3(a, 6, ga, 6, q1, rem);
    poly_divmod_f3(b, 6, ga, 6, q2, rem);
    int d1 = poly_deg_vec(q1, 6), d2 = poly_deg_vec(q2, 6);
    return d1 > d2 ? d1 : d2;
}
static int is_irred5_f3(int p_int) {
    int p[12] = {0};
    int_to_vec(p_int, 6, p);
    if (poly_deg_vec(p, 6) != 5 || p[5] != 1) return 0;
    int q[12], r[12];
    for (int d = 1; d <= 2; d++) {
        for (int low = 0; low < POW3[d]; low++) {
            int g[12] = {0};
            int_to_vec(low, d, g);
            g[d] = 1;
            poly_divmod_f3(p, 6, g, d + 1, q, r);
            if (poly_deg_vec(r, 6) < 0) return 0;
        }
    }
    return 1;
}

// ---------- Projective spaces & PGL_2(F_3) ~= S_4 ----------

static int P5[364], P5_IDX[729];
static int P4[121], P4_IDX[243];
static uint8_t IS_IRRED5[364];
static int G_R5[24][6][6], G_R5T[24][6][6];
static int U_PERM[24][364], A_PERM[24][364];
static int N_ORBS;
static int ORB_REP[30], ORB_SZ[30], ORB_ID[364];

typedef struct { int p[4]; } Plane4;
static Plane4 PLANES4[1210];
static int N_PLANES4;
static uint8_t M1[121][121];
static uint8_t M2[1210][121];

static void poly_mul_biv_pow(int cX, int cY, int exp, int *out) {
    int cur[12] = {0}; cur[0] = 1;
    for (int e = 0; e < exp; e++) {
        int nxt[12] = {0};
        for (int k = 0; k <= e; k++) if (cur[k]) {
            nxt[k] = (nxt[k] + cur[k] * cY) % 3;
            nxt[k + 1] = (nxt[k + 1] + cur[k] * cX) % 3;
        }
        memcpy(cur, nxt, sizeof(cur));
    }
    memcpy(out, cur, sizeof(int) * (exp + 1));
}
static void build_rho5(int a, int b, int c, int d, int R[6][6]) {
    memset(R, 0, sizeof(int) * 36);
    for (int i = 0; i < 6; i++) {
        int p1[12] = {0}, p2[12] = {0};
        poly_mul_biv_pow(a, b, i, p1);
        poly_mul_biv_pow(c, d, 5 - i, p2);
        for (int k1 = 0; k1 <= i; k1++)
            for (int k2 = 0; k2 <= 5 - i; k2++)
                R[k1 + k2][i] = (R[k1 + k2][i] + p1[k1] * p2[k2]) % 3;
    }
}

static void init_f3_geometry(void) {
    POW3[0] = 1;
    for (int i = 1; i < 12; i++) POW3[i] = POW3[i - 1] * 3;

    memset(P5_IDX, -1, sizeof(P5_IDX));
    int n5 = 0;
    for (int x = 1; x < 729; x++) {
        int v[6]; int_to_vec(x, 6, v);
        if (canon_proj_vec(v, 6) == x) {
            P5[n5] = x; P5_IDX[x] = n5;
            IS_IRRED5[n5] = (uint8_t)is_irred5_f3(x);
            n5++;
        }
    }
    if (n5 != 364) { fprintf(stderr, "BUG n5=%d\n", n5); exit(1); }
    int nirr = 0; for (int i = 0; i < 364; i++) nirr += IS_IRRED5[i];
    if (nirr != 48) { fprintf(stderr, "BUG nirr=%d\n", nirr); exit(1); }

    memset(P4_IDX, -1, sizeof(P4_IDX));
    int n4 = 0;
    for (int x = 1; x < 243; x++) {
        int v[5]; int_to_vec(x, 5, v);
        if (canon_proj_vec(v, 5) == x) { P4[n4] = x; P4_IDX[x] = n4; n4++; }
    }
    if (n4 != 121) { fprintf(stderr, "BUG n4=%d\n", n4); exit(1); }

    for (int c = 0; c < 121; c++)
        for (int w = 0; w < 121; w++)
            M1[c][w] = (uint8_t)(dot_f3_int(P4[w], P4[c], 5) != 0);

    uint8_t seen_p[121][121];
    memset(seen_p, 0, sizeof(seen_p));
    N_PLANES4 = 0;
    for (int i = 0; i < 121; i++) {
        int vi[5]; int_to_vec(P4[i], 5, vi);
        for (int j = i + 1; j < 121; j++) {
            if (seen_p[i][j]) continue;
            int vj[5], v3[5], v4[5]; int_to_vec(P4[j], 5, vj);
            for (int k = 0; k < 5; k++) { v3[k] = (vi[k] + vj[k]) % 3; v4[k] = (vi[k] + 2 * vj[k]) % 3; }
            int p[4] = {i, j, P4_IDX[canon_proj_vec(v3, 5)], P4_IDX[canon_proj_vec(v4, 5)]};
            for (int a = 0; a < 4; a++)
                for (int b = a + 1; b < 4; b++)
                    if (p[a] > p[b]) { int t = p[a]; p[a] = p[b]; p[b] = t; }
            for (int a = 0; a < 4; a++)
                for (int b = a + 1; b < 4; b++)
                    seen_p[p[a]][p[b]] = 1;
            for (int a = 0; a < 4; a++) PLANES4[N_PLANES4].p[a] = p[a];
            for (int w = 0; w < 121; w++) M2[N_PLANES4][w] = (uint8_t)(M1[p[0]][w] | M1[p[1]][w]);
            N_PLANES4++;
        }
    }
    if (N_PLANES4 != 1210) { fprintf(stderr, "BUG planes=%d\n", N_PLANES4); exit(1); }

    int ng = 0;
    int seen_m[81] = {0};
    for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
    for (int c = 0; c < 3; c++) for (int d = 0; d < 3; d++) {
        if ((a * d - b * c + 9) % 3 == 0) continue;
        int f[4] = {a, b, c, d};
        int sc = 1;
        for (int k = 0; k < 4; k++) if (f[k]) { sc = (f[k] == 2) ? 2 : 1; break; }
        int code = ((f[0]*sc)%3) + 3*((f[1]*sc)%3) + 9*((f[2]*sc)%3) + 27*((f[3]*sc)%3);
        if (seen_m[code]) continue;
        seen_m[code] = 1;
        build_rho5((f[0]*sc)%3, (f[1]*sc)%3, (f[2]*sc)%3, (f[3]*sc)%3, G_R5[ng]);
        for (int r = 0; r < 6; r++) for (int cc = 0; cc < 6; cc++) G_R5T[ng][r][cc] = G_R5[ng][cc][r];
        for (int idx = 0; idx < 364; idx++) {
            int v[6], uo[6], ao[6]; int_to_vec(P5[idx], 6, v);
            for (int r = 0; r < 6; r++) {
                int su = 0, sa = 0;
                for (int cc = 0; cc < 6; cc++) {
                    su += G_R5T[ng][r][cc] * v[cc];
                    sa += G_R5[ng][r][cc] * v[cc];
                }
                uo[r] = su % 3; ao[r] = sa % 3;
            }
            U_PERM[ng][idx] = P5_IDX[canon_proj_vec(uo, 6)];
            A_PERM[ng][idx] = P5_IDX[canon_proj_vec(ao, 6)];
        }
        ng++;
    }
    if (ng != 24) { fprintf(stderr, "BUG ng=%d\n", ng); exit(1); }

    // Verify adjointness <U_PERM[g][u], a> != 0 <=> <u, A_PERM[g][a]> != 0 on sample
    for (int g = 0; g < 24; g++) {
        for (int ui = 0; ui < 364; ui += 17)
            for (int ai = 0; ai < 364; ai += 19) {
                int d1 = dot_f3_int(P5[U_PERM[g][ui]], P5[ai], 6) != 0;
                int d2 = dot_f3_int(P5[ui], P5[A_PERM[g][ai]], 6) != 0;
                if (d1 != d2) { fprintf(stderr, "ADJOINT BUG g=%d\n", g); exit(1); }
            }
    }

    int vis[364] = {0};
    N_ORBS = 0;
    for (int i = 0; i < 364; i++) if (!vis[i]) {
        ORB_REP[N_ORBS] = i;
        int sz = 0;
        for (int g = 0; g < 24; g++) {
            int y = U_PERM[g][i];
            if (!vis[y]) { vis[y] = 1; ORB_ID[y] = N_ORBS; sz++; }
        }
        ORB_SZ[N_ORBS] = sz;
        N_ORBS++;
    }
    if (N_ORBS != 23) { fprintf(stderr, "BUG N_ORBS=%d\n", N_ORBS); exit(1); }
}

// ---------- Global preference table for S_4-canonical 2D planes ----------
static uint8_t G_2D_PREF[364][364];
static void mark_plane_pref_s4(const int a_idx[4]) {
    for (int g = 0; g < 24; g++) {
        int q[4];
        for (int i = 0; i < 4; i++) q[i] = A_PERM[g][a_idx[i]];
        for (int i = 0; i < 4; i++)
            for (int j = i + 1; j < 4; j++) {
                int x = q[i] < q[j] ? q[i] : q[j];
                int y = q[i] < q[j] ? q[j] : q[i];
                G_2D_PREF[x][y] = 1;
            }
    }
}

static void canon_plane_s4(const int a_idx[4], int out[4]) {
    int best[4] = {999, 999, 999, 999};
    for (int g = 0; g < 24; g++) {
        int q[4];
        for (int i = 0; i < 4; i++) q[i] = A_PERM[g][a_idx[i]];
        for (int i = 0; i < 4; i++)
            for (int j = i + 1; j < 4; j++)
                if (q[i] > q[j]) { int t = q[i]; q[i] = q[j]; q[j] = t; }
        int cmp = 0;
        for (int i = 0; i < 4; i++) if (q[i] != best[i]) { cmp = q[i] - best[i]; break; }
        if (cmp < 0) memcpy(best, q, sizeof(best));
    }
    memcpy(out, best, sizeof(best));
}

// ---------- Revised Dual Simplex + Farkas B&B ----------
#define MAXNV 121
#define MR 1400

typedef struct {
    int kind; // 1=1D/irred5, 2=2D_alg, 3=2D_rank
    int a[4]; // P5 base-3 ints
    int a_idx[4]; // P5 indices
    int rhs;
    int pref;
} RowMeta;

static int NV_FULL, NR;
static int WLIST_FULL[MAXNV];
static uint8_t A_FULL[MR][MAXNV];
static int BRHS[MR];
static RowMeta RMETA[MR];

static int NV; // NV_red <= NV_FULL
static int RED_TO_FULL[MAXNV];
static int IS_FORCED_ZERO[MAXNV];
static int N_COVER_ROWS;
static int COVER_ROWS[MR]; // all rows with BRHS[r] == S_LIM
static uint8_t A[MR][MAXNV];
static double PERT[MAXNV];

typedef struct {
    int basis[MAXNV];
    double Binv[MAXNV][MAXNV];
    double xB[MAXNV];
} Bas;

static void bas_init(Bas *st) {
    for (int i = 0; i < NV; i++) {
        for (int j = 0; j < NV; j++) st->Binv[i][j] = 0.0;
        st->basis[i] = MR + NV + i;
        st->Binv[i][i] = 1.0;
        st->xB[i] = PERT[i];
    }
}

static int bas_ref(Bas *st) {
    static double M[MAXNV][MAXNV], Inv[MAXNV][MAXNV];
    for (int i = 0; i < NV; i++) {
        for (int j = 0; j < NV; j++) { M[i][j] = 0.0; Inv[i][j] = 0.0; }
        Inv[i][i] = 1.0;
    }
    for (int c = 0; c < NV; c++) {
        int bc = st->basis[c];
        if (bc < NR) {
            for (int i = 0; i < NV; i++) M[i][c] = (double)A[bc][i];
        } else if (bc < MR + NV) {
            M[bc - MR][c] = -1.0;
        } else {
            M[bc - MR - NV][c] = 1.0;
        }
    }
    for (int k = 0; k < NV; k++) {
        int piv = k; double best = fabs(M[k][k]);
        for (int i = k + 1; i < NV; i++) if (fabs(M[i][k]) > best) { best = fabs(M[i][k]); piv = i; }
        if (best < 1e-11) return 0;
        if (piv != k) {
            for (int j = 0; j < NV; j++) {
                double t = M[k][j]; M[k][j] = M[piv][j]; M[piv][j] = t;
                t = Inv[k][j]; Inv[k][j] = Inv[piv][j]; Inv[piv][j] = t;
            }
        }
        double invd = 1.0 / M[k][k];
        for (int j = 0; j < NV; j++) { M[k][j] *= invd; Inv[k][j] *= invd; }
        for (int i = 0; i < NV; i++) if (i != k && fabs(M[i][k]) > 1e-15) {
            double f = M[i][k];
            for (int j = 0; j < NV; j++) { M[i][j] -= f * M[k][j]; Inv[i][j] -= f * Inv[k][j]; }
        }
    }
    for (int i = 0; i < NV; i++)
        for (int j = 0; j < NV; j++) st->Binv[i][j] = Inv[i][j];
    for (int i = 0; i < NV; i++) {
        double sp = 0;
        for (int j = 0; j < NV; j++) sp += st->Binv[i][j] * PERT[j];
        if (sp < -1e-6) return 0;
        st->xB[i] = sp < 0 ? 0 : sp;
    }
    return 1;
}

static double cert_lb(const Bas *st, const double *bp, const double *ub, double slo) {
    double ATy[MAXNV];
    for (int j = 0; j < NV; j++) ATy[j] = 0.0;
    double obj = 0.0;
    for (int i = 0; i < NV; i++) if (st->xB[i] > 0) {
        int bc = st->basis[i]; double v = st->xB[i];
        if (bc < NR) {
            obj += bp[bc] * v;
            const uint8_t *Ar = A[bc];
            for (int j = 0; j < NV; j++) if (Ar[j]) ATy[j] += v;
        } else if (bc >= MR && bc < MR + NV) {
            int jj = bc - MR; obj -= ub[jj] * v; ATy[jj] -= v;
        }
    }
    for (int j = 0; j < NV; j++) if (ATy[j] > 1.0) obj -= ub[j] * (ATy[j] - 1.0);
    return slo + obj;
}

static double solve_lp(Bas *st, const int *lo, const int *hi, double *xout, double cutoff, int *inf_row) {
    *inf_row = -1;
    double slo = 0, bp[MR], ub[MAXNV];
    for (int j = 0; j < NV; j++) {
        if (lo[j] > hi[j]) { *inf_row = -2; return 1e9; }
        slo += lo[j]; ub[j] = (double)(hi[j] - lo[j]);
    }
    for (int i = 0; i < NR; i++) {
        int al = 0, ah = 0;
        const uint8_t *Ar = A[i];
        for (int j = 0; j < NV; j++) if (Ar[j]) { al += lo[j]; ah += hi[j]; }
        if (ah < BRHS[i]) { *inf_row = i; return 1e9; }
        bp[i] = (double)(BRHS[i] - al);
    }
    if (NV == 0) return slo;
    double c0 = cert_lb(st, bp, ub, slo);
    if (c0 > cutoff) return c0;

    double pi[MAXNV], dcol[MAXNV];
    int did_ref = 0;
    for (int it = 0; it < 3000; it++) {
        if (it > 0 && it % 200 == 0) { if (!bas_ref(st)) bas_init(st); }
        for (int j = 0; j < NV; j++) pi[j] = 0.0;
        for (int i = 0; i < NV; i++) {
            int bc = st->basis[i];
            double cb = (bc < NR) ? bp[bc] : (bc >= MR && bc < MR + NV ? -ub[bc - MR] : 0.0);
            if (cb != 0.0) {
                const double *Bi = st->Binv[i];
                for (int j = 0; j < NV; j++) pi[j] += cb * Bi[j];
            }
        }
        int enter = -1; double best = 1e-7;
        for (int i = 0; i < NR; i++) if (RMETA[i].pref) {
            double dot = 0; const uint8_t *Ar = A[i];
            for (int j = 0; j < NV; j++) if (Ar[j]) dot += pi[j];
            double rc = bp[i] - dot;
            if (rc > best) { best = rc; enter = i; }
        }
        for (int j = 0; j < NV; j++) {
            if (-ub[j] + pi[j] > best) { best = -ub[j] + pi[j]; enter = MR + j; }
            if (-pi[j] > best) { best = -pi[j]; enter = MR + NV + j; }
        }
        if (enter < 0) {
            for (int i = 0; i < NR; i++) if (!RMETA[i].pref) {
                double dot = 0; const uint8_t *Ar = A[i];
                for (int j = 0; j < NV; j++) if (Ar[j]) dot += pi[j];
                double rc = bp[i] - dot;
                if (rc > best) { best = rc; enter = i; }
            }
        }
        if (enter < 0) break;

        if (enter < NR) {
            const uint8_t *Ae = A[enter];
            for (int i = 0; i < NV; i++) {
                double s = 0; const double *Bi = st->Binv[i];
                for (int j = 0; j < NV; j++) if (Ae[j]) s += Bi[j];
                dcol[i] = s;
            }
        } else if (enter < MR + NV) {
            int jj = enter - MR;
            for (int i = 0; i < NV; i++) dcol[i] = -st->Binv[i][jj];
        } else {
            int jj = enter - MR - NV;
            for (int i = 0; i < NV; i++) dcol[i] = st->Binv[i][jj];
        }

        int leave = -1; double mr = 1e300;
        for (int i = 0; i < NV; i++) if (dcol[i] > 1e-9) {
            double rat = st->xB[i] / dcol[i];
            if (rat < mr - 1e-12 || (fabs(rat - mr) <= 1e-12 && st->basis[i] < st->basis[leave])) {
                mr = rat; leave = i;
            }
        }
        if (leave < 0) {
            if (!did_ref) { did_ref = 1; if (!bas_ref(st)) bas_init(st); continue; }
            *inf_row = -3; return 1e9;
        }
        did_ref = 0;
        double invp = 1.0 / dcol[leave];
        double *Bl = st->Binv[leave];
        for (int j = 0; j < NV; j++) Bl[j] *= invp;
        st->xB[leave] *= invp;
        for (int i = 0; i < NV; i++) if (i != leave && fabs(dcol[i]) > 1e-15) {
            double f = dcol[i]; double *Bi = st->Binv[i];
            for (int j = 0; j < NV; j++) Bi[j] -= f * Bl[j];
            st->xB[i] -= f * st->xB[leave];
            if (st->xB[i] < 0 && st->xB[i] > -1e-11) st->xB[i] = 0;
        }
        st->basis[leave] = enter;
        if ((it & 15) == 15) {
            double cc = cert_lb(st, bp, ub, slo);
            if (cc > cutoff) return cc;
        }
    }
    if (xout) {
        for (int j = 0; j < NV; j++) pi[j] = 0.0;
        for (int i = 0; i < NV; i++) {
            int bc = st->basis[i];
            double cb = (bc < NR) ? bp[bc] : (bc >= MR && bc < MR + NV ? -ub[bc - MR] : 0.0);
            if (cb != 0.0) {
                const double *Bi = st->Binv[i];
                for (int j = 0; j < NV; j++) pi[j] += cb * Bi[j];
            }
        }
        for (int j = 0; j < NV; j++) xout[j] = (double)lo[j] + pi[j];
    }
    return cert_lb(st, bp, ub, slo);
}

// ---------- Exact Nat Farkas B&B Tree ----------

#define MAX_Y 160

typedef struct Node {
    int is_leaf;
    int var_full;
    int split;
    struct Node *left, *right;
    int64_t D;
    int ny;
    int y_row[MAX_Y];
    int64_t y_val[MAX_Y];
} Node;

static int verify_leaf_full(const Node *nd, const int *lo_full, const int *hi_full, int S_lim) {
    if (nd->D < 0) return 0;
    i128 col[MAXNV] = {0};
    i128 rhs_sum = 0;
    for (int k = 0; k < nd->ny; k++) {
        int r = nd->y_row[k]; int64_t w = nd->y_val[k];
        if (w < 0 || r < 0 || r >= NR) return 0;
        rhs_sum += (i128)w * BRHS[r];
        const uint8_t *Ar = A_FULL[r];
        for (int j = 0; j < NV_FULL; j++) if (Ar[j]) col[j] += (i128)w * Ar[j];
    }
    i128 lhs = (i128)nd->D * S_lim;
    i128 rhs = rhs_sum;
    for (int j = 0; j < NV_FULL; j++) {
        if (col[j] > (i128)nd->D) lhs += (col[j] - (i128)nd->D) * hi_full[j];
        else rhs += ((i128)nd->D - col[j]) * lo_full[j];
    }
    return lhs < rhs;
}

static int verify_leaf_red(int64_t D, int ny, const int *y_row, const int64_t *y_val,
                           const int *lo_red, const int *hi_red, int S_lim) {
    i128 col[MAXNV] = {0};
    i128 rhs_sum = 0;
    for (int k = 0; k < ny; k++) {
        int r = y_row[k]; int64_t w = y_val[k];
        rhs_sum += (i128)w * BRHS[r];
        const uint8_t *Ar = A[r];
        for (int j = 0; j < NV; j++) if (Ar[j]) col[j] += (i128)w * Ar[j];
    }
    i128 lhs = (i128)D * S_lim;
    i128 rhs = rhs_sum;
    for (int j = 0; j < NV; j++) {
        if (col[j] > (i128)D) lhs += (col[j] - (i128)D) * hi_red[j];
        else rhs += ((i128)D - col[j]) * lo_red[j];
    }
    return lhs < rhs;
}

static void add_y_term(Node *nd, int r, int64_t w) {
    if (w <= 0) return;
    for (int k = 0; k < nd->ny; k++) {
        if (nd->y_row[k] == r) { nd->y_val[k] += w; return; }
    }
    if (nd->ny >= MAX_Y) { fprintf(stderr, "BUG MAX_Y overflow!\n"); exit(1); }
    nd->y_row[nd->ny] = r;
    nd->y_val[nd->ny] = w;
    nd->ny++;
}

static int64_t gcd64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a;
}

// Greedy minimum-D lifting from reduced space to full alive_w space!
static void lift_leaf_to_full(Node *nd, const int *lo_red, const int *hi_red, int S_lim) {
    int lo_full[MAXNV] = {0}, hi_full[MAXNV];
    for (int j = 0; j < NV_FULL; j++) hi_full[j] = S_lim;
    for (int jr = 0; jr < NV; jr++) {
        int jf = RED_TO_FULL[jr];
        lo_full[jf] = lo_red[jr];
        hi_full[jf] = hi_red[jr];
    }
    i128 col[MAXNV] = {0};
    for (int k = 0; k < nd->ny; k++) {
        int r = nd->y_row[k]; int64_t w = nd->y_val[k];
        for (int jf = 0; jf < NV_FULL; jf++) if (A_FULL[r][jf]) col[jf] += (i128)w * A_FULL[r][jf];
    }
    // Iteratively pick cover row E in COVER_ROWS maximizing total reduction of excess on forced-zero vars!
    while (1) {
        int64_t max_ex = 0;
        for (int jf = 0; jf < NV_FULL; jf++)
            if (IS_FORCED_ZERO[jf] && col[jf] > (i128)nd->D) {
                int64_t ex = (int64_t)(col[jf] - (i128)nd->D);
                if (ex > max_ex) max_ex = ex;
            }
        if (max_ex == 0) break;
        int best_r = -1;
        i128 best_gain = -1;
        int64_t best_step = 0;
        for (int ci = 0; ci < N_COVER_ROWS; ci++) {
            int erow = COVER_ROWS[ci];
            // Step K = max excess among forced-zero vars covered by erow (A_FULL[erow][jf] == 0)
            int64_t K = 0;
            for (int jf = 0; jf < NV_FULL; jf++)
                if (IS_FORCED_ZERO[jf] && A_FULL[erow][jf] == 0 && col[jf] > (i128)nd->D) {
                    int64_t ex = (int64_t)(col[jf] - (i128)nd->D);
                    if (ex > K) K = ex;
                }
            if (K == 0) continue;
            // Gain = sum of reductions / K (prefer cover rows covering many high-excess vars simultaneously)
            i128 total_red = 0;
            for (int jf = 0; jf < NV_FULL; jf++)
                if (IS_FORCED_ZERO[jf] && A_FULL[erow][jf] == 0 && col[jf] > (i128)nd->D) {
                    int64_t ex = (int64_t)(col[jf] - (i128)nd->D);
                    total_red += ex < K ? ex : K;
                }
            // Score by total_red * 1000 / K
            i128 score = (total_red * 1000) / K;
            if (score > best_gain) { best_gain = score; best_r = erow; best_step = K; }
        }
        if (best_r < 0) { fprintf(stderr, "FATAL: no cover row found!\n"); exit(1); }
        add_y_term(nd, best_r, best_step);
        nd->D += best_step;
        for (int j2 = 0; j2 < NV_FULL; j2++)
            if (A_FULL[best_r][j2]) col[j2] += (i128)best_step * A_FULL[best_r][j2];
    }
    int64_t g = nd->D;
    for (int k = 0; k < nd->ny; k++) g = gcd64(g, nd->y_val[k]);
    if (g > 1) {
        nd->D /= g;
        for (int k = 0; k < nd->ny; k++) nd->y_val[k] /= g;
    }
    if (!verify_leaf_full(nd, lo_full, hi_full, S_lim)) {
        fprintf(stderr, "FATAL: lifted leaf failed full verification!\n");
        exit(1);
    }
}

static void mark_used_pref(const Node *nd) {
    for (int k = 0; k < nd->ny; k++) {
        int r = nd->y_row[k];
        RMETA[r].pref = 1;
        if (RMETA[r].kind == 3) mark_plane_pref_s4(RMETA[r].a_idx);
    }
}

static Node *make_leaf_from_dual(const Bas *st, const int *lo_red, const int *hi_red, int S_lim, int inf_row) {
    Node *nd = (Node *)calloc(1, sizeof(Node));
    nd->is_leaf = 1;
    int slo = 0; for (int j = 0; j < NV; j++) slo += lo_red[j];
    if (slo > S_lim) {
        nd->D = 1; nd->ny = 0;
        lift_leaf_to_full(nd, lo_red, hi_red, S_lim);
        return nd;
    }
    if (inf_row >= 0) {
        nd->D = 0; nd->ny = 1; nd->y_row[0] = inf_row; nd->y_val[0] = 1;
        lift_leaf_to_full(nd, lo_red, hi_red, S_lim);
        mark_used_pref(nd);
        return nd;
    }
    static const int64_t SCALES[] = {
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 25, 30, 32, 36, 40, 48, 50, 60,
        72, 80, 90, 100, 120, 150, 180, 200, 240, 300, 360, 400, 500, 600, 800, 1000,
        1500, 2000, 3000, 5000, 10000, 20000, 50000, 100000, 200000, 500000, 1000000, 5000000, 10000000
    };
    int nsc = (int)(sizeof(SCALES) / sizeof(SCALES[0]));
    for (int si = 0; si < nsc; si++) {
        int64_t D = SCALES[si];
        nd->D = D; nd->ny = 0;
        for (int i = 0; i < NV; i++) if (st->basis[i] < NR && st->xB[i] > 1e-12) {
            int64_t w = (int64_t)llround(st->xB[i] * (double)D);
            if (w > 0) add_y_term(nd, st->basis[i], w);
        }
        if (verify_leaf_red(nd->D, nd->ny, nd->y_row, nd->y_val, lo_red, hi_red, S_lim)) {
            lift_leaf_to_full(nd, lo_red, hi_red, S_lim);
            mark_used_pref(nd);
            return nd;
        }
    }
    fprintf(stderr, "ERROR: Failed to scale Farkas cert! inf_row=%d slo=%d NV=%d\n", inf_row, slo, NV);
    exit(1);
}

static int S_LIM = 13;
static double CUTOFF_MARGIN = 0.25;
static int64_t D_BRANCH_THRESH = 2000;
static long long NB_NODES, NB_LEAVES, NB_SOLS;
static long long MAX_NODES_LIMIT = 500000;
static int ABORTED_LIMIT = 0;
static Bas BSTACK[128];

static void free_tree(Node *nd) {
    if (!nd) return;
    if (!nd->is_leaf) { free_tree(nd->left); free_tree(nd->right); }
    free(nd);
}

static Node *bnb_tree(int depth, const int *lo_in, const int *hi_in) {
    if (ABORTED_LIMIT || NB_NODES >= MAX_NODES_LIMIT || depth >= 120) { ABORTED_LIMIT = 1; return NULL; }
    NB_NODES++;
    int lo[MAXNV], hi[MAXNV];
    memcpy(lo, lo_in, sizeof(int) * NV);
    memcpy(hi, hi_in, sizeof(int) * NV);

    int slo = 0; for (int j = 0; j < NV; j++) slo += lo[j];
    if (slo > S_LIM) { NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, -1); }

    double x[MAXNV]; int inf_row = -1;
    double lb = solve_lp(&BSTACK[depth], lo, hi, x, (double)S_LIM + CUTOFF_MARGIN, &inf_row);
    if (inf_row >= 0) { NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, inf_row); }
    if (inf_row == -3) {
        bas_init(&BSTACK[depth]);
        lb = solve_lp(&BSTACK[depth], lo, hi, x, (double)S_LIM + 0.25, &inf_row);
        if (inf_row >= 0 || lb > (double)S_LIM + 1e-4) {
            NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, inf_row);
        }
    }
    if (lb > (double)S_LIM + 1e-4) {
        Node *cand = make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, -1);
        // If D is large and x has fractional variables and depth is small, try branching once to get tiny D!
        int has_frac = 0;
        if (cand->D > D_BRANCH_THRESH && depth < 26) {
            for (int j = 0; j < NV; j++)
                if (lo[j] < hi[j] && fabs(x[j] - round(x[j])) > 1e-4) { has_frac = 1; break; }
        }
        if (!has_frac) { NB_LEAVES++; return cand; }
        // Keep cand as fallback if branching doesn't improve or aborts; actually just branch!
        free_tree(cand);
    }

    int cands[MAXNV], nc = 0; double frac[MAXNV];
    for (int j = 0; j < NV; j++) if (lo[j] < hi[j]) {
        double f = fabs(x[j] - round(x[j]));
        if (f > 1e-5) { cands[nc] = j; frac[nc] = f; nc++; }
    }
    if (nc == 0) {
        int ok = 1;
        int sum_x = 0;
        for (int j = 0; j < NV; j++) sum_x += (int)llround(x[j]);
        if (sum_x > S_LIM) ok = 0;
        for (int i = 0; i < NR && ok; i++) {
            int s = 0;
            for (int j = 0; j < NV; j++) if (A[i][j]) s += (int)llround(x[j]);
            if (s < BRHS[i]) ok = 0;
        }
        if (ok) { NB_SOLS++; return NULL; }
        bas_init(&BSTACK[depth]);
        lb = solve_lp(&BSTACK[depth], lo, hi, x, (double)S_LIM + 1e-5, &inf_row);
        if (inf_row >= 0 || lb > (double)S_LIM + 1e-5) {
            NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, inf_row);
        }
        for (int j = 0; j < NV; j++) if (lo[j] < hi[j]) {
            double f = fabs(x[j] - round(x[j]));
            if (f > 1e-5) { cands[nc] = j; frac[nc] = f; nc++; }
        }
        if (nc == 0) { NB_SOLS++; return NULL; }
    }

    int bj = cands[0];
    if (nc > 1) {
        int max_test = (depth < 4) ? 16 : 10;
        for (int a = 0; a < nc && a < max_test; a++) {
            int best = a;
            for (int b = a + 1; b < nc; b++) if (frac[b] > frac[best]) best = b;
            int tj = cands[a]; cands[a] = cands[best]; cands[best] = tj;
            double tf = frac[a]; frac[a] = frac[best]; frac[best] = tf;
        }
        int nt = nc < max_test ? nc : max_test;
        double best_score = -1.0;
        static Bas btmp;
        for (int ci = 0; ci < nt; ci++) {
            int j = cands[ci];
            int sp = (int)floor(x[j]);
            if (sp < lo[j]) sp = lo[j];
            if (sp >= hi[j]) sp = hi[j] - 1;
            int ir1 = -1, ir2 = -1;
            int h1[MAXNV]; memcpy(h1, hi, sizeof(int) * NV); h1[j] = sp;
            btmp = BSTACK[depth];
            double lb1 = solve_lp(&btmp, lo, h1, NULL, (double)S_LIM + 0.05, &ir1);
            if (ir1 >= 0 || lb1 > S_LIM + 1e-4) lb1 = S_LIM + 1.0;
            int l2[MAXNV]; memcpy(l2, lo, sizeof(int) * NV); l2[j] = sp + 1;
            btmp = BSTACK[depth];
            double lb2 = solve_lp(&btmp, l2, hi, NULL, (double)S_LIM + 0.05, &ir2);
            if (ir2 >= 0 || lb2 > S_LIM + 1e-4) lb2 = S_LIM + 1.0;
            double mn = lb1 < lb2 ? lb1 : lb2;
            double mx = lb1 > lb2 ? lb1 : lb2;
            double sc = 10.0 * mn + mx;
            if (sc > best_score) { best_score = sc; bj = j; }
            if (mn >= S_LIM + 0.99) break;
        }
    }
    int sp = (int)floor(x[bj]);
    if (sp < lo[bj]) sp = lo[bj];
    if (sp >= hi[bj]) sp = hi[bj] - 1;

    Node *nd = (Node *)calloc(1, sizeof(Node));
    nd->is_leaf = 0; nd->var_full = RED_TO_FULL[bj]; nd->split = sp;
    BSTACK[depth + 1] = BSTACK[depth];
    int h1[MAXNV]; memcpy(h1, hi, sizeof(int) * NV); h1[bj] = sp;
    nd->left = bnb_tree(depth + 1, lo, h1);
    if (!nd->left) { free(nd); return NULL; }
    BSTACK[depth + 1] = BSTACK[depth];
    int l2[MAXNV]; memcpy(l2, lo, sizeof(int) * NV); l2[bj] = sp + 1;
    nd->right = bnb_tree(depth + 1, l2, hi);
    if (!nd->right) { free_tree(nd->left); free(nd); return NULL; }
    return nd;
}

// ---------- Audit & JSON Export ----------

static int64_t MAX_D = 0, MAX_W = 0;
static int USED_ROW[MR];

static void audit_tree_full(const Node *nd, const int *lo_full, const int *hi_full,
                            int *leaves, int *dmax, int64_t *orb_max_d, int d) {
    if (d > *dmax) *dmax = d;
    if (nd->is_leaf) {
        (*leaves)++;
        if (!verify_leaf_full(nd, lo_full, hi_full, S_LIM)) {
            fprintf(stderr, "AUDIT FAILED AT DEPTH %d!\n", d); exit(1);
        }
        if (nd->D > MAX_D) MAX_D = nd->D;
        if (nd->D > *orb_max_d) *orb_max_d = nd->D;
        for (int k = 0; k < nd->ny; k++) {
            USED_ROW[nd->y_row[k]] = 1;
            if (nd->y_val[k] > MAX_W) MAX_W = nd->y_val[k];
        }
        return;
    }
    int h1[MAXNV]; memcpy(h1, hi_full, sizeof(int) * NV_FULL); h1[nd->var_full] = nd->split;
    audit_tree_full(nd->left, lo_full, h1, leaves, dmax, orb_max_d, d + 1);
    int l2[MAXNV]; memcpy(l2, lo_full, sizeof(int) * NV_FULL); l2[nd->var_full] = nd->split + 1;
    audit_tree_full(nd->right, l2, hi_full, leaves, dmax, orb_max_d, d + 1);
}

static void write_tree_json(FILE *fp, const Node *nd) {
    if (nd->is_leaf) {
        fprintf(fp, "{\"L\":%lld,\"y\":[", (long long)nd->D);
        for (int k = 0; k < nd->ny; k++) {
            if (k) fputc(',', fp);
            fprintf(fp, "[%d,%lld]", nd->y_row[k], (long long)nd->y_val[k]);
        }
        fprintf(fp, "]}");
    } else {
        fprintf(fp, "{\"v\":%d,\"s\":%d,\"l\":", WLIST_FULL[nd->var_full], nd->split);
        write_tree_json(fp, nd->left);
        fprintf(fp, ",\"r\":");
        write_tree_json(fp, nd->right);
        fputc('}', fp);
    }
}

static void remap_tree(Node *p, const int *rmap) {
    if (p->is_leaf) {
        for (int k = 0; k < p->ny; k++) p->y_row[k] = rmap[p->y_row[k]];
    } else {
        remap_tree(p->left, rmap);
        remap_tree(p->right, rmap);
    }
}

static void kernel_basis_u0(int u0_int, int B5[5]) {
    int u[6]; int_to_vec(u0_int, 6, u);
    int piv = 0;
    for (int i = 0; i < 6; i++) if (u[i]) { piv = i; break; }
    int inv_p = (u[piv] == 1) ? 1 : 2;
    int nb = 0;
    for (int j = 0; j < 6; j++) {
        if (j == piv) continue;
        int v[6] = {0};
        v[j] = 1;
        v[piv] = (3 - (u[j] * inv_p) % 3) % 3;
        B5[nb++] = vec_to_int(v, 6);
    }
}

static void build_orbit_lp(int oi, const int *killed, int r_target, int use_2d_rank, int B5_out[5]) {
    int u0_idx = ORB_REP[oi];
    int u0_int = P5[u0_idx];
    kernel_basis_u0(u0_int, B5_out);

    int B5v[5][6];
    for (int k = 0; k < 5; k++) int_to_vec(B5_out[k], 6, B5v[k]);

    int alive_p4[121] = {0};
    for (int ui = 0; ui < 364; ui++) if (!killed[ui]) {
        int wv[5];
        for (int k = 0; k < 5; k++) wv[k] = dot_f3_int(P5[ui], B5_out[k], 6);
        int wc = canon_proj_vec(wv, 5);
        if (wc > 0) alive_p4[P4_IDX[wc]] = 1;
    }
    NV_FULL = 0;
    int alive_p4_idx[MAXNV];
    for (int wi = 0; wi < 121; wi++) if (alive_p4[wi]) {
        WLIST_FULL[NV_FULL] = P4[wi];
        alive_p4_idx[NV_FULL] = wi;
        NV_FULL++;
    }

    int A5_int[121], A5_idx[121], LB1[121];
    int irred_lb = (r_target == 14) ? 11 : 10;
    for (int ci = 0; ci < 121; ci++) {
        int cv[5], av[6] = {0};
        int_to_vec(P4[ci], 5, cv);
        for (int k = 0; k < 5; k++) if (cv[k])
            for (int i = 0; i < 6; i++) av[i] = (av[i] + cv[k] * B5v[k][i]) % 3;
        int ac = canon_proj_vec(av, 6);
        A5_int[ci] = ac;
        A5_idx[ci] = P5_IDX[ac];
        LB1[ci] = IS_IRRED5[A5_idx[ci]] ? irred_lb : 6;
    }

    NR = 0;
    for (int ci = 0; ci < 121; ci++) {
        for (int j = 0; j < NV_FULL; j++) A_FULL[NR][j] = M1[ci][alive_p4_idx[j]];
        BRHS[NR] = LB1[ci];
        RMETA[NR] = (RowMeta){1, {A5_int[ci], 0, 0, 0}, {A5_idx[ci], 0, 0, 0}, LB1[ci], 1};
        NR++;
    }
    for (int pi = 0; pi < N_PLANES4; pi++) {
        int p0 = PLANES4[pi].p[0], p1 = PLANES4[pi].p[1], p2 = PLANES4[pi].p[2], p3 = PLANES4[pi].p[3];
        int r_alg = (LB1[p0] + LB1[p1] + LB1[p2] + LB1[p3] + 2) / 3;
        int r_rk = use_2d_rank ? (6 + poly_gcd_deg_d1(A5_int[p0], A5_int[p1])) : 0;
        int rk = r_rk > r_alg ? r_rk : r_alg;
        if (rk <= 8) continue;
        for (int j = 0; j < NV_FULL; j++) A_FULL[NR][j] = M2[pi][alive_p4_idx[j]];
        BRHS[NR] = rk;
        int kind = (r_rk > r_alg) ? 3 : 2;
        int i0 = A5_idx[p0], i1 = A5_idx[p1];
        int x = i0 < i1 ? i0 : i1, y = i0 < i1 ? i1 : i0;
        int pref = (kind == 2) ? 1 : (int)G_2D_PREF[x][y];
        RMETA[NR] = (RowMeta){kind,
            {A5_int[p0], A5_int[p1], A5_int[p2], A5_int[p3]},
            {A5_idx[p0], A5_idx[p1], A5_idx[p2], A5_idx[p3]},
            rk, pref};
        NR++;
    }

    memset(IS_FORCED_ZERO, 0, sizeof(IS_FORCED_ZERO));
    N_COVER_ROWS = 0;
    for (int r = 0; r < NR; r++) {
        if (BRHS[r] == S_LIM) {
            COVER_ROWS[N_COVER_ROWS++] = r;
            for (int j = 0; j < NV_FULL; j++)
                if (A_FULL[r][j] == 0) IS_FORCED_ZERO[j] = 1;
        }
    }
    NV = 0;
    for (int j = 0; j < NV_FULL; j++) {
        if (!IS_FORCED_ZERO[j]) RED_TO_FULL[NV++] = j;
    }
    for (int r = 0; r < NR; r++) {
        for (int jr = 0; jr < NV; jr++) A[r][jr] = A_FULL[r][RED_TO_FULL[jr]];
    }
}

int main(int argc, char **argv) {
    int use_2d_rank = 1;
    int r_target = 14;
    const char *out_path = "f3_p6_farkas_cert.json";
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--alg-only")) use_2d_rank = 0;
        else if (!strcmp(argv[i], "--r") && i + 1 < argc) r_target = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--out") && i + 1 < argc) out_path = argv[++i];
        else if (!strcmp(argv[i], "--cutoff") && i + 1 < argc) CUTOFF_MARGIN = atof(argv[++i]);
        else if (!strcmp(argv[i], "--d-thresh") && i + 1 < argc) D_BRANCH_THRESH = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--max-nodes") && i + 1 < argc) MAX_NODES_LIMIT = atoll(argv[++i]);
    }
    S_LIM = r_target - 1;
    init_f3_geometry();
    for (int j = 0; j < MAXNV; j++) PERT[j] = 1.0 + 1e-8 * (j + 1);

    // Optimized order: kill easy 24-pt orbits early (17, 13, 20, 19, 21, 10, 14, 22, 9)
    // right after the ultra-cheap root/3-leaf orbits (15, 6)!
    int order[23] = {15, 6, 17, 13, 8, 12, 16, 5, 20, 21, 19, 10, 14, 22, 9, 3, 2, 7, 1, 4, 18, 11, 0};
    int killed[364] = {0};

    FILE *fp = NULL;
    if (out_path && strcmp(out_path, "none") != 0) {
        fp = fopen(out_path, "w");
        if (!fp) { perror("fopen"); return 1; }
        fprintf(fp, "{\n\"field\":3,\"problem\":\"P6\",\"n\":6,\"target_rank\":%d,\"S_lim\":%d,\"irred5_lb\":%d,\"orbits\":[\n",
                r_target, S_LIM, r_target == 14 ? 11 : 10);
    }

    int grand_leaves = 0, grand_nodes = 0;
    int canon2d_list[1000][5]; // [a0, a1, a2, a3, rhs]
    int n_canon2d = 0;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    for (int step = 0; step < 23; step++) {
        int oi = order[step];
        int B5[5];
        build_orbit_lp(oi, killed, r_target, use_2d_rank, B5);

        struct timespec ts0, ts1;
        clock_gettime(CLOCK_MONOTONIC, &ts0);
        bas_init(&BSTACK[0]);
        int lo[MAXNV] = {0}, hi[MAXNV];
        for (int j = 0; j < NV; j++) hi[j] = S_LIM;
        NB_NODES = NB_LEAVES = NB_SOLS = 0;
        ABORTED_LIMIT = 0;

        Node *root = bnb_tree(0, lo, hi);
        clock_gettime(CLOCK_MONOTONIC, &ts1);
        double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

        if (NB_SOLS > 0 || !root || ABORTED_LIMIT) {
            printf("Step %2d: Orb %2d (u0=%3d, sz=%2d, NV=%3d->%3d): %s (nodes=%lld, %.3fs)\n",
                   step + 1, oi, P5[ORB_REP[oi]], ORB_SZ[oi], NV_FULL, NV,
                   NB_SOLS > 0 ? "SAT (FEASIBLE!)" : "ABORTED_LIMIT", NB_NODES, dt);
            if (fp) fclose(fp);
            return NB_SOLS > 0 ? 2 : 3;
        }

        memset(USED_ROW, 0, sizeof(USED_ROW));
        int lo_full[MAXNV] = {0}, hi_full[MAXNV];
        for (int j = 0; j < NV_FULL; j++) hi_full[j] = S_LIM;
        int chk_leaves = 0, dmax = 0;
        int64_t orb_max_d = 0;
        audit_tree_full(root, lo_full, hi_full, &chk_leaves, &dmax, &orb_max_d, 0);

        int r1 = 0, r1i = 0, r2a = 0, r2r = 0;
        for (int r = 0; r < NR; r++) if (USED_ROW[r]) {
            if (RMETA[r].kind == 1) { if (RMETA[r].rhs > 6) r1i++; else r1++; }
            else if (RMETA[r].kind == 2) r2a++;
            else if (RMETA[r].kind == 3) {
                r2r++;
                int cp[4]; canon_plane_s4(RMETA[r].a_idx, cp);
                int found = 0;
                for (int q = 0; q < n_canon2d; q++) {
                    if (canon2d_list[q][0]==cp[0] && canon2d_list[q][1]==cp[1] &&
                        canon2d_list[q][2]==cp[2] && canon2d_list[q][3]==cp[3] &&
                        canon2d_list[q][4]==RMETA[r].rhs) { found = 1; break; }
                }
                if (!found && n_canon2d < 1000) {
                    for (int k = 0; k < 4; k++) canon2d_list[n_canon2d][k] = cp[k];
                    canon2d_list[n_canon2d][4] = RMETA[r].rhs;
                    n_canon2d++;
                }
            }
        }
        grand_leaves += chk_leaves;
        grand_nodes += (int)NB_NODES;
        printf("Step %2d: Orb %2d (u0=%3d, sz=%2d, NV=%3d->%3d): leaves=%3d depth=%2d maxD=%6lld (1D=%2d irr=%2d 2Da=%2d 2Dr=%3d) %.3fs VERIFIED!\n",
               step + 1, oi, P5[ORB_REP[oi]], ORB_SZ[oi], NV_FULL, NV,
               chk_leaves, dmax, (long long)orb_max_d, r1, r1i, r2a, r2r, dt);
        fflush(stdout);

        if (fp) {
            int rmap[MR], nused = 0;
            for (int r = 0; r < NR; r++) rmap[r] = USED_ROW[r] ? (nused++) : -1;
            remap_tree(root, rmap);
            if (step) fprintf(fp, ",\n");
            fprintf(fp, "{\"orbit_id\":%d,\"orbit_size\":%d,\"u0\":%d,\"B5\":[%d,%d,%d,%d,%d],\"alive_w\":[",
                    oi, ORB_SZ[oi], P5[ORB_REP[oi]], B5[0], B5[1], B5[2], B5[3], B5[4]);
            for (int j = 0; j < NV_FULL; j++) fprintf(fp, "%s%d", j ? "," : "", WLIST_FULL[j]);
            fprintf(fp, "],\"rows\":[");
            int first = 1;
            for (int r = 0; r < NR; r++) if (USED_ROW[r]) {
                if (!first) fputc(',', fp);
                first = 0;
                fprintf(fp, "[%d,%d,%d,%d,%d,%d]",
                        RMETA[r].kind, RMETA[r].a[0], RMETA[r].a[1], RMETA[r].a[2], RMETA[r].a[3], RMETA[r].rhs);
            }
            fprintf(fp, "],\"tree\":");
            write_tree_json(fp, root);
            fprintf(fp, "}");
        }

        free_tree(root);
        for (int u = 0; u < 364; u++) if (ORB_ID[u] == oi) killed[u] = 1;
    }

    if (fp) {
        fprintf(fp, "\n]}\n");
        fclose(fp);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double tot = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("\nTOTAL VERIFIED LEAVES = %d (nodes=%d) across 23 orbits in %.3fs!\n", grand_leaves, grand_nodes, tot);
    printf("MAX_D = %lld, MAX_W = %lld, S_4-canonical 2D_rank orbits = %d\n",
           (long long)MAX_D, (long long)MAX_W, n_canon2d);
    return 0;
}
