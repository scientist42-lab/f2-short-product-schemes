// 63-Variable Cascading Borel-Orbit Exact Nat-Farkas B&B Prover & Certificate Exporter
// for F_2: M(6, 10) = 17 (proving NO rank-16 scheme exists!).
//
// Mathematical structure:
//   Variables y[0..62] = multiplicity of u = j+1 in {1..63}, sum y_j <= 16.
//   Since rk(T(e_5)) = 5 >= 1, any rank-16 scheme MUST have some u in {32..63}.
//   Borel symmetry B_2(F_2) (order 2, verified algebraically) partitions {32..63} into 16 orbits.
//   In cascading order oi = 0..15:
//     Assume y[ku-1] = 0 for all previously refuted orbits ku, and y[rep-1] >= 1.
//     Refute via exact unsigned-Nat Farkas B&B tree using ONLY:
//       - Kind 1: 1D slice ranks (63 rows, with |S_f| >= 8 on the 6 irreducible quintics I_{5,2})
//       - Kind 2: Exact 2D pencil ranks (651 rows from exact_2d_10.txt)
//       - Kind 3: Exact 3D subspace ranks (1395 rows from exact_3d_10.txt)
//       - Kind 4: Exact 4D subspace ranks (651 certified rows from exact_4d_10_all651_certified.txt)
//   Every Farkas leaf is verified in exact __int128 arithmetic with ZERO floats!
//
// Compile: gcc -O3 -march=native -Wall -Wextra -o m610_farkas63 m610_farkas63.c -lm

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

typedef __int128 i128;

static inline int par64(uint32_t x) { return __builtin_parity(x); }

static int rk_f2(const uint32_t *masks, int n) {
    uint32_t bas[16]; int rk = 0;
    for (int i = 0; i < n; i++) {
        uint32_t x = masks[i];
        for (int b = 0; b < rk; b++) if ((x ^ bas[b]) < x) x ^= bas[b];
        if (x) {
            bas[rk++] = x;
            for (int k = rk - 1; k > 0 && bas[k] > bas[k - 1]; k--) {
                uint32_t t = bas[k]; bas[k] = bas[k - 1]; bas[k - 1] = t;
            }
        }
    }
    return rk;
}

static int binom2(int n, int k) { return (k < 0 || k > n) ? 0 : (((k & n) == k) ? 1 : 0); }

#define NV 63
#define MR 3200
#define MAX_Y 128

typedef struct {
    int kind; // 1=1D, 2=2D_exact, 3=3D_exact, 4=4D_exact
    int p[7]; // kind 1: p[0]=a; kind 2: a,b,c; kind 3: 7 pts; kind 4: u0,u1,u2
    int rhs;
    int pref;
} RowMeta;

static int NR = 0;
static uint8_t A[MR][NV];
static int BRHS[MR];
static RowMeta RMETA[MR];
static double PERT[NV];
static int ORB_REP[16], ORB_PARTNER[16];

static int L_OUT = 10, S_LIM = 16, IRRED5_LB = 8;
static int64_t D_BRANCH_THRESH = 2000;
static long long MAX_NODES_LIMIT = 500000;

static void init_all(const char *ex2d, const char *ex3d, const char *ex4d) {
    uint32_t full_mask = (1u << L_OUT) - 1u;
    int is_ir5[64] = {0};
    int ir5[6] = {37, 41, 47, 55, 59, 61};
    for (int i = 0; i < 6; i++) is_ir5[ir5[i]] = 1;

    NR = 0;
    // 1D rows (63)
    for (int a = 1; a < 64; a++) {
        uint32_t im[6];
        for (int j = 0; j < 6; j++) im[j] = ((uint32_t)a << j) & full_mask;
        int rk = rk_f2(im, 6);
        if (is_ir5[a] && rk < IRRED5_LB) rk = IRRED5_LB;
        for (int j = 0; j < NV; j++) A[NR][j] = (uint8_t)par64((uint32_t)(j + 1) & (uint32_t)a);
        BRHS[NR] = rk;
        memset(&RMETA[NR], 0, sizeof(RowMeta));
        RMETA[NR].kind = 1; RMETA[NR].p[0] = a; RMETA[NR].rhs = rk; RMETA[NR].pref = 1;
        NR++;
    }
    // 2D exact rows (651)
    if (ex2d) {
        FILE *fp = fopen(ex2d, "r"); if (!fp) { perror("ex2d"); exit(1); }
        int a, b, c, v;
        while (fscanf(fp, "%d %d %d %d", &a, &b, &c, &v) == 4) {
            for (int j = 0; j < NV; j++) {
                uint32_t u = (uint32_t)(j + 1);
                A[NR][j] = (uint8_t)(par64(u & (uint32_t)a) | par64(u & (uint32_t)b));
            }
            BRHS[NR] = v;
            memset(&RMETA[NR], 0, sizeof(RowMeta));
            RMETA[NR].kind = 2; RMETA[NR].p[0] = a; RMETA[NR].p[1] = b; RMETA[NR].p[2] = c; RMETA[NR].rhs = v; RMETA[NR].pref = 1;
            NR++;
        }
        fclose(fp);
    }
    // 3D exact rows (1395)
    if (ex3d) {
        FILE *fp = fopen(ex3d, "r"); if (!fp) { perror("ex3d"); exit(1); }
        int ps[7], uo, ex;
        while (fscanf(fp, "%d %d %d %d %d %d %d %d %d",
                      &ps[0], &ps[1], &ps[2], &ps[3], &ps[4], &ps[5], &ps[6], &uo, &ex) == 9) {
            for (int j = 0; j < NV; j++) {
                uint32_t u = (uint32_t)(j + 1);
                int hit = 0;
                for (int k = 0; k < 7; k++) if (par64(u & (uint32_t)ps[k])) { hit = 1; break; }
                A[NR][j] = (uint8_t)hit;
            }
            BRHS[NR] = ex;
            memset(&RMETA[NR], 0, sizeof(RowMeta));
            RMETA[NR].kind = 3;
            for (int k = 0; k < 7; k++) RMETA[NR].p[k] = ps[k];
            RMETA[NR].rhs = ex; RMETA[NR].pref = 1;
            NR++;
        }
        fclose(fp);
    }
    // 4D exact rows (496)
    if (ex4d) {
        FILE *fp = fopen(ex4d, "r"); if (!fp) { perror("ex4d"); exit(1); }
        int a, b, c, v;
        while (fscanf(fp, "%d %d %d %d", &a, &b, &c, &v) == 4) {
            for (int j = 0; j < NV; j++) {
                int u = j + 1;
                A[NR][j] = (uint8_t)((u != a && u != b && u != c) ? 1 : 0);
            }
            BRHS[NR] = v;
            memset(&RMETA[NR], 0, sizeof(RowMeta));
            RMETA[NR].kind = 4; RMETA[NR].p[0] = a; RMETA[NR].p[1] = b; RMETA[NR].p[2] = c; RMETA[NR].rhs = v; RMETA[NR].pref = 1;
            NR++;
        }
        fclose(fp);
    }

    // Borel B_2(F_2) orbits on 32..63
    int R6[6][6] = {{0}};
    for (int r = 0; r < 6; r++) for (int i = 0; i <= r; i++) R6[r][i] = binom2(5 - i, r - i);
    int u_map[64] = {0};
    for (int u = 0; u < 64; u++) {
        int u2 = 0;
        for (int i = 0; i < 6; i++) { int s = 0; for (int r = 0; r < 6; r++) s ^= R6[r][i] & ((u >> r) & 1); if (s) u2 |= 1 << i; }
        u_map[u] = u2;
    }
    int seen[64] = {0}, no = 0;
    for (int u = 32; u < 64; u++) if (!seen[u]) {
        int p = u_map[u]; seen[u] = seen[p] = 1;
        ORB_REP[no] = u < p ? u : p; ORB_PARTNER[no] = u < p ? p : u; no++;
    }
    for (int j = 0; j < NV; j++) PERT[j] = 1.0 - 1e-7 * (double)(j + 1) - 1e-10 * (double)((j * 17 + 3) % 63);
}

typedef struct { int basis[NV]; double Binv[NV][NV]; double xB[NV]; } Bas;

static void bas_init(Bas *st) {
    for (int i = 0; i < NV; i++) {
        for (int j = 0; j < NV; j++) st->Binv[i][j] = 0.0;
        st->basis[i] = MR + NV + i; st->Binv[i][i] = 1.0; st->xB[i] = PERT[i];
    }
}

static int bas_ref(Bas *st) {
    double M[NV][NV], Inv[NV][NV];
    for (int i = 0; i < NV; i++) { for (int j = 0; j < NV; j++) { M[i][j] = 0.0; Inv[i][j] = 0.0; } Inv[i][i] = 1.0; }
    for (int c = 0; c < NV; c++) {
        int bc = st->basis[c];
        if (bc < NR) { for (int i = 0; i < NV; i++) M[i][c] = (double)A[bc][i]; }
        else if (bc < MR + NV) M[bc - MR][c] = -1.0;
        else M[bc - MR - NV][c] = 1.0;
    }
    for (int k = 0; k < NV; k++) {
        int piv = k; double best = fabs(M[k][k]);
        for (int i = k + 1; i < NV; i++) if (fabs(M[i][k]) > best) { best = fabs(M[i][k]); piv = i; }
        if (best < 1e-11) return 0;
        if (piv != k) for (int j = 0; j < NV; j++) {
            double t = M[k][j]; M[k][j] = M[piv][j]; M[piv][j] = t;
            t = Inv[k][j]; Inv[k][j] = Inv[piv][j]; Inv[piv][j] = t;
        }
        double invd = 1.0 / M[k][k];
        for (int j = 0; j < NV; j++) { M[k][j] *= invd; Inv[k][j] *= invd; }
        for (int i = 0; i < NV; i++) if (i != k && fabs(M[i][k]) > 1e-15) {
            double f = M[i][k];
            for (int j = 0; j < NV; j++) { M[i][j] -= f * M[k][j]; Inv[i][j] -= f * Inv[k][j]; }
        }
    }
    for (int i = 0; i < NV; i++) for (int j = 0; j < NV; j++) st->Binv[i][j] = Inv[i][j];
    for (int i = 0; i < NV; i++) {
        double sp = 0; for (int j = 0; j < NV; j++) sp += st->Binv[i][j] * PERT[j];
        if (sp < -1e-6) return 0;
        st->xB[i] = sp < 0 ? 0 : sp;
    }
    return 1;
}

static double cert_lb(const Bas *st, const double *bp, const double *ub, double slo) {
    double ATy[NV] = {0}, obj = 0.0;
    for (int i = 0; i < NV; i++) if (st->xB[i] > 0) {
        int bc = st->basis[i]; double v = st->xB[i];
        if (bc < NR) {
            obj += bp[bc] * v;
            const uint8_t *Ar = A[bc];
            for (int j = 0; j < NV; j++) if (Ar[j]) ATy[j] += (double)Ar[j] * v;
        } else if (bc >= MR && bc < MR + NV) { int jj = bc - MR; obj -= ub[jj] * v; ATy[jj] -= v; }
    }
    for (int j = 0; j < NV; j++) if (ATy[j] > 1.0) obj -= ub[j] * (ATy[j] - 1.0);
    return slo + obj;
}

static double solve_lp(Bas *st, const int *lo, const int *hi, double *xout, double cutoff, int *inf_row) {
    *inf_row = -1;
    double slo = 0, bp[MR], ub[NV];
    for (int j = 0; j < NV; j++) {
        if (lo[j] > hi[j]) { *inf_row = -2; return 1e9; }
        slo += lo[j]; ub[j] = (double)(hi[j] - lo[j]);
    }
    for (int i = 0; i < NR; i++) {
        int al = 0, ah = 0; const uint8_t *Ar = A[i];
        for (int j = 0; j < NV; j++) if (Ar[j]) { al += (int)Ar[j] * lo[j]; ah += (int)Ar[j] * hi[j]; }
        if (ah < BRHS[i]) { *inf_row = i; return 1e9; }
        bp[i] = (double)(BRHS[i] - al);
    }
    double c0 = cert_lb(st, bp, ub, slo);
    if (c0 > cutoff) return c0;
    double pi[NV], dcol[NV]; int did_ref = 0;
    for (int it = 0; it < 4000; it++) {
        if (it > 0 && it % 200 == 0) { if (!bas_ref(st)) bas_init(st); }
        for (int j = 0; j < NV; j++) pi[j] = 0.0;
        for (int i = 0; i < NV; i++) {
            int bc = st->basis[i];
            double cb = (bc < NR) ? bp[bc] : (bc >= MR && bc < MR + NV ? -ub[bc - MR] : 0.0);
            if (cb != 0.0) { const double *Bi = st->Binv[i]; for (int j = 0; j < NV; j++) pi[j] += cb * Bi[j]; }
        }
        int enter = -1; double best = 1e-7;
        for (int i = 0; i < NR; i++) {
            double dot = 0; const uint8_t *Ar = A[i];
            for (int j = 0; j < NV; j++) if (Ar[j]) dot += (double)Ar[j] * pi[j];
            double rc = bp[i] - dot;
            if (rc > best) { best = rc; enter = i; }
        }
        for (int j = 0; j < NV; j++) {
            if (-ub[j] + pi[j] > best) { best = -ub[j] + pi[j]; enter = MR + j; }
            if (-pi[j] > best) { best = -pi[j]; enter = MR + NV + j; }
        }
        if (enter < 0) break;
        if (enter < NR) {
            const uint8_t *Ae = A[enter];
            for (int i = 0; i < NV; i++) { double s = 0; const double *Bi = st->Binv[i]; for (int j = 0; j < NV; j++) if (Ae[j]) s += (double)Ae[j] * Bi[j]; dcol[i] = s; }
        } else if (enter < MR + NV) { int jj = enter - MR; for (int i = 0; i < NV; i++) dcol[i] = -st->Binv[i][jj]; }
        else { int jj = enter - MR - NV; for (int i = 0; i < NV; i++) dcol[i] = st->Binv[i][jj]; }

        int leave = -1; double mr = 1e300;
        for (int i = 0; i < NV; i++) if (dcol[i] > 1e-9) {
            double rat = st->xB[i] / dcol[i];
            if (rat < mr - 1e-12 || (fabs(rat - mr) <= 1e-12 && st->basis[i] < st->basis[leave])) { mr = rat; leave = i; }
        }
        if (leave < 0) { if (!did_ref) { did_ref = 1; if (!bas_ref(st)) bas_init(st); continue; } *inf_row = -3; return 1e9; }
        did_ref = 0;
        double invp = 1.0 / dcol[leave]; double *Bl = st->Binv[leave];
        for (int j = 0; j < NV; j++) Bl[j] *= invp;
        st->xB[leave] *= invp;
        for (int i = 0; i < NV; i++) if (i != leave && fabs(dcol[i]) > 1e-15) {
            double f = dcol[i]; double *Bi = st->Binv[i];
            for (int j = 0; j < NV; j++) Bi[j] -= f * Bl[j];
            st->xB[i] -= f * st->xB[leave];
            if (st->xB[i] < 0 && st->xB[i] > -1e-11) st->xB[i] = 0;
        }
        st->basis[leave] = enter;
        if ((it & 15) == 15) { double cc = cert_lb(st, bp, ub, slo); if (cc > cutoff) return cc; }
    }
    if (xout) {
        for (int j = 0; j < NV; j++) pi[j] = 0.0;
        for (int i = 0; i < NV; i++) {
            int bc = st->basis[i];
            double cb = (bc < NR) ? bp[bc] : (bc >= MR && bc < MR + NV ? -ub[bc - MR] : 0.0);
            if (cb != 0.0) { const double *Bi = st->Binv[i]; for (int j = 0; j < NV; j++) pi[j] += cb * Bi[j]; }
        }
        for (int j = 0; j < NV; j++) xout[j] = (double)lo[j] + pi[j];
    }
    return cert_lb(st, bp, ub, slo);
}

typedef struct Node {
    int is_leaf, var_idx, split;
    struct Node *left, *right;
    int64_t D; int ny; int y_row[MAX_Y]; int64_t y_val[MAX_Y];
} Node;

static int64_t gcd64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a;
}

static int verify_leaf(int64_t D, int ny, const int *y_row, const int64_t *y_val,
                       const int *lo, const int *hi, int s_lim) {
    if (D < 0) return 0;
    i128 col[NV] = {0}, rhs_sum = 0;
    for (int k = 0; k < ny; k++) {
        int r = y_row[k]; int64_t w = y_val[k];
        if (w < 0 || r < 0 || r >= NR) return 0;
        rhs_sum += (i128)w * BRHS[r];
        const uint8_t *Ar = A[r];
        for (int j = 0; j < NV; j++) if (Ar[j]) col[j] += (i128)w * Ar[j];
    }
    i128 lhs = (i128)D * s_lim, rhs = rhs_sum;
    for (int j = 0; j < NV; j++) {
        if (col[j] > (i128)D) lhs += (col[j] - (i128)D) * hi[j];
        else rhs += ((i128)D - col[j]) * lo[j];
    }
    return lhs < rhs;
}

static void add_y_term(Node *nd, int r, int64_t w) {
    if (w <= 0) return;
    for (int k = 0; k < nd->ny; k++) if (nd->y_row[k] == r) { nd->y_val[k] += w; return; }
    if (nd->ny >= MAX_Y) { fprintf(stderr, "BUG MAX_Y\n"); exit(1); }
    nd->y_row[nd->ny] = r; nd->y_val[nd->ny] = w; nd->ny++;
}

static Node *make_leaf_from_dual(const Bas *st, const int *lo, const int *hi, int s_lim, int inf_row) {
    Node *nd = (Node *)calloc(1, sizeof(Node));
    nd->is_leaf = 1;
    int slo = 0; for (int j = 0; j < NV; j++) slo += lo[j];
    if (slo > s_lim) { nd->D = 1; nd->ny = 0; return nd; }
    if (inf_row >= 0) { nd->D = 0; nd->ny = 1; nd->y_row[0] = inf_row; nd->y_val[0] = 1; return nd; }
    static const int64_t SCALES[] = {
        1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,24,25,30,32,36,40,48,50,60,72,80,90,100,120,150,180,200,
        240,300,360,400,500,600,800,1000,1500,2000,3000,5000,10000,20000,50000,100000,500000,1000000,10000000
    };
    int nsc = (int)(sizeof(SCALES) / sizeof(SCALES[0]));
    for (int si = 0; si < nsc; si++) {
        int64_t D = SCALES[si];
        nd->D = D; nd->ny = 0;
        for (int i = 0; i < NV; i++) if (st->basis[i] < NR && st->xB[i] > 1e-12) {
            int64_t w = (int64_t)llround(st->xB[i] * (double)D);
            if (w > 0) add_y_term(nd, st->basis[i], w);
        }
        if (verify_leaf(nd->D, nd->ny, nd->y_row, nd->y_val, lo, hi, s_lim)) {
            int64_t g = nd->D;
            for (int k = 0; k < nd->ny; k++) g = gcd64(g, nd->y_val[k]);
            if (g > 1) { nd->D /= g; for (int k = 0; k < nd->ny; k++) nd->y_val[k] /= g; }
            return nd;
        }
    }
    fprintf(stderr, "ERROR: Failed to scale Farkas cert!\n"); exit(1);
}

static long long NB_NODES, NB_LEAVES, NB_SOLS;
static int ABORTED_LIMIT = 0;
static Bas BSTACK[128];

static void free_tree(Node *nd) { if (!nd) return; if (!nd->is_leaf) { free_tree(nd->left); free_tree(nd->right); } free(nd); }

static Node *bnb_tree(int depth, const int *lo_in, const int *hi_in) {
    if (ABORTED_LIMIT || NB_NODES >= MAX_NODES_LIMIT || depth >= 120) { ABORTED_LIMIT = 1; return NULL; }
    NB_NODES++;
    int lo[NV], hi[NV];
    memcpy(lo, lo_in, sizeof(int) * NV); memcpy(hi, hi_in, sizeof(int) * NV);

    int slo = 0; for (int j = 0; j < NV; j++) slo += lo[j];
    if (slo > S_LIM) { NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, -1); }

    double x[NV]; int inf_row = -1;
    double lb = solve_lp(&BSTACK[depth], lo, hi, x, (double)S_LIM + 0.15, &inf_row);
    if (inf_row >= 0) { NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, inf_row); }
    if (inf_row == -3) {
        bas_init(&BSTACK[depth]);
        lb = solve_lp(&BSTACK[depth], lo, hi, x, (double)S_LIM + 0.15, &inf_row);
        if (inf_row >= 0 || lb > (double)S_LIM + 1e-4) { NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, inf_row); }
    }
    if (lb > (double)S_LIM + 1e-4) {
        Node *cand = make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, -1);
        int has_frac = 0;
        if (cand->D > D_BRANCH_THRESH && depth < 16) {
            for (int j = 0; j < NV; j++) if (lo[j] < hi[j] && fabs(x[j] - round(x[j])) > 1e-4) { has_frac = 1; break; }
        }
        if (!has_frac) { NB_LEAVES++; return cand; }
        free_tree(cand);
    }

    int cands[NV], nc = 0; double frac[NV];
    for (int j = 0; j < NV; j++) if (lo[j] < hi[j]) {
        double f = fabs(x[j] - round(x[j]));
        if (f > 1e-5) { cands[nc] = j; frac[nc] = f; nc++; }
    }
    if (nc == 0) {
        int ok = 1, sum_x = 0, xi[NV];
        for (int j = 0; j < NV; j++) { xi[j] = (int)llround(x[j]); sum_x += xi[j]; }
        if (sum_x > S_LIM) ok = 0;
        for (int i = 0; i < NR && ok; i++) {
            int s = 0; for (int j = 0; j < NV; j++) if (A[i][j]) s += (int)A[i][j] * xi[j];
            if (s < BRHS[i]) ok = 0;
        }
        if (ok) { NB_SOLS++; return NULL; }
        bas_init(&BSTACK[depth]);
        lb = solve_lp(&BSTACK[depth], lo, hi, x, (double)S_LIM + 1e-5, &inf_row);
        if (inf_row >= 0 || lb > (double)S_LIM + 1e-5) { NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, inf_row); }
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
            int best = a; for (int b = a + 1; b < nc; b++) if (frac[b] > frac[best]) best = b;
            int tj = cands[a]; cands[a] = cands[best]; cands[best] = tj;
            double tf = frac[a]; frac[a] = frac[best]; frac[best] = tf;
        }
        int nt = nc < max_test ? nc : max_test; double best_score = -1.0; static Bas btmp;
        for (int ci = 0; ci < nt; ci++) {
            int j = cands[ci]; int sp = (int)floor(x[j]);
            if (sp < lo[j]) sp = lo[j];
            if (sp >= hi[j]) sp = hi[j] - 1;
            int ir1 = -1, ir2 = -1;
            int h1[NV]; memcpy(h1, hi, sizeof(int) * NV); h1[j] = sp;
            btmp = BSTACK[depth];
            double lb1 = solve_lp(&btmp, lo, h1, NULL, (double)S_LIM + 0.05, &ir1);
            if (ir1 >= 0 || lb1 > S_LIM + 1e-4) lb1 = S_LIM + 1.0;
            int l2[NV]; memcpy(l2, lo, sizeof(int) * NV); l2[j] = sp + 1;
            btmp = BSTACK[depth];
            double lb2 = solve_lp(&btmp, l2, hi, NULL, (double)S_LIM + 0.05, &ir2);
            if (ir2 >= 0 || lb2 > S_LIM + 1e-4) lb2 = S_LIM + 1.0;
            double mn = lb1 < lb2 ? lb1 : lb2, mx = lb1 > lb2 ? lb1 : lb2;
            double sc = 10.0 * mn + mx;
            if (sc > best_score) { best_score = sc; bj = j; }
            if (mn >= S_LIM + 0.99) break;
        }
    }
    int sp = (int)floor(x[bj]);
    if (sp < lo[bj]) sp = lo[bj];
    if (sp >= hi[bj]) sp = hi[bj] - 1;

    Node *nd = (Node *)calloc(1, sizeof(Node));
    nd->is_leaf = 0; nd->var_idx = bj; nd->split = sp;
    BSTACK[depth + 1] = BSTACK[depth];
    int h1[NV]; memcpy(h1, hi, sizeof(int) * NV); h1[bj] = sp;
    nd->left = bnb_tree(depth + 1, lo, h1);
    if (!nd->left) { free(nd); return NULL; }
    BSTACK[depth + 1] = BSTACK[depth];
    int l2[NV]; memcpy(l2, lo, sizeof(int) * NV); l2[bj] = sp + 1;
    nd->right = bnb_tree(depth + 1, l2, hi);
    if (!nd->right) { free_tree(nd->left); free(nd); return NULL; }
    return nd;
}

static void collect_stats(const Node *nd, int depth, int *max_dep, int64_t *max_D, int64_t *max_W, int *used_rows) {
    if (depth > *max_dep) *max_dep = depth;
    if (nd->is_leaf) {
        if (nd->D > *max_D) *max_D = nd->D;
        for (int k = 0; k < nd->ny; k++) {
            if (nd->y_val[k] > *max_W) *max_W = nd->y_val[k];
            used_rows[nd->y_row[k]] = 1;
        }
    } else {
        collect_stats(nd->left, depth + 1, max_dep, max_D, max_W, used_rows);
        collect_stats(nd->right, depth + 1, max_dep, max_D, max_W, used_rows);
    }
}

static void write_tree_json(FILE *fp, const Node *nd, const int *row_remap) {
    if (nd->is_leaf) {
        fprintf(fp, "{\"L\":%lld,\"y\":[", (long long)nd->D);
        for (int k = 0; k < nd->ny; k++) {
            if (k) fputc(',', fp);
            fprintf(fp, "[%d,%lld]", row_remap[nd->y_row[k]], (long long)nd->y_val[k]);
        }
        fprintf(fp, "]}");
    } else {
        fprintf(fp, "{\"v\":%d,\"s\":%d,\"l\":", nd->var_idx + 1, nd->split);
        write_tree_json(fp, nd->left, row_remap);
        fprintf(fp, ",\"r\":");
        write_tree_json(fp, nd->right, row_remap);
        fputc('}', fp);
    }
}

int main(int argc, char **argv) {
    const char *ex2d = "exact_2d_10.txt", *ex3d = "exact_3d_10.txt", *ex4d = "exact_4d_10_all651_certified.txt";
    const char *export_path = "m610_farkas63_cert.json";
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--exact2d") && i + 1 < argc) ex2d = argv[++i];
        else if (!strcmp(argv[i], "--exact3d") && i + 1 < argc) ex3d = argv[++i];
        else if (!strcmp(argv[i], "--exact4d") && i + 1 < argc) ex4d = argv[++i];
        else if (!strcmp(argv[i], "--export") && i + 1 < argc) export_path = argv[++i];
        else if (!strcmp(argv[i], "--max-nodes") && i + 1 < argc) MAX_NODES_LIMIT = atoll(argv[++i]);
    }
    init_all(ex2d, ex3d, ex4d);
    printf("=== M(6,%d) 63-Var Cascading Nat-Farkas (NR=%d, S_LIM=%d, irred5_lb=%d) ===\n",
           L_OUT, NR, S_LIM, IRRED5_LB);

    int order[16] = {1, 2, 4, 6, 8, 11, 12, 15, 3, 7, 14, 5, 9, 10, 13, 0};
    int killed[NV] = {0};
    Node *roots[16] = {0};
    long long lv_arr[16] = {0}, nd_arr[16] = {0};
    int dep_arr[16] = {0};
    int64_t mD_arr[16] = {0}, mW_arr[16] = {0};
    int used_global[MR] = {0};
    int closed = 0;
    long long tot_leaves = 0, tot_nodes = 0;
    int64_t gmaxD = 0, gmaxW = 0;
    struct timespec tall0, tall1; clock_gettime(CLOCK_MONOTONIC, &tall0);

    for (int step = 0; step < 16; step++) {
        int oi = order[step];
        int u0 = ORB_REP[oi], partner = ORB_PARTNER[oi];
        int lo[NV] = {0}, hi[NV];
        for (int j = 0; j < NV; j++) hi[j] = killed[j] ? 0 : S_LIM;
        lo[u0 - 1] = 1;

        struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
        bas_init(&BSTACK[0]);
        int inf_row = -1; double root_x[NV];
        double rlp = solve_lp(&BSTACK[0], lo, hi, root_x, 1e9, &inf_row);

        NB_NODES = NB_LEAVES = NB_SOLS = 0; ABORTED_LIMIT = 0;
        bas_init(&BSTACK[0]);
        Node *root = bnb_tree(0, lo, hi);
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

        if (root) {
            closed++;
            roots[step] = root;
            lv_arr[step] = NB_LEAVES; nd_arr[step] = NB_NODES;
            collect_stats(root, 0, &dep_arr[step], &mD_arr[step], &mW_arr[step], used_global);
            if (mD_arr[step] > gmaxD) gmaxD = mD_arr[step];
            if (mW_arr[step] > gmaxW) gmaxW = mW_arr[step];
            tot_leaves += NB_LEAVES; tot_nodes += NB_NODES;
            killed[u0 - 1] = 1; killed[partner - 1] = 1;
            printf("  Step %2d | Orb %2d (u0=%2d,%2d): UNSAT | RootLP=%7.4f | lv=%4lld nd=%5lld dep=%2d maxD=%5lld maxW=%4lld | %.3fs\n",
                   step, oi, u0, partner, rlp, NB_LEAVES, NB_NODES, dep_arr[step], (long long)mD_arr[step], (long long)mW_arr[step], dt);
        } else {
            printf("  Step %2d | Orb %2d (u0=%2d,%2d): %-5s | RootLP=%7.4f | lv=%4lld nd=%5lld | %.3fs\n",
                   step, oi, u0, partner, ABORTED_LIMIT ? "LIMIT" : "SAT", rlp, NB_LEAVES, NB_NODES, dt);
            break;
        }
        fflush(stdout);
    }
    clock_gettime(CLOCK_MONOTONIC, &tall1);
    double dt_all = (tall1.tv_sec - tall0.tv_sec) + 1e-9 * (tall1.tv_nsec - tall0.tv_nsec);

    int ck[5] = {0}, remap[MR], nu = 0;
    for (int r = 0; r < NR; r++) {
        if (used_global[r]) { remap[r] = nu++; ck[RMETA[r].kind]++; }
        else remap[r] = -1;
    }
    printf("=== CLOSED: %d/16 in %.2fs | leaves=%lld nodes=%lld maxD=%lld maxW=%lld | used rows=%d (1D=%d, 2D=%d, 3D=%d, 4D=%d) ===\n",
           closed, dt_all, tot_leaves, tot_nodes, (long long)gmaxD, (long long)gmaxW, nu, ck[1], ck[2], ck[3], ck[4]);

    if (closed == 16 && export_path) {
        FILE *fp = fopen(export_path, "w"); if (!fp) { perror("fopen export"); return 1; }
        fprintf(fp, "{\n  \"field\":2,\"problem\":\"M6_10\",\"n\":6,\"l\":10,\"target_r\":16,\"S_lim\":16,\"irred5_lb\":%d,\n", IRRED5_LB);
        fprintf(fp, "  \"summary\":{\"closed\":16,\"total_leaves\":%lld,\"total_nodes\":%lld,\"max_D\":%lld,\"max_W\":%lld,\"used_rows\":%d,\"used_1d\":%d,\"used_2d\":%d,\"used_3d\":%d,\"used_4d\":%d},\n",
                tot_leaves, tot_nodes, (long long)gmaxD, (long long)gmaxW, nu, ck[1], ck[2], ck[3], ck[4]);
        fprintf(fp, "  \"rows\":[\n");
        int first = 1;
        for (int r = 0; r < NR; r++) if (used_global[r]) {
            if (!first) fprintf(fp, ",\n");
            first = 0;
            RowMeta *m = &RMETA[r];
            if (m->kind == 1)
                fprintf(fp, "    {\"kind\":1,\"a\":%d,\"rhs\":%d}", m->p[0], m->rhs);
            else if (m->kind == 2)
                fprintf(fp, "    {\"kind\":2,\"pts\":[%d,%d,%d],\"rhs\":%d}", m->p[0], m->p[1], m->p[2], m->rhs);
            else if (m->kind == 3)
                fprintf(fp, "    {\"kind\":3,\"pts\":[%d,%d,%d,%d,%d,%d,%d],\"rhs\":%d}",
                        m->p[0], m->p[1], m->p[2], m->p[3], m->p[4], m->p[5], m->p[6], m->rhs);
            else
                fprintf(fp, "    {\"kind\":4,\"perp\":[%d,%d,%d],\"rhs\":%d}", m->p[0], m->p[1], m->p[2], m->rhs);
        }
        fprintf(fp, "\n  ],\n  \"steps\":[\n");
        for (int step = 0; step < 16; step++) {
            int oi = order[step];
            if (step) fprintf(fp, ",\n");
            fprintf(fp, "    {\"step\":%d,\"orbit_id\":%d,\"u0\":%d,\"partner\":%d,\"leaves\":%lld,\"nodes\":%lld,\"max_depth\":%d,\"max_D\":%lld,\"max_W\":%lld,\"tree\":",
                    step, oi, ORB_REP[oi], ORB_PARTNER[oi], lv_arr[step], nd_arr[step], dep_arr[step], (long long)mD_arr[step], (long long)mW_arr[step]);
            write_tree_json(fp, roots[step], remap);
            fprintf(fp, "}");
        }
        fprintf(fp, "\n  ]\n}\n");
        fclose(fp);
        printf("Exported certificate to %s\n", export_path);
    }
    for (int step = 0; step < 16; step++) free_tree(roots[step]);
    return (closed == 16) ? 0 : 2;
}
