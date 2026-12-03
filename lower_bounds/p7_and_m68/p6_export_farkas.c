// Optimize and export a COMPACT 100% exact integer Farkas B&B proof of P6 >= 17
// via cascading S_3-orbit elimination on ker(u0) (S = 15).
// Improvements over v1:
//   - cutoff = 15.05 => tiny integer multipliers D (typically <= 100)!
//   - Two-pass pricing preferring 1D + 2D + globally-reused k3 rows => minimal unique k3 table!
//   - Optimal orbit order => minimal total leaves!
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
static inline int par(int x) { return __builtin_parity(x); }
static inline int deg(int p) { return p ? (31 - __builtin_clz((u32)p)) : -1; }
static int pmod(int a, int b) { int db = deg(b); while (a && deg(a) >= db) a ^= b << (deg(a) - db); return a; }
static int pgcd(int a, int b) { while (b) { int r = pmod(a, b); a = b; b = r; } return a; }
static int pdiv(int a, int b) { int db = deg(b), q = 0; while (a && deg(a) >= db) { int s = deg(a) - db; q ^= 1 << s; a ^= b << s; } return q; }
static int is_irred(int p) { int d = deg(p); if (d <= 0) return 0; for (int q = 2; q < (1 << (d/2 + 1)); q++) if (deg(q) < d && pmod(p, q) == 0) return 0; return 1; }

static int rev6(int a) { int r = 0; for (int i = 0; i < 6; i++) if ((a >> i) & 1) r |= 1 << (5 - i); return r; }
static int shT(int x) {
    int r = 0;
    for (int i = 0; i < 6; i++) {
        int s = 0;
        for (int k = 0; k <= i; k++) if (((i & k) == k) && ((x >> k) & 1)) s ^= 1;
        if (s) r |= 1 << i;
    }
    return r;
}
static int s3_min_u(int u) {
    int q[6] = {u}, seen[64] = {0}, h = 0, t = 1, mn = u; seen[u] = 1;
    while (h < t) {
        int x = q[h++]; if (x < mn) mn = x;
        int y1 = rev6(x), y2 = shT(x);
        if (!seen[y1]) { seen[y1] = 1; q[t++] = y1; }
        if (!seen[y2]) { seen[y2] = 1; q[t++] = y2; }
    }
    return mn;
}

static u16 ANN[64][6];
static int f2_add(u16 *piv, u16 v) { while (v) { int b=31-__builtin_clz((u32)v); if (!piv[b]) { piv[b]=v; return 1; } v^=piv[b]; } return 0; }
static int is_dim0(int a1, int a2, int a3) {
    u16 piv[11] = {0}; int d = 0;
    for (int q=0;q<5;q++) d += f2_add(piv, ANN[a1][q]);
    for (int q=0;q<5;q++) d += f2_add(piv, ANN[a2][q]);
    for (int q=0;q<5;q++) d += f2_add(piv, ANN[a3][q]);
    return d == 11;
}

// Global k3 lookup table (64^3 = 262144 bytes) for preferring already-certified k3 triples!
static uint8_t G_K3_PREF[64][64][64];
static uint8_t G_2D_PREF[64][64];
static inline void sort3(int *a, int *b, int *c) {
    if (*a > *b) { int t=*a;*a=*b;*b=t; }
    if (*b > *c) { int t=*b;*b=*c;*c=t; }
    if (*a > *b) { int t=*a;*a=*b;*b=t; }
}

#define MAXNV 31
#define MR 4096

typedef struct {
    int kind; // 1 = 1D, 2 = 2D_alg (ceil), 3 = 2D_rank (6+d1), 4 = k3
    int a1, a2, a3; // actual P6 slice masks in 1..63
    int rhs;
    int pref; // 1 if already globally preferred (1D, 2D_alg, or previously used 2Dr/k3)
} RowMeta;

static int NV, NR;
static int WLIST[MAXNV];
static uint8_t A[MR][MAXNV];
static int BRHS[MR];
static RowMeta RMETA[MR];
static double PERT[MAXNV];
typedef struct { int basis[MAXNV]; double Binv[MAXNV][MAXNV]; double xB[MAXNV]; } Bas;

static void bas_init(Bas *st) {
    memset(st->Binv, 0, sizeof(st->Binv));
    for (int i = 0; i < NV; i++) { st->basis[i] = MR + NV + i; st->Binv[i][i] = 1.0; st->xB[i] = PERT[i]; }
}
static int bas_ref(Bas *st) {
    double M[MAXNV][MAXNV], Inv[MAXNV][MAXNV];
    memset(M, 0, sizeof(M)); memset(Inv, 0, sizeof(Inv));
    for (int i = 0; i < NV; i++) Inv[i][i] = 1.0;
    for (int c = 0; c < NV; c++) {
        int bc = st->basis[c];
        if (bc < NR) { for (int i = 0; i < NV; i++) M[i][c] = A[bc][i]; }
        else if (bc < MR + NV) M[bc - MR][c] = -1.0;
        else M[bc - MR - NV][c] = 1.0;
    }
    for (int k = 0; k < NV; k++) {
        int piv = k; double best = fabs(M[k][k]);
        for (int i = k + 1; i < NV; i++) if (fabs(M[i][k]) > best) { best = fabs(M[i][k]); piv = i; }
        if (best < 1e-11) return 0;
        if (piv != k) for (int j = 0; j < NV; j++) { double t=M[k][j]; M[k][j]=M[piv][j]; M[piv][j]=t; t=Inv[k][j]; Inv[k][j]=Inv[piv][j]; Inv[piv][j]=t; }
        double invd = 1.0 / M[k][k];
        for (int j = 0; j < NV; j++) { M[k][j] *= invd; Inv[k][j] *= invd; }
        for (int i = 0; i < NV; i++) if (i != k && fabs(M[i][k]) > 1e-15) {
            double f = M[i][k]; for (int j = 0; j < NV; j++) { M[i][j] -= f*M[k][j]; Inv[i][j] -= f*Inv[k][j]; }
        }
    }
    memcpy(st->Binv, Inv, sizeof(Inv));
    for (int i = 0; i < NV; i++) { double sp=0; for (int j=0;j<NV;j++) sp+=st->Binv[i][j]*PERT[j]; if (sp<-1e-6) return 0; st->xB[i]=sp<0?0:sp; }
    return 1;
}
static double cert_lb(const Bas *st, const double *bp, const double *ub, double slo) {
    double ATy[MAXNV] = {0}, obj = 0.0;
    for (int i = 0; i < NV; i++) if (st->xB[i] > 0) {
        int bc = st->basis[i]; double v = st->xB[i];
        if (bc < NR) { obj += bp[bc] * v; for (int j = 0; j < NV; j++) if (A[bc][j]) ATy[j] += A[bc][j] * v; }
        else if (bc >= MR && bc < MR + NV) { int jj = bc - MR; obj -= ub[jj] * v; ATy[jj] -= v; }
    }
    for (int j = 0; j < NV; j++) if (ATy[j] > 1.0) obj -= ub[j] * (ATy[j] - 1.0);
    return slo + obj;
}
static double solve_lp(Bas *st, const int *lo, const int *hi, double *xout, double cutoff, int *inf_row) {
    *inf_row = -1;
    double slo = 0, bp[MR], ub[MAXNV];
    for (int j = 0; j < NV; j++) { if (lo[j] > hi[j]) { *inf_row = -2; return 1e9; } slo += lo[j]; ub[j] = hi[j] - lo[j]; }
    for (int i = 0; i < NR; i++) {
        int al = 0, ah = 0;
        for (int j = 0; j < NV; j++) if (A[i][j]) { al += A[i][j] * lo[j]; ah += A[i][j] * hi[j]; }
        if (ah < BRHS[i]) { *inf_row = i; return 1e9; }
        bp[i] = BRHS[i] - al;
    }
    double c0 = cert_lb(st, bp, ub, slo);
    if (c0 > cutoff) return c0;
    double pi[MAXNV], dcol[MAXNV];
    int did_ref = 0;
    for (int it = 0; it < 1500; it++) {
        if (it > 0 && it % 180 == 0) { if (!bas_ref(st)) bas_init(st); }
        for (int j = 0; j < NV; j++) pi[j] = 0;
        for (int i = 0; i < NV; i++) {
            int bc = st->basis[i];
            double cb = (bc < NR) ? bp[bc] : (bc >= MR && bc < MR + NV ? -ub[bc - MR] : 0.0);
            if (cb != 0.0) for (int j = 0; j < NV; j++) pi[j] += cb * st->Binv[i][j];
        }
        // Two-pass pricing: prefer globally preferred rows + bound vars first!
        int enter = -1; double best = 1e-7;
        for (int i = 0; i < NR; i++) if (RMETA[i].pref) {
            double dot = 0; for (int j = 0; j < NV; j++) if (A[i][j]) dot += A[i][j] * pi[j];
            double rc = bp[i] - dot; if (rc > best) { best = rc; enter = i; }
        }
        for (int j = 0; j < NV; j++) {
            if (-ub[j] + pi[j] > best) { best = -ub[j] + pi[j]; enter = MR + j; }
            if (-pi[j] > best) { best = -pi[j]; enter = MR + NV + j; }
        }
        if (enter < 0) {
            // Now check non-preferred rows!
            for (int i = 0; i < NR; i++) if (!RMETA[i].pref) {
                double dot = 0; for (int j = 0; j < NV; j++) if (A[i][j]) dot += A[i][j] * pi[j];
                double rc = bp[i] - dot; if (rc > best) { best = rc; enter = i; }
            }
        }
        if (enter < 0) break;
        if (enter < NR) {
            for (int i = 0; i < NV; i++) { double s = 0; for (int j = 0; j < NV; j++) if (A[enter][j]) s += A[enter][j] * st->Binv[i][j]; dcol[i] = s; }
        } else if (enter < MR + NV) {
            int jj = enter - MR; for (int i = 0; i < NV; i++) dcol[i] = -st->Binv[i][jj];
        } else {
            int jj = enter - MR - NV; for (int i = 0; i < NV; i++) dcol[i] = st->Binv[i][jj];
        }
        int leave = -1; double mr = 1e300;
        for (int i = 0; i < NV; i++) if (dcol[i] > 1e-9) {
            double rat = st->xB[i] / dcol[i];
            if (rat < mr - 1e-12 || (fabs(rat - mr) <= 1e-12 && st->basis[i] < st->basis[leave])) { mr = rat; leave = i; }
        }
        if (leave < 0) {
            if (!did_ref) { did_ref = 1; if (!bas_ref(st)) bas_init(st); continue; }
            *inf_row = -3; return 1e9;
        }
        did_ref = 0;
        double invp = 1.0 / dcol[leave];
        for (int j = 0; j < NV; j++) st->Binv[leave][j] *= invp;
        st->xB[leave] *= invp;
        for (int i = 0; i < NV; i++) if (i != leave && fabs(dcol[i]) > 1e-15) {
            double f = dcol[i];
            for (int j = 0; j < NV; j++) st->Binv[i][j] -= f * st->Binv[leave][j];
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
        for (int j = 0; j < NV; j++) pi[j] = 0;
        for (int i = 0; i < NV; i++) {
            int bc = st->basis[i];
            double cb = (bc < NR) ? bp[bc] : (bc >= MR && bc < MR + NV ? -ub[bc - MR] : 0.0);
            if (cb != 0.0) for (int j = 0; j < NV; j++) pi[j] += cb * st->Binv[i][j];
        }
        for (int j = 0; j < NV; j++) xout[j] = lo[j] + pi[j];
    }
    return cert_lb(st, bp, ub, slo);
}

typedef struct Node {
    int is_leaf;
    int var, split;
    struct Node *left, *right;
    int64_t D;
    int ny;
    int y_row[MAXNV];
    int64_t y_val[MAXNV];
} Node;

static int verify_leaf_cert(const Node *nd, const int *lo, const int *hi, int S_lim) {
    int64_t col[MAXNV] = {0};
    int64_t rhs_sum = 0;
    for (int k = 0; k < nd->ny; k++) {
        int r = nd->y_row[k]; int64_t w = nd->y_val[k];
        if (w < 0 || r < 0 || r >= NR) return 0;
        rhs_sum += w * BRHS[r];
        for (int j = 0; j < NV; j++) if (A[r][j]) col[j] += w * A[r][j];
    }
    int64_t lhs = nd->D * S_lim;
    int64_t rhs = rhs_sum;
    for (int j = 0; j < NV; j++) {
        if (col[j] > nd->D) lhs += (col[j] - nd->D) * hi[j];
        else rhs += (nd->D - col[j]) * lo[j];
    }
    return lhs < rhs;
}

static int sh6_a(int a) {
    int r = 0;
    for (int i = 0; i < 6; i++) if ((a >> i) & 1)
        for (int k = 0; k <= i; k++) if ((i & k) == k) r ^= 1 << k;
    return r;
}
static void s3_apply_a(int g, int *x) {
    // g in 0..5: S_3 generated by rev6 and sh6_a
    int v = *x;
    if (g == 1) v = rev6(v);
    else if (g == 2) v = sh6_a(v);
    else if (g == 3) v = rev6(sh6_a(v));
    else if (g == 4) v = sh6_a(rev6(v));
    else if (g == 5) v = rev6(sh6_a(rev6(v)));
    *x = v;
}
static void mark_used_pref(const Node *nd) {
    for (int k = 0; k < nd->ny; k++) {
        int r = nd->y_row[k];
        RMETA[r].pref = 1;
        if (RMETA[r].kind == 3) {
            for (int g = 0; g < 6; g++) {
                int a = RMETA[r].a1, b = RMETA[r].a2;
                s3_apply_a(g, &a); s3_apply_a(g, &b);
                if (a > b) { int t=a;a=b;b=t; }
                G_2D_PREF[a][b] = 1;
            }
        } else if (RMETA[r].kind == 4) {
            for (int g = 0; g < 6; g++) {
                int a = RMETA[r].a1, b = RMETA[r].a2, c = RMETA[r].a3;
                s3_apply_a(g, &a); s3_apply_a(g, &b); s3_apply_a(g, &c);
                sort3(&a, &b, &c);
                G_K3_PREF[a][b][c] = 1;
            }
        }
    }
}

static Node *make_leaf_from_dual(const Bas *st, const int *lo, const int *hi, int S_lim, int inf_row) {
    Node *nd = (Node *)calloc(1, sizeof(Node));
    nd->is_leaf = 1;
    int slo = 0; for (int j = 0; j < NV; j++) slo += lo[j];
    if (slo > S_lim) {
        nd->D = 1; nd->ny = 0;
        if (!verify_leaf_cert(nd, lo, hi, S_lim)) { fprintf(stderr, "BUG sum(lo)\n"); exit(1); }
        return nd;
    }
    if (inf_row >= 0) {
        nd->D = 0; nd->ny = 1; nd->y_row[0] = inf_row; nd->y_val[0] = 1;
        if (!verify_leaf_cert(nd, lo, hi, S_lim)) { fprintf(stderr, "BUG inf_row\n"); exit(1); }
        mark_used_pref(nd);
        return nd;
    }
    static const int64_t SCALES[] = {1, 2, 3, 4, 6, 8, 10, 12, 16, 20, 24, 30, 36, 48, 60, 100, 120, 240, 500, 1000, 2000, 5000, 10000, 50000, 200000, 1000000, 10000000};
    int nsc = (int)(sizeof(SCALES)/sizeof(SCALES[0]));
    for (int si = 0; si < nsc; si++) {
        int64_t D = SCALES[si];
        nd->D = D; nd->ny = 0;
        for (int i = 0; i < NV; i++) if (st->basis[i] < NR && st->xB[i] > 1e-12) {
            int64_t w = (int64_t)llround(st->xB[i] * (double)D);
            if (w > 0) { nd->y_row[nd->ny] = st->basis[i]; nd->y_val[nd->ny] = w; nd->ny++; }
        }
        if (verify_leaf_cert(nd, lo, hi, S_lim)) { mark_used_pref(nd); return nd; }
    }
    fprintf(stderr, "ERROR: Failed to scale Farkas cert! inf_row=%d slo=%d\n", inf_row, slo);
    exit(1);
}

static int S_LIM = 15;
static long long NB_NODES, NB_LEAVES, NB_SOLS;
static Bas BSTACK[128];

static Node *bnb_tree(int depth, const int *lo_in, const int *hi_in) {
    NB_NODES++;
    int lo[MAXNV], hi[MAXNV]; memcpy(lo, lo_in, sizeof(int)*NV); memcpy(hi, hi_in, sizeof(int)*NV);
    int slo = 0; for (int j = 0; j < NV; j++) slo += lo[j];
    if (slo > S_LIM) { NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, -1); }
    double x[MAXNV]; int inf_row = -1;
    // Cutoff 15.05 gives comfortable slack for tiny integer D!
    double lb = solve_lp(&BSTACK[depth], lo, hi, x, (double)S_LIM + 0.05, &inf_row);
    if (inf_row >= 0) { NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, inf_row); }
    if (inf_row == -3) {
        bas_init(&BSTACK[depth]);
        lb = solve_lp(&BSTACK[depth], lo, hi, x, (double)S_LIM + 0.25, &inf_row);
        if (inf_row >= 0 || lb > (double)S_LIM + 1e-4) { NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, inf_row); }
    }
    if (lb > (double)S_LIM + 1e-4) { NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, -1); }

    int cands[MAXNV], nc = 0; double frac[MAXNV];
    for (int j = 0; j < NV; j++) if (lo[j] < hi[j]) {
        double f = fabs(x[j] - round(x[j]));
        if (f > 1e-5) { cands[nc] = j; frac[nc] = f; nc++; }
    }
    if (nc == 0) {
        int ok = 1;
        for (int i = 0; i < NR && ok; i++) {
            int s = 0; for (int j = 0; j < NV; j++) s += A[i][j] * (int)llround(x[j]);
            if (s < BRHS[i]) ok = 0;
        }
        if (ok) { NB_SOLS++; return NULL; }
        bas_init(&BSTACK[depth]);
        lb = solve_lp(&BSTACK[depth], lo, hi, x, (double)S_LIM + 1e-5, &inf_row);
        NB_LEAVES++; return make_leaf_from_dual(&BSTACK[depth], lo, hi, S_LIM, inf_row);
    }

    int bj = cands[0];
    if (nc > 1) {
        for (int a = 0; a < nc && a < 8; a++) {
            int best = a; for (int b = a + 1; b < nc; b++) if (frac[b] > frac[best]) best = b;
            int tj = cands[a]; cands[a] = cands[best]; cands[best] = tj;
            double tf = frac[a]; frac[a] = frac[best]; frac[best] = tf;
        }
        int nt = nc < 8 ? nc : 8;
        double best_score = -1.0;
        for (int ci = 0; ci < nt; ci++) {
            int j = cands[ci];
            int sp = (int)floor(x[j]); if (sp < lo[j]) sp = lo[j]; if (sp >= hi[j]) sp = hi[j] - 1;
            Bas btmp; int ir1 = -1, ir2 = -1;
            int h1[MAXNV]; memcpy(h1, hi, sizeof(int)*NV); h1[j] = sp;
            btmp = BSTACK[depth];
            double lb1 = solve_lp(&btmp, lo, h1, NULL, (double)S_LIM + 0.05, &ir1);
            if (ir1 >= 0 || lb1 > S_LIM + 1e-4) lb1 = S_LIM + 1.0;
            int l2[MAXNV]; memcpy(l2, lo, sizeof(int)*NV); l2[j] = sp + 1;
            btmp = BSTACK[depth];
            double lb2 = solve_lp(&btmp, l2, hi, NULL, (double)S_LIM + 0.05, &ir2);
            if (ir2 >= 0 || lb2 > S_LIM + 1e-4) lb2 = S_LIM + 1.0;
            double mn = lb1 < lb2 ? lb1 : lb2;
            double mx = lb1 > lb2 ? lb1 : lb2;
            double sc = 10.0 * mn + mx;
            if (sc > best_score) { best_score = sc; bj = j; }
        }
    }
    int sp = (int)floor(x[bj]); if (sp < lo[bj]) sp = lo[bj]; if (sp >= hi[bj]) sp = hi[bj] - 1;

    Node *nd = (Node *)calloc(1, sizeof(Node));
    nd->is_leaf = 0; nd->var = bj; nd->split = sp;
    BSTACK[depth + 1] = BSTACK[depth];
    int h1[MAXNV]; memcpy(h1, hi, sizeof(int)*NV); h1[bj] = sp;
    nd->left = bnb_tree(depth + 1, lo, h1);
    BSTACK[depth + 1] = BSTACK[depth];
    int l2[MAXNV]; memcpy(l2, lo, sizeof(int)*NV); l2[bj] = sp + 1;
    nd->right = bnb_tree(depth + 1, l2, hi);
    return nd;
}

static int64_t MAX_D = 0, MAX_W = 0;
static int USED_ROW[MR];
static void audit_tree(const Node *nd, const int *lo, const int *hi, int *leaves, int *depth_max, int d) {
    if (d > *depth_max) *depth_max = d;
    if (nd->is_leaf) {
        (*leaves)++;
        if (!verify_leaf_cert(nd, lo, hi, S_LIM)) { fprintf(stderr, "AUDIT FAILED!\n"); exit(1); }
        if (nd->D > MAX_D) MAX_D = nd->D;
        for (int k = 0; k < nd->ny; k++) {
            USED_ROW[nd->y_row[k]] = 1;
            if (nd->y_val[k] > MAX_W) MAX_W = nd->y_val[k];
        }
        return;
    }
    int h1[MAXNV]; memcpy(h1, hi, sizeof(int)*NV); h1[nd->var] = nd->split;
    audit_tree(nd->left, lo, h1, leaves, depth_max, d + 1);
    int l2[MAXNV]; memcpy(l2, lo, sizeof(int)*NV); l2[nd->var] = nd->split + 1;
    audit_tree(nd->right, l2, hi, leaves, depth_max, d + 1);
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
        fprintf(fp, "{\"v\":%d,\"s\":%d,\"l\":", WLIST[nd->var], nd->split);
        write_tree_json(fp, nd->left);
        fprintf(fp, ",\"r\":");
        write_tree_json(fp, nd->right);
        fputc('}', fp);
    }
}
static void free_tree(Node *nd) { if (!nd) return; if (!nd->is_leaf) { free_tree(nd->left); free_tree(nd->right); } free(nd); }

int main(void) {
    for (int j = 0; j < MAXNV; j++) PERT[j] = 1.0 + 1e-8 * (j + 1);
    for (int a = 1; a < 64; a++) {
        u16 piv[11] = {0};
        for (int j = 0; j < 6; j++) {
            u16 v = (u16)(a << j);
            for (int b = 10; b >= 0 && v; b--) if ((v >> b) & 1) {
                if (piv[b]) v ^= piv[b];
                else {
                    for (int c = b - 1; c >= 0; c--) if (((v >> c) & 1) && piv[c]) v ^= piv[c];
                    for (int c = b + 1; c < 11; c++) if (piv[c] && ((piv[c] >> b) & 1)) piv[c] ^= v;
                    piv[b] = v; break;
                }
            }
        }
        int na = 0;
        for (int f = 0; f < 11; f++) if (!piv[f]) {
            u16 v = (u16)(1u << f);
            for (int p = 0; p < 11; p++) if (piv[p] && ((piv[p] >> f) & 1)) v |= (u16)(1u << p);
            ANN[a][na++] = v;
        }
    }

    int order[15] = {31, 9, 18, 5, 11, 10, 35, 39, 6, 4, 2, 19, 27, 30, 1};
    int killed[64] = {0};
    FILE *fp = fopen("p6_farkas_cert.json", "w");
    fprintf(fp, "{\"orbits\":[\n");

    int grand_leaves = 0;
    int used_2d[64][64] = {{0}};
    int n_u2d = 0, n_uk3 = 0;
    int k3_list[5000][3];

    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    for (int oi = 0; oi < 15; oi++) {
        int u0 = order[oi];
        int B5[5], nb = 0;
        for (int a = 1; a < 64 && nb < 5; a++) if (par(a & u0) == 0) {
            int v = a;
            for (int k = 0; k < nb; k++) { int msb = 31 - __builtin_clz((u32)B5[k]); if ((v >> msb) & 1) v ^= B5[k]; }
            if (v) B5[nb++] = v;
        }
        int alive_w[32] = {0};
        for (int u = 1; u < 64; u++) if (!killed[u]) {
            int w = 0; for (int k = 0; k < 5; k++) if (par(u & B5[k])) w |= 1 << k;
            if (w > 0) alive_w[w] = 1;
        }
        NV = 0; for (int w = 1; w < 32; w++) if (alive_w[w]) WLIST[NV++] = w;
        int A5[32], LB1_5[32];
        for (int c = 1; c < 32; c++) {
            int a = 0; for (int k = 0; k < 5; k++) if ((c>>k)&1) a ^= B5[k];
            A5[c] = a; LB1_5[c] = (a >= 32 && is_irred(a)) ? 10 : 6;
        }
        NR = 0;
        for (int c = 1; c < 32; c++) {
            for (int j=0;j<NV;j++) A[NR][j]=(uint8_t)par(WLIST[j]&c);
            BRHS[NR] = LB1_5[c];
            RMETA[NR] = (RowMeta){1, A5[c], 0, 0, LB1_5[c], 1};
            NR++;
        }
        for (int a = 1; a < 32; a++) for (int b = a + 1; b < 32; b++) {
            int c = a ^ b; if (c < b) continue;
            int g = pgcd(A5[a], A5[b]), d1 = deg(pdiv(A5[a], g)), d2 = deg(pdiv(A5[b], g)); if (d2 > d1) d1 = d2;
            int r_alg = (LB1_5[a] + LB1_5[b] + LB1_5[c] + 1) / 2;
            int r_rk = 6 + d1;
            int rk = (r_rk > r_alg) ? r_rk : r_alg;
            int sa = A5[a], sb = A5[b]; if (sa > sb) { int t=sa;sa=sb;sb=t; }
            int pref = (r_rk <= r_alg) ? 1 : (int)G_2D_PREF[sa][sb];
            for (int j=0;j<NV;j++) A[NR][j]=(uint8_t)((par(WLIST[j]&a)||par(WLIST[j]&b))?1:0);
            BRHS[NR] = rk;
            RMETA[NR] = (RowMeta){(r_rk > r_alg) ? 3 : 2, A5[a], A5[b], A5[c], rk, pref};
            NR++;
        }
        for (int a = 1; a < 32; a++) for (int b = a + 1; b < 32; b++) for (int c = b + 1; c < 32; c++)
            if (c != (a^b) && is_dim0(A5[a], A5[b], A5[c]) && NR < MR) {
                for (int j=0;j<NV;j++) { int p1=par(WLIST[j]&a),p2=par(WLIST[j]&b),p3=par(WLIST[j]&c); A[NR][j]=(uint8_t)(p1+p2+p3-(p1&p2&p3)); }
                BRHS[NR] = 18;
                int x1 = A5[a], x2 = A5[b], x3 = A5[c]; sort3(&x1, &x2, &x3);
                RMETA[NR] = (RowMeta){4, A5[a], A5[b], A5[c], 18, (int)G_K3_PREF[x1][x2][x3]};
                NR++;
            }
        bas_init(&BSTACK[0]);
        int lo[MAXNV] = {0}, hi[MAXNV]; for (int j = 0; j < NV; j++) hi[j] = 15;
        NB_NODES = NB_LEAVES = NB_SOLS = 0;
        Node *root = bnb_tree(0, lo, hi);
        if (NB_SOLS > 0 || !root) { fprintf(stderr, "SAT at u0=%d!\n", u0); exit(1); }
        memset(USED_ROW, 0, sizeof(USED_ROW));
        int chk_leaves = 0, dmax = 0;
        audit_tree(root, lo, hi, &chk_leaves, &dmax, 0);
        int orb = 0; for (int u = 1; u < 64; u++) if (s3_min_u(u) == u0) orb++;
        int r1=0, r2=0, r3=0, r4=0;
        for (int r = 0; r < NR; r++) if (USED_ROW[r]) {
            if (RMETA[r].kind == 1) r1++;
            else if (RMETA[r].kind == 2) r2++;
            else if (RMETA[r].kind == 3) {
                r3++;
                int a = RMETA[r].a1, b = RMETA[r].a2; if (a > b) { int t=a;a=b;b=t; }
                if (!used_2d[a][b]) { used_2d[a][b] = 1; n_u2d++; }
            } else if (RMETA[r].kind == 4) {
                r4++;
                int x[3] = {RMETA[r].a1, RMETA[r].a2, RMETA[r].a3};
                sort3(&x[0], &x[1], &x[2]);
                int found = 0;
                for (int q = 0; q < n_uk3; q++) if (k3_list[q][0]==x[0] && k3_list[q][1]==x[1] && k3_list[q][2]==x[2]) { found=1; break; }
                if (!found && n_uk3 < 5000) { k3_list[n_uk3][0]=x[0]; k3_list[n_uk3][1]=x[1]; k3_list[n_uk3][2]=x[2]; n_uk3++; }
            }
        }
        grand_leaves += chk_leaves;
        printf("Step %2d: u0=%2d (orb=%d, NV=%2d): leaves=%3d depth=%2d (1D=%2d 2Da=%2d 2Dr=%2d k3=%3d) VERIFIED!\n",
               oi+1, u0, orb, NV, chk_leaves, dmax, r1, r2, r3, r4);
        fflush(stdout);

        int rmap[MR], nused = 0;
        for (int r = 0; r < NR; r++) rmap[r] = USED_ROW[r] ? (nused++) : -1;
        void remap(Node *p) {
            if (p->is_leaf) { for (int k=0;k<p->ny;k++) p->y_row[k] = rmap[p->y_row[k]]; }
            else { remap(p->left); remap(p->right); }
        }
        remap(root);
        if (oi) fprintf(fp, ",\n");
        fprintf(fp, "{\"u0\":%d,\"B5\":[%d,%d,%d,%d,%d],\"alive_w\":[", u0, B5[0], B5[1], B5[2], B5[3], B5[4]);
        for (int j=0;j<NV;j++) fprintf(fp, "%s%d", j?",":"", WLIST[j]);
        fprintf(fp, "],\"rows\":[");
        int first = 1;
        for (int r = 0; r < NR; r++) if (USED_ROW[r]) {
            if (!first) fputc(',', fp); first = 0;
            fprintf(fp, "[%d,%d,%d,%d,%d]", RMETA[r].kind, RMETA[r].a1, RMETA[r].a2, RMETA[r].a3, RMETA[r].rhs);
        }
        fprintf(fp, "],\"tree\":");
        write_tree_json(fp, root);
        fprintf(fp, "}");

        free_tree(root);
        for (int u = 1; u < 64; u++) if (s3_min_u(u) == u0) killed[u] = 1;
    }
    fprintf(fp, "\n]}\n");
    fclose(fp);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("\nTOTAL VERIFIED LEAVES = %d across 15 orbits (%.3fs)!\n",
           grand_leaves, (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec));
    printf("MAX_D = %lld, MAX_W = %lld, unique 2D_rank = %d, unique k3 = %d\n",
           (long long)MAX_D, (long long)MAX_W, n_u2d, n_uk3);
    return 0;
}
