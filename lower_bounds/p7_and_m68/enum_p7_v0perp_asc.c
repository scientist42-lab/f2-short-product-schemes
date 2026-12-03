// Independent Enumerator 1 (ascending 1..31 variable order) for P7|_{W_0^perp}.
// Enumerates ALL raw 1D+2D left-factor multisets of size S over F_2^5 \ {0}
// subject to the exact 1D/2D flattening ranks on W_0^perp = span{6,10,18,34,67}
// and the irreducible-sextic activity lower bound |S_f| >= ir6_lb (f in I_6).
// Zero pre-filtering, zero symmetry breaking, zero hardcoded paths.
//
// Usage: enum_p7_v0perp_asc <S> <ir6_lb> [--out <file>]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef uint32_t u32;
static inline int par(int x) { return __builtin_parity(x); }
static inline int poly_deg(int p) { return p ? (31 - __builtin_clz((u32)p)) : -1; }
static int poly_mod(int a, int b) { int db = poly_deg(b); while (a && poly_deg(a) >= db) a ^= b << (poly_deg(a) - db); return a; }
static int poly_gcd(int a, int b) { while (b) { int r = poly_mod(a, b); a = b; b = r; } return a; }
static int poly_div(int a, int b) { int db = poly_deg(b), q = 0; while (a && poly_deg(a) >= db) { int s = poly_deg(a) - db; q ^= 1 << s; a ^= b << s; } return q; }
static int is_irred(int p) { int d = poly_deg(p); if (d <= 0) return 0; for (int q = 2; q < (1 << (d/2 + 1)); q++) if (poly_deg(q) < d && poly_mod(p, q) == 0) return 0; return 1; }
static int r2_Pn(int n, int a, int b) { int g = poly_gcd(a, b); int D = poly_deg(poly_div(a, g)), db = poly_deg(poly_div(b, g)); if (db > D) D = db; int c = (3*n + 1) / 2; return (n + D) > c ? (n + D) : c; }

static const int B5[5] = {6, 10, 18, 34, 67};
static int c2h[32];
static int full_lb1[128], full_r2[128][128];

static int E_S, E_NC, E_lb[200], E_cap[200], E_vc[200], E_ac[200];
static int E_vl[32][200], E_nv[32], E_al[32][200], E_na[32], E_ll[32][200], E_nl[32];
static int E_mult[32];
static FILE *fraw = NULL;
static long long E_tot = 0;

static void edfs(int idx, int tot) {
    int rem = E_S - tot;
    if (rem == 0) {
        for (int f = 0; f < E_NC; f++) if (E_ac[f] < E_lb[f]) return;
        E_tot++;
        if (fraw) {
            int first = 1;
            for (int i = 0; i < 31; i++) {
                for (int k = 0; k < E_mult[i]; k++) {
                    fprintf(fraw, "%s%d", first ? "" : " ", i + 1);
                    first = 0;
                }
            }
            fprintf(fraw, "\n");
        }
        return;
    }
    if (idx == 31) return;
    int top = rem;
    for (int i = 0; i < E_nv[idx]; i++) {
        int sl = E_cap[E_vl[idx][i]] - E_vc[E_vl[idx][i]];
        if (sl < top) { top = sl; if (!top) break; }
    }
    int bot = 0;
    for (int i = 0; i < E_nl[idx]; i++) {
        int nd = E_lb[E_ll[idx][i]] - E_ac[E_ll[idx][i]];
        if (nd > bot) { bot = nd; if (bot > top) return; }
    }
    for (int c = top; c >= bot; c--) {
        E_mult[idx] = c;
        if (c) {
            for (int i = 0; i < E_nv[idx]; i++) E_vc[E_vl[idx][i]] += c;
            for (int i = 0; i < E_na[idx]; i++) E_ac[E_al[idx][i]] += c;
        }
        edfs(idx + 1, tot + c);
        if (c) {
            for (int i = 0; i < E_nv[idx]; i++) E_vc[E_vl[idx][i]] -= c;
            for (int i = 0; i < E_na[idx]; i++) E_ac[E_al[idx][i]] -= c;
        }
    }
    E_mult[idx] = 0;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <S> <ir6_lb> [--out <file>]\n", argv[0]);
        return 2;
    }
    E_S = atoi(argv[1]);
    int ir6_lb = atoi(argv[2]);
    const char *out_path = NULL;
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "--out") && i + 1 < argc) out_path = argv[++i];
    }

    for (int c = 1; c <= 31; c++) {
        int h = 0;
        for (int i = 0; i < 5; i++) if ((c >> i) & 1) h ^= B5[i];
        c2h[c] = h;
    }
    for (int a = 1; a < 128; a++) {
        full_lb1[a] = (a >= 64 && is_irred(a)) ? ir6_lb : 7;
    }
    for (int a = 1; a < 128; a++) for (int b = 1; b < 128; b++) if (a != b) {
        int rk = r2_Pn(7, a, b);
        int ri = (full_lb1[a] + full_lb1[b] + full_lb1[a ^ b] + 1) / 2;
        full_r2[a][b] = ri > rk ? ri : rk;
    }

    uint8_t act[32][200];
    E_NC = 0;
    for (int c = 1; c <= 31; c++) {
        E_lb[E_NC] = full_lb1[c2h[c]];
        for (int i = 0; i < 31; i++) act[i][E_NC] = (uint8_t)par((i + 1) & c);
        E_NC++;
    }
    for (int c1 = 1; c1 <= 31; c1++) for (int c2 = c1 + 1; c2 <= 31; c2++) {
        if ((c1 ^ c2) < c2) continue;
        E_lb[E_NC] = full_r2[c2h[c1]][c2h[c2]];
        for (int i = 0; i < 31; i++) act[i][E_NC] = (uint8_t)(par((i + 1) & c1) || par((i + 1) & c2));
        E_NC++;
    }
    for (int k = 0; k < E_NC; k++) { E_cap[k] = E_S - E_lb[k]; E_vc[k] = E_ac[k] = 0; }
    for (int i = 0; i < 31; i++) {
        E_nv[i] = E_na[i] = E_nl[i] = 0;
        for (int k = 0; k < E_NC; k++) {
            if (act[i][k]) E_al[i][E_na[i]++] = k;
            else E_vl[i][E_nv[i]++] = k;
        }
    }
    for (int k = 0; k < E_NC; k++) {
        for (int i = 30; i >= 0; i--) if (act[i][k]) { E_ll[i][E_nl[i]++] = k; break; }
    }

    if (out_path) {
        fraw = fopen(out_path, "w");
        if (!fraw) { perror(out_path); return 1; }
    }
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    E_tot = 0;
    edfs(0, 0);
    if (fraw) fclose(fraw);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    printf("{\"enum\":\"asc\",\"S\":%d,\"ir6\":%d,\"c1d2d\":%lld,\"sec\":%.4f}\n", E_S, ir6_lb, E_tot, dt);
    return 0;
}
