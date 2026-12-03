// Clean widened copy of cs2m.c (neon/r6c/gate0/cs2m.c untouched!) supporting R <= 32, NB <= 7, M <= 16.
// Used as completely independent second completion solver (alongside vs3) for P7 >= 20 (V0perp_5x7x13, R=19)
// and verified on positive control P7_r22 (R=22)!
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef unsigned __int128 u128;

static inline int ctz128(u128 x) { u64 lo = (u64)x; return lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll((u64)(x >> 64))); }
static inline int popcnt128(u128 x) { return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64)); }

static int D, NB, M, R, NA;
static int T[8][8];
#define MAXE 400
typedef struct { u64 P[42], Dm[42]; int dp, dd, k; } ES;
static int NE; static int Eact[MAXE][5]; static int Edim[MAXE];

static int u[32], ncls, clsU[32], clsCnt[32], clsTerm0[32], vv[32], asg[32], lo[32];
static long long nodes; static double tstart, tlimit; static int timed_out, sol_found, solw[32];

static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + ts.tv_nsec * 1e-9; }

static inline u64 reducef(const u64 *B, u64 x, int maxb) {
    for (int h = maxb - 1; h >= 0; h--) if (((x >> h) & 1ULL) && B[h]) x ^= B[h];
    return x;
}
static inline int addvec(u64 *B, u64 x, int maxb) {
    for (int h = maxb - 1; h >= 0 && x; h--) {
        if (!((x >> h) & 1ULL)) continue;
        if (B[h]) x ^= B[h]; else { B[h] = x; return 1; }
    }
    return 0;
}
static inline u64 xvec(int e, int uu, int v) {
    u64 x = 0;
    for (int s = 0; s < Edim[e]; s++) if (__builtin_parity(uu & Eact[e][s])) x |= ((u64)v) << (s * NB);
    return x;
}

static int leaf(void) {
    u64 rows[64]; int nr = 0;
    for (int i = 0; i < D; i++)
        for (int j = 0; j < NB; j++) {
            u64 c = 0;
            for (int t = 0; t < R; t++) if (((u[t] >> i) & 1) && ((vv[t] >> j) & 1)) c |= (1ULL << t);
            rows[nr++] = c | (((u64)T[i][j]) << R);
        }
    int piv[32], prow[32], np = 0, used[64] = {0};
    for (int t = 0; t < R; t++) {
        int p = -1;
        for (int r = 0; r < nr; r++) if (!used[r] && ((rows[r] >> t) & 1ULL)) { p = r; break; }
        if (p < 0) continue;
        used[p] = 1;
        for (int r = 0; r < nr; r++) if (r != p && ((rows[r] >> t) & 1ULL)) rows[r] ^= rows[p];
        piv[np] = t; prow[np] = p; np++;
    }
    for (int r = 0; r < nr; r++) if (!used[r] && (rows[r] >> R)) return 0;
    for (int t = 0; t < R; t++) solw[t] = 0;
    for (int q = 0; q < np; q++) solw[piv[q]] = (int)(rows[prow[q]] >> R);
    // Direct tensor verification!
    for (int i = 0; i < D; i++) for (int j = 0; j < NB; j++) {
        int acc = 0;
        for (int t = 0; t < R; t++) if (((u[t] >> i) & 1) && ((vv[t] >> j) & 1)) acc ^= solw[t];
        if (acc != T[i][j]) return 0;
    }
    return 1;
}

static u128 FULL;
static void rec(ES *st, int depth) {
    if (timed_out) return;
    nodes++;
    if ((nodes & 255) == 0 && now() - tstart > tlimit) { timed_out = 1; return; }
    if (depth == R) { if (leaf()) sol_found = 1; return; }
    int best = -1, bestc = 1 << 30; u128 bestm = 0;
    for (int c = 0; c < ncls; c++) {
        if (asg[c] >= clsCnt[c]) continue;
        u128 lmask = (lo[c] == 0) ? FULL : (FULL & ~((((u128)1) << lo[c]) - (u128)1));
        u128 mask = lmask;
        int uc = clsU[c];
        for (int e = 0; e < NE && mask; e++) {
            const ES *s = &st[e];
            if (s->dd - s->dp != s->k) continue;
            int act = 0; for (int q = 0; q < Edim[e]; q++) if (__builtin_parity(uc & Eact[e][q])) { act = 1; break; }
            if (!act) continue;
            int maxb = Edim[e] * NB;
            u64 rP[8], rD[8];
            for (int j = 0; j < NB; j++) { u64 g = xvec(e, uc, 1 << j); rP[j] = reducef(s->P, g, maxb); rD[j] = reducef(s->Dm, g, maxb); }
            u128 ok = 0; u64 aP[128], aD[128]; aP[0] = aD[0] = 0;
            for (int v = 1; v < (1 << NB); v++) {
                int j = __builtin_ctz(v);
                aP[v] = aP[v & (v - 1)] ^ rP[j];
                aD[v] = aD[v & (v - 1)] ^ rD[j];
                if (aD[v] == 0 && aP[v] != 0) ok |= (((u128)1) << v);
            }
            mask &= ok;
        }
        int pc = popcnt128(mask);
        if (pc < bestc) { bestc = pc; best = c; bestm = mask; if (pc == 0) return; }
    }
    int c = best, uc = clsU[c], term = clsTerm0[c] + asg[c], savelo = lo[c];
    ES *nst = malloc(sizeof(ES) * NE);
    u128 m = bestm;
    while (m) {
        int v = ctz128(m); m &= m - (u128)1;
        memcpy(nst, st, sizeof(ES) * NE);
        int ok = 1;
        for (int e = 0; e < NE; e++) {
            int act = 0; for (int q = 0; q < Edim[e]; q++) if (__builtin_parity(uc & Eact[e][q])) { act = 1; break; }
            if (!act) continue;
            ES *s = &nst[e];
            int maxb = Edim[e] * NB;
            u64 x = xvec(e, uc, v);
            s->dp += addvec(s->P, x, maxb); s->dd += addvec(s->Dm, x, maxb); s->k--;
            if (s->dd - s->dp > s->k) { ok = 0; break; }
        }
        if (!ok) continue;
        vv[term] = v; asg[c]++; lo[c] = v;
        rec(nst, depth + 1);
        asg[c]--; lo[c] = savelo;
        if (sol_found || timed_out) break;
    }
    free(nst);
}

int main(int argc, char **argv) {
    if (argc < 7) return 2;
    FILE *ft = fopen(argv[1], "r"); if (fscanf(ft, "%d %d %d", &D, &NB, &M) != 3) return 2;
    for (int i = 0; i < D; i++) for (int j = 0; j < NB; j++) if (fscanf(ft, "%d", &T[i][j]) != 1) return 2;
    fclose(ft);
    NA = (1 << D) - 1; R = atoi(argv[3]); tlimit = atof(argv[4]); int shard = atoi(argv[5]), nsh = atoi(argv[6]);
    FULL = (NB == 7) ? (~(u128)1) : (((((u128)1) << (1 << NB)) - (u128)1) & ~(u128)1);
    int dimsel = 0; { const char *e = getenv("DIMS"); if (!e) e = "1 2"; char buf[64]; strncpy(buf, e, 63); buf[63] = 0; for (char *p = strtok(buf, " "); p; p = strtok(NULL, " ")) dimsel |= 1 << atoi(p); }
    static u32 keys[4096]; static int basis[4096][5]; int nk = 0;
    keys[nk++] = 1;
    for (int q = 0; q < nk; q++) {
        int dq = 0; { int sz = __builtin_popcount(keys[q]); while ((1 << dq) < sz) dq++; }
        if (dq >= 2) continue; // DIMS <= 2 fits easily in 2*7 = 14 <= 42 bits!
        for (int x = 1; x <= NA; x++) {
            if ((keys[q] >> x) & 1) continue;
            u32 nk2 = keys[q]; for (int y = 0; y <= NA; y++) if ((keys[q] >> y) & 1) nk2 |= 1u << (x ^ y);
            int dup = 0; for (int z = 0; z < nk; z++) if (keys[z] == nk2) { dup = 1; break; }
            if (dup) continue;
            keys[nk] = nk2; memcpy(basis[nk], basis[q], sizeof(int) * 5); basis[nk][dq] = x; nk++;
        }
    }
    NE = 0;
    for (int q = 1; q < nk; q++) {
        int sz = __builtin_popcount(keys[q]), dq = 0; while ((1 << dq) < sz) dq++;
        if (!((dimsel >> dq) & 1)) continue;
        Edim[NE] = dq; for (int s = 0; s < dq; s++) Eact[NE][s] = basis[q][s]; NE++;
    }
    static u64 F0[MAXE][16];
    for (int e = 0; e < NE; e++)
        for (int c = 0; c < M; c++) {
            u64 vec = 0;
            for (int s = 0; s < Edim[e]; s++) {
                int a = Eact[e][s]; int col = 0;
                for (int j = 0; j < NB; j++) { int bit = 0; for (int i = 0; i < D; i++) if ((a >> i) & 1) bit ^= (T[i][j] >> c) & 1; col |= bit << j; }
                vec |= ((u64)col) << (s * NB);
            }
            F0[e][c] = vec;
        }
    static int (*codes)[32]; int ncodes = 0, cap = 4096; codes = malloc(sizeof(int[32]) * cap);
    FILE *fc = fopen(argv[2], "r"); char line[512];
    while (fgets(line, sizeof line, fc)) {
        int n = 0; char *p = line, *e2;
        while (1) { long x = strtol(p, &e2, 10); if (e2 == p) break; if (n < 32) codes[ncodes][n] = (int)x; n++; p = e2; }
        if (n == 0) continue;
        if (n != R) { fprintf(stderr, "bad line len %d != %d\n", n, R); return 2; }
        ncodes++; if (ncodes >= cap) { cap *= 2; codes = realloc(codes, sizeof(int[32]) * cap); }
    }
    fclose(fc);
    ES *st0 = malloc(sizeof(ES) * NE);
    long long sat = 0, unsat = 0, unk = 0, tot_nodes = 0;
    double T0 = now();
    for (int i = 0; i < ncodes; i++) {
        if (i % nsh != shard) continue;
        memcpy(u, codes[i], sizeof(int) * R);
        for (int x = 1; x < R; x++) { int y = u[x], z = x - 1; while (z >= 0 && u[z] > y) { u[z + 1] = u[z]; z--; } u[z + 1] = y; }
        ncls = 0;
        for (int t = 0; t < R; t++) { if (t > 0 && u[t] == u[t - 1]) clsCnt[ncls - 1]++; else { clsU[ncls] = u[t]; clsCnt[ncls] = 1; clsTerm0[ncls] = t; ncls++; } }
        for (int c = 0; c < ncls; c++) { asg[c] = 0; lo[c] = 0; }
        int feasible = 1;
        for (int e = 0; e < NE; e++) {
            ES *s = &st0[e]; memset(s, 0, sizeof(ES));
            int maxb = Edim[e] * NB;
            for (int c = 0; c < M; c++) s->dd += addvec(s->Dm, F0[e][c], maxb);
            int k = 0; for (int t = 0; t < R; t++) { int act = 0; for (int q2 = 0; q2 < Edim[e]; q2++) if (__builtin_parity(u[t] & Eact[e][q2])) act = 1; k += act; }
            s->k = k; if (s->dd > k) feasible = 0;
        }
        nodes = 0; timed_out = 0; sol_found = 0; tstart = now();
        if (feasible) rec(st0, 0);
        tot_nodes += nodes;
        if (sol_found) sat++; else if (timed_out) unk++; else unsat++;
    }
    printf("cs2m32 summary: cases=%lld SAT=%lld UNSAT=%lld UNK=%lld nodes=%lld sec=%.3f\n",
           sat + unsat + unk, sat, unsat, unk, tot_nodes, now() - T0);
    return 0;
}
