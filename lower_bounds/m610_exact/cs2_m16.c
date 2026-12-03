// V7 (version 2): completion search for fixed left factors u_1..u_r.
// Branch on v_t only. Necessary condition for every subspace E of the dual of the a side (dims in env DIMS, default all):
//   restricted tensor flattened along c lies in span{ (u_t|E) (x) v_t }; with k_E unassigned active terms the
//   excess  dim(F+P) - dim(P)  must be <= k_E; if equal, the next v must keep x in (F+P)\P.
// Leaf: linear algebra for w. usage: cs2 TENSOR CODES R CAP SHARD NSHARDS [INDEXFILE]; env DIMS="1 2 5"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

typedef uint64_t u64; typedef uint32_t u32;
static int D, NB, M, R, NA;
static int T[8][8];
#define MAXE 400
typedef struct { u32 P[32], Dm[32]; int dp, dd, k; } ES;
static int NE; static int Eact[MAXE][5]; static int Edim[MAXE];   // functionals a_s
static u32 Eflat[MAXE][16]; static int Enf[MAXE];                   // initial F vectors (m of them)
static int Ebits[MAXE];

static int u[16], ncls, clsU[16], clsCnt[16], clsTerm0[16], vv[16], asg[16], lo[16];
static long long nodes; static double tstart, tlimit; static int timed_out, sol_found, solw[16];

static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + ts.tv_nsec * 1e-9; }

static inline u32 reduce(const u32 *B, u32 x) {
    while (x) { int h = 31 - __builtin_clz(x); if (!B[h]) break; x ^= B[h]; }   // only top bit reduction; finished below
    return x;
}
// full canonical reduction: clear every pivot position (pivot = top bit of basis vector)
static inline u32 reducef(const u32 *B, u32 x) {
    for (int h = 31; h >= 0; h--) if ((x >> h & 1) && B[h]) x ^= B[h];
    return x;
}
static inline int addvec(u32 *B, u32 x) {   // returns 1 if added
    for (int h = 31; h >= 0 && x; h--) {
        if (!(x >> h & 1)) continue;
        if (B[h]) x ^= B[h]; else { B[h] = x; return 1; }
    }
    return 0;
}
static inline u32 xvec(int e, int uu, int v) {   // (u|E) (x) v
    u32 x = 0;
    for (int s = 0; s < Edim[e]; s++) if (__builtin_parity(uu & Eact[e][s])) x |= (u32)v << (s * NB);
    return x;
}

static int leaf(void) {
    u32 rows[64]; int nr = 0;
    for (int i = 0; i < D; i++)
        for (int j = 0; j < NB; j++) {
            u32 c = 0;
            for (int t = 0; t < R; t++) if ((u[t] >> i & 1) && (vv[t] >> j & 1)) c |= 1u << t;
            rows[nr++] = c | ((u32)T[i][j] << R);
        }
    int piv[16], prow[16], np = 0, used[64] = {0};
    for (int t = 0; t < R; t++) {
        int p = -1;
        for (int r = 0; r < nr; r++) if (!used[r] && (rows[r] >> t & 1)) { p = r; break; }
        if (p < 0) continue;
        used[p] = 1;
        for (int r = 0; r < nr; r++) if (r != p && (rows[r] >> t & 1)) rows[r] ^= rows[p];
        piv[np] = t; prow[np] = p; np++;
    }
    for (int r = 0; r < nr; r++) if (!used[r] && (rows[r] >> R)) return 0;
    for (int t = 0; t < R; t++) solw[t] = 0;
    for (int q = 0; q < np; q++) solw[piv[q]] = (int)(rows[prow[q]] >> R);
    return 1;
}

static u64 FULL;
static void rec(ES *st, int depth) {
    if (timed_out) return;
    nodes++;
    if ((nodes & 255) == 0 && now() - tstart > tlimit) { timed_out = 1; return; }
    if (depth == R) { if (leaf()) sol_found = 1; return; }
    int best = -1, bestc = 1 << 30; u64 bestm = 0;
    for (int c = 0; c < ncls; c++) {
        if (asg[c] >= clsCnt[c]) continue;
        u64 mask = FULL & (~0ULL << lo[c]);
        int uc = clsU[c];
        for (int e = 0; e < NE && mask; e++) {
            const ES *s = &st[e];
            if (s->dd - s->dp != s->k) continue;
            // is class active in E?
            int act = 0; for (int q = 0; q < Edim[e]; q++) if (__builtin_parity(uc & Eact[e][q])) { act = 1; break; }
            if (!act) continue;
            u32 rP[6], rD[6];
            for (int j = 0; j < NB; j++) { u32 g = xvec(e, uc, 1 << j); rP[j] = reducef(s->P, g); rD[j] = reducef(s->Dm, g); }
            u64 ok = 0; u32 aP[64], aD[64]; aP[0] = aD[0] = 0;
            for (int v = 1; v < (1 << NB); v++) { int j = __builtin_ctz(v); aP[v] = aP[v & (v - 1)] ^ rP[j]; aD[v] = aD[v & (v - 1)] ^ rD[j]; if (aD[v] == 0 && aP[v] != 0) ok |= 1ULL << v; }
            mask &= ok;
        }
        int pc = __builtin_popcountll(mask);
        if (pc < bestc) { bestc = pc; best = c; bestm = mask; if (pc == 0) return; }
    }
    int c = best, uc = clsU[c], term = clsTerm0[c] + asg[c], savelo = lo[c];
    ES *nst = malloc(sizeof(ES) * NE);
    u64 m = bestm;
    while (m) {
        int v = __builtin_ctzll(m); m &= m - 1;
        memcpy(nst, st, sizeof(ES) * NE);
        for (int e = 0; e < NE; e++) {
            u32 x = xvec(e, uc, v);
            if (!x && 0) continue;
            int act = 0; for (int q = 0; q < Edim[e]; q++) if (__builtin_parity(uc & Eact[e][q])) { act = 1; break; }
            if (!act) continue;
            ES *s = &nst[e];
            s->dp += addvec(s->P, x); s->dd += addvec(s->Dm, x); s->k--;
        }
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
    FULL = (NB == 6) ? ~0ULL : ((1ULL << (1 << NB)) - 1);
    int dimsel = 0; { const char *e = getenv("DIMS"); if (!e) e = "1 2 3 4 5 6"; char buf[64]; strncpy(buf, e, 63); buf[63] = 0; for (char *p = strtok(buf, " "); p; p = strtok(NULL, " ")) dimsel |= 1 << atoi(p); }
    // enumerate subspaces of F2^D (as sets of elements, key = bitmask over 2^D elements)
    static u32 keys[4096]; static int basis[4096][5]; int nk = 0;
    // BFS by adding vectors
    keys[nk] = 1; nk++;   // {0}
    for (int q = 0; q < nk; q++) {
        int dq = 0; { int sz = __builtin_popcount(keys[q]); while ((1 << dq) < sz) dq++; }
        if (dq >= D) continue;
        for (int x = 1; x <= NA; x++) {
            if (keys[q] >> x & 1) continue;
            u32 nk2 = keys[q]; for (int y = 0; y <= NA; y++) if (keys[q] >> y & 1) nk2 |= 1u << (x ^ y);
            int dup = 0; for (int z = 0; z < nk; z++) if (keys[z] == nk2) { dup = 1; break; }
            if (dup) continue;
            keys[nk] = nk2; memcpy(basis[nk], basis[q], sizeof(int) * 5); basis[nk][dq] = x; nk++;
        }
    }
    NE = 0;
    for (int q = 1; q < nk; q++) {
        int sz = __builtin_popcount(keys[q]), dq = 0; while ((1 << dq) < sz) dq++;
        if (!(dimsel >> dq & 1)) continue;
        Edim[NE] = dq; for (int s = 0; s < dq; s++) Eact[NE][s] = basis[q][s]; NE++;
    }
    fprintf(stderr, "subspaces used: %d\n", NE);
    static u32 F0[MAXE][16];
    for (int e = 0; e < NE; e++)
        for (int c = 0; c < M; c++) {
            u32 vec = 0;
            for (int s = 0; s < Edim[e]; s++) {
                int a = Eact[e][s]; int col = 0;
                for (int j = 0; j < NB; j++) { int bit = 0; for (int i = 0; i < D; i++) if (a >> i & 1) bit ^= T[i][j] >> c & 1; col |= bit << j; }
                vec |= (u32)col << (s * NB);
            }
            F0[e][c] = vec;
        }
    static int (*codes)[16]; int ncodes = 0, cap = 1 << 16; codes = malloc(sizeof(int[16]) * cap);
    FILE *fc = fopen(argv[2], "r"); char line[512];
    while (fgets(line, sizeof line, fc)) {
        int n = 0; char *p = line, *e2;
        while (1) { long x = strtol(p, &e2, 10); if (e2 == p) break; if (n < 16) codes[ncodes][n] = (int)x; n++; p = e2; }
        if (n == 0) continue;
        if (n != R) { fprintf(stderr, "bad line\n"); return 2; }
        ncodes++; if (ncodes >= cap) { cap *= 2; codes = realloc(codes, sizeof(int[16]) * cap); }
    }
    fclose(fc);
    int *idx; int nidx = 0;
    if (argc > 7) { FILE *fi = fopen(argv[7], "r"); idx = malloc(sizeof(int) * 4000000); int x; while (fscanf(fi, "%d", &x) == 1) idx[nidx++] = x; fclose(fi); }
    else { idx = malloc(sizeof(int) * ncodes); for (int i = 0; i < ncodes; i++) idx[nidx++] = i; }
    ES *st0 = malloc(sizeof(ES) * NE);
    for (int q = 0; q < nidx; q++) {
        if (q % nsh != shard) continue;
        int i = idx[q];
        memcpy(u, codes[i], sizeof(int) * R);
        for (int x = 1; x < R; x++) { int y = u[x], z = x - 1; while (z >= 0 && u[z] > y) { u[z + 1] = u[z]; z--; } u[z + 1] = y; }
        ncls = 0;
        for (int t = 0; t < R; t++) { if (t > 0 && u[t] == u[t - 1]) clsCnt[ncls - 1]++; else { clsU[ncls] = u[t]; clsCnt[ncls] = 1; clsTerm0[ncls] = t; ncls++; } }
        for (int c = 0; c < ncls; c++) { asg[c] = 0; lo[c] = 0; }
        int feasible = 1;
        for (int e = 0; e < NE; e++) {
            ES *s = &st0[e]; memset(s, 0, sizeof(ES));
            for (int c = 0; c < M; c++) { s->dd += addvec(s->Dm, F0[e][c]); }
            int k = 0; for (int t = 0; t < R; t++) { int act = 0; for (int q2 = 0; q2 < Edim[e]; q2++) if (__builtin_parity(u[t] & Eact[e][q2])) act = 1; k += act; }
            s->k = k; if (s->dd > k) feasible = 0;
        }
        nodes = 0; timed_out = 0; sol_found = 0; tstart = now();
        if (feasible) rec(st0, 0);
        double dt = now() - tstart;
        const char *ans = sol_found ? "SAT" : (timed_out ? "UNKNOWN" : "UNSAT");
        printf("{\"i\":%d,\"a\":\"%s\",\"s\":%.4f,\"n\":%lld", i, ans, dt, nodes);
        if (sol_found) {
            printf(",\"scheme\":[["); for (int t = 0; t < R; t++) printf("%s%d", t ? "," : "", u[t]);
            printf("],["); for (int t = 0; t < R; t++) printf("%s%d", t ? "," : "", vv[t]);
            printf("],["); for (int t = 0; t < R; t++) printf("%s%d", t ? "," : "", solw[t]);
            printf("]]");
        }
        printf("}\n"); fflush(stdout);
        if (sol_found && getenv("STOP_ON_SAT")) return 0;
    }
    return 0;
}
