// Second completely independent enumerator for M(6,8) S<=14 (ascending order 1..31, 1D+2D exact)
// Verifies S<=12: 0, S=13: 3920, S=14: 3377216 independently of enum_m6_32c.c!
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

typedef uint16_t u16;
typedef uint32_t u32;

static inline int par(int x) { return __builtin_parity(x); }
static int f2_rank(const u16 *rows, int nr) {
    u16 piv[16] = {0}; int rk = 0;
    for (int i = 0; i < nr; i++) {
        u16 v = rows[i];
        while (v) { int b = 31 - __builtin_clz((u32)v); if (!piv[b]) { piv[b] = v; rk++; break; } v ^= piv[b]; }
    }
    return rk;
}

static int LB1[32], PL_A[155], PL_B[155], PL_C[155], PL_RK[155];
static u32 HMASK[32], RMASK[33];
static int S_TOT;
typedef struct { int u, left, s1[32]; } Job;
static Job JOBS[8192]; static int NJ = 0, NEXT_J = 0;
static pthread_mutex_t MTX = PTHREAD_MUTEX_INITIALIZER;

static void gen_jobs(int u, int left, int *s1) {
    for (int c = 1; c <= 31; c++) if (s1[c] + (((RMASK[u] >> c) & 1u) ? left : 0) < LB1[c]) return;
    if (u == 5 || left == 0) {
        JOBS[NJ].u = u; JOBS[NJ].left = left; memcpy(JOBS[NJ].s1, s1, sizeof(int) * 32); NJ++;
        return;
    }
    u32 hm = HMASK[u];
    for (int m = 0; m <= left; m++) {
        gen_jobs(u + 1, left - m, s1);
        for (int c = 1; c <= 31; c++) if ((hm >> c) & 1u) s1[c]++;
    }
    for (int c = 1; c <= 31; c++) if ((hm >> c) & 1u) s1[c] -= (left + 1);
}

static long long dfs(int u, int left, int *s1) {
    if (left == 0) {
        for (int c = 1; c <= 31; c++) if (s1[c] < LB1[c]) return 0;
        for (int i = 0; i < 155; i++) if (s1[PL_A[i]] + s1[PL_B[i]] + s1[PL_C[i]] < 2 * PL_RK[i]) return 0;
        return 1;
    }
    if (u > 31) return 0;
    u32 rm = RMASK[u];
    for (int c = 1; c <= 31; c++) if (s1[c] + (((rm >> c) & 1u) ? left : 0) < LB1[c]) return 0;
    if (left <= 7) {
        int r2 = 2 * left;
        for (int i = 0; i < 155; i++) if (s1[PL_A[i]] + s1[PL_B[i]] + s1[PL_C[i]] + r2 < 2 * PL_RK[i]) return 0;
    }
    u32 hm = HMASK[u];
    u32 only = hm & ~RMASK[u + 1];
    int mmin = 0;
    while (only) { int c = __builtin_ctz(only); only &= only - 1; int nd = LB1[c] - s1[c]; if (nd > mmin) mmin = nd; }
    if (mmin > left) return 0;
    if (mmin > 0) for (int c = 1; c <= 31; c++) if ((hm >> c) & 1u) s1[c] += mmin;
    long long tot = 0;
    for (int m = mmin; m <= left; m++) {
        tot += dfs(u + 1, left - m, s1);
        for (int c = 1; c <= 31; c++) if ((hm >> c) & 1u) s1[c]++;
    }
    for (int c = 1; c <= 31; c++) if ((hm >> c) & 1u) s1[c] -= (left + 1);
    return tot;
}

static void *wfn(void *arg) {
    long long *out = (long long *)arg; *out = 0;
    while (1) {
        int id; pthread_mutex_lock(&MTX); id = NEXT_J++; pthread_mutex_unlock(&MTX);
        if (id >= NJ) break;
        int s1[32]; memcpy(s1, JOBS[id].s1, sizeof(s1));
        *out += dfs(JOBS[id].u, JOBS[id].left, s1);
    }
    return NULL;
}

int main(int argc, char **argv) {
    int ell = atoi(argv[1]); S_TOT = atoi(argv[2]);
    u16 mask = (u16)((1u << ell) - 1u);
    for (int c = 1; c <= 31; c++) {
        u16 rows[6]; for (int j = 0; j < 6; j++) rows[j] = (u16)((c << j) & mask);
        LB1[c] = f2_rank(rows, 6);
    }
    int np = 0;
    for (int a = 1; a <= 31; a++) for (int b = a + 1; b <= 31; b++) {
        int c = a ^ b; if (c < b) continue;
        u16 rows[12];
        for (int j = 0; j < 6; j++) { rows[j] = (u16)((a << j) & mask); rows[6+j] = (u16)((b << j) & mask); }
        int rk = f2_rank(rows, 12), ri = (LB1[a]+LB1[b]+LB1[c]+1)/2;
        if (ri > rk) rk = ri;
        PL_A[np] = a; PL_B[np] = b; PL_C[np] = c; PL_RK[np] = rk; np++;
    }
    for (int u = 1; u <= 31; u++) {
        u32 hm = 0; for (int c = 1; c <= 31; c++) if (par(u & c)) hm |= (1u << c);
        HMASK[u] = hm;
    }
    RMASK[32] = 0;
    for (int u = 31; u >= 1; u--) RMASK[u] = RMASK[u + 1] | HMASK[u];
    int s1[32] = {0};
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    gen_jobs(1, S_TOT, s1);
    pthread_t th[32]; long long res[32];
    for (int t = 0; t < 32; t++) pthread_create(&th[t], NULL, wfn, &res[t]);
    long long tot = 0;
    for (int t = 0; t < 32; t++) { pthread_join(th[t], NULL); tot += res[t]; }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("indep_asc ell=%d S=%d cnt=%lld sec=%.4f\n", ell, S_TOT, tot, (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec));
    return 0;
}
