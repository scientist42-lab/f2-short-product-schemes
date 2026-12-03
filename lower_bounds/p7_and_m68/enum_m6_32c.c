// Ultra-fast 32-core UNREDUCED 1D+2D multiset enumerator for 5D cells ker(u0) of M(6, ell)
// 100% COMPLETE: NO symmetry breaking, NO extra assumptions, ONLY proved 1D & 2D flattening ranks!
// Usage: ./enum_m6_32c <ell> <u0> <S> [--threads T] [--out file] [--count-only]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

typedef uint16_t u16;
typedef uint32_t u32;

static inline int par(int x) { return __builtin_parity(x); }

static int f2_rank_u16(const u16 *rows, int nr) {
    u16 piv[16] = {0};
    int rk = 0;
    for (int i = 0; i < nr; i++) {
        u16 v = rows[i];
        while (v) {
            int b = 31 - __builtin_clz((u32)v);
            if (!piv[b]) { piv[b] = v; rk++; break; }
            v ^= piv[b];
        }
    }
    return rk;
}

static int ELL, U0, S_TOT, NTHR = 32, COUNT_ONLY = 0;
static int BASIS[5], A_OF_C[32], LB1[32];
static int PL_A[155], PL_B[155], PL_C[155], PL_RK[155];
static int ORDER[31];
static u32 HIT_MASK[32];      // bit c set iff par(u & c)
static u32 REM_HIT_MASK[32];  // OR of HIT_MASK[ORDER[idx..30]]
static int MAX_REM_W[32];     // max sum_{c: par(u&c)} 1 = 16 always
static int SUM1_LB = 0;
static const char *OUT_PATH = NULL;

typedef struct {
    int idx, left;
    int s1[32];
    uint8_t cur[32];
} Job;

static Job *JOBS = NULL;
static int NJOBS = 0, CAP_JOBS = 0, NEXT_JOB = 0;
static pthread_mutex_t JMTX = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t OMTX = PTHREAD_MUTEX_INITIALIZER;
static FILE *FOUT = NULL;

static void collect_jobs(int idx, int left, int *s1, uint8_t *cur, int split_idx) {
    for (int c = 1; c <= 31; c++) {
        if (s1[c] + (((REM_HIT_MASK[idx] >> c) & 1u) ? left : 0) < LB1[c]) return;
    }
    int rem2 = 2 * left;
    for (int i = 0; i < 155; i++) {
        if (s1[PL_A[i]] + s1[PL_B[i]] + s1[PL_C[i]] + rem2 < 2 * PL_RK[i]) return;
    }
    if (idx == split_idx || left == 0) {
        if (NJOBS >= CAP_JOBS) {
            CAP_JOBS = CAP_JOBS ? CAP_JOBS * 2 : 4096;
            JOBS = (Job *)realloc(JOBS, (size_t)CAP_JOBS * sizeof(Job));
        }
        JOBS[NJOBS].idx = idx;
        JOBS[NJOBS].left = left;
        memcpy(JOBS[NJOBS].s1, s1, sizeof(int) * 32);
        memcpy(JOBS[NJOBS].cur, cur, 32);
        NJOBS++;
        return;
    }
    int u = ORDER[idx];
    for (int m = 0; m <= left; m++) {
        cur[u] = (uint8_t)m;
        collect_jobs(idx + 1, left - m, s1, cur, split_idx);
        for (int c = 1; c <= 31; c++) if ((HIT_MASK[u] >> c) & 1u) s1[c]++;
    }
    for (int c = 1; c <= 31; c++) if ((HIT_MASK[u] >> c) & 1u) s1[c] -= (left + 1);
    cur[u] = 0;
}

typedef struct {
    long long cnt;
    char *buf;
    size_t blen, bcap;
} WState;

static inline void flush_buf(WState *ws) {
    if (ws->blen > 0 && FOUT) {
        pthread_mutex_lock(&OMTX);
        fwrite(ws->buf, 1, ws->blen, FOUT);
        pthread_mutex_unlock(&OMTX);
        ws->blen = 0;
    }
}

static void dfs_w(int idx, int left, int *s1, uint8_t *cur, WState *ws) {
    if (left == 0) {
        for (int c = 1; c <= 31; c++) if (s1[c] < LB1[c]) return;
        for (int i = 0; i < 155; i++) {
            if (s1[PL_A[i]] + s1[PL_B[i]] + s1[PL_C[i]] < 2 * PL_RK[i]) return;
        }
        ws->cnt++;
        if (FOUT && !COUNT_ONLY) {
            if (ws->blen + 128 > ws->bcap) flush_buf(ws);
            int first = 1;
            for (int u = 1; u <= 31; u++) {
                for (int k = 0; k < cur[u]; k++) {
                    if (!first) ws->buf[ws->blen++] = ' ';
                    if (u >= 10) {
                        ws->buf[ws->blen++] = (char)('0' + u / 10);
                        ws->buf[ws->blen++] = (char)('0' + u % 10);
                    } else {
                        ws->buf[ws->blen++] = (char)('0' + u);
                    }
                    first = 0;
                }
            }
            ws->buf[ws->blen++] = '\n';
        }
        return;
    }
    if (idx == 31) return;
    u32 rmask = REM_HIT_MASK[idx];
    for (int c = 1; c <= 31; c++) {
        if (s1[c] + (((rmask >> c) & 1u) ? left : 0) < LB1[c]) return;
    }
    // Check 2D only if left is small enough to prune!
    if (left <= 8) {
        int rem2 = 2 * left;
        for (int i = 0; i < 155; i++) {
            if (s1[PL_A[i]] + s1[PL_B[i]] + s1[PL_C[i]] + rem2 < 2 * PL_RK[i]) return;
        }
    }
    int u = ORDER[idx];
    u32 hm = HIT_MASK[u];
    // Upper bound on m: can't exceed left, and if adding m makes nothing impossible...
    // Actually also check if m=0 is already impossible when some c needs remaining hits and only u has it!
    u32 next_rmask = REM_HIT_MASK[idx + 1];
    u32 only_here = hm & ~next_rmask;
    int m_min = 0;
    while (only_here) {
        int c = __builtin_ctz(only_here);
        only_here &= only_here - 1;
        int need = LB1[c] - s1[c];
        if (need > m_min) m_min = need;
    }
    if (m_min > left) return;
    if (m_min > 0) {
        for (int c = 1; c <= 31; c++) if ((hm >> c) & 1u) s1[c] += m_min;
    }
    for (int m = m_min; m <= left; m++) {
        cur[u] = (uint8_t)m;
        dfs_w(idx + 1, left - m, s1, cur, ws);
        for (int c = 1; c <= 31; c++) if ((hm >> c) & 1u) s1[c]++;
    }
    int sub = left + 1;
    for (int c = 1; c <= 31; c++) if ((hm >> c) & 1u) s1[c] -= sub;
    cur[u] = 0;
}

static void *worker(void *arg) {
    WState *ws = (WState *)arg;
    ws->cnt = 0;
    ws->bcap = 1 << 20;
    ws->blen = 0;
    ws->buf = (FOUT && !COUNT_ONLY) ? (char *)malloc(ws->bcap) : NULL;
    while (1) {
        int jid;
        pthread_mutex_lock(&JMTX);
        jid = NEXT_JOB++;
        pthread_mutex_unlock(&JMTX);
        if (jid >= NJOBS) break;
        int s1[32]; uint8_t cur[32];
        memcpy(s1, JOBS[jid].s1, sizeof(s1));
        memcpy(cur, JOBS[jid].cur, sizeof(cur));
        dfs_w(JOBS[jid].idx, JOBS[jid].left, s1, cur, ws);
    }
    flush_buf(ws);
    if (ws->buf) free(ws->buf);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s <ell> <u0> <S> [--threads T] [--out file] [--count-only]\n", argv[0]);
        return 1;
    }
    ELL = atoi(argv[1]); U0 = atoi(argv[2]); S_TOT = atoi(argv[3]);
    for (int i = 4; i < argc; i++) {
        if (!strcmp(argv[i], "--threads") && i + 1 < argc) NTHR = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--out") && i + 1 < argc) OUT_PATH = argv[++i];
        else if (!strcmp(argv[i], "--count-only")) COUNT_ONLY = 1;
    }
    // Canonical basis of ker(U0) in F2^6
    int piv = -1;
    for (int i = 0; i < 6; i++) if ((U0 >> i) & 1) { piv = i; break; }
    int d = 0;
    for (int i = 0; i < 6; i++) {
        if (i == piv) continue;
        BASIS[d++] = (1 << i) | (((U0 >> i) & 1) ? (1 << piv) : 0);
    }
    u16 out_mask = (u16)((1u << ELL) - 1u);
    SUM1_LB = 0;
    for (int c = 1; c <= 31; c++) {
        int a = 0;
        for (int i = 0; i < 5; i++) if ((c >> i) & 1) a ^= BASIS[i];
        A_OF_C[c] = a;
        u16 rows[6];
        for (int j = 0; j < 6; j++) rows[j] = (u16)((a << j) & out_mask);
        LB1[c] = f2_rank_u16(rows, 6);
        SUM1_LB += LB1[c];
    }
    int np = 0, sum2 = 0;
    for (int c1 = 1; c1 <= 31; c1++) for (int c2 = c1 + 1; c2 <= 31; c2++) {
        int c3 = c1 ^ c2; if (c3 < c2) continue;
        u16 rows[12];
        for (int j = 0; j < 6; j++) rows[j] = (u16)((A_OF_C[c1] << j) & out_mask);
        for (int j = 0; j < 6; j++) rows[6 + j] = (u16)((A_OF_C[c2] << j) & out_mask);
        int rk = f2_rank_u16(rows, 12);
        int ri = (LB1[c1] + LB1[c2] + LB1[c3] + 1) / 2;
        if (ri > rk) rk = ri;
        PL_A[np] = c1; PL_B[np] = c2; PL_C[np] = c3; PL_RK[np] = rk;
        sum2 += rk; np++;
    }
    for (int u = 1; u <= 31; u++) {
        u32 hm = 0;
        for (int c = 1; c <= 31; c++) if (par(u & c)) hm |= (1u << c);
        HIT_MASK[u] = hm;
    }
    // Order u ascending 1..31 (so low-bit dependencies trigger only_here early? Actually order by score descending!)
    // Better: order so variables hitting bit 4 (lowest rank) are early or high-weight early -> test ascending vs weighted:
    // Actually bit-reverse or ascending 1..31 lets low c's close early (only_here pruning triggers MASSIVELY!).
    // Wait: u in 1..31 ascending: c=1 is ONLY hit by odd u; even better: order by LSB / reverse-lex or descending popcount!
    // Best for only_here: put u with bit0=0 LAST? No, put u with bit0=1 FIRST (16 vars), then bit0=0!
    // Wait: if all u hitting c=1 come FIRST, then at idx=16, c=1 has NO remaining hitters (exact check right at idx=16!).
    // Even better: sort u by (par(u&16) desc, par(u&8) desc, par(u&4) desc, par(u&2) desc, par(u&1) desc) -> 31,30,...,1!
    for (int i = 0; i < 31; i++) ORDER[i] = 31 - i;
    REM_HIT_MASK[31] = 0;
    for (int idx = 30; idx >= 0; idx--) REM_HIT_MASK[idx] = REM_HIT_MASK[idx + 1] | HIT_MASK[ORDER[idx]];

    if (OUT_PATH && !COUNT_ONLY) FOUT = fopen(OUT_PATH, "w");
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    int s1[32] = {0}; uint8_t cur[32] = {0};
    collect_jobs(0, S_TOT, s1, cur, 4);
    pthread_t th[64];
    WState ws[64];
    for (int t = 0; t < NTHR; t++) pthread_create(&th[t], NULL, worker, &ws[t]);
    long long tot = 0;
    for (int t = 0; t < NTHR; t++) { pthread_join(th[t], NULL); tot += ws[t].cnt; }
    if (FOUT) fclose(FOUT);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("{\"ell\":%d,\"u0\":%d,\"S\":%d,\"sum1\":%d,\"sum2\":%d,\"jobs\":%d,\"cnt_1d2d\":%lld,\"sec\":%.4f}\n",
           ELL, U0, S_TOT, SUM1_LB, sum2, NJOBS, tot, dt);
    return 0;
}
