// Independent Enumerator 2 (multi-threaded, irreducible-sextic score-ordered variable order)
// for P7|_{W_0^perp}, with optional inline algebraic filtering (k=3 + exact + Nash projection).
//
// Modes:
//   --raw-only --p47 0 : enumerates ALL raw 1D+2D multisets on W_0^perp (independently
//                        cross-checking enum_p7_v0perp_asc.c in a completely different variable order).
//   --p47 1            : also enforces P(4,7) >= 15 (m_{16} <= S - 15) and runs the inline filter
//                        (used for the rank-20 barrier analysis on W_0^perp).
//
// Usage: enum_p7_v0perp_desc <S> <ir6_lb> [--raw-only] [--p47 0|1] [--threads T] [--out <file>] [--limit-surv K]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
static inline int par(int x) { return __builtin_parity(x); }
static inline int poly_deg(int p) { return p ? (31 - __builtin_clz((u32)p)) : -1; }
static int poly_mod(int a, int b) { int db = poly_deg(b); while (a && poly_deg(a) >= db) a ^= b << (poly_deg(a) - db); return a; }
static int poly_gcd(int a, int b) { while (b) { int r = poly_mod(a, b); a = b; b = r; } return a; }
static int poly_div(int a, int b) { int db = poly_deg(b), q = 0; while (a && poly_deg(a) >= db) { int s = poly_deg(a) - db; q ^= 1 << s; a ^= b << s; } return q; }
static int is_irred(int p) { int d = poly_deg(p); if (d <= 0) return 0; for (int q = 2; q < (1 << (d/2 + 1)); q++) if (poly_deg(q) < d && poly_mod(p, q) == 0) return 0; return 1; }
static int r2_Pn(int n, int a, int b) { int g = poly_gcd(a, b); int D = poly_deg(poly_div(a, g)), db = poly_deg(poly_div(b, g)); if (db > D) D = db; int c = (3*n + 1) / 2; return (n + D) > c ? (n + D) : c; }

typedef struct { u16 piv[16]; int dim; } Sub;
static inline void sub_zero(Sub *s) { memset(s, 0, sizeof(Sub)); }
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
    int ch = 0; for (int b = 0; b < K; b++) if (src->piv[b]) ch |= sub_add_rref(dst, src->piv[b], K); return ch;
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

static const int B5[5] = {6, 10, 18, 34, 67};
static int c2h[32];
static const int USTAR = 16;
static Sub sl_row[32], sl_ann[32];
static u16 sl_row_v[32][16], sl_ann_v[32][16];
static int sl_ann_n[32];
static uint8_t k3_list[4000][3];
static int nk3 = 0;

static int G_S, G_IR6, G_P47 = 0, G_RAW_ONLY = 0, G_NC = 186, G_THREADS = 32;
static long long G_LIMIT_SURV = -1;
static int G_lb[200], G_cap[200];
static int G_vlist[32][200], G_nv[32], G_alist[32][200], G_na[32], G_llist[32][200], G_nl[32];
static int G_forms[32], G_maxm[32], G_pos_of_u[32];

static void setup_all(void) {
    for (int c = 1; c <= 31; c++) {
        int h = 0; for (int i = 0; i < 5; i++) if ((c >> i) & 1) h ^= B5[i];
        c2h[c] = h;
        sub_zero(&sl_row[c]);
        for (int j = 0; j < 7; j++) sub_add_rref(&sl_row[c], (u16)(h << j), 13);
        sub_ortho(&sl_row[c], &sl_ann[c], 13);
        int k = 0; for (int b = 0; b < 13; b++) if (sl_row[c].piv[b]) sl_row_v[c][k++] = sl_row[c].piv[b];
        sl_ann_n[c] = 0; for (int b = 0; b < 13; b++) if (sl_ann[c].piv[b]) sl_ann_v[c][sl_ann_n[c]++] = sl_ann[c].piv[b];
    }
    nk3 = 0;
    if (!G_RAW_ONLY) {
        for (int a1 = 1; a1 <= 31; a1++) {
            u16 p1[16] = {0}; int d1 = 0;
            for (int q = 0; q < sl_ann_n[a1]; q++) d1 += sub_add_ech(p1, sl_ann_v[a1][q]);
            for (int a2 = a1 + 1; a2 <= 31; a2++) {
                u16 p12[16]; memcpy(p12, p1, sizeof(p1)); int d12 = d1;
                for (int q = 0; q < sl_ann_n[a2]; q++) d12 += sub_add_ech(p12, sl_ann_v[a2][q]);
                int x12 = a1 ^ a2;
                for (int a3 = a2 + 1; a3 <= 31; a3++) {
                    if (a3 == x12) continue;
                    u16 p123[16]; memcpy(p123, p12, sizeof(p12)); int d123 = d12;
                    for (int q = 0; q < sl_ann_n[a3]; q++) d123 += sub_add_ech(p123, sl_ann_v[a3][q]);
                    if (d123 == 13 && nk3 < 4000) { k3_list[nk3][0] = a1; k3_list[nk3][1] = a2; k3_list[nk3][2] = a3; nk3++; }
                }
            }
        }
    }
    int lb1[32], wt[32];
    for (int c = 1; c <= 31; c++) lb1[c] = (c2h[c] >= 64 && is_irred(c2h[c])) ? G_IR6 : 7;
    for (int u = 1; u <= 31; u++) {
        int w = 0; for (int c = 1; c <= 31; c++) if (lb1[c] > 7 && par(u & c)) w++;
        wt[u] = w;
    }
    for (int i = 0; i < 31; i++) G_forms[i] = i + 1;
    for (int i = 0; i < 31; i++) for (int j = i + 1; j < 31; j++) {
        int ui = G_forms[i], uj = G_forms[j];
        int si = (ui == USTAR) ? -1000 : (wt[ui] * 100 - ui);
        int sj = (uj == USTAR) ? -1000 : (wt[uj] * 100 - uj);
        if (sj < si) { G_forms[i] = uj; G_forms[j] = ui; }
    }
    for (int i = 0; i < 31; i++) {
        G_pos_of_u[G_forms[i]] = i;
        G_maxm[i] = (G_P47 && G_forms[i] == USTAR) ? (G_S - 15) : G_S;
    }
    uint8_t act[32][200]; int f = 0;
    for (int c = 1; c <= 31; c++) { G_lb[f] = lb1[c]; for (int i = 0; i < 31; i++) act[i][f] = (uint8_t)par(G_forms[i] & c); f++; }
    for (int c1 = 1; c1 <= 31; c1++) for (int c2 = c1 + 1; c2 <= 31; c2++) {
        int c3 = c1 ^ c2; if (c3 < c2) continue;
        int rk = r2_Pn(7, c2h[c1], c2h[c2]);
        int ri = (lb1[c1] + lb1[c2] + lb1[c3] + 1) / 2;
        G_lb[f] = ri > rk ? ri : rk;
        for (int i = 0; i < 31; i++) act[i][f] = (uint8_t)(par(G_forms[i] & c1) || par(G_forms[i] & c2));
        f++;
    }
    G_NC = f;
    for (int k = 0; k < G_NC; k++) G_cap[k] = G_S - G_lb[k];
    for (int i = 0; i < 31; i++) {
        G_nv[i] = G_na[i] = G_nl[i] = 0;
        for (int k = 0; k < G_NC; k++) { if (act[i][k]) G_alist[i][G_na[i]++] = k; else G_vlist[i][G_nv[i]++] = k; }
    }
    for (int k = 0; k < G_NC; k++) for (int i = 30; i >= 0; i--) if (act[i][k]) { G_llist[i][G_nl[i]++] = k; break; }
}

static int eval_full_filter(const int *mult) {
    int arr[24], na = 0;
    for (int u = 1; u <= 31; u++) {
        int c = mult[G_pos_of_u[u]];
        for (int k = 0; k < c; k++) arr[na++] = u;
    }
    int s1[32] = {0}; u32 um[32] = {0};
    for (int i = 0; i < na; i++) {
        int u = arr[i];
        for (int a = 1; a <= 31; a++) if (par(u & a)) { s1[a]++; um[a] |= (1u << i); }
    }
    for (int k = 0; k < nk3; k++) {
        int a1 = k3_list[k][0], a2 = k3_list[k][1], a3 = k3_list[k][2];
        if (s1[a1] + s1[a2] + s1[a3] - __builtin_popcount(um[a1] & um[a2] & um[a3]) < 21) return 0;
    }
    int uniq[24], m[24], nu = 0;
    for (int i = 0; i < na; i++) {
        if (nu > 0 && arr[i] == uniq[nu - 1]) m[nu - 1]++;
        else { uniq[nu] = arr[i]; m[nu] = 1; nu++; }
    }
    Sub wann[24];
    for (int i = 0; i < nu; i++) sub_zero(&wann[i]);
    int tight[32], nt = 0;
    for (int a = 1; a <= 31; a++) if (s1[a] == 7) {
        tight[nt++] = a;
        for (int i = 0; i < nu; i++) if (par(uniq[i] & a)) sub_merge_rref(&wann[i], &sl_ann[a], 13);
    }
    if (nt == 0) return 3;
    u16 wb[24][16]; int wd[24];
    for (int i = 0; i < nu; i++) {
        wd[i] = sub_primal_basis(&wann[i], wb[i], 13);
        for (int ti = 0; ti < nt; ti++) if (par(uniq[i] & tight[ti])) { if (wd[i] < m[i]) return 1; break; }
    }
    for (int ti = 0; ti < nt; ti++) {
        int a = tight[ti], Z[10], nz = 0;
        for (int i = 0; i < nu; i++) if (par(uniq[i] & a)) Z[nz++] = i;
        u32 lim = 1u << nz;
        for (u32 mask = 3; mask < lim; mask++) {
            if ((mask & (mask - 1)) == 0) continue;
            int req = 0, dim = 0; u16 piv[16] = {0};
            for (int j = 0; j < nz; j++) if ((mask >> j) & 1) {
                int idx = Z[j]; req += m[idx];
                for (int q = 0; q < wd[idx]; q++) dim += sub_add_ech(piv, wb[idx][q]);
            }
            if (dim < req) return 1;
        }
    }
    int changed = 1, iter = 0;
    while (changed && iter < 12) {
        changed = 0; iter++;
        for (int i = 0; i < nu; i++) {
            wd[i] = sub_primal_basis(&wann[i], wb[i], 13);
            if (m[i] > wd[i]) { m[i] = wd[i]; changed = 1; }
        }
        for (int a = 1; a <= 31; a++) {
            int ord[24], nord = 0, tot = 0;
            for (int i = 0; i < nu; i++) if (m[i] > 0 && par(uniq[i] & a)) { ord[nord++] = i; tot += m[i]; }
            if (tot < 7) return 2;
            if (tot == 7) {
                for (int k = 0; k < nord; k++) changed |= sub_merge_rref(&wann[ord[k]], &sl_ann[a], 13);
            }
            Sub wsum; sub_zero(&wsum);
            for (int k = 0; k < nord; k++) for (int q = 0; q < wd[ord[k]]; q++) sub_add_rref(&wsum, wb[ord[k]][q], 13);
            for (int q = 0; q < 7; q++) if (!sub_contains(&wsum, sl_row_v[a][q])) return 2;
            for (int i = 1; i < nord; i++) { int v = ord[i], j = i - 1; while (j >= 0 && wd[ord[j]] > wd[v]) { ord[j + 1] = ord[j]; j--; } ord[j + 1] = v; }
            Sub UF; sub_zero(&UF); int inF = 0;
            for (int k = 0; k < nord; k++) {
                int idx = ord[k]; if (wd[idx] >= 13) break;
                for (int q = 0; q < wd[idx]; q++) sub_add_rref(&UF, wb[idx][q], 13);
                inF += m[idx];
                if (UF.dim >= 13) break;
                int rem = tot - inF;
                Sub sumTU = UF;
                for (int q = 0; q < 7; q++) sub_add_rref(&sumTU, sl_row_v[a][q], 13);
                int qdim = sumTU.dim - UF.dim;
                if (rem < qdim) return 2;
                if (rem == qdim && qdim > 0 && sumTU.dim < 13) {
                    Sub sa; sub_ortho(&sumTU, &sa, 13);
                    for (int k2 = k + 1; k2 < nord; k2++) changed |= sub_merge_rref(&wann[ord[k2]], &sa, 13);
                }
            }
        }
    }
    return 3;
}

typedef struct { int idx, tot; int mult[32]; int vcnt[200], acnt[200]; } SubTask;
static SubTask *TASKS = NULL;
static int NTASKS = 0, CAP_TASKS = 0, NEXT_TASK = 0;
static pthread_mutex_t MTX = PTHREAD_MUTEX_INITIALIZER;
static FILE *FOUT = NULL;
static volatile int STOP_ALL = 0;
static long long GLOBAL_SURV = 0;

typedef struct { long long nodes, c1d2d, k_k3, k_exact, k_nash, surv; } TStat;
static TStat TSTATS[64];

static void dfs_collect(int idx, int tot, int split_d, int *mult, int *vcnt, int *acnt) {
    int rem = G_S - tot;
    if (idx == split_d || rem == 0) {
        if (NTASKS == CAP_TASKS) { CAP_TASKS = CAP_TASKS ? CAP_TASKS * 2 : 4096; TASKS = realloc(TASKS, (size_t)CAP_TASKS * sizeof(SubTask)); }
        TASKS[NTASKS].idx = idx; TASKS[NTASKS].tot = tot;
        memcpy(TASKS[NTASKS].mult, mult, sizeof(int) * 32);
        memcpy(TASKS[NTASKS].vcnt, vcnt, sizeof(int) * G_NC);
        memcpy(TASKS[NTASKS].acnt, acnt, sizeof(int) * G_NC);
        NTASKS++;
        return;
    }
    int top = rem < G_maxm[idx] ? rem : G_maxm[idx];
    for (int i = 0; i < G_nv[idx]; i++) { int sl = G_cap[G_vlist[idx][i]] - vcnt[G_vlist[idx][i]]; if (sl < top) { top = sl; if (!top) break; } }
    int bot = 0;
    for (int i = 0; i < G_nl[idx]; i++) { int nd = G_lb[G_llist[idx][i]] - acnt[G_llist[idx][i]]; if (nd > bot) { bot = nd; if (bot > top) return; } }
    for (int c = top; c >= bot; c--) {
        mult[idx] = c;
        if (c) {
            for (int i = 0; i < G_nv[idx]; i++) vcnt[G_vlist[idx][i]] += c;
            for (int i = 0; i < G_na[idx]; i++) acnt[G_alist[idx][i]] += c;
        }
        dfs_collect(idx + 1, tot + c, split_d, mult, vcnt, acnt);
        if (c) {
            for (int i = 0; i < G_nv[idx]; i++) vcnt[G_vlist[idx][i]] -= c;
            for (int i = 0; i < G_na[idx]; i++) acnt[G_alist[idx][i]] -= c;
        }
    }
    mult[idx] = 0;
}

static void dfs_worker(int idx, int tot, int *mult, int *vcnt, int *acnt, TStat *st) {
    if (STOP_ALL) return;
    st->nodes++;
    int rem = G_S - tot;
    if (rem == 0) {
        for (int f = 0; f < G_NC; f++) if (acnt[f] < G_lb[f]) return;
        st->c1d2d++;
        int ev = G_RAW_ONLY ? 3 : eval_full_filter(mult);
        if (ev == 0) st->k_k3++;
        else if (ev == 1) st->k_exact++;
        else if (ev == 2) st->k_nash++;
        else {
            st->surv++;
            pthread_mutex_lock(&MTX);
            GLOBAL_SURV++;
            if (FOUT) {
                int first = 1;
                for (int u = 1; u <= 31; u++) {
                    int c = mult[G_pos_of_u[u]];
                    for (int k = 0; k < c; k++) { fprintf(FOUT, "%s%d", first ? "" : " ", u); first = 0; }
                }
                fprintf(FOUT, "\n");
            }
            if (G_LIMIT_SURV > 0 && GLOBAL_SURV >= G_LIMIT_SURV) STOP_ALL = 1;
            pthread_mutex_unlock(&MTX);
        }
        return;
    }
    if (idx == 31) return;
    int top = rem < G_maxm[idx] ? rem : G_maxm[idx];
    for (int i = 0; i < G_nv[idx]; i++) { int sl = G_cap[G_vlist[idx][i]] - vcnt[G_vlist[idx][i]]; if (sl < top) { top = sl; if (!top) break; } }
    int bot = 0;
    for (int i = 0; i < G_nl[idx]; i++) { int nd = G_lb[G_llist[idx][i]] - acnt[G_llist[idx][i]]; if (nd > bot) { bot = nd; if (bot > top) return; } }
    for (int c = top; c >= bot; c--) {
        mult[idx] = c;
        if (c) {
            for (int i = 0; i < G_nv[idx]; i++) vcnt[G_vlist[idx][i]] += c;
            for (int i = 0; i < G_na[idx]; i++) acnt[G_alist[idx][i]] += c;
        }
        dfs_worker(idx + 1, tot + c, mult, vcnt, acnt, st);
        if (c) {
            for (int i = 0; i < G_nv[idx]; i++) vcnt[G_vlist[idx][i]] -= c;
            for (int i = 0; i < G_na[idx]; i++) acnt[G_alist[idx][i]] -= c;
        }
        if (STOP_ALL) break;
    }
    mult[idx] = 0;
}

static void *thread_main(void *arg) {
    int tid = (int)(intptr_t)arg;
    TStat *st = &TSTATS[tid];
    memset(st, 0, sizeof(TStat));
    while (!STOP_ALL) {
        pthread_mutex_lock(&MTX);
        int t = NEXT_TASK++;
        pthread_mutex_unlock(&MTX);
        if (t >= NTASKS) break;
        int mult[32], vcnt[200], acnt[200];
        memcpy(mult, TASKS[t].mult, sizeof(mult));
        memcpy(vcnt, TASKS[t].vcnt, sizeof(int) * G_NC);
        memcpy(acnt, TASKS[t].acnt, sizeof(int) * G_NC);
        dfs_worker(TASKS[t].idx, TASKS[t].tot, mult, vcnt, acnt, st);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <S> <ir6_lb> [--raw-only] [--p47 0|1] [--threads 32] [--out F] [--limit-surv K]\n", argv[0]);
        return 2;
    }
    G_S = atoi(argv[1]); G_IR6 = atoi(argv[2]);
    const char *outp = NULL;
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "--raw-only")) G_RAW_ONLY = 1;
        else if (!strcmp(argv[i], "--p47") && i + 1 < argc) G_P47 = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--threads") && i + 1 < argc) G_THREADS = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--out") && i + 1 < argc) outp = argv[++i];
        else if (!strcmp(argv[i], "--limit-surv") && i + 1 < argc) G_LIMIT_SURV = atoll(argv[++i]);
    }
    setup_all();
    if (outp) {
        FOUT = fopen(outp, "w");
        if (!FOUT) { perror(outp); return 1; }
    }
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    int mult[32] = {0}, vcnt[200] = {0}, acnt[200] = {0};
    dfs_collect(0, 0, 5, mult, vcnt, acnt);
    pthread_t th[64];
    int nt = G_THREADS < NTASKS ? G_THREADS : NTASKS;
    if (nt > 64) nt = 64; if (nt < 1) nt = 1;
    for (int i = 0; i < nt; i++) pthread_create(&th[i], NULL, thread_main, (void *)(intptr_t)i);
    for (int i = 0; i < nt; i++) pthread_join(th[i], NULL);
    if (FOUT) fclose(FOUT);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    TStat tot = {0};
    for (int i = 0; i < nt; i++) {
        tot.nodes += TSTATS[i].nodes; tot.c1d2d += TSTATS[i].c1d2d;
        tot.k_k3 += TSTATS[i].k_k3; tot.k_exact += TSTATS[i].k_exact;
        tot.k_nash += TSTATS[i].k_nash; tot.surv += TSTATS[i].surv;
    }
    printf("{\"enum\":\"desc\",\"S\":%d,\"ir6\":%d,\"raw_only\":%d,\"p47\":%d,\"tasks\":%d,\"nodes\":%lld,\"c1d2d\":%lld,\"k_k3\":%lld,\"k_exact\":%lld,\"k_nash\":%lld,\"surv\":%lld,\"stopped\":%d,\"sec\":%.4f}\n",
           G_S, G_IR6, G_RAW_ONLY, G_P47, NTASKS, tot.nodes, tot.c1d2d, tot.k_k3, tot.k_exact, tot.k_nash, tot.surv, STOP_ALL, dt);
    free(TASKS);
    return 0;
}
