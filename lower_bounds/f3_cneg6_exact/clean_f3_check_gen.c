/* General-dimension textbook clean-room F_3 completion solver (D <= 5, NB <= 6, M <= 7, R <= 16).
 * ZERO bit-slicing, ZERO kernel masks, ZERO incremental undo stacks: recomputes exact F_3 Gaussian
 * elimination rank from scratch at every node on plain uint8_t matrices!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int D, NB, M, R;
static uint8_t T[5][6][7];
static uint8_t PU[121][5];
static int NPU = 0;
static uint8_t PV[364][6];
static int NPV = 0;
static uint8_t U[16][5];
static uint8_t V[16][6];
static int u_idx[16];
static long long nodes = 0, max_nodes = 5000000;
static int aborted = 0;

static void gen_pg(int d, int pos, int nz, uint8_t *cur, uint8_t out[][6], int *cnt) {
    if (pos == d) {
        if (nz) { for (int i = 0; i < d; i++) out[*cnt][i] = cur[i]; (*cnt)++; }
        return;
    }
    if (!nz) { cur[pos]=0; gen_pg(d,pos+1,0,cur,out,cnt); cur[pos]=1; gen_pg(d,pos+1,1,cur,out,cnt); }
    else { for (uint8_t v=0;v<3;v++) { cur[pos]=v; gen_pg(d,pos+1,1,cur,out,cnt); } }
}
static void gen_pu(int d, int pos, int nz, uint8_t *cur) {
    if (pos == d) {
        if (nz) { for (int i = 0; i < d; i++) PU[NPU][i] = cur[i]; NPU++; }
        return;
    }
    if (!nz) { cur[pos]=0; gen_pu(d,pos+1,0,cur); cur[pos]=1; gen_pu(d,pos+1,1,cur); }
    else { for (uint8_t v=0;v<3;v++) { cur[pos]=v; gen_pu(d,pos+1,1,cur); } }
}

static int rank_rows(uint8_t A[][6], int nr, int nc) {
    int rk = 0;
    for (int c = 0; c < nc && rk < nr; c++) {
        int p = -1;
        for (int r = rk; r < nr; r++) if (A[r][c]) { p = r; break; }
        if (p < 0) continue;
        if (p != rk) for (int k = c; k < nc; k++) { uint8_t t = A[rk][k]; A[rk][k] = A[p][k]; A[p][k] = t; }
        if (A[rk][c] == 2) for (int k = c; k < nc; k++) A[rk][k] = (2 * A[rk][k]) % 3;
        for (int r = rk + 1; r < nr; r++) {
            uint8_t f = A[r][c];
            if (f) {
                for (int k = c; k < nc; k++) A[r][k] = (A[r][k] + (3 - f) * A[rk][k]) % 3;
            }
        }
        rk++;
    }
    return rk;
}

static uint8_t SLICE_T[121][7][6]; /* SLICE_T[a][k][b] = sum_i PU[a][i] * T[i][b][k] */

static int check_partial(int depth) {
    uint8_t mat[24][6];
    for (int a = 0; a < NPU; a++) {
        int nv = 0, free = 0;
        for (int t = 0; t < depth; t++) {
            int d = 0; for (int i = 0; i < D; i++) d += PU[a][i] * U[t][i];
            if (d % 3) { memcpy(mat[nv++], V[t], NB); }
        }
        for (int t = depth; t < R; t++) {
            int d = 0; for (int i = 0; i < D; i++) d += PU[a][i] * U[t][i];
            if (d % 3) free++;
        }
        int rk_v = rank_rows(mat, nv, NB);
        int nr = 0;
        for (int t = 0; t < depth; t++) {
            int d = 0; for (int i = 0; i < D; i++) d += PU[a][i] * U[t][i];
            if (d % 3) memcpy(mat[nr++], V[t], NB);
        }
        for (int k = 0; k < M; k++) memcpy(mat[nr++], SLICE_T[a][k], NB);
        int rk_all = rank_rows(mat, nr, NB);
        if (rk_all - rk_v > free) return 0;
    }
    return 1;
}

static int check_full_solve(void) {
    int nr = D * NB, nc = R + M;
    uint8_t A[30][24];
    memset(A, 0, sizeof(A));
    for (int i = 0; i < D; i++) {
        for (int b = 0; b < NB; b++) {
            int row = i * NB + b;
            for (int t = 0; t < R; t++) A[row][t] = (U[t][i] * V[t][b]) % 3;
            for (int k = 0; k < M; k++) A[row][R + k] = T[i][b][k];
        }
    }
    int rk = 0;
    for (int c = 0; c < R && rk < nr; c++) {
        int p = -1;
        for (int r = rk; r < nr; r++) if (A[r][c]) { p = r; break; }
        if (p < 0) continue;
        if (p != rk) for (int k = c; k < nc; k++) { uint8_t tmp = A[rk][k]; A[rk][k] = A[p][k]; A[p][k] = tmp; }
        if (A[rk][c] == 2) for (int k = c; k < nc; k++) A[rk][k] = (2 * A[rk][k]) % 3;
        for (int r = rk + 1; r < nr; r++) {
            uint8_t f = A[r][c];
            if (f) for (int k = c; k < nc; k++) A[r][k] = (A[r][k] + (3 - f) * A[rk][k]) % 3;
        }
        rk++;
    }
    for (int r = rk; r < nr; r++)
        for (int k = 0; k < M; k++)
            if (A[r][R + k]) return 0;
    return 1;
}

static int dfs(int depth) {
    nodes++;
    if (nodes > max_nodes) { aborted = 1; return 0; }
    if (depth == R) return check_full_solve();
    int start_v = 0;
    if (depth > 0 && u_idx[depth] == u_idx[depth - 1]) {
        for (int iv = 0; iv < NPV; iv++) {
            if (memcmp(PV[iv], V[depth - 1], NB) == 0) { start_v = iv; break; }
        }
    }
    int tight_a[16], ntight = 0;
    uint8_t tight_span[16][24][6]; int tight_rk[16];
    for (int a = 0; a < NPU; a++) {
        int du = 0; for (int i = 0; i < D; i++) du += PU[a][i] * U[depth][i];
        if (du % 3 == 0) continue;
        uint8_t mat[24][6]; int nv = 0, free = 0;
        for (int t = 0; t < depth; t++) {
            int d = 0; for (int i = 0; i < D; i++) d += PU[a][i] * U[t][i];
            if (d % 3) memcpy(mat[nv++], V[t], NB);
        }
        for (int t = depth; t < R; t++) {
            int d = 0; for (int i = 0; i < D; i++) d += PU[a][i] * U[t][i];
            if (d % 3) free++;
        }
        int rk_v = rank_rows(mat, nv, NB);
        int nr = 0;
        for (int t = 0; t < depth; t++) {
            int d = 0; for (int i = 0; i < D; i++) d += PU[a][i] * U[t][i];
            if (d % 3) memcpy(mat[nr++], V[t], NB);
        }
        for (int k = 0; k < M; k++) memcpy(mat[nr++], SLICE_T[a][k], NB);
        int rk_all = rank_rows(mat, nr, NB);
        if (rk_all - rk_v > free) return 0;
        if (rk_all - rk_v == free && rk_all < NB && ntight < 16) {
            tight_a[ntight] = a;
            tight_rk[ntight] = rk_all;
            memcpy(tight_span[ntight], mat, (size_t)rk_all * 6);
            ntight++;
        }
    }
    for (int iv = start_v; iv < NPV; iv++) {
        int ok = 1;
        for (int ti = 0; ti < ntight; ti++) {
            uint8_t m2[8][6];
            memcpy(m2, tight_span[ti], (size_t)tight_rk[ti] * 6);
            memcpy(m2[tight_rk[ti]], PV[iv], NB);
            if (rank_rows(m2, tight_rk[ti] + 1, NB) > tight_rk[ti]) { ok = 0; break; }
        }
        if (!ok) continue;
        memcpy(V[depth], PV[iv], NB);
        if (check_partial(depth + 1)) {
            if (dfs(depth + 1)) return 1;
            if (aborted) return 0;
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    FILE *ft = fopen(argv[1], "r"); if (!ft) return 2;
    if (fscanf(ft, "%d %d %d", &D, &NB, &M) != 3) return 2;
    if (D < 2 || D > 5 || NB > 6 || M > 7) return 2;
    for (int i = 0; i < D; i++)
        for (int b = 0; b < NB; b++)
            for (int k = 0; k < M; k++) { int x; if (fscanf(ft, "%d", &x) != 1) return 2; T[i][b][k] = (uint8_t)(x % 3); }
    fclose(ft);
    R = atoi(argv[3]);
    if (argc >= 5) max_nodes = atoll(argv[4]);
    uint8_t cur[6] = {0};
    gen_pu(D, 0, 0, cur);
    memset(cur, 0, sizeof(cur));
    gen_pg(NB, 0, 0, cur, PV, &NPV);
    for (int a = 0; a < NPU; a++) {
        for (int k = 0; k < M; k++) {
            for (int b = 0; b < NB; b++) {
                int s = 0;
                for (int i = 0; i < D; i++) s += PU[a][i] * T[i][b][k];
                SLICE_T[a][k][b] = (uint8_t)(s % 3);
            }
        }
    }
    FILE *fc = fopen(argv[2], "r"); if (!fc) return 2;
    char line[1024]; int idx = 0;
    while (fgets(line, sizeof(line), fc)) {
        char *p = line; int cnt = 0;
        while (*p && cnt < R) {
            while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
            if (!*p) break;
            u_idx[cnt++] = (int)strtol(p, &p, 10);
        }
        if (cnt != R) continue;
        for (int t = 0; t < R; t++) memcpy(U[t], PU[u_idx[t]], D);
        nodes = 0; aborted = 0;
        int sat = check_partial(0) ? dfs(0) : 0;
        const char *ans = sat ? "SAT" : (aborted ? "UNKNOWN" : "UNSAT");
        printf("{\"i\":%d,\"a\":\"%s\",\"n\":%lld}\n", idx++, ans, nodes);
        fflush(stdout);
    }
    fclose(fc);
    return 0;
}
