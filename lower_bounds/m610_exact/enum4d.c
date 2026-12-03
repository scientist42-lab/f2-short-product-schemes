// Blazing-fast exact 15-variable u-multiset enumerator for a 4D subspace (4 x 6 x L) at rank R,
// filtering by 1D + exact 2D + exact 3D + ALL k=3 dim-0 cuts!
// Usage: enum4d L R b0 b1 b2 b3 exact_2d_L.txt exact_3d_L.txt OUT_CODES
// Prints count of surviving u-multisets to stdout.
// Compile: gcc -O3 -march=native -o enum4d enum4d.c

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static inline int parity32(uint32_t x) { return __builtin_parity(x); }

static int rank_f2_masks(const uint32_t *masks, int n) {
    uint32_t basis[16]; int rk = 0;
    for (int i = 0; i < n; i++) {
        uint32_t x = masks[i];
        for (int b = 0; b < rk; b++) if ((x ^ basis[b]) < x) x ^= basis[b];
        if (x) {
            basis[rk++] = x;
            for (int k = rk - 1; k > 0 && basis[k] > basis[k - 1]; k--) {
                uint32_t t = basis[k]; basis[k] = basis[k - 1]; basis[k - 1] = t;
            }
        }
    }
    return rk;
}

static int nullspace_f2_masks(const uint32_t *row_masks, int n_rows, int ncols, uint32_t *out_basis) {
    uint32_t piv[16] = {0}; int has_piv[16] = {0};
    for (int i = 0; i < n_rows; i++) {
        uint32_t x = row_masks[i];
        while (x) {
            int col = __builtin_ctz(x);
            if (has_piv[col]) x ^= piv[col];
            else { piv[col] = x; has_piv[col] = 1; break; }
        }
    }
    for (int c = ncols - 1; c >= 0; c--) if (has_piv[c])
        for (int c2 = 0; c2 < c; c2++) if (has_piv[c2] && ((piv[c2] >> c) & 1u)) piv[c2] ^= piv[c];
    int nn = 0;
    for (int fc = 0; fc < ncols; fc++) if (!has_piv[fc]) {
        uint32_t q = 1u << fc;
        for (int pc = 0; pc < ncols; pc++) if (has_piv[pc] && ((piv[pc] >> fc) & 1u)) q |= 1u << pc;
        out_basis[nn++] = q;
    }
    return nn;
}

static int L_OUT, R_TARGET;
static int EXACT_2D[64][64];
typedef struct { uint64_t mask; int uo, ex; } S3;
static S3 SUB3[1400]; static int N_SUB3 = 0;

static int FL_MASK[64], FL_CAP[64], N_FL = 0;
static int CAPU[16], OF_IDX[16][64], OF_LEN[16], ORD[16], SUF[17];
static int K3_C[420][3], K3_RHS[420], N_K3 = 0;
static int RK1_4[16];
static int MULT[16], FCNT[64];
static long long SOLS = 0;
static FILE *FOUT = NULL;

static void dfs(int pos, int tot) {
    if (tot == R_TARGET) {
        int S1[16];
        for (int c = 1; c < 16; c++) {
            int s = 0;
            for (int w = 1; w < 16; w++) if (MULT[w] && parity32((uint32_t)(w & c))) s += MULT[w];
            if (s < RK1_4[c]) return;
            S1[c] = s;
        }
        for (int k = 0; k < N_K3; k++) {
            int c1 = K3_C[k][0], c2 = K3_C[k][1], c3 = K3_C[k][2];
            int inter = 0;
            for (int w = 1; w < 16; w++)
                if (MULT[w] && parity32((uint32_t)(w & c1)) && parity32((uint32_t)(w & c2)) && parity32((uint32_t)(w & c3)))
                    inter += MULT[w];
            if (S1[c1] + S1[c2] + S1[c3] - inter < K3_RHS[k]) return;
        }
        SOLS++;
        if (FOUT) {
            int first = 1;
            for (int w = 1; w < 16; w++) for (int m = 0; m < MULT[w]; m++) {
                if (!first) fputc(' ', FOUT);
                fprintf(FOUT, "%d", w);
                first = 0;
            }
            fputc('\n', FOUT);
        }
        return;
    }
    if (pos == 15 || tot + SUF[pos] < R_TARGET) return;
    int w = ORD[pos];
    int top = CAPU[w];
    int rem = R_TARGET - tot;
    if (rem < top) top = rem;
    for (int i = 0; i < OF_LEN[w]; i++) {
        int f = OF_IDX[w][i];
        int av = FL_CAP[f] - FCNT[f];
        if (av < top) { top = av; if (top <= 0) break; }
    }
    if (top < 0) return;
    for (int c = top; c >= 0; c--) {
        MULT[w] = c;
        if (c) for (int i = 0; i < OF_LEN[w]; i++) FCNT[OF_IDX[w][i]] += c;
        dfs(pos + 1, tot + c);
        if (c) for (int i = 0; i < OF_LEN[w]; i++) FCNT[OF_IDX[w][i]] -= c;
    }
    MULT[w] = 0;
}

int main(int argc, char **argv) {
    if (argc < 10) return 2;
    L_OUT = atoi(argv[1]);
    R_TARGET = atoi(argv[2]);
    int B4[4] = { atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), atoi(argv[6]) };
    const char *f2 = argv[7], *f3 = argv[8], *outp = argv[9];

    uint32_t full_mask = (1u << L_OUT) - 1u;
    uint32_t IM[64][6], ANN[64][12]; int RK1[64], N_ANN[64];
    for (int a = 1; a < 64; a++) {
        for (int j = 0; j < 6; j++) IM[a][j] = ((uint32_t)a << j) & full_mask;
        RK1[a] = rank_f2_masks(IM[a], 6);
        N_ANN[a] = nullspace_f2_masks(IM[a], 6, L_OUT, ANN[a]);
    }
    FILE *fp = fopen(f2, "r"); if (!fp) return 2;
    int a, b, c, v;
    while (fscanf(fp, "%d %d %d %d", &a, &b, &c, &v) == 4) {
        EXACT_2D[a][b] = EXACT_2D[b][a] = v;
        EXACT_2D[a][c] = EXACT_2D[c][a] = v;
        EXACT_2D[b][c] = EXACT_2D[c][b] = v;
    }
    fclose(fp);
    fp = fopen(f3, "r"); if (!fp) return 2;
    int p[7], uo, ex;
    while (fscanf(fp, "%d %d %d %d %d %d %d %d %d", &p[0],&p[1],&p[2],&p[3],&p[4],&p[5],&p[6],&uo,&ex) == 9) {
        uint64_t m = 0; for (int k = 0; k < 7; k++) m |= 1ULL << p[k];
        SUB3[N_SUB3].mask = m; SUB3[N_SUB3].uo = uo; SUB3[N_SUB3].ex = ex; N_SUB3++;
    }
    fclose(fp);

    int A4[16] = {0};
    for (int x = 1; x < 16; x++) {
        int val = 0; for (int k = 0; k < 4; k++) if ((x >> k) & 1) val ^= B4[k];
        A4[x] = val;
        RK1_4[x] = RK1[val];
    }

    for (int w = 1; w < 16; w++) CAPU[w] = R_TARGET;
    int infeasible = 0;
    // 15 3D subspaces (perps of w0 in 1..15)
    for (int w0 = 1; w0 < 16; w0++) {
        uint64_t m6 = 0;
        for (int x = 1; x < 16; x++) if (!parity32((uint32_t)(x & w0))) m6 |= 1ULL << A4[x];
        int lb3 = 0;
        for (int i = 0; i < N_SUB3; i++) if (SUB3[i].mask == m6) { lb3 = SUB3[i].ex; break; }
        int cap = R_TARGET - lb3;
        if (cap < 0) infeasible = 1;
        if (cap < CAPU[w0]) CAPU[w0] = cap;
    }
    // 15 1D flats + 35 2D flats
    N_FL = 0;
    for (int x = 1; x < 16; x++) {
        int m = 0; for (int w = 1; w < 16; w++) if (!parity32((uint32_t)(w & x))) m |= 1 << w;
        FL_MASK[N_FL] = m; FL_CAP[N_FL] = R_TARGET - RK1_4[x];
        if (FL_CAP[N_FL] < 0) infeasible = 1;
        N_FL++;
    }
    uint8_t seen2[16][16] = {{0}};
    for (int c1 = 1; c1 < 16; c1++) for (int c2 = c1 + 1; c2 < 16; c2++) {
        if (seen2[c1][c2]) continue;
        int c3 = c1 ^ c2;
        seen2[c1][c2] = seen2[c1][c3] = seen2[c2][c3] = seen2[c2][c1] = seen2[c3][c1] = seen2[c3][c2] = 1;
        int lb2 = EXACT_2D[A4[c1]][A4[c2]];
        int m = 0; for (int w = 1; w < 16; w++) if (!parity32((uint32_t)(w & c1)) && !parity32((uint32_t)(w & c2))) m |= 1 << w;
        FL_MASK[N_FL] = m; FL_CAP[N_FL] = R_TARGET - lb2;
        if (FL_CAP[N_FL] < 0) infeasible = 1;
        N_FL++;
    }
    // k=3 dim-0 cuts
    N_K3 = 0;
    for (int c1 = 1; c1 < 16; c1++) for (int c2 = c1 + 1; c2 < 16; c2++) {
        int c12 = c1 ^ c2;
        for (int c3 = c2 + 1; c3 < 16; c3++) if (c3 != c12) {
            int a1 = A4[c1], a2 = A4[c2], a3 = A4[c3];
            uint32_t comb[36]; int nc = 0;
            for (int k = 0; k < N_ANN[a1]; k++) comb[nc++] = ANN[a1][k];
            for (int k = 0; k < N_ANN[a2]; k++) comb[nc++] = ANN[a2][k];
            for (int k = 0; k < N_ANN[a3]; k++) comb[nc++] = ANN[a3][k];
            if (rank_f2_masks(comb, nc) == L_OUT) {
                K3_C[N_K3][0] = c1; K3_C[N_K3][1] = c2; K3_C[N_K3][2] = c3;
                K3_RHS[N_K3] = RK1_4[c1] + RK1_4[c2] + RK1_4[c3];
                N_K3++;
            }
        }
    }

    for (int w = 1; w < 16; w++) if (CAPU[w] < 0) CAPU[w] = 0;
    for (int f = 0; f < N_FL; f++) for (int w = 1; w < 16; w++) if ((FL_MASK[f] >> w) & 1) OF_IDX[w][OF_LEN[w]++] = f;
    for (int i = 0; i < 15; i++) ORD[i] = i + 1;
    for (int i = 0; i < 15; i++) for (int j = i + 1; j < 15; j++) {
        int x = ORD[i], y = ORD[j];
        if (CAPU[x] > CAPU[y] || (CAPU[x] == CAPU[y] && OF_LEN[x] < OF_LEN[y])) { ORD[i] = y; ORD[j] = x; }
    }
    SUF[15] = 0; for (int i = 14; i >= 0; i--) SUF[i] = SUF[i + 1] + CAPU[ORD[i]];

    if (strcmp(outp, "-") != 0) FOUT = fopen(outp, "w");
    if (!infeasible && SUF[0] >= R_TARGET) dfs(0, 0);
    if (FOUT) fclose(FOUT);
    printf("%lld\n", SOLS);
    return 0;
}
