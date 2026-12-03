
/* Textbook clean-room F_3 completion solver for D x NB x M tensor with fixed u-code of length R.
 * ZERO bit-slicing, ZERO kernel masks, ZERO incremental undo stacks: recomputes exact F_3 Gaussian
 * elimination rank from scratch at every node on plain uint8_t matrices!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int D, NB, M, R;
static uint8_t T[4][6][7];
static uint8_t P2[13][3];
static int NP2 = 0;
static uint8_t PV[364][6];
static int NPV = 0;
static uint8_t U[16][4];
static uint8_t V[16][6];
static int u_idx[16];
static long long nodes = 0, max_nodes = 2000000;
static int aborted = 0;

static void gen_pg(int d, int pos, int nz, uint8_t *cur, uint8_t out[][6], int *cnt) {
    if (pos == d) {
        if (nz) { for (int i = 0; i < d; i++) out[*cnt][i] = cur[i]; (*cnt)++; }
        return;
    }
    if (!nz) { cur[pos] = 0; gen_pg(d, pos+1, 0, cur, out, cnt); cur[pos] = 1; gen_pg(d, pos+1, 1, cur, out, cnt); }
    else { for (uint8_t v = 0; v < 3; v++) { cur[pos] = v; gen_pg(d, pos+1, 1, cur, out, cnt); } }
}

static void gen_p2(int pos, int nz, uint8_t cur[3]) {
    if (pos == 3) {
        if (nz) { for (int i = 0; i < 3; i++) P2[NP2][i] = cur[i]; NP2++; }
        return;
    }
    if (!nz) { cur[pos] = 0; gen_p2(pos+1, 0, cur); cur[pos] = 1; gen_p2(pos+1, 1, cur); }
    else { for (uint8_t v = 0; v < 3; v++) { cur[pos] = v; gen_p2(pos+1, 1, cur); } }
}

/* Exact F_3 matrix rank on rows[0..nr-1][0..nc-1] (modifies copy). */
static int rank_f3(uint8_t A[][24], int nr, int nc) {
    int rk = 0;
    for (int c = 0; c < nc && rk < nr; c++) {
        int p = -1;
        for (int r = rk; r < nr; r++) if (A[r][c]) { p = r; break; }
        if (p < 0) continue;
        if (p != rk) for (int k = c; k < nc; k++) { uint8_t t = A[rk][k]; A[rk][k] = A[p][k]; A[p][k] = t; }
        if (A[rk][c] == 2) for (int k = c; k < nc; k++) A[rk][k] = (A[rk][k] * 2) % 3;
        for (int r = rk + 1; r < nr; r++) {
            uint8_t f = A[r][c];
            if (f) for (int k = c; k < nc; k++) A[r][k] = (A[r][k] + (3 - f) * A[rk][k]) % 3;
        }
        rk++;
    }
    return rk;
}

/* Check subspace E of mode A: basis a_bas[0..dimE-1][0..D-1], and remaining unplaced terms t >= depth.
 * Exact necessary condition (and exact sufficient condition when dimE == D and depth == R!):
 *   Let Span_chosen = span_{t < depth} { (u_t|_E) \otimes v_t }  (in F_3^{dimE * NB}).
 *   Every output slice k=0..M-1 gives a vector T_E(k) in F_3^{dimE * NB}.
 *   The dimension of (Span_chosen + span_k { T_E(k) }) / Span_chosen MUST be <= #{t >= depth : u_t|_E != 0}!
 */
typedef struct {
    int dimE;
    uint8_t bas[3][3];
    int active_after[17]; /* #{t >= d : u_t|_E != 0} */
    uint8_t Tvecs[7][18];
    uint8_t u_proj[16][3];
    uint8_t u_nz[16];
} SubE;

static SubE SUBS[32];
static int NSUBS = 0;

static int check_all_subs(int depth) {
    uint8_t mat[32][24];
    for (int s = 0; s < NSUBS; s++) {
        const SubE *E = &SUBS[s];
        int nc = E->dimE * NB;
        int nr = 0;
        for (int t = 0; t < depth; t++) {
            if (!E->u_nz[t]) continue;
            for (int e = 0; e < E->dimE; e++)
                for (int b = 0; b < NB; b++)
                    mat[nr][e * NB + b] = (E->u_proj[t][e] * V[t][b]) % 3;
            nr++;
        }
        int rk_before = rank_f3(mat, nr, nc);
        /* Copy back reduced basis rows? Even simpler: re-fill chosen + Tvecs! */
        nr = 0;
        for (int t = 0; t < depth; t++) {
            if (!E->u_nz[t]) continue;
            for (int e = 0; e < E->dimE; e++)
                for (int b = 0; b < NB; b++)
                    mat[nr][e * NB + b] = (E->u_proj[t][e] * V[t][b]) % 3;
            nr++;
        }
        for (int k = 0; k < M; k++) {
            memcpy(mat[nr], E->Tvecs[k], (size_t)nc);
            nr++;
        }
        int rk_after = rank_f3(mat, nr, nc);
        int deficit = rk_after - rk_before;
        if (deficit > E->active_after[depth]) return 0;
    }
    return 1;
}

static int dfs(int depth) {
    nodes++;
    if (nodes > max_nodes) { aborted = 1; return 0; }
    if (depth == R) return check_all_subs(R);
    int start_v = (depth > 0 && u_idx[depth] == u_idx[depth - 1]) ? 0 : 0;
    (void)start_v;
    /* Symmetry breaking for equal u: enforce v_idx nondecreasing */
    static int chosen_vi[16];
    int v0 = (depth > 0 && u_idx[depth] == u_idx[depth - 1]) ? chosen_vi[depth - 1] : 0;
    for (int vi = v0; vi < NPV; vi++) {
        memcpy(V[depth], PV[vi], (size_t)NB);
        chosen_vi[depth] = vi;
        if (!check_all_subs(depth + 1)) continue;
        if (dfs(depth + 1)) return 1;
        if (aborted) return 0;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    FILE *ft = fopen(argv[1], "r"); if (!ft) return 2;
    if (fscanf(ft, "%d %d %d", &D, &NB, &M) != 3) return 2;
    for (int a = 0; a < D; a++)
        for (int b = 0; b < NB; b++)
            for (int c = 0; c < M; c++) { int x; if (fscanf(ft, "%d", &x) != 1) return 2; T[a][b][c] = (uint8_t)(x % 3); }
    fclose(ft);
    R = atoi(argv[2]);
    if (argc >= 5) max_nodes = atoll(argv[4]);
    uint8_t cur2[3] = {0}; gen_p2(0, 0, cur2);
    uint8_t curV[6] = {0}; gen_pg(NB, 0, 0, curV, PV, &NPV);

    /* Build all 1D (13), 2D (13), and 3D (1) subspaces of F_3^3 */
    NSUBS = 0;
    /* Full 3D space FIRST (gives exact sufficiency check at leaf and strong pruning!) */
    {
        SubE *E = &SUBS[NSUBS++]; memset(E, 0, sizeof(*E));
        E->dimE = 3; E->bas[0][0] = 1; E->bas[1][1] = 1; E->bas[2][2] = 1;
    }
    /* All 13 1D subspaces */
    for (int i = 0; i < 13; i++) {
        SubE *E = &SUBS[NSUBS++]; memset(E, 0, sizeof(*E));
        E->dimE = 1; for (int k = 0; k < 3; k++) E->bas[0][k] = P2[i][k];
    }
    /* All 13 2D subspaces = ker(P2[u]) */
    for (int u = 0; u < 13; u++) {
        SubE *E = &SUBS[NSUBS++]; memset(E, 0, sizeof(*E));
        E->dimE = 2;
        int piv = 0; while (P2[u][piv] == 0) piv++;
        int inv = (P2[u][piv] == 1) ? 1 : 2;
        int bi = 0;
        for (int c = 0; c < 3; c++) if (c != piv) {
            E->bas[bi][c] = 1;
            E->bas[bi][piv] = (uint8_t)((3 - (P2[u][c] * inv) % 3) % 3);
            bi++;
        }
    }
    for (int s = 0; s < NSUBS; s++) {
        SubE *E = &SUBS[s];
        for (int k = 0; k < M; k++)
            for (int e = 0; e < E->dimE; e++)
                for (int b = 0; b < NB; b++) {
                    int val = 0;
                    for (int a = 0; a < D; a++) val += E->bas[e][a] * T[a][b][k];
                    E->Tvecs[k][e * NB + b] = (uint8_t)(val % 3);
                }
    }

    FILE *fc = fopen(argv[3], "r"); if (!fc) return 2;
    int ci = 0;
    while (1) {
        int ok = 1;
        for (int t = 0; t < R; t++) if (fscanf(fc, "%d", &u_idx[t]) != 1) { ok = 0; break; }
        if (!ok) break;
        for (int t = 0; t < R; t++) for (int a = 0; a < D; a++) U[t][a] = P2[u_idx[t]][a];
        for (int s = 0; s < NSUBS; s++) {
            SubE *E = &SUBS[s];
            for (int t = 0; t < R; t++) {
                int nz = 0;
                for (int e = 0; e < E->dimE; e++) {
                    int d = 0; for (int a = 0; a < D; a++) d += U[t][a] * E->bas[e][a];
                    E->u_proj[t][e] = (uint8_t)(d % 3);
                    if (E->u_proj[t][e]) nz = 1;
                }
                E->u_nz[t] = (uint8_t)nz;
            }
            E->active_after[R] = 0;
            for (int t = R - 1; t >= 0; t--) E->active_after[t] = E->active_after[t + 1] + E->u_nz[t];
        }
        nodes = 0; aborted = 0;
        int sat = check_all_subs(0) ? dfs(0) : 0;
        printf("%d %s %lld\n", ci, sat ? "SAT" : (aborted ? "ABORT" : "UNSAT"), nodes);
        fflush(stdout);
        ci++;
    }
    fclose(fc);
    return 0;
}
