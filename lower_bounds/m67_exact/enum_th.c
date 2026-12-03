// Independent C enumerator of u-multisets of size R on TH = M(6,7)|_{a_5=0} (d=5, nb=6, m=7).
// Supports two bound modes:
//   elem   : 100% self-contained elementary bounds computed directly from TH.tens:
//            exact dim-1 slice ranks + exact dim-2..4 flattening & Plotkin-ceiling bounds.
//   file   : subspace lower bounds loaded from a text file (lines: "dim k b0 ... b_{k-1} lb").
// Outputs all surviving u-multisets (sorted non-decreasing, 1..31) to OUTFILE (or "-" for count only).
// Usage: enum_th TH.tens R elem|file [BOUNDS_FILE] [OUTFILE]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static int D, NB, M;
static int T[8][8];

static int gf2_rank_u64(uint64_t *rows, int n) {
    int r = 0;
    for (int b = 63; b >= 0 && r < n; b--) {
        int p = -1;
        for (int i = r; i < n; i++) if ((rows[i] >> b) & 1ULL) { p = i; break; }
        if (p < 0) continue;
        uint64_t tmp = rows[r]; rows[r] = rows[p]; rows[p] = tmp;
        for (int i = 0; i < n; i++) if (i != r && ((rows[i] >> b) & 1ULL)) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

static int slice_rank(int a) {
    uint64_t rows[8];
    for (int j = 0; j < NB; j++) {
        int val = 0;
        for (int i = 0; i < D; i++) if ((a >> i) & 1) val ^= T[i][j];
        rows[j] = (uint64_t)val;
    }
    return gf2_rank_u64(rows, NB);
}

static int flat_lb_sub(const int *basis, int k) {
    // Restricted tensor RT[p][j] for p=0..k-1, j=0..NB-1
    int RT[5][8];
    for (int p = 0; p < k; p++) {
        for (int j = 0; j < NB; j++) {
            int val = 0;
            for (int i = 0; i < D; i++) if ((basis[p] >> i) & 1) val ^= T[i][j];
            RT[p][j] = val;
        }
    }
    // A-flattening (k rows, each NB*M <= 42 bits)
    uint64_t ra[8];
    for (int p = 0; p < k; p++) {
        uint64_t v = 0;
        for (int j = 0; j < NB; j++) v |= ((uint64_t)RT[p][j]) << (j * M);
        ra[p] = v;
    }
    int rA = gf2_rank_u64(ra, k);

    // B-flattening (NB rows, each k*M <= 35 bits)
    uint64_t rb[8];
    for (int j = 0; j < NB; j++) {
        uint64_t v = 0;
        for (int p = 0; p < k; p++) v |= ((uint64_t)RT[p][j]) << (p * M);
        rb[j] = v;
    }
    int rB = gf2_rank_u64(rb, NB);

    // C-flattening (M rows, each k*NB <= 30 bits)
    uint64_t rc[8];
    for (int c = 0; c < M; c++) {
        uint64_t v = 0;
        for (int p = 0; p < k; p++)
            for (int j = 0; j < NB; j++)
                if ((RT[p][j] >> c) & 1) v |= 1ULL << (p * NB + j);
        rc[c] = v;
    }
    int rC = gf2_rank_u64(rc, M);

    int mx = rA;
    if (rB > mx) mx = rB;
    if (rC > mx) mx = rC;
    return mx;
}

typedef struct {
    uint32_t mask;   // bitmask of u in 1..31 orthogonal to subspace E
    int cap;         // max total multiplicity of u in mask (= R - lb(E))
    int lb;
    int dim;
} Flat;

static Flat flats[512];
static int nflats = 0;
static int capu[32];
static int of_idx[32][512];
static int of_len[32];
static int order[32];
static int suffix[33];
static int mult[32];
static int fcnt[512];
static int R_target;
static long long found = 0;
static long long nodes = 0;
static FILE *fout = NULL;

static void dfs(int pos, int total) {
    nodes++;
    if (total == R_target) {
        found++;
        if (fout) {
            int first = 1;
            for (int u = 1; u < 32; u++) {
                for (int c = 0; c < mult[u]; c++) {
                    if (!first) fputc(' ', fout);
                    fprintf(fout, "%d", u);
                    first = 0;
                }
            }
            fputc('\n', fout);
        }
        return;
    }
    if (pos == 31 || total + suffix[pos] < R_target) return;
    int u = order[pos];
    int top = capu[u];
    int rem = R_target - total;
    if (rem < top) top = rem;
    int flen = of_len[u];
    const int *fl = of_idx[u];
    for (int k = 0; k < flen; k++) {
        int f = fl[k];
        int avail = flats[f].cap - fcnt[f];
        if (avail < top) top = avail;
    }
    if (top < 0) return;
    for (int c = top; c >= 0; c--) {
        mult[u] = c;
        if (c > 0) for (int k = 0; k < flen; k++) fcnt[fl[k]] += c;
        dfs(pos + 1, total + c);
        if (c > 0) for (int k = 0; k < flen; k++) fcnt[fl[k]] -= c;
    }
    mult[u] = 0;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s TH.tens R elem|file [BOUNDS_FILE] [OUTFILE]\n", argv[0]);
        return 2;
    }
    FILE *ft = fopen(argv[1], "r");
    if (!ft || fscanf(ft, "%d %d %d", &D, &NB, &M) != 3) return 2;
    for (int i = 0; i < D; i++)
        for (int j = 0; j < NB; j++)
            if (fscanf(ft, "%d", &T[i][j]) != 1) return 2;
    fclose(ft);
    if (D != 5) { fprintf(stderr, "Expected D=5\n"); return 2; }

    R_target = atoi(argv[2]);
    const char *mode = argv[3];
    const char *bfile = (argc >= 5 && strcmp(mode, "file") == 0) ? argv[4] : NULL;
    const char *outpath = (strcmp(mode, "file") == 0) ? (argc >= 6 ? argv[5] : "-") : (argc >= 5 ? argv[4] : "-");

    int srk[32];
    for (int a = 1; a < 32; a++) srk[a] = slice_rank(a);

    // Enumerate all proper subspaces of F_2^5 via BFS
    uint32_t keys[512];
    int basis[512][5];
    int dim[512];
    int nk = 0;
    keys[nk] = 1u; dim[nk] = 0; nk++;
    for (int q = 0; q < nk; q++) {
        if (dim[q] >= D) continue;
        for (int x = 1; x < 32; x++) {
            if ((keys[q] >> x) & 1u) continue;
            uint32_t nk2 = keys[q];
            for (int y = 0; y < 32; y++) if ((keys[q] >> y) & 1u) nk2 |= 1u << (x ^ y);
            int dup = 0;
            for (int z = 0; z < nk; z++) if (keys[z] == nk2) { dup = 1; break; }
            if (dup) continue;
            keys[nk] = nk2;
            memcpy(basis[nk], basis[q], sizeof(int) * 5);
            basis[nk][dim[q]] = x;
            dim[nk] = dim[q] + 1;
            nk++;
        }
    }

    // Map subspace key -> lb
    int lb_of[512];
    for (int q = 1; q < nk; q++) {
        if (dim[q] == D) { lb_of[q] = 0; continue; }
        // Elementary bound: max(flattening, Plotkin ceiling from dim-1 slice ranks)
        int flb = flat_lb_sub(basis[q], dim[q]);
        int sum_rk = 0;
        for (int a = 1; a < 32; a++) if ((keys[q] >> a) & 1u) sum_rk += srk[a];
        int denom = 1 << (dim[q] - 1);
        int plotkin = (sum_rk + denom - 1) / denom;
        lb_of[q] = (plotkin > flb) ? plotkin : flb;
    }

    // Also check global Plotkin bound on full space dim=5:
    int sum_all_rk = 0;
    for (int a = 1; a < 32; a++) sum_all_rk += srk[a];
    int global_plotkin = (sum_all_rk + 15) / 16;

    if (strcmp(mode, "file") == 0) {
        if (!bfile) { fprintf(stderr, "Missing bounds file\n"); return 2; }
        FILE *fb = fopen(bfile, "r");
        if (!fb) { perror("fopen bounds"); return 2; }
        int k;
        while (fscanf(fb, "%d", &k) == 1) {
            int bv[5];
            for (int i = 0; i < k; i++) if (fscanf(fb, "%d", &bv[i]) != 1) return 2;
            int lbv;
            if (fscanf(fb, "%d", &lbv) != 1) return 2;
            uint32_t key = 1u;
            for (int i = 0; i < k; i++) {
                uint32_t nk2 = key;
                for (int y = 0; y < 32; y++) if ((key >> y) & 1u) nk2 |= 1u << (bv[i] ^ y);
                key = nk2;
            }
            int idx = -1;
            for (int q = 1; q < nk; q++) if (keys[q] == key) { idx = q; break; }
            if (idx < 0) { fprintf(stderr, "Subspace not found!\n"); return 2; }
            if (lbv > lb_of[idx]) lb_of[idx] = lbv;
        }
        fclose(fb);
    }

    // Build capu (from dim=4 subspaces) and flats (from dim=1,2,3 subspaces)
    for (int u = 1; u < 32; u++) capu[u] = R_target;
    nflats = 0;
    int infeasible = (R_target < global_plotkin);
    for (int q = 1; q < nk; q++) {
        if (dim[q] >= D) continue;
        int cap = R_target - lb_of[q];
        if (cap < 0) { infeasible = 1; }
        uint32_t orth = 0;
        for (int u = 1; u < 32; u++) {
            int ok = 1;
            for (int s = 0; s < dim[q]; s++) {
                if (__builtin_parity(u & basis[q][s])) { ok = 0; break; }
            }
            if (ok) orth |= 1u << u;
        }
        if (dim[q] == D - 1) {
            int u0 = __builtin_ctz(orth);
            if (cap < capu[u0]) capu[u0] = cap;
        } else {
            flats[nflats].mask = orth;
            flats[nflats].cap = cap;
            flats[nflats].lb = lb_of[q];
            flats[nflats].dim = dim[q];
            nflats++;
        }
    }
    for (int u = 1; u < 32; u++) if (capu[u] < 0) capu[u] = 0;

    // Build incidence lists and variable ordering (most constrained first, matching ucount.py)
    memset(of_len, 0, sizeof(of_len));
    for (int f = 0; f < nflats; f++) {
        for (int u = 1; u < 32; u++) {
            if ((flats[f].mask >> u) & 1u) {
                of_idx[u][of_len[u]++] = f;
            }
        }
    }
    for (int i = 0; i < 31; i++) order[i] = i + 1;
    // Sort by (capu ascending, -of_len ascending, u ascending) for fast pruning
    for (int i = 0; i < 31; i++) {
        for (int j = i + 1; j < 31; j++) {
            int a = order[i], b = order[j];
            int swap = 0;
            if (capu[a] != capu[b]) swap = (capu[a] > capu[b]);
            else if (of_len[a] != of_len[b]) swap = (of_len[a] < of_len[b]);
            else swap = (a > b);
            if (swap) { order[i] = b; order[j] = a; }
        }
    }
    suffix[31] = 0;
    for (int i = 30; i >= 0; i--) suffix[i] = suffix[i + 1] + capu[order[i]];

    if (strcmp(outpath, "-") != 0) {
        fout = fopen(outpath, "w");
        if (!fout) { perror("fopen out"); return 2; }
    }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    if (!infeasible && suffix[0] >= R_target) {
        dfs(0, 0);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    if (fout) fclose(fout);

    printf("{\"mode\":\"%s\",\"R\":%d,\"global_plotkin_lb\":%d,\"flats\":%d,\"sum_capu\":%d,\"u_multisets\":%lld,\"nodes\":%lld,\"s\":%.4f}\n",
           mode, R_target, global_plotkin, nflats, suffix[0], found, nodes, dt);
    return 0;
}
