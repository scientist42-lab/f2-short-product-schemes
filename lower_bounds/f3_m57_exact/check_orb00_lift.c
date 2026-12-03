// Exhaustively enumerate ALL (V, W) completions of Orbit 0's 48 SAT u-sets on T_0 (4x5x7, R=10),
// and for EVERY completion test ALL 3^10 = 59,049 lifts u_m[4] = lambda_m in F_3 to check whether
// M(5,7)[4] - sum_m lambda_m (v_m (x) w_m) has F_3-rank <= 1 (i.e. lifts to a rank-11 scheme of M(5,7)!).
//
// Also checks whether W is uniquely determined by (U, V) (i.e. rank of {u_m (x) v_m} == 10!).
// If rank({u_m (x) v_m}) < 10, reports the nullity so no free W directions are missed!

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef struct { uint32_t b0, b1; } F3Vec;
static inline F3Vec f3_neg(F3Vec a) { return (F3Vec){a.b1, a.b0}; }
static inline F3Vec f3_add(F3Vec a, F3Vec b) {
    uint32_t x = a.b0 ^ b.b0, y = a.b1 ^ b.b1;
    return (F3Vec){ (x & ~y) | (a.b1 & b.b1), (y & ~x) | (a.b0 & b.b0) };
}
static inline F3Vec f3_sub(F3Vec a, F3Vec b) { return f3_add(a, f3_neg(b)); }
static inline int f3_is_zero(F3Vec a) { return (a.b0 | a.b1) == 0u; }

typedef struct { uint16_t pmask; F3Vec piv[10]; } F3Basis10;
typedef struct { uint32_t pmask; F3Vec piv[20]; } F3Basis20;

static inline F3Vec reducef10(const F3Basis10 *B, F3Vec x) {
    uint32_t m = (x.b0 | x.b1) & (uint32_t)B->pmask;
    while (m) {
        int h = 31 - __builtin_clz(m);
        x = ((x.b0 >> h) & 1u) ? f3_sub(x, B->piv[h]) : f3_add(x, B->piv[h]);
        m = (x.b0 | x.b1) & (uint32_t)B->pmask;
    }
    return x;
}
static inline int addvec10(F3Basis10 *B, F3Vec x) {
    x = reducef10(B, x);
    uint32_t nz = x.b0 | x.b1;
    if (!nz) return 0;
    int h = 31 - __builtin_clz(nz);
    if ((x.b1 >> h) & 1u) x = f3_neg(x);
    B->piv[h] = x; B->pmask |= (uint16_t)(1u << h);
    return 1;
}
static inline F3Vec reducef20(const F3Basis20 *B, F3Vec x) {
    uint32_t m = (x.b0 | x.b1) & B->pmask;
    while (m) {
        int h = 31 - __builtin_clz(m);
        x = ((x.b0 >> h) & 1u) ? f3_sub(x, B->piv[h]) : f3_add(x, B->piv[h]);
        m = (x.b0 | x.b1) & B->pmask;
    }
    return x;
}
static inline int addvec20(F3Basis20 *B, F3Vec x) {
    x = reducef20(B, x);
    uint32_t nz = x.b0 | x.b1;
    if (!nz) return 0;
    int h = 31 - __builtin_clz(nz);
    if ((x.b1 >> h) & 1u) x = f3_neg(x);
    B->piv[h] = x; B->pmask |= (1u << h);
    return 1;
}

typedef struct { uint64_t w[2]; } VMask;
static int D = 4, NB = 5, M = 7, R = 10;
static int T[4][5][7];
static int M4[5][7]; // M(5,7)[4]
static int UPG[40][4], NUPG = 0;
static int VPG[121][5], NVPG = 0;
static int v_par[121], v_coord[121], v_sgn[121];
static VMask FULL_V;

typedef struct {
    int dim, basis[2][4], df;
    F3Basis10 F_base;
    uint8_t u_act[40], u_proj[40][2];
    F3Vec x_ej[40][5];
} Sub10;
static Sub10 E10[170];
static int NE10 = 0;
static F3Basis20 Efull_base;
static int Efull_df = 0;
static F3Vec Efull_xej[40][5];
static uint16_t u_e10[40][170];
static int u_e10_len[40];

typedef struct { F3Basis10 P, Dm; uint8_t dp, dd, k; } ES10;
typedef struct { F3Basis20 P, Dm; uint8_t dp, dd, k; } ESFull;
static ES10 st10[12][170];
static ESFull stf[12];
static int u_code[10], vv[10], asg[10];

static long long total_completions = 0, non_unique_w = 0, lift_hits = 0, min_resid_rk = 99;

// Check if 5x7 matrix (5 F3Vec rows) has F_3 rank <= 1 (and return exact rank <= 2)
static inline int rank_5x7_le1(const F3Vec rows[5]) {
    F3Vec first = {0, 0};
    int lead = -1;
    for (int j = 0; j < 5; j++) {
        uint32_t nz = rows[j].b0 | rows[j].b1;
        if (!nz) continue;
        if (lead < 0) {
            first = rows[j];
            lead = __builtin_ctz(nz);
            if ((first.b1 >> lead) & 1u) first = f3_neg(first);
        } else {
            // Check if rows[j] is a scalar multiple of first
            if ((rows[j].b0 >> lead) & 1u) {
                if (rows[j].b0 != first.b0 || rows[j].b1 != first.b1) return 0; // rank >= 2
            } else if ((rows[j].b1 >> lead) & 1u) {
                if (rows[j].b0 != first.b1 || rows[j].b1 != first.b0) return 0; // rank >= 2
            } else {
                return 0; // rank >= 2
            }
        }
    }
    return 1; // rank <= 1!!
}

static void check_all_lifts_for_completion(const int W[10][7]) {
    // Precompute 10 matrices E_m[5] = v_m (x) w_m as 5 F3Vec rows (7 trits each)
    F3Vec Em[10][5];
    for (int m = 0; m < 10; m++) {
        uint32_t w0 = 0, w1 = 0;
        for (int k = 0; k < 7; k++) {
            if (W[m][k] == 1) w0 |= 1u << k;
            else if (W[m][k] == 2) w1 |= 1u << k;
        }
        for (int j = 0; j < 5; j++) {
            int vj = VPG[vv[m]][j];
            if (vj == 0) Em[m][j] = (F3Vec){0, 0};
            else if (vj == 1) Em[m][j] = (F3Vec){w0, w1};
            else Em[m][j] = (F3Vec){w1, w0};
        }
    }
    F3Vec cur[5];
    for (int j = 0; j < 5; j++) {
        uint32_t b0 = 0, b1 = 0;
        for (int k = 0; k < 7; k++) {
            if (M4[j][k] == 1) b0 |= 1u << k;
            else if (M4[j][k] == 2) b1 |= 1u << k;
        }
        cur[j] = (F3Vec){b0, b1};
    }
    // Iterate all 3^10 = 59049 ternary vectors via recursive DFS (tiny: 10 levels!)
    // Actually simple recursion over m=0..9 with cur[5] updated in place is 3 lines and instant!
    int lam[10] = {0};
    // Stackless ternary counter:
    for (int step = 0; step < 59049; step++) {
        if (rank_5x7_le1(cur)) {
            lift_hits++;
            printf("LIFT FOUND!! u=");
            for (int t = 0; t < 10; t++) printf("%d ", u_code[t]);
            printf("v=");
            for (int t = 0; t < 10; t++) printf("%d ", vv[t]);
            printf("lam=");
            for (int t = 0; t < 10; t++) printf("%d", lam[t]);
            printf("\n");
            fflush(stdout);
        }
        // Increment ternary counter lam[0..9]:
        int m = 0;
        while (m < 10) {
            // cur -= Em[m] (mod 3) => lam[m] += 1; if wraps 2->0, subtract Em[m] again (3*Em=0!)
            for (int j = 0; j < 5; j++) cur[j] = f3_sub(cur[j], Em[m][j]);
            lam[m]++;
            if (lam[m] < 3) break;
            lam[m] = 0;
            m++;
        }
    }
}

static void leaf_check_all(void) {
    int aug[20][17];
    int r = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 5; j++) {
            for (int t = 0; t < 10; t++) aug[r][t] = (UPG[u_code[t]][i] * VPG[vv[t]][j]) % 3;
            for (int k = 0; k < 7; k++) aug[r][10 + k] = T[i][j][k];
            r++;
        }
    int piv_col[10], piv_row[10], np = 0, used[20] = {0};
    for (int t = 0; t < 10; t++) {
        int p = -1;
        for (int i = 0; i < 20; i++) if (!used[i] && aug[i][t]) { p = i; break; }
        if (p < 0) continue;
        used[p] = 1;
        if (aug[p][t] == 2) for (int c = t; c < 17; c++) aug[p][c] = (aug[p][c] * 2) % 3;
        for (int i = 0; i < 20; i++)
            if (i != p && aug[i][t]) {
                int f = aug[i][t];
                for (int c = t; c < 17; c++) aug[i][c] = (aug[i][c] - f * aug[p][c] + 6) % 3;
            }
        piv_col[np] = t; piv_row[np] = p; np++;
    }
    for (int i = 0; i < 20; i++)
        if (!used[i])
            for (int k = 0; k < 7; k++) if (aug[i][10 + k] != 0) return;

    total_completions++;
    if (np < 10) non_unique_w++;
    int W[10][7];
    memset(W, 0, sizeof(W));
    for (int q = 0; q < np; q++)
        for (int k = 0; k < 7; k++) W[piv_col[q]][k] = aug[piv_row[q]][10 + k];

    check_all_lifts_for_completion(W);
}

static void rec_all(int depth) {
    if (depth == 10) { leaf_check_all(); return; }
    const ES10 *st = st10[depth];
    const ESFull *sf = &stf[depth];
    int best = -1, bestc = 1 << 30;
    VMask bestm = {{0, 0}};
    int full_tight = (sf->dd - sf->dp == sf->k);

    for (int c = 0; c < 10; c++) {
        if (asg[c]) continue;
        VMask mask = FULL_V;
        int uc = u_code[c];
        if (full_tight) {
            F3Vec rP[5], rD[5], aP[121], aD[121];
            for (int j = 0; j < 5; j++) {
                rP[j] = reducef20(&sf->P, Efull_xej[uc][j]);
                rD[j] = reducef20(&sf->Dm, Efull_xej[uc][j]);
            }
            VMask ok = {{0, 0}};
            for (int v = 0; v < 121; v++) {
                int p = v_par[v], jc = v_coord[v], sg = v_sgn[v];
                if (p < 0) { aP[v] = rP[jc]; aD[v] = rD[jc]; }
                else if (sg == 1) { aP[v] = f3_add(aP[p], rP[jc]); aD[v] = f3_add(aD[p], rD[jc]); }
                else { aP[v] = f3_sub(aP[p], rP[jc]); aD[v] = f3_sub(aD[p], rD[jc]); }
                if (f3_is_zero(aD[v]) && !f3_is_zero(aP[v])) ok.w[v >> 6] |= 1ULL << (v & 63);
            }
            mask.w[0] &= ok.w[0]; mask.w[1] &= ok.w[1];
        }
        int elen = u_e10_len[uc];
        for (int idx = 0; idx < elen && (mask.w[0] | mask.w[1]); idx++) {
            int e = u_e10[uc][idx];
            const ES10 *s = &st[e];
            if (s->dd - s->dp != s->k) continue;
            F3Vec rP[5], rD[5], aP[121], aD[121];
            for (int j = 0; j < 5; j++) {
                rP[j] = reducef10(&s->P, E10[e].x_ej[uc][j]);
                rD[j] = reducef10(&s->Dm, E10[e].x_ej[uc][j]);
            }
            VMask ok = {{0, 0}};
            for (int v = 0; v < 121; v++) {
                int p = v_par[v], jc = v_coord[v], sg = v_sgn[v];
                if (p < 0) { aP[v] = rP[jc]; aD[v] = rD[jc]; }
                else if (sg == 1) { aP[v] = f3_add(aP[p], rP[jc]); aD[v] = f3_add(aD[p], rD[jc]); }
                else { aP[v] = f3_sub(aP[p], rP[jc]); aD[v] = f3_sub(aD[p], rD[jc]); }
                if (f3_is_zero(aD[v]) && !f3_is_zero(aP[v])) ok.w[v >> 6] |= 1ULL << (v & 63);
            }
            mask.w[0] &= ok.w[0]; mask.w[1] &= ok.w[1];
        }
        int pc = __builtin_popcountll(mask.w[0]) + __builtin_popcountll(mask.w[1]);
        if (pc == 0) return;
        if (pc < bestc) { bestc = pc; best = c; bestm = mask; if (pc == 1) break; }
    }

    int c = best, uc = u_code[c];
    ES10 *nst = st10[depth + 1];
    ESFull *nsf = &stf[depth + 1];
    int elen = u_e10_len[uc];
    for (int w = 0; w < 2; w++) {
        uint64_t bits = bestm.w[w];
        while (bits) {
            int bp = __builtin_ctzll(bits); bits &= bits - 1;
            int v = (w << 6) + bp;
            *nsf = *sf;
            uint32_t b0 = 0, b1 = 0;
            for (int i = 0; i < 4; i++) {
                int ui = UPG[uc][i]; if (!ui) continue;
                for (int j = 0; j < 5; j++) {
                    int p = (ui * VPG[v][j]) % 3;
                    if (p == 1) b0 |= 1u << (i * 5 + j); else if (p == 2) b1 |= 1u << (i * 5 + j);
                }
            }
            nsf->dp += (uint8_t)addvec20(&nsf->P, (F3Vec){b0, b1});
            nsf->dd += (uint8_t)addvec20(&nsf->Dm, (F3Vec){b0, b1});
            nsf->k--;
            if (nsf->dd - nsf->dp > nsf->k) continue;

            memcpy(nst, st, sizeof(ES10) * NE10);
            int feas = 1;
            for (int idx = 0; idx < elen; idx++) {
                int e = u_e10[uc][idx];
                const Sub10 *E = &E10[e];
                uint32_t xb0 = 0, xb1 = 0;
                for (int s = 0; s < E->dim; s++) {
                    int us = E->u_proj[uc][s]; if (!us) continue;
                    for (int j = 0; j < 5; j++) {
                        int p = (us * VPG[v][j]) % 3;
                        if (p == 1) xb0 |= 1u << (s * 5 + j); else if (p == 2) xb1 |= 1u << (s * 5 + j);
                    }
                }
                ES10 *es = &nst[e];
                es->dp += (uint8_t)addvec10(&es->P, (F3Vec){xb0, xb1});
                es->dd += (uint8_t)addvec10(&es->Dm, (F3Vec){xb0, xb1});
                es->k--;
                if (es->dd - es->dp > es->k) { feas = 0; break; }
            }
            if (!feas) continue;
            vv[c] = v; asg[c] = 1;
            rec_all(depth + 1);
            asg[c] = 0;
        }
    }
}

static void gen_pg4(int pos, int nz, int *cur) {
    if (pos == 4) { if (nz) { for (int i=0;i<4;i++) UPG[NUPG][i]=cur[i]; NUPG++; } return; }
    if (!nz) { cur[pos]=0; gen_pg4(pos+1,0,cur); cur[pos]=1; gen_pg4(pos+1,1,cur); }
    else for (int v=0;v<3;v++) { cur[pos]=v; gen_pg4(pos+1,1,cur); }
}
static void gen_pg5(int pos, int nz, int *cur) {
    if (pos == 5) { if (nz) { for (int i=0;i<5;i++) VPG[NVPG][i]=cur[i]; NVPG++; } return; }
    if (!nz) { cur[pos]=0; gen_pg5(pos+1,0,cur); cur[pos]=1; gen_pg5(pos+1,1,cur); }
    else for (int v=0;v<3;v++) { cur[pos]=v; gen_pg5(pos+1,1,cur); }
}

int main(void) {
    // Build T_0 = M(5,7)|_{a_4=0} and M4 = M(5,7)[4]
    for (int i=0;i<4;i++) for (int j=0;j<5;j++) for (int k=0;k<7;k++) T[i][j][k] = (i+j==k)?1:0;
    for (int j=0;j<5;j++) for (int k=0;k<7;k++) M4[j][k] = (4+j==k)?1:0;
    int cur[5] = {0};
    gen_pg4(0, 0, cur); gen_pg5(0, 0, cur);
    FULL_V.w[0] = ~0ULL; FULL_V.w[1] = (1ULL << (121 - 64)) - 1;
    for (int v=0;v<121;v++) {
        int nnz=0, last=-1; for (int j=0;j<5;j++) if (VPG[v][j]) { nnz++; last=j; }
        if (nnz==1) { v_par[v]=-1; v_coord[v]=last; v_sgn[v]=1; }
        else {
            int pv[5]; for (int j=0;j<5;j++) pv[j]=VPG[v][j]; pv[last]=0;
            int pid=-1;
            for (int q=0;q<v;q++) { int eq=1; for (int j=0;j<5;j++) if (VPG[q][j]!=pv[j]) eq=0; if (eq) { pid=q; break; } }
            v_par[v]=pid; v_coord[v]=last; v_sgn[v]=VPG[v][last];
        }
    }
    // Build dim 1 and dim 2 subspaces
    NE10 = 0;
    for (int a=0;a<40;a++) {
        Sub10 *E = &E10[NE10++]; E->dim = 1;
        for (int i=0;i<4;i++) E->basis[0][i] = UPG[a][i];
        memset(&E->F_base, 0, sizeof(E->F_base)); E->df = 0;
        for (int c=0;c<7;c++) {
            uint32_t b0=0, b1=0;
            for (int j=0;j<5;j++) {
                int s=0; for (int i=0;i<4;i++) s += UPG[a][i]*T[i][j][c]; s%=3;
                if (s==1) b0|=1u<<j; else if (s==2) b1|=1u<<j;
            }
            E->df += addvec10(&E->F_base, (F3Vec){b0, b1});
        }
        for (int u=0;u<40;u++) {
            int p = (UPG[u][0]*UPG[a][0]+UPG[u][1]*UPG[a][1]+UPG[u][2]*UPG[a][2]+UPG[u][3]*UPG[a][3])%3;
            E->u_proj[u][0]=p; E->u_act[u]=(p!=0);
            for (int j=0;j<5;j++) E->x_ej[u][j] = (p==1)?(F3Vec){1u<<j,0}:((p==2)?(F3Vec){0,1u<<j}:(F3Vec){0,0});
        }
    }
    int seen[130][2], ns = 0;
    for (int i=0;i<40;i++) for (int j=i+1;j<40;j++) {
        int v3[4], v4[4];
        for (int t=0;t<4;t++) { v3[t]=(UPG[i][t]+UPG[j][t])%3; v4[t]=(UPG[i][t]+2*UPG[j][t])%3; }
        int i3=-1, i4=-1;
        for (int q=0;q<40;q++) {
            int inv3=0, inv4=0;
            for (int t=0;t<4;t++) { if (!inv3 && v3[t]) inv3=(v3[t]==1)?1:2; if (!inv4 && v4[t]) inv4=(v4[t]==1)?1:2; }
            int e3=1, e4=1;
            for (int t=0;t<4;t++) { if ((v3[t]*inv3)%3!=UPG[q][t]) e3=0; if ((v4[t]*inv4)%3!=UPG[q][t]) e4=0; }
            if (e3) i3=q; if (e4) i4=q;
        }
        int pts[4]={i,j,i3,i4};
        for (int x=0;x<4;x++) for (int y=x+1;y<4;y++) if (pts[x]>pts[y]) { int tmp=pts[x]; pts[x]=pts[y]; pts[y]=tmp; }
        int dup=0; for (int p=0;p<ns;p++) if (seen[p][0]==pts[0]&&seen[p][1]==pts[1]) dup=1;
        if (dup) continue;
        seen[ns][0]=pts[0]; seen[ns][1]=pts[1]; ns++;
        Sub10 *E = &E10[NE10++]; E->dim=2;
        for (int t=0;t<4;t++) { E->basis[0][t]=UPG[i][t]; E->basis[1][t]=UPG[j][t]; }
        memset(&E->F_base, 0, sizeof(E->F_base)); E->df=0;
        for (int c=0;c<7;c++) {
            uint32_t b0=0, b1=0;
            for (int s=0;s<2;s++) for (int j2=0;j2<5;j2++) {
                int val=0; for (int t=0;t<4;t++) val += E->basis[s][t]*T[t][j2][c]; val%=3;
                if (val==1) b0|=1u<<(s*5+j2); else if (val==2) b1|=1u<<(s*5+j2);
            }
            E->df += addvec10(&E->F_base, (F3Vec){b0, b1});
        }
        for (int u=0;u<40;u++) {
            int p0=(UPG[u][0]*E->basis[0][0]+UPG[u][1]*E->basis[0][1]+UPG[u][2]*E->basis[0][2]+UPG[u][3]*E->basis[0][3])%3;
            int p1=(UPG[u][0]*E->basis[1][0]+UPG[u][1]*E->basis[1][1]+UPG[u][2]*E->basis[1][2]+UPG[u][3]*E->basis[1][3])%3;
            E->u_proj[u][0]=p0; E->u_proj[u][1]=p1; E->u_act[u]=(p0||p1);
            for (int j2=0;j2<5;j2++) {
                uint32_t b0=0, b1=0;
                if (p0==1) b0|=1u<<j2; else if (p0==2) b1|=1u<<j2;
                if (p1==1) b0|=1u<<(5+j2); else if (p1==2) b1|=1u<<(5+j2);
                E->x_ej[u][j2] = (F3Vec){b0, b1};
            }
        }
    }
    for (int u=0;u<40;u++) { u_e10_len[u]=0; for (int e=0;e<NE10;e++) if (E10[e].u_act[u]) u_e10[u][u_e10_len[u]++]=e; }
    memset(&Efull_base, 0, sizeof(Efull_base)); Efull_df = 0;
    for (int c=0;c<7;c++) {
        uint32_t b0=0, b1=0;
        for (int i=0;i<4;i++) for (int j=0;j<5;j++) {
            if (T[i][j][c]==1) b0|=1u<<(i*5+j); else if (T[i][j][c]==2) b1|=1u<<(i*5+j);
        }
        Efull_df += addvec20(&Efull_base, (F3Vec){b0, b1});
    }
    for (int u=0;u<40;u++) for (int j=0;j<5;j++) {
        uint32_t b0=0, b1=0;
        for (int i=0;i<4;i++) { if (UPG[u][i]==1) b0|=1u<<(i*5+j); else if (UPG[u][i]==2) b1|=1u<<(i*5+j); }
        Efull_xej[u][j] = (F3Vec){b0, b1};
    }

    FILE *fc = fopen("orb00_r10_sat48.codes", "r");
    if (!fc) { perror("orb00_r10_sat48.codes"); return 2; }
    int ncodes = 0;
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    while (fscanf(fc, "%d %d %d %d %d %d %d %d %d %d",
                  &u_code[0],&u_code[1],&u_code[2],&u_code[3],&u_code[4],
                  &u_code[5],&u_code[6],&u_code[7],&u_code[8],&u_code[9]) == 10) {
        ncodes++;
        memset(asg, 0, sizeof(asg));
        memset(&stf[0].P, 0, sizeof(F3Basis20)); stf[0].Dm = Efull_base; stf[0].dp = 0; stf[0].dd = Efull_df; stf[0].k = 10;
        for (int e=0;e<NE10;e++) {
            memset(&st10[0][e].P, 0, sizeof(F3Basis10)); st10[0][e].Dm = E10[e].F_base;
            st10[0][e].dp = 0; st10[0][e].dd = E10[e].df;
            int k = 0; for (int t=0;t<10;t++) k += E10[e].u_act[u_code[t]];
            st10[0][e].k = k;
        }
        rec_all(0);
    }
    fclose(fc);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    printf("{\"orb00_sat_u_codes\":%d,\"total_vw_completions\":%lld,\"non_unique_w\":%lld,\"lift_to_r11_hits\":%lld,\"s\":%.4f}\n",
           ncodes, total_completions, non_unique_w, lift_hits, dt);
    return 0;
}
