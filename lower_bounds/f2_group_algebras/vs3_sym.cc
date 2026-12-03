// vs3_sym: standalone audited extension of vs3.cc with right-associativity symmetry breaking (--sym).
// Bounds-checked for NSYM <= 128, NBr,Mr <= 8, !O_INP, and G_STACK depth < MAXR+2.
// vs3: exact completion search over F2 (created with AI tools, 26.11.2026).
// Task: tensor T of shape d x nb x m (T[i][j] = bitmask over m outputs), r given left factors u_t in 1..2^d-1 (multiset).
// Decide whether nonzero v_t (nb bits), w_t (m bits) exist with  sum_t u_t[i] v_t[j] w_t = T[i][j]  for all i,j.
// Own code.  Method rebuilt from T. S. Tomar's tsolve4.cc (tejasvi/rank333-f2, Apache 2.0, read in
// ../tomar/src/tsolve4.cc): for every nonzero functional X on the a-side keep the residual matrix
// Res(X) = T(X) - sum_{assigned t, X(u_t)=1} v_t w_t^T and the number u(X) of unassigned active products; necessary:
// rank Res(X) <= u(X).  Candidates for a product: X tight (rank = u): v in col(Res), w orthogonal to ker(Res) and
// w.x = 1 for Res x = v; X with reserve 1: v in col(Res) or w in row(Res).  Branch on the product with fewest
// candidates.  Products with equal u are kept in non-decreasing order of the key (v<<16|w).
// Limits are checked at start (abort with message, exit 3, never a verdict outside the limits).
// Each improvement can be switched on/off (--opt), see usage().
#include <bits/stdc++.h>
using namespace std;
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
static const int MAXD = 6, MAXNB = 16, MAXM = 16, MAXR = 32;
static int D, NB, M, NBr, Mr, NX;
static u16 Tt[MAXD][MAXNB];
static u16 TX[64][16], TXT[64][16]; static int rankTX[64];
static u8 XSl[64][32]; static int XSn[64];           // per left factor value: functionals X with X(u)=1
// ---- options
static bool O_SUBC = true;     // a: candidate constraints from tight / reserve-1 subspaces (dim>=2)
static bool O_VFLAT = true;    // a: also the linear parts of the v-flattening for tight subspaces
static bool O_LAZY = true;     // e: infos of the changed functionals computed on demand
static bool O_KILL = true;     // e: test first the product that refuted the previous node (same verdicts and node counts)
static bool O_OC = false;      // g: count only candidates compatible with the order of equal-u products
static int INPMAX = 0;         // c: threshold on u(X) for the input chosen (0 = off)
static bool O_INP = false;     // c: branch only on products of one input (functional) without reserve (smallest u(X)), fewest candidates within it
static bool O_LIN = true;      // e: linearised per-v work (precomputed generator images, incremental)
static bool O_ORD = true;      // evaluate products in order of increasing number of v-solutions (same choice, cheaper)
static bool O_INC = true;      // e: incremental info (only X touched by the last assignment recomputed)
static bool O_PAD9 = false;    // emulate tsolve4 (nb, m padded to 9) for node-count comparison
static long long MAXNODES = LLONG_MAX; static double MAXSEC = 1e300;
static void die(const char* fmt, ...) { va_list ap; va_start(ap, fmt); fprintf(stderr, "vs3 ABORT: "); vfprintf(stderr, fmt, ap); fprintf(stderr, "\n"); exit(3); }

static inline int rankN(const u16* m, int n) { u16 bas[16] = {0}; int rk = 0; for (int i = 0; i < n; i++) { u32 v = m[i]; while (v) { int h = 31 - __builtin_clz(v); if (!bas[h]) { bas[h] = v; rk++; break; } v ^= bas[h]; } } return rk; }

struct Info { int rk, u; u16 cb[16], cc[16]; int ncb; u16 rker[16]; int nrk; u16 lker[16]; int nlk; u16 rowl[16]; u16 coll[16]; bool aff; bool valid; bool rkok; };
struct Sys { u16 m[16]; u8 r[16]; bool bad;
  void clear() { memset(m, 0, sizeof m); memset(r, 0, sizeof r); bad = false; }
  inline void add(u32 mask, int rhs) { if (bad) return; while (mask) { int h = 31 - __builtin_clz(mask); if (!m[h]) { m[h] = mask; r[h] = rhs; return; } mask ^= m[h]; rhs ^= r[h]; } if (rhs) bad = true; }
  int rank() const { int k = 0; for (int h = 0; h < 16; h++) if (m[h]) k++; return k; }
};
// enumerate affine solution space of s over nvar variables
struct SolIt { int fr[16], nf; const Sys* s;
  void init(const Sys& sy, int nvar) { s = &sy; nf = 0; for (int h = 0; h < nvar; h++) if (!sy.m[h]) fr[nf++] = h; }
  inline u32 get(u32 k, int nvar) const { u32 c = 0; for (int i = 0; i < nf; i++) if ((k >> i) & 1) c |= 1u << fr[i];
    for (int h = 0; h < nvar; h++) if (s->m[h]) { int val = s->r[h] ^ __builtin_parity(s->m[h] & c & ((1u << h) - 1)); if (val) c |= 1u << h; }
    return c; } };


// ---- subspaces of the dual of the a-side (dimension 1..D), for the dim>=2 rank conditions
static int NS; static vector<int> SdimV, SparV, SgenV; static vector<u64> Smem;       // membership over functionals 0..63
static vector<vector<int>> actList;                                                   // per left-factor value: subspaces E not inside ker(u)
static vector<u64> Sact; static map<u64,int> IDX;                                                              // per subspace: bit u set iff E not inside ker(u)
static int SUBDEPTH = 1; static u32 DIMSET = 4; static int DIMMAX = 2;                                                                // bit s set: use subspaces of dimension s (s>=2)
static void buildSubspaces() {
  SdimV.clear(); SparV.clear(); SgenV.clear(); Smem.clear(); map<u64,int> idx;
  for (int X = 1; X < NX; X++) { u64 m = 1ULL | (1ULL << X); idx[m] = SdimV.size(); SdimV.push_back(1); SparV.push_back(-1); SgenV.push_back(X); Smem.push_back(m); }
  size_t lo = 0;
  for (int s = 2; s <= D; s++) { size_t hi = SdimV.size();
    for (size_t e = lo; e < hi; e++) for (int X = 1; X < NX; X++) if (!((Smem[e] >> X) & 1)) {
      u64 m = Smem[e]; for (int Y = 0; Y < NX; Y++) if ((Smem[e] >> Y) & 1) m |= 1ULL << (Y ^ X);
      if (!idx.count(m)) { idx[m] = SdimV.size(); SdimV.push_back(s); SparV.push_back((int)e); SgenV.push_back(X); Smem.push_back(m); } }
    lo = hi; }
  IDX = idx; NS = SdimV.size(); Sact.assign(NS, 0); actList.assign(64, {});
  for (int e = 0; e < NS; e++) for (int uv = 1; uv < NX; uv++) { bool a = false; for (int X = 1; X < NX && !a; X++) if (((Smem[e] >> X) & 1) && __builtin_parity(X & uv)) a = true; if (a) { Sact[e] |= 1ULL << uv; if (SdimV[e] >= 2 && SdimV[e] <= DIMMAX) actList[uv].push_back(e); } }
}
static const int MAXSRC = 96;
struct TP { u32 kmin, kmax; Sys bs, base; int nt, n1; const struct Info* tI[MAXSRC]; const struct Info* sI[MAXSRC]; int nfb; };

static int NSYM = 0;
static u16 SYM_B[128][256], SYM_C[128][256];
static unsigned __int128 G_STACK[MAXR + 2];
static inline int popcnt128(unsigned __int128 x) {
  return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64));
}
static void loadSym(const char* fn) {
  FILE* f = fopen(fn, "r"); if (!f) die("cannot open sym file");
  if (fscanf(f, "%d", &NSYM) != 1 || NSYM < 1 || NSYM > 128) die("bad NSYM (must be 1..128)");
  for (int s = 0; s < NSYM; s++) {
    for (int x = 0; x < 256; x++) if (fscanf(f, "%hu", &SYM_B[s][x]) != 1 || SYM_B[s][x] >= 256) die("bad SYM_B");
    for (int x = 0; x < 256; x++) if (fscanf(f, "%hu", &SYM_C[s][x]) != 1 || SYM_C[s][x] >= 256) die("bad SYM_C");
  }
  fclose(f);
}

struct Solver {
  u16 Res[64][16], ResT[64][16]; int u[64]; u32 assigned; int B[32], C[32];
  int R, NU[32], GRP[32], GSZ[32];
  const Info* tab[34][64];           // info table per depth (pointers); child tables redirect only the changed entries
  Info pool[34][32];                 // infos recomputed after the assignment made at that depth
  Info rootpool[64];
  vector<u32> candD[34];
  int kE[3000]; u16 RW[3000][16], RV[3000][16]; u8 subOn[3000];
  void initK() { for (int e = 0; e < NS; e++) kE[e] = 0; for (int l = 0; l < R; l++) for (int e : actList[NU[l]]) kE[e]++; }
  // dim>=2 conditions: flattenings of the residual tensor on E must have rank <= number of open products active on E.
  // returns false if violated (node refuted)
  bool subCheck(const Info* const* tb) {
    for (int e = 0; e < NS; e++) { if (SdimV[e] < 2) continue; subOn[e] = 0; if (SdimV[e] > DIMMAX) break;
      int k = kE[e]; int mk = max(M, NB); if (k > mk) continue;
      int p = SparV[e], X = SgenV[e]; int rw, rv; const Info& I = *gi(tb, X);
      if (SdimV[e] == 2) { const Info& J = *gi(tb, SgenV[p]); memset(RW[e], 0, 32); memset(RV[e], 0, 32); rw = 0; rv = 0;
        for (int i = 0; i < J.rk; i++) { u32 v = J.rowl[i]; while (v) { int h = 31 - __builtin_clz(v); if (!RW[e][h]) { RW[e][h] = v; rw++; break; } v ^= RW[e][h]; } }
        for (int i = 0; i < J.rk; i++) { u32 v = J.coll[i]; while (v) { int h = 31 - __builtin_clz(v); if (!RV[e][h]) { RV[e][h] = v; rv++; break; } v ^= RV[e][h]; } } }
      else { if (!subOn[p]) continue;
        memcpy(RW[e], RW[p], 32); memcpy(RV[e], RV[p], 32); rw = 0; rv = 0; for (int h = 0; h < 16; h++) { rw += RW[e][h] != 0; rv += RV[e][h] != 0; } }
      for (int i = 0; i < I.rk; i++) { u32 v = I.rowl[i]; while (v) { int h = 31 - __builtin_clz(v); if (!RW[e][h]) { RW[e][h] = v; rw++; break; } v ^= RW[e][h]; } }
      for (int i = 0; i < I.rk; i++) { u32 v = I.coll[i]; while (v) { int h = 31 - __builtin_clz(v); if (!RV[e][h]) { RV[e][h] = v; rv++; break; } v ^= RV[e][h]; } }
      if (((DIMSET >> SdimV[e]) & 1) && (rw > k || rv > k)) return false;
      subOn[e] = 1; }
    return true; }
  int killer = 0;   // left-factor value of the last product that refuted a node (kept across cases)
  long long nodes, maxnodes; bool aborted, found; chrono::steady_clock::time_point tstart;
  void init() {
    memset(u, 0, sizeof u);
    for (int X = 1; X < NX; X++) { memcpy(Res[X], TX[X], 32); memcpy(ResT[X], TXT[X], 32); }
    for (int l = 0; l < R; l++) for (int i = 0; i < XSn[NU[l]]; i++) u[XSl[NU[l]][i]]++;
    assigned = 0; nodes = 0; aborted = false; found = false; if (DIMSET) initK(); }
  inline void apply(int l, int b, int c) { const u8* xs = XSl[NU[l]]; int n = XSn[NU[l]];
    for (int i = 0; i < n; i++) { int X = xs[i]; u16* r = Res[X]; u16* rt = ResT[X];
      for (u32 bb = b; bb; bb &= bb - 1) r[__builtin_ctz(bb)] ^= c;
      for (u32 cc = c; cc; cc &= cc - 1) rt[__builtin_ctz(cc)] ^= b;
      u[X]--; }
    if (DIMSET && SUBDEPTH > 0) for (int e : actList[NU[l]]) kE[e]--; }
  inline void unapply(int l, int b, int c) { const u8* xs = XSl[NU[l]]; int n = XSn[NU[l]];
    for (int i = 0; i < n; i++) { int X = xs[i]; u16* r = Res[X]; u16* rt = ResT[X];
      for (u32 bb = b; bb; bb &= bb - 1) r[__builtin_ctz(bb)] ^= c;
      for (u32 cc = c; cc; cc &= cc - 1) rt[__builtin_ctz(cc)] ^= b;
      u[X]++; }
    if (DIMSET && SUBDEPTH > 0) for (int e : actList[NU[l]]) kE[e]++; }
  void computeRank(int X, Info& I) { I.u = u[X]; I.aff = true; I.rkok = true;
    u16 bv[16] = {0}; int rk = 0;
    for (int z = 0; z < M; z++) { u32 a = ResT[X][z]; while (a) { int h = 31 - __builtin_clz(a); if (!bv[h]) { bv[h] = a; rk++; break; } a ^= bv[h]; } }
    I.rk = rk; }
  void computeInfo(int X, Info& I) { I.u = u[X]; I.aff = true; I.valid = true; I.rkok = true;
    u16 bv[16] = {0}, bc[16] = {0}; int rk = 0; I.ncb = 0; I.nrk = 0;
    for (int z = 0; z < M; z++) { u32 a = ResT[X][z], k = 1u << z;
      while (a) { int h = 31 - __builtin_clz(a); if (!bv[h]) { bv[h] = a; bc[h] = k; rk++; break; } a ^= bv[h]; k ^= bc[h]; }
      if (!a) I.rker[I.nrk++] = k; }
    I.rk = rk; for (int h = NB - 1; h >= 0; h--) if (bv[h]) { I.cb[I.ncb] = bv[h]; I.cc[I.ncb] = bc[h]; I.ncb++; }
    { int q = 0; for (int h = 0; h < 16; h++) if (bv[h]) I.coll[q++] = bv[h]; }
    u16 lv[16] = {0}, lc[16] = {0}; I.nlk = 0;
    for (int y = 0; y < NB; y++) { u32 a = Res[X][y], k = 1u << y;
      while (a) { int h = 31 - __builtin_clz(a); if (!lv[h]) { lv[h] = a; lc[h] = k; break; } a ^= lv[h]; k ^= lc[h]; }
      if (!a) I.lker[I.nlk++] = k; }
    { int q = 0; for (int h = 0; h < 16; h++) if (lv[h]) I.rowl[q++] = lv[h]; } }
  inline const Info* gi(const Info* const* tb, int X) { const Info* p = tb[X]; if (!p->valid) computeInfo(X, *const_cast<Info*>(p)); return p; }   // full info
  inline const Info* gr(const Info* const* tb, int X) { const Info* p = tb[X]; if (!p->rkok) computeRank(X, *const_cast<Info*>(p)); return p; }   // rank (and u) only
  static inline u32 reduceCol(const Info& I, u32 b, u32& x) { u32 a = b; x = 0; for (int i = 0; i < I.ncb; i++) { int h = 31 - __builtin_clz(I.cb[i]); if ((a >> h) & 1) { a ^= I.cb[i]; x ^= I.cc[i]; } } return a; }
  static inline bool inCol(const Info& I, u32 b, u32& x) { u32 a = b; x = 0; for (int i = 0; i < I.ncb; i++) { int h = 31 - __builtin_clz(I.cb[i]); if ((a >> h) & 1) { a ^= I.cb[i]; x ^= I.cc[i]; } } return a == 0; }
  // phase 1 for product l: tight / reserve-1 functionals and the linear system for v
  // virtual sources from subspaces E (dim>=2): built per node and cached by (E, E0 = E cap ker u)
  struct VKey { int e, e0, kind; }; VKey vkey[64]; int nv; Info vpool[34][64]; int curDepth;
  int stW[3000], stV[3000]; int tw[3000], ntw, s1w[3000], ns1w, tv[3000], ntv;
  void fillStatus(int depth) { ntw = ns1w = ntv = 0; nv = 0; curDepth = depth;
    for (int e = 0; e < NS; e++) { if (SdimV[e] < 2) continue; if (SdimV[e] > DIMMAX) break; if (!subOn[e]) continue; if (!((DIMSET >> SdimV[e]) & 1)) continue;
      int k = kE[e]; int rw = 0, rv = 0; for (int h = 0; h < 16; h++) { rw += RW[e][h] != 0; rv += RV[e][h] != 0; }
      if (k - rw == 0) tw[ntw++] = e; else if (k - rw == 1) s1w[ns1w++] = e;
      if (k - rv == 0) tv[ntv++] = e; } }
  // basis vectors of RW (rows, F2^M) or RV (cols, F2^NB) of subspace e (dim 1: from the info)
  int spaceBasis(const Info* const* tb, int e, bool row, u16* out) { int n = 0;
    if (SdimV[e] == 1) { const Info& I = *gi(tb, SgenV[e]); for (int i = 0; i < I.rk; i++) out[n++] = row ? I.rowl[i] : I.coll[i]; return n; }
    const u16* B = row ? RW[e] : RV[e]; for (int h = 0; h < 16; h++) if (B[h]) out[n++] = B[h]; return n; }
  // Derivation (all conditions are necessary, so the search stays exhaustive).  For a subspace E of functionals with basis X_1..X_s let
  // k_E = number of open products t with u_t|E != 0.  The residual tensor on E has tensor rank <= k_E, so every flattening has rank <= k_E.
  // w-flattening: M_E = stack of Res(X_i) ((s*nb) x m), rank M_E = dim sum_i rowspace Res(X_i).  If rank M_E = k_E, the vectors (u_t|E (x) v_t)
  // are a basis of col(M_E) and the w_t a basis of row(M_E): for a product l with E0 = E cap ker(u_l) and X1 in E \ E0,
  //   x in K = intersection of ker Res(X), X in E0;  v_l = Res(X1) x  (v_l in Res(X1)(K)),  w_l orthogonal to ker M_E,  w_l.x = 1 .
  // Reserve 1 (rank M_E = k_E - 1): rank(M_E + z w^T) <= rank M_E, so z = (u|E (x) v) in col(M_E) or w in row(M_E).
  // v-flattening (kind 1): b in sum_{X in E} col Res(X) and w in Res(X1)^T(K'), K' = (sum_{X in E0} col Res(X))^perp (linear parts only).
  // Dimension 1 is the rule of tsolve4 itself.
  const Info* getVirtual(const Info* const* tb, int e, int uval, int kind) {   // kind 0: w-flatten (full), 1: v-flatten (linear parts only)
    u64 ker = 1ULL; for (int X = 1; X < NX; X++) if (!__builtin_parity(X & uval)) ker |= 1ULL << X;
    u64 mem0 = Smem[e] & ker; auto it = IDX.find(mem0); if (it == IDX.end()) return nullptr; int e0 = it->second;
    for (int i = 0; i < nv; i++) if (vkey[i].e == e && vkey[i].e0 == e0 && vkey[i].kind == kind) return &vpool[curDepth][i];
    if (nv >= 64) return nullptr;
    int X1 = -1; u64 diff = Smem[e] & ~ker; for (int X = 1; X < NX; X++) if ((diff >> X) & 1) { X1 = X; break; }
    if (X1 < 0) return nullptr;
    Info& V = vpool[curDepth][nv]; V.aff = (kind == 0); V.ncb = 0; V.nrk = 0; V.nlk = 0; V.u = kE[e]; V.rk = 0;
    u16 e0b[16]; int ne0 = spaceBasis(tb, e0, kind == 0, e0b);
    int nvar = kind == 0 ? M : NB;                      // space where K lives
    Sys sk; sk.clear(); for (int i = 0; i < ne0; i++) sk.add(e0b[i], 0);
    SolIt gi; gi.init(sk, nvar); int nf = gi.nf; u32 gk[16]; for (int i = 0; i < nf; i++) gk[i] = gi.get(1u << i, nvar);
    // image of K under Res_X1 (kind 0: rows y, result in F2^NB) or Res_X1^T (kind 1: result in F2^M)
    int nout = kind == 0 ? NB : M; const u16* rows = kind == 0 ? Res[X1] : ResT[X1];
    u16 bv[16] = {0}, bc[16] = {0}; int rk = 0;
    for (int i = 0; i < nf; i++) { u32 a = 0; for (int y = 0; y < nout; y++) if (__builtin_parity(rows[y] & gk[i])) a |= 1u << y; u32 kk = gk[i];
      while (a) { int h = 31 - __builtin_clz(a); if (!bv[h]) { bv[h] = a; bc[h] = kk; rk++; break; } a ^= bv[h]; kk ^= bc[h]; }
      if (!a && kind == 0) V.rker[V.nrk++] = kk; }
    if (kind == 0) { for (int h = nout - 1; h >= 0; h--) if (bv[h]) { V.cb[V.ncb] = bv[h]; V.cc[V.ncb] = bc[h]; V.ncb++; }
      Sys sl; sl.clear(); for (int h = 0; h < 16; h++) if (bv[h]) sl.add(bv[h], 0);
      SolIt li; li.init(sl, NB); for (int i = 0; i < li.nf; i++) V.lker[V.nlk++] = (u16)li.get(1u << i, NB); }
    else { // c in span(image): masks = nullspace of image; b in CS(E): masks = nullspace of RV[e]
      Sys sl; sl.clear(); for (int h = 0; h < 16; h++) if (bv[h]) sl.add(bv[h], 0);
      SolIt li; li.init(sl, M); for (int i = 0; i < li.nf; i++) V.rker[V.nrk++] = (u16)li.get(1u << i, M);
      u16 cs[16]; int ncs = spaceBasis(tb, e, false, cs); Sys sb; sb.clear(); for (int i = 0; i < ncs; i++) sb.add(cs[i], 0);
      SolIt bi2; bi2.init(sb, NB); for (int i = 0; i < bi2.nf; i++) V.lker[V.nlk++] = (u16)bi2.get(1u << i, NB); }
    vkey[nv] = {e, e0, kind}; return &vpool[curDepth][nv++]; }
  void prep(const Info* const* tb, int l, TP& t) {
    const u8* xs = XSl[NU[l]]; int n = XSn[NU[l]]; t.nt = 0; t.n1 = 0;
    for (int i = 0; i < n; i++) { int X = xs[i]; const Info* q = gr(tb, X); int s = q->u - q->rk; if (s <= 1) { if (!q->valid) computeInfo(X, *const_cast<Info*>(q)); if (s == 0) t.tI[t.nt++] = q; else t.sI[t.n1++] = q; } }
    if (DIMSET) { u64 bit = 1ULL << NU[l];
      for (int i = 0; i < ntw && t.nt < MAXSRC; i++) if (Sact[tw[i]] & bit) { const Info* V = getVirtual(tb, tw[i], NU[l], 0); if (V) t.tI[t.nt++] = V; }
      for (int i = 0; i < ns1w && t.n1 < MAXSRC; i++) if (Sact[s1w[i]] & bit) { const Info* V = getVirtual(tb, s1w[i], NU[l], 0); if (V) t.sI[t.n1++] = V; }
      if (O_VFLAT) for (int i = 0; i < ntv && t.nt < MAXSRC; i++) if (Sact[tv[i]] & bit) { const Info* V = getVirtual(tb, tv[i], NU[l], 1); if (V) t.tI[t.nt++] = V; } }
    t.kmin = 0; t.kmax = 0xFFFFFFFFu;
    if (GSZ[GRP[l]] > 1) for (int l2 = 0; l2 < R; l2++) if (l2 != l && GRP[l2] == GRP[l] && ((assigned >> l2) & 1)) { u32 k2 = ((u32)B[l2] << 16) | C[l2]; if (l2 < l) t.kmin = max(t.kmin, k2); else t.kmax = min(t.kmax, k2); }
    t.bs.clear(); t.base.clear();
    for (int i = 0; i < t.nt; i++) { const Info& I = *t.tI[i]; for (int k = 0; k < I.nlk; k++) t.bs.add(I.lker[k], 0); for (int k = 0; k < I.nrk; k++) t.base.add(I.rker[k], 0); }
    t.nfb = t.bs.bad ? -1 : NB - t.bs.rank(); }
  // number of candidates (affine solution counts, c=0 included, as tsolve4); stops once the count exceeds cap
  long long countTerm(const Info* const* tb, const TP& t, long long cap, vector<u32>* out) {
    const u32 kmin = t.kmin, kmax = t.kmax; const bool rng = (kmin != 0 || kmax != 0xFFFFFFFFu);
    if (t.nfb < 0) return 0;
    SolIt bi; bi.init(t.bs, NB); long long tot = 0; int nf = bi.nf;
    if (!O_LIN) {
      for (u32 k = 0; k < (1u << nf); k++) { u32 b = bi.get(k, NB); if (!b) continue;
        Sys s = t.base; bool ok = true;
        for (int i = 0; i < t.nt; i++) { if (!t.tI[i]->aff) continue; u32 x; if (!inCol(*t.tI[i], b, x)) { ok = false; break; } s.add(x, 1); if (s.bad) { ok = false; break; } }
        if (!ok) continue;
        for (int i = 0; i < t.n1; i++) { u32 x; if (!inCol(*t.sI[i], b, x)) { const Info& I = *t.sI[i]; for (int k2 = 0; k2 < I.nrk; k2++) s.add(I.rker[k2], 0); if (s.bad) break; } }
        if (s.bad) continue;
        int nfc = M - s.rank(); long long cnt = 1LL << nfc;
        if (out) { SolIt ci; ci.init(s, M); for (u32 q = 0; q < (1u << ci.nf); q++) { u32 c = ci.get(q, M); u32 kk = (b << 16) | c; if (c && kk >= kmin && kk <= kmax) out->push_back(kk); } }
        tot += cnt; if (tot > cap) return tot; }
      return tot; }
    // linearised: b(k) = xor of generators g_i for the bits of k; preimage x and remainder of inCol are F2-linear in b,
    // so they are updated by xor-ing precomputed per-generator values while k counts up (same order of b as above)
    u32 g[16]; static thread_local u16 gx[16][MAXSRC]; static thread_local u16 gr[16][MAXSRC];
    for (int i = 0; i < nf; i++) { g[i] = bi.get(1u << i, NB);
      for (int j = 0; j < t.nt; j++) { u32 x; (void)reduceCol(*t.tI[j], g[i], x); gx[i][j] = (u16)x; }
      for (int j = 0; j < t.n1; j++) { u32 x; gr[i][j] = (u16)reduceCol(*t.sI[j], g[i], x); } }
    u32 b = 0; u16 cx[MAXSRC], cr[MAXSRC]; memset(cx, 0, sizeof cx); memset(cr, 0, sizeof cr);
    for (u32 k = 1; k < (1u << nf); k++) {
      for (u32 fl = k ^ (k - 1); fl; fl &= fl - 1) { int i = __builtin_ctz(fl); b ^= g[i]; for (int j = 0; j < t.nt; j++) cx[j] ^= gx[i][j]; for (int j = 0; j < t.n1; j++) cr[j] ^= gr[i][j]; }
      Sys s = t.base;
      for (int j = 0; j < t.nt; j++) { if (!t.tI[j]->aff) continue; s.add(cx[j], 1); if (s.bad) break; }
      if (s.bad) continue;
      for (int j = 0; j < t.n1; j++) if (cr[j]) { const Info& I = *t.sI[j]; for (int k2 = 0; k2 < I.nrk; k2++) s.add(I.rker[k2], 0); if (s.bad) break; }
      if (s.bad) continue;
      int nfc = M - s.rank(); long long cnt = 1LL << nfc;
      if (O_OC && rng) { u32 lo = (b << 16) | 1, hi = (b << 16) | 0xFFFF; if (hi < kmin || lo > kmax) continue;
        if (lo < kmin || hi > kmax) { cnt = 0; SolIt ci; ci.init(s, M); for (u32 q = 0; q < (1u << ci.nf); q++) { u32 c = ci.get(q, M); u32 kk = (b << 16) | c; if (c && kk >= kmin && kk <= kmax) cnt++; } } }
      if (out) { SolIt ci; ci.init(s, M); for (u32 q = 0; q < (1u << ci.nf); q++) { u32 c = ci.get(q, M); u32 kk = (b << 16) | c; if (c && kk >= kmin && kk <= kmax) out->push_back(kk); } }
      tot += cnt; if (tot > cap) return tot; }
    return tot; }
  void prepRoot() { for (int X = 1; X < NX; X++) { if (u[X] > 0) { if (O_LAZY) { rootpool[X].valid = false; rootpool[X].rkok = false; } else computeInfo(X, rootpool[X]); } else { rootpool[X].u = 0; rootpool[X].rk = 0; rootpool[X].ncb = 0; rootpool[X].valid = true; rootpool[X].rkok = true; } tab[0][X] = &rootpool[X]; } }
  bool timeUp() { return chrono::duration<double>(chrono::steady_clock::now() - tstart).count() > MAXSEC; }
  void dfs(int depth) {
    if (aborted || found) return;
    if (++nodes > maxnodes) { aborted = true; return; }
    if ((nodes & 1023) == 0 && MAXSEC < 1e299 && timeUp()) { aborted = true; return; }
    if (assigned == (R == 32 ? 0xFFFFFFFFu : ((1u << R) - 1))) { found = true; return; }
    const Info* const* tb = tab[depth];
    if (!O_INC && depth > 0) { Info* P = pool[depth - 1]; (void)P; }
    if (!O_INC) { Info* rp = rootpool; for (int X = 1; X < NX; X++) { if (u[X] > 0) { computeInfo(X, rp[X]); } else { rp[X].u = 0; rp[X].rk = 0; rp[X].ncb = 0; rp[X].valid = true; rp[X].rkok = true; } tab[depth][X] = &rp[X]; } }
    if (DIMSET && depth <= SUBDEPTH) { if (!subCheck(tb)) return; if (O_SUBC) fillStatus(depth); else { ntw = ns1w = ntv = 0; nv = 0; } } else { ntw = ns1w = ntv = 0; nv = 0; }
    if (O_KILL && killer > 0) { int kl = -1; for (int l = 0; l < R; l++) if (NU[l] == killer && !((assigned >> l) & 1)) { kl = l; break; }
      if (kl >= 0) { TP kt; prep(tb, kl, kt); if (kt.nfb < 0 || countTerm(tb, kt, 0, nullptr) == 0) return; } }
    TP tp[32]; int ord[32], nord = 0;
    for (int l = 0; l < R; l++) if (!((assigned >> l) & 1)) { prep(tb, l, tp[l]); ord[nord++] = l; }
    for (int i = 0; i < nord; i++) if (tp[ord[i]].nfb < 0) { killer = NU[ord[i]]; return; }      // a product without any candidate
    if (O_ORD) { for (int i = 1; i < nord; i++) { int l = ord[i]; int j = i - 1; while (j >= 0 && (tp[ord[j]].nfb > tp[l].nfb)) { ord[j + 1] = ord[j]; j--; } ord[j + 1] = l; } }
    int best = -1; long long bc = LLONG_MAX; int xstar = -1;
    if (O_INP) { int bu = 99; for (int X = 1; X < NX; X++) { if (u[X] <= 0) continue; const Info* q = gr(tb, X); if (q->u == q->rk && q->u < bu && q->u <= INPMAX) { bu = q->u; xstar = X; } } }
    bool has_uniq = false;
    if (popcnt128(G_STACK[depth]) > 1) { for (int i = 0; i < nord; i++) if ((xstar < 0 || __builtin_parity(NU[ord[i]] & xstar)) && GSZ[GRP[ord[i]]] == 1) { has_uniq = true; break; } }
    for (int i = 0; i < nord; i++) { int l = ord[i]; bool allowed = (xstar < 0 || __builtin_parity(NU[l] & xstar)) && (!has_uniq || GSZ[GRP[l]] == 1);
      long long cap = !allowed ? 0 : (best < 0 ? LLONG_MAX : (l < best ? bc : bc - 1));
      long long c = countTerm(tb, tp[l], cap, nullptr); if (c == 0) { killer = NU[l]; return; }
      if (allowed && c <= cap) { best = l; bc = c; } }
    vector<u32>& cand = candD[depth]; cand.clear(); countTerm(tb, tp[best], LLONG_MAX, &cand);
    int l = best; assigned |= 1u << l; const u8* xs = XSl[NU[l]]; int nx = XSn[NU[l]];
    if (depth + 1 >= MAXR + 2) die("G_STACK depth overflow");
    unsigned __int128 Gcur = G_STACK[depth];
    bool use_sym = (popcnt128(Gcur) > 1 && GSZ[GRP[l]] == 1);
    for (u32 key : cand) { int b = key >> 16, c = key & 0xFFFF;
      if (use_sym) {
        if (b < 0 || b >= 256 || c < 0 || c >= 256) die("SYM index out of range");
        bool is_min = true;
        unsigned __int128 Gnext = 0;
        unsigned __int128 gm = Gcur;
        while (gm) {
          u64 lo64 = (u64)gm;
          int s = lo64 ? __builtin_ctzll(lo64) : (64 + __builtin_ctzll((u64)(gm >> 64)));
          gm &= gm - 1;
          u32 k2 = ((u32)SYM_B[s][b] << 16) | (u32)SYM_C[s][c];
          if (k2 < key) { is_min = false; break; }
          if (k2 == key) Gnext |= ((unsigned __int128)1) << s;
        }
        if (!is_min) continue;
        G_STACK[depth + 1] = Gnext;
      } else {
        G_STACK[depth + 1] = 0;
      }
      if (GSZ[GRP[l]] > 1) { bool bad = false;
        for (int l2 = 0; l2 < R && !bad; l2++) if (l2 != l && GRP[l2] == GRP[l] && ((assigned >> l2) & 1)) { u32 k2 = ((u32)B[l2] << 16) | C[l2]; if ((l2 < l && key < k2) || (l2 > l && key > k2)) bad = true; }
        if (bad) continue; }
      apply(l, b, c);
      bool ok = true;
      if (O_INC) { Info* P = pool[depth]; memcpy(tab[depth + 1], tab[depth], sizeof tab[0]);
        for (int i = 0; i < nx; i++) { tab[depth + 1][xs[i]] = &P[i];
          if (O_LAZY) { P[i].valid = false; P[i].rkok = false; } else { computeInfo(xs[i], P[i]); if (P[i].rk > P[i].u) ok = false; } } }
      else { for (int i = 0; i < nx; i++) if (rankN(Res[xs[i]], NB) > u[xs[i]]) { ok = false; break; } }
      if (ok) { B[l] = b; C[l] = c; dfs(depth + 1); }
      unapply(l, b, c); if (found || aborted) break; }
    assigned &= ~(1u << l); }
};

static Solver* SV;
static void usage() { fprintf(stderr,
  "usage: vs3 [--maxnodes N] [--maxsec S] [--shard k/n] [--opt LIST] [--pad9] [--quiet] tensor cases\n"
  "  tensor: line 'd nb m', then d lines of nb bitmasks over the outputs (d<=6, nb<=16, m<=16)\n"
  "  cases : one case per line, optional 'tag:' then r numbers (left factors, 1..2^d-1, r<=32)\n"
  "  output: one JSON line per case {id,verdict,nodes,sec[,u,v,w]}; verdicts SAT/UNSAT/ABORT; exit 3 on any limit violation\n"
  "  --maxnodes N: ABORT a case after N nodes (never reported as UNSAT); --shard k/n: cases with index mod n = k\n"
  "  --pad9: pad nb, m to 9 like tsolve4 (identical trees incl. SAT; only for nb,m<=9);  --quiet: no case lines\n"
  "  --opt: comma list.  Speed (same trees): noinc noord nolin nolazy nokill.\n"
  "         Pruning: nosub (no dim-2 subspace conditions), sub<dims> e.g. sub23, subd<N> (depth limit, default 1),\n"
  "         nosubc (rank test only), novflat; experimental: oc, inp<N>.  Default: sub2, subd1.\n"); exit(2); }

int main(int argc, char** argv) {
  const char* tfn = nullptr; const char* cfn = nullptr; int shk = 0, shn = 1; bool quiet = false;
  for (int i = 1; i < argc; i++) { string a = argv[i];
    if (a == "--maxnodes") { if (++i >= argc) usage(); MAXNODES = atoll(argv[i]); if (MAXNODES <= 0) die("--maxnodes must be > 0"); }
    else if (a == "--maxsec") { if (++i >= argc) usage(); MAXSEC = atof(argv[i]); }
    else if (a == "--shard") { if (++i >= argc || sscanf(argv[i], "%d/%d", &shk, &shn) != 2 || shn < 1 || shk < 0 || shk >= shn) die("bad --shard (k/n with 0<=k<n)"); }
    else if (a == "--pad9") O_PAD9 = true;
    else if (a == "--quiet") quiet = true;
    else if (a == "--sym") { if (++i >= argc) usage(); loadSym(argv[i]); }
    else if (a == "--opt") { if (++i >= argc) usage(); string s = argv[i]; stringstream ss(s); string t; while (getline(ss, t, ',')) { if (t == "default") {} else if (t == "noinc") O_INC = false; else if (t == "noord") O_ORD = false; else if (t == "nolin") O_LIN = false; else if (t.rfind("inp", 0) == 0) { O_INP = true; INPMAX = t.size() > 3 ? atoi(t.c_str() + 3) : 99; } else if (t == "oc") O_OC = true; else if (t == "nolazy") O_LAZY = false; else if (t == "nokill") O_KILL = false; else if (t == "nosubc") O_SUBC = false; else if (t.rfind("subd", 0) == 0) SUBDEPTH = atoi(t.c_str() + 4); else if (t == "novflat") O_VFLAT = false; else if (t == "nosub") { DIMSET = 0; DIMMAX = 0; } else if (t.rfind("sub", 0) == 0 && t.rfind("subd", 0) != 0 && t != "subc") { DIMSET = 0; DIMMAX = 0; for (char ch : t.substr(3)) { if (ch < '2' || ch > '6') die("bad sub list in %s", t.c_str()); DIMSET |= 1u << (ch - '0'); DIMMAX = max(DIMMAX, ch - '0'); } } else if (!t.empty()) die("unknown option switch '%s'", t.c_str()); } }
    else if (a.size() > 1 && a[0] == '-' && a[1] == '-') die("unknown option %s", a.c_str());
    else if (!tfn) tfn = argv[i]; else if (!cfn) cfn = argv[i]; else usage(); }
  if (!tfn || !cfn) usage();
  // ---- tensor
  { ifstream tf(tfn); if (!tf) die("cannot open tensor file %s", tfn); string line; int d = 0, nb = 0, m = 0;
    if (!getline(tf, line)) die("empty tensor file"); { stringstream ss(line); string extra; if (!(ss >> d >> nb >> m) || (ss >> extra)) die("tensor header must be 'd nb m'"); }
    if (d < 1 || d > MAXD) die("d=%d outside 1..%d", d, MAXD); if (nb < 1 || nb > MAXNB) die("nb=%d outside 1..%d", nb, MAXNB); if (m < 1 || m > MAXM) die("m=%d outside 1..%d", m, MAXM);
    D = d; NBr = nb; Mr = m; memset(Tt, 0, sizeof Tt);
    for (int i = 0; i < d; i++) { if (!getline(tf, line)) die("tensor file has %d rows, expected %d", i, d); stringstream ss(line); long long x; int j = 0;
      while (ss >> x) { if (j >= nb) die("tensor row %d has more than nb=%d entries", i, nb); if (x < 0 || x >= (1LL << m)) die("tensor entry %lld outside 0..2^m-1", x); Tt[i][j++] = (u16)x; }
      if (!ss.eof()) die("tensor row %d has a non-numeric token", i); if (j != nb) die("tensor row %d has %d entries, expected nb=%d", i, j, nb); }
    while (getline(tf, line)) { for (char ch : line) if (!isspace((unsigned char)ch)) die("tensor file has data after the %d rows", d); } }
  NB = NBr; M = Mr; if (O_PAD9) { if (NBr > 9 || Mr > 9) die("--pad9 only for nb,m <= 9"); NB = 9; M = 9; }
  NX = 1 << D;
  for (int X = 1; X < NX; X++) { for (int y = 0; y < 16; y++) { int row = 0; for (int i = 0; i < D; i++) if ((X >> i) & 1) row ^= (y < NBr ? Tt[i][y] : 0); TX[X][y] = row; }
    for (int z = 0; z < 16; z++) { int row = 0; for (int y = 0; y < 16; y++) if ((TX[X][y] >> z) & 1) row |= 1 << y; TXT[X][z] = row; }
    rankTX[X] = rankN(TX[X], 16); }
  for (int uv = 1; uv < NX; uv++) { XSn[uv] = 0; for (int X = 1; X < NX; X++) if (__builtin_parity(uv & X)) XSl[uv][XSn[uv]++] = X; }
  if (NSYM > 0 && (NBr > 8 || Mr > 8 || NB > 8 || M > 8)) die("--sym requires nb,m <= 8");
  if (NSYM > 0 && O_INP) die("--sym incompatible with O_INP");
  if (DIMMAX > D) DIMMAX = D; if (DIMMAX < 2) { DIMSET = 0; DIMMAX = 0; } DIMSET &= (DIMMAX >= 2 ? ((2u << DIMMAX) - 1) : 0); buildSubspaces(); SV = new Solver();
  // ---- cases
  FILE* cf = fopen(cfn, "r"); if (!cf) die("cannot open cases file %s", cfn);
  static char buf[1 << 16]; long long idx = -1, ncase = 0, totnodes = 0; double totsec = 0; long long cnt[3] = {0, 0, 0};
  string out; out.reserve(1 << 20);
  while (fgets(buf, sizeof buf, cf)) { size_t len = strlen(buf); if (len == sizeof buf - 1 && buf[len - 1] != '\n') die("case line too long");
    char* p = buf; while (*p == ' ' || *p == '\t') p++; if (*p == '\n' || *p == '\r' || *p == 0) continue;
    idx++; if (idx % shn != shk) continue;
    string tag; char* colon = strchr(buf, ':'); if (colon) { tag.assign(buf, colon - buf); p = colon + 1; for (char ch : tag) if ((unsigned char)ch < 32 || ch == '"' || ch == '\\') die("case %lld: unsupported character in tag", idx); }
    int v[MAXR + 1]; int R = 0;
    while (true) { while (*p == ' ' || *p == '\t') p++; if (*p == '\n' || *p == '\r' || *p == 0) break; if (*p < '0' || *p > '9') die("case %lld: non-numeric token", idx);
      long long x = 0; while (*p >= '0' && *p <= '9') { x = x * 10 + (*p - '0'); if (x > 1000000) die("case %lld: number too large", idx); p++; }
      if (*p && *p != ' ' && *p != '\t' && *p != '\n' && *p != '\r') die("case %lld: non-numeric token", idx);
      if (R >= MAXR) die("case %lld: more than %d products", idx, MAXR); if (x < 1 || x >= NX) die("case %lld: u=%lld outside 1..%d", idx, x, NX - 1); v[R++] = (int)x; }
    if (R < 1) die("case %lld: no products", idx);
    Solver* S = SV; S->R = R; S->maxnodes = MAXNODES; for (int l = 0; l < R; l++) S->NU[l] = v[l];
    for (int l = 0; l < R; l++) { S->GRP[l] = l; for (int l2 = 0; l2 < l; l2++) if (v[l2] == v[l]) { S->GRP[l] = S->GRP[l2]; break; } }
    for (int l = 0; l < R; l++) S->GSZ[l] = 0; for (int l = 0; l < R; l++) S->GSZ[S->GRP[l]]++;
    auto t0 = chrono::steady_clock::now(); S->tstart = t0;
    int ucnt[64]; memset(ucnt, 0, sizeof ucnt); for (int l = 0; l < R; l++) for (int i = 0; i < XSn[v[l]]; i++) ucnt[XSl[v[l]][i]]++;
    bool pre = true; for (int X = 1; X < NX; X++) if (rankTX[X] > ucnt[X]) { pre = false; break; }
    S->nodes = 0; S->aborted = false; S->found = false;
    if (pre) { S->init(); S->prepRoot(); G_STACK[0] = NSYM ? ((NSYM == 128) ? (~(unsigned __int128)0) : ((((unsigned __int128)1) << NSYM) - 1)) : 0; S->dfs(0); }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    int vd = S->found ? 0 : (S->aborted ? 2 : 1);   // 0 SAT, 1 UNSAT, 2 ABORT
    if (vd == 0) { // verify against the tensor
      bool ok = true; for (int l = 0; l < R; l++) if (S->B[l] <= 0 || S->B[l] >= (1 << NBr) || S->C[l] <= 0 || S->C[l] >= (1 << Mr)) ok = false;
      for (int i = 0; i < D && ok; i++) for (int j = 0; j < NBr && ok; j++) { int s = 0; for (int l = 0; l < R; l++) if (((v[l] >> i) & 1) && ((S->B[l] >> j) & 1)) s ^= S->C[l]; if (s != Tt[i][j]) ok = false; }
      if (!ok) { fprintf(stderr, "vs3 INTERNAL ERROR: case %lld: found scheme does not reproduce the tensor\n", idx); exit(4); } }
    cnt[vd]++; ncase++; totnodes += S->nodes; totsec += dt;
    char tmp[128]; if (colon) { out += "{\"id\":\""; out += tag; out += "\""; } else { snprintf(tmp, sizeof tmp, "{\"id\":%lld", idx); out += tmp; }
    snprintf(tmp, sizeof tmp, ",\"verdict\":\"%s\",\"nodes\":%lld,\"sec\":%.6f", vd == 0 ? "SAT" : (vd == 1 ? "UNSAT" : "ABORT"), S->nodes, dt); out += tmp;
    if (vd == 0) { out += ",\"u\":["; for (int l = 0; l < R; l++) { out += to_string(v[l]); if (l + 1 < R) out += ","; } out += "],\"v\":["; for (int l = 0; l < R; l++) { out += to_string(S->B[l]); if (l + 1 < R) out += ","; } out += "],\"w\":["; for (int l = 0; l < R; l++) { out += to_string(S->C[l]); if (l + 1 < R) out += ","; } out += "]"; }
    out += "}\n"; if (out.size() > (1 << 19)) { if (!quiet) fwrite(out.data(), 1, out.size(), stdout); out.clear(); } }
  if (!quiet) fwrite(out.data(), 1, out.size(), stdout); fclose(cf);
  fprintf(stderr, "vs3 summary: cases %lld SAT %lld UNSAT %lld ABORT %lld nodes %lld sec(sum of case times) %.3f\n", ncase, cnt[0], cnt[1], cnt[2], totnodes, totsec);
  return 0; }
