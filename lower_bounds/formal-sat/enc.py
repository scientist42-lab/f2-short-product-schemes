"""SAT encoding of "tensor has a rank-r scheme over F2" with implied constraints only (own implementation).

Beyond the tensor (Brent) equations the file adds only statements that hold for EVERY valid scheme of length r:
  (R) weight: #{t : x_t.a = 1} >= rank of the slice of a, on all three sides (u, v, w);
  (F) tight forcing: if that count equals the rank d, the slice is a sum of d rank-one terms, so the other two
      factors of each active term lie in the row and column space of the slice;
and one relabelling that every scheme admits:
  (L) terms sorted by the bit string (u_t, v_t, w_t).
A change of basis on the three sides (invertible matrices) does not change the rank.
"""
import argparse, json, os, random, subprocess, sys, time

def par(x): return bin(x).count("1") & 1

T_, F_ = "T", "F"
class CNF:
    def __init__(self): self.n = 0; self.cl = []
    def new(self): self.n += 1; return self.n
    def add(self, *lits):
        out = []
        for l in lits:
            if l == T_: return
            if l == F_: continue
            out.append(l)
        self.cl.append(out)
    @staticmethod
    def neg(a): return F_ if a == T_ else T_ if a == F_ else -a
    def xor2(self, a, b):
        if a == F_: return b
        if b == F_: return a
        if a == T_: return self.neg(b)
        if b == T_: return self.neg(a)
        y = self.new(); self.add(-a, -b, -y); self.add(a, b, -y); self.add(a, -b, y); self.add(-a, b, y); return y
    def and2(self, a, b):
        if a == F_ or b == F_: return F_
        if a == T_: return b
        if b == T_: return a
        y = self.new(); self.add(-a, -b, y); self.add(a, -y); self.add(b, -y); return y
    def or2(self, a, b):
        if a == T_ or b == T_: return T_
        if a == F_: return b
        if b == F_: return a
        y = self.new(); self.add(a, b, -y); self.add(-a, y); self.add(-b, y); return y
    def write(self, path, extra=()):
        with open(path, "w") as fh:
            fh.write(f"p cnf {self.n} {len(self.cl) + len(extra)}\n")
            for c in self.cl: fh.write(" ".join(map(str, c)) + " 0\n")
            for c in extra: fh.write(" ".join(map(str, c)) + " 0\n")

# ---------- tensors: T[i][j] = bitmask over outputs k ----------
def tensor(fam, n, l=None):
    if fam == "C": return [[1 << ((i + j) % n) for j in range(n)] for i in range(n)], n
    m = {"P": 2 * n - 1, "T": n}.get(fam) or l
    return [[(1 << (i + j)) if i + j < m else 0 for j in range(n)] for i in range(n)], m
def rank_rows(rows):
    rows = list(rows); rk = 0
    for bit in range(max([r.bit_length() for r in rows] + [0])):
        p = next((i for i in range(rk, len(rows)) if rows[i] >> bit & 1), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i] >> bit & 1: rows[i] ^= rows[rk]
        rk += 1
    return rk
def solve_cols(cols, target):
    """x with XOR_{i in x} cols[i] = target (cols linearly independent), by brute force over 2^len(cols)."""
    for x in range(1 << len(cols)):
        s = 0
        for i in range(len(cols)):
            if x >> i & 1: s ^= cols[i]
        if s == target: return x
    raise ValueError("not in span")
def change_basis(T, m, Ba, Bb, Bc):
    """New tensor in coordinates a = Ba a', b = Bb b', c = Bc c' (columns as bitmasks, each set a basis)."""
    assert rank_rows(Ba) == len(T) == len(Ba) and rank_rows(Bb) == len(T[0]) == len(Bb) and rank_rows(Bc) == m == len(Bc)
    out = []
    for ca in Ba:
        row = []
        for cb in Bb:
            c = 0
            for i in range(len(T)):
                if ca >> i & 1:
                    for j in range(len(T[0])):
                        if cb >> j & 1: c ^= T[i][j]
            row.append(solve_cols(Bc, c))
        out.append(row)
    return out
def crt_basis(n):
    """Basis of F2[x]/(x^n - 1) adapted to its primitive idempotents (blocks of the ring)."""
    def mul(a, b):
        c = 0
        for i in range(n):
            if a >> i & 1:
                for j in range(n):
                    if b >> j & 1: c ^= 1 << ((i + j) % n)
        return c
    idem = [e for e in range(1, 1 << n) if mul(e, e) == e]
    prim = [e for e in idem if not any(f != e and mul(e, f) == f for f in idem)]
    basis = []
    for e in prim:
        blk = []
        for a in range(1, 1 << n):
            x = mul(e, a)
            if x and rank_rows(blk + [x]) > len(blk): blk.append(x)
        basis += blk
    assert rank_rows(basis) == n == len(basis)
    return basis

# ---------- encoding ----------
def build(T, m, r, rw=True, force=True, lex=True):
    na, nb = len(T), len(T[0]); cnf = CNF()
    U = [[cnf.new() for _ in range(na)] for _ in range(r)]
    V = [[cnf.new() for _ in range(nb)] for _ in range(r)]
    W = [[cnf.new() for _ in range(m)] for _ in range(r)]
    for i in range(na):                                    # tensor equations
        for j in range(nb):
            p = [cnf.and2(U[t][i], V[t][j]) for t in range(r)]
            for k in range(m):
                acc = F_
                for t in range(r): acc = cnf.xor2(acc, cnf.and2(p[t], W[t][k]))
                cnf.add(acc if T[i][j] >> k & 1 else cnf.neg(acc))
    if lex:
        for t in range(r - 1):
            x = U[t] + V[t] + W[t]; y = U[t + 1] + V[t + 1] + W[t + 1]; eq = T_
            for a, b in zip(x, y):
                cnf.add(cnf.neg(eq), -a, b)
                nxt = cnf.new(); cnf.add(cnf.neg(eq), a, b, nxt); cnf.add(cnf.neg(eq), -a, -b, nxt); eq = nxt
    if rw:
        def parities(base, n):
            out = []
            for t in range(r):
                P = [F_] * (1 << n)
                for x in range(1, 1 << n):
                    low = (x & -x).bit_length() - 1; P[x] = cnf.xor2(P[x & (x - 1)], base[t][low])
                out.append(P)
            return out
        PU, PV, PW = parities(U, na), parities(V, nb), parities(W, m)
        def side(PX, nx, slice_rows, PY, ny, PZ, nz):
            for x in range(1, 1 << nx):
                rows = slice_rows(x); d = rank_rows(rows)
                if d == 0: continue
                # s[j] = "at least j of the first i terms are active", exact in both directions
                s = [T_] + [F_] * (d + 1)
                for t in range(r):
                    s = [T_] + [cnf.or2(s[j], cnf.and2(PX[t][x], s[j - 1])) for j in range(1, d + 2)]
                cnf.add(s[d])
                if not force or s[d + 1] == T_: continue
                ky = [y for y in range(1, 1 << ny) if not xor_rows(rows, y)]
                kz = [z for z in range(1, 1 << nz) if all(not par(rw_ & z) for rw_ in rows)]
                for t in range(r):
                    for y in ky: cnf.add(s[d + 1], cnf.neg(PX[t][x]), cnf.neg(PY[t][y]))
                    for z in kz: cnf.add(s[d + 1], cnf.neg(PX[t][x]), cnf.neg(PZ[t][z]))
        def xor_rows(rows, y):
            acc = 0
            for i, rw_ in enumerate(rows):
                if y >> i & 1: acc ^= rw_
            return acc
        def comb(vecs, x):
            acc = 0
            for i, v in enumerate(vecs):
                if x >> i & 1: acc ^= v
            return acc
        # u side: rows indexed by j, bits by k
        side(PU, na, lambda a: [comb([T[i][j] for i in range(na)], a) for j in range(nb)], PV, nb, PW, m)
        # v side: rows indexed by i, bits by k
        side(PV, nb, lambda b: [comb(T[i], b) for i in range(na)], PU, na, PW, m)
        # w side: rows indexed by i, bits by j
        side(PW, m, lambda c: [sum(par(T[i][j] & c) << j for j in range(nb)) for i in range(na)], PU, na, PV, nb)
    return cnf, U, V, W

def valid(T, m, u, v, w):
    for i in range(len(T)):
        for j in range(len(T[0])):
            acc = 0
            for t in range(len(u)):
                if u[t] >> i & 1 and v[t] >> j & 1: acc ^= w[t]
            if acc != T[i][j]: return False
    return True
def run(path, cap, solver="cadical", proof=None):
    cmd = ["nice", "-n", "19", "cadical", "-t", str(cap), path] if solver == "cadical" else \
          ["nice", "-n", "19", "cryptominisat5", "--verb", "0", "--threads", "1", "--maxtime", str(cap), path]
    if proof: cmd = ["nice", "-n", "19", "cadical", "--lrat", "--no-binary", "-t", str(cap), path, proof]
    t0 = time.time(); out = subprocess.run(cmd, capture_output=True, text=True).stdout; wall = time.time() - t0
    st = "SAT" if "s SATISFIABLE" in out else "UNSAT" if "s UNSATISFIABLE" in out else "UNKNOWN"
    model = set()
    if st == "SAT":
        for line in out.splitlines():
            if line.startswith("v "): model |= {int(x) for x in line[2:].split() if int(x) > 0}
    return st, wall, model
def to_basis(vecs_u, vecs_v, vecs_w, Ba, Bb, Bc):
    """Scheme in old coordinates -> new coordinates: u' = Ba^T u, v' = Bb^T v, w' = Bc^-1 w."""
    u = [sum(par(col & x) << i for i, col in enumerate(Ba)) for x in vecs_u]
    v = [sum(par(col & x) << i for i, col in enumerate(Bb)) for x in vecs_v]
    w = [solve_cols(Bc, x) for x in vecs_w]
    return u, v, w

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("fam"); ap.add_argument("n", type=int); ap.add_argument("r", type=int)
    ap.add_argument("--l", type=int); ap.add_argument("--cap", type=int, default=600)
    ap.add_argument("--basis", default="mono"); ap.add_argument("--norw", action="store_true")
    ap.add_argument("--noforce", action="store_true"); ap.add_argument("--nolex", action="store_true")
    ap.add_argument("--solver", default="cadical"); ap.add_argument("--inject", help="scheme json to plant (must stay SAT)")
    ap.add_argument("--variants", type=int, default=0); ap.add_argument("--out", default="cnf"); ap.add_argument("--proof", action="store_true")
    a = ap.parse_args()
    T0, m = tensor(a.fam, a.n, a.l); n = a.n
    Ba = Bb = Bc = [1 << i for i in range(n)] if a.basis == "mono" else crt_basis(n)
    if a.basis != "mono": assert a.fam == "C"
    if len(Bc) != m: Bc = [1 << i for i in range(m)]
    T = change_basis(T0, m, Ba, Bb, Bc) if a.basis != "mono" else T0
    cnf, U, V, W = build(T, m, a.r, rw=not a.norw, force=not a.noforce, lex=not a.nolex)
    os.makedirs(a.out, exist_ok=True)
    tag = f"{a.fam}{n}{'_' + str(a.l) if a.l else ''}_r{a.r}_{a.basis}{'_norw' if a.norw else ''}{'_noforce' if a.noforce else ''}{'_nolex' if a.nolex else ''}"
    path = os.path.join(a.out, tag + ".cnf")
    if a.inject:
        d = json.load(open(a.inject)); bits = lambda rows: [sum((x & 1) << i for i, x in enumerate(row)) for row in rows]
        u0, v0, w0 = bits(d["u"]), bits(d["v"]), bits(d["w"]); assert valid(T0, m, u0, v0, w0), "planted scheme invalid"
        rng = random.Random(1); ok = 0; tot = 0
        def mulmat(g):                                     # matrix of b -> g*b in the algebra (columns), only T and C
            return [sum((T0[i][j] if g >> i & 1 else 0) for i in range(0)) for j in range(0)]
        def amul(x, y):
            c = 0
            for i in range(n):
                if x >> i & 1:
                    for j in range(n):
                        if y >> j & 1: c ^= T0[i][j]
            return c
        units = [g for g in range(1, 1 << n) if rank_rows([amul(g, 1 << j) for j in range(n)]) == n] if m == n else []
        for var in range(a.variants + 1):
            u1, v1, w1 = u0[:], v0[:], w0[:]
            if var and units:
                g, h = rng.choice(units), rng.choice(units)
                ginv = next(x for x in units if amul(amul(g, h), x) == amul(1, 1) and True) if False else None
                one = next(e for e in units if all(amul(e, 1 << j) == 1 << j for j in range(n)))
                ghinv = next(x for x in units if amul(amul(g, h), x) == one)
                # sum_t (u_t . g a)(v_t . h b) (gh)^-1 w_t = a b
                u1 = [sum(par(x & amul(g, 1 << i)) << i for i in range(n)) for x in u0]
                v1 = [sum(par(x & amul(h, 1 << i)) << i for i in range(n)) for x in v0]
                w1 = [amul(ghinv, x) for x in w0]
                if var % 2: u1, v1 = v1, u1
                assert valid(T0, m, u1, v1, w1)
            u2, v2, w2 = to_basis(u1, v1, w1, Ba, Bb, Bc); assert valid(T, m, u2, v2, w2)
            rows = sorted(zip(u2, v2, w2), key=lambda x: [x[0] >> i & 1 for i in range(n)] + [x[1] >> i & 1 for i in range(n)] + [x[2] >> i & 1 for i in range(m)])
            rows = [(0, 0, 0)] * (a.r - len(rows)) + rows
            extra = []
            for t, (x, y, z) in enumerate(rows):
                extra += [[U[t][i] if x >> i & 1 else -U[t][i]] for i in range(n)]
                extra += [[V[t][i] if y >> i & 1 else -V[t][i]] for i in range(n)]
                extra += [[W[t][i] if z >> i & 1 else -W[t][i]] for i in range(m)]
            cnf.write(path + ".inj", extra); st, wall, _ = run(path + ".inj", 60); tot += 1; ok += st == "SAT"
        print(json.dumps({"tag": tag, "inject": os.path.basename(a.inject), "planted_variants": tot, "accepted": ok})); sys.exit(0 if ok == tot else 1)
    cnf.write(path)
    st, wall, model = run(path, a.cap, a.solver, proof=path + ".lrat" if a.proof else None)
    res = {"tag": tag, "solver": a.solver, "vars": cnf.n, "clauses": len(cnf.cl), "status": st, "wall_s": round(wall, 2), "cap": a.cap}
    if st == "SAT":
        dec = lambda M: [sum((1 << i) for i, x in enumerate(row) if x in model) for row in M]
        res["model_valid"] = valid(T, m, dec(U), dec(V), dec(W))
    print(json.dumps(res), flush=True)
    open(os.path.join(a.out, "runs.jsonl"), "a").write(json.dumps(res) + "\n")
