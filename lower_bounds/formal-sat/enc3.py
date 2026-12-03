"""SAT encoding of "tensor has a rank-r scheme over F3" (own implementation, F3 version of enc.py).

An F3 value is a pair of literals (p, n): p = value is 1, n = value is 2, never both.
Beyond the tensor equations the formula adds only statements that hold for every valid scheme of length r:
  (R) weight: #{t : x_t.a != 0} >= rank of the slice of a, on all three sides (u, v, w);
  (F) tight forcing: if that count equals the rank d, the other two factors of each active term lie in the column
      and row space of the slice;
and relabellings that every scheme admits:
  (S) signs: (u, v, w) -> (-u, -v, w) and (-u, v, -w) leave a term unchanged, so the first nonzero coordinate of
      u_t and of v_t may be taken as 1;
  (L) terms sorted by the literal string (u_t, v_t, w_t).
A tensor is a list T[i][j] = list of m values in {0, 1, 2}.
"""
import argparse, itertools, json, os, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import enc as E
T_, F_ = E.T_, E.F_
ZERO = (F_, F_)


def neg3(x): return (x[1], x[0])
def nz(cnf, x): return cnf.or2(x[0], x[1])
def mul3(cnf, a, b):
    return (cnf.or2(cnf.and2(a[0], b[0]), cnf.and2(a[1], b[1])), cnf.or2(cnf.and2(a[0], b[1]), cnf.and2(a[1], b[0])))
def add3(cnf, a, b):
    if a == ZERO: return b
    if b == ZERO: return a
    p, n = cnf.new(), cnf.new()
    def prem(x, i):          # literals that are false exactly when x == i
        return [x[0], x[1]] if i == 0 else [cnf.neg(x[0])] if i == 1 else [cnf.neg(x[1])]
    for i in range(3):
        for j in range(3):
            s = (i + j) % 3; pre = prem(a, i) + prem(b, j)
            cnf.add(*pre, p if s == 1 else -p)
            cnf.add(*pre, n if s == 2 else -n)
    return (p, n)


# ---------- tensors ----------
def tensor3(fam, n, l=None):
    m = {"P": 2 * n - 1, "T": n, "C": n, "Cneg": n}.get(fam) or l
    T = [[[0] * m for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            k = i + j
            if fam in ("P", "T", "M"):
                if k < m: T[i][j][k] = 1
            elif fam == "C": T[i][j][k % n] = 1
            elif fam == "Cneg": T[i][j][k % n] = 1 if k < n else 2
    return T, m
def restrict(T, A, B):
    """Tensor on the subspaces spanned by the rows of A and of B (vectors over F3)."""
    m = len(T[0][0])
    return [[[sum(x[p] * y[q] * T[p][q][k] for p in range(len(T)) for q in range(len(T[0]))) % 3 for k in range(m)] for y in B] for x in A]
def rank3(rows):
    rows = [list(r) for r in rows if any(r)]; rk = 0
    ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        p = next((i for i in range(rk, len(rows)) if rows[i][c] % 3), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]
        inv = 1 if rows[rk][c] % 3 == 1 else 2
        rows[rk] = [(inv * x) % 3 for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % 3:
                f = rows[i][c]; rows[i] = [(x - f * y) % 3 for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
def canon(n):
    """All nonzero vectors of F3^n whose highest nonzero coordinate is 1 (one per sign class), as digit tuples."""
    out = []
    for x in itertools.product(range(3), repeat=n):
        nzs = [i for i in range(n) if x[i]]
        if nzs and x[nzs[-1]] == 1: out.append(x)
    return out


# ---------- encoding ----------
def build(T, r, rw=True, force=True, lex=True, signs=True):
    na, nb, m = len(T), len(T[0]), len(T[0][0]); cnf = E.CNF()
    def fresh(k):
        out = []
        for _ in range(k):
            p, n = cnf.new(), cnf.new(); cnf.add(-p, -n); out.append((p, n))
        return out
    U = [fresh(na) for _ in range(r)]; V = [fresh(nb) for _ in range(r)]; W = [fresh(m) for _ in range(r)]
    for i in range(na):                                    # tensor equations
        for j in range(nb):
            q = [mul3(cnf, U[t][i], V[t][j]) for t in range(r)]
            for k in range(m):
                acc = ZERO
                for t in range(r): acc = add3(cnf, acc, mul3(cnf, q[t], W[t][k]))
                c = T[i][j][k] % 3
                cnf.add(acc[0] if c == 1 else cnf.neg(acc[0])); cnf.add(acc[1] if c == 2 else cnf.neg(acc[1]))
    if signs:
        for t in range(r):
            for X in (U[t], V[t]):
                for i in range(len(X)):
                    cnf.add(-X[i][1], *[l for x in X[:i] for l in x])
    if lex:
        flat = lambda t: [l for x in U[t] + V[t] + W[t] for l in x]
        for t in range(r - 1):
            x, y = flat(t), flat(t + 1); eq = T_
            for a, b in zip(x, y):
                cnf.add(cnf.neg(eq), -a, b)
                nxt = cnf.new(); cnf.add(cnf.neg(eq), a, b, nxt); cnf.add(cnf.neg(eq), -a, -b, nxt); eq = nxt
    if rw:
        def dots(base, n):
            """D[t][x] = x . base[t] for every canonical x (and the prefixes needed), sharing prefixes."""
            reps = canon(n); out = []
            for t in range(r):
                D = {tuple([0] * n): ZERO}
                for x in sorted(reps, key=lambda x: sum(1 for d in x if d)):
                    low = next(i for i in range(n) if x[i]); prev = list(x); prev[low] = 0
                    term = base[t][low] if x[low] == 1 else neg3(base[t][low])
                    D[x] = add3(cnf, D[tuple(prev)], term)
                out.append({x: nz(cnf, D[x]) for x in reps})
            return reps, out
        RU, AU = dots(U, na); RV, AV = dots(V, nb); RW, AW = dots(W, m)
        def side(RX, AX, slice_of, RY, AY, RZ, AZ):
            for x in RX:
                M = slice_of(x); d = rank3(M)
                if d == 0: continue
                s = [T_] + [F_] * (d + 1)
                for t in range(r):
                    s = [T_] + [cnf.or2(s[j], cnf.and2(AX[t][x], s[j - 1])) for j in range(1, d + 2)]
                cnf.add(s[d])
                if not force or s[d + 1] == T_: continue
                ny, nzc = len(M), len(M[0])
                ky = [y for y in RY if not any(sum(y[i] * M[i][c] for i in range(ny)) % 3 for c in range(nzc))]
                kz = [z for z in RZ if not any(sum(M[i][c] * z[c] for c in range(nzc)) % 3 for i in range(ny))]
                for t in range(r):
                    for y in ky: cnf.add(s[d + 1], cnf.neg(AX[t][x]), cnf.neg(AY[t][y]))
                    for z in kz: cnf.add(s[d + 1], cnf.neg(AX[t][x]), cnf.neg(AZ[t][z]))
        side(RU, AU, lambda a: [[sum(a[i] * T[i][j][k] for i in range(na)) % 3 for k in range(m)] for j in range(nb)], RV, AV, RW, AW)
        side(RV, AV, lambda b: [[sum(b[j] * T[i][j][k] for j in range(nb)) % 3 for k in range(m)] for i in range(na)], RU, AU, RW, AW)
        side(RW, AW, lambda c: [[sum(c[k] * T[i][j][k] for k in range(m)) % 3 for j in range(nb)] for i in range(na)], RU, AU, RV, AV)
    return cnf, U, V, W


def valid(T, terms):
    na, nb, m = len(T), len(T[0]), len(T[0][0])
    return all(sum(u[i] * v[j] * w[k] for u, v, w in terms) % 3 == T[i][j][k] % 3 for i in range(na) for j in range(nb) for k in range(m))
def decode(model, U, V, W):
    val = lambda x: 1 if x[0] in model else 2 if x[1] in model else 0
    return [(tuple(val(x) for x in U[t]), tuple(val(x) for x in V[t]), tuple(val(x) for x in W[t])) for t in range(len(U))]
def normal(terms):
    """Sign-normalise every term and sort by the literal string used in (L)."""
    out = []
    for u, v, w in terms:
        su = next((x for x in u if x), 1); sv = next((x for x in v if x), 1)
        u = tuple((su * x) % 3 for x in u); v = tuple((sv * x) % 3 for x in v); w = tuple((su * sv * x) % 3 for x in w)
        out.append((u, v, w))
    bits = lambda t: [b for x in t[0] + t[1] + t[2] for b in (int(x == 1), int(x == 2))]
    return sorted(out, key=bits)
def units(terms, U, V, W):
    ex = []
    for t, (u, v, w) in enumerate(terms):
        for X, x in ((U[t], u), (V[t], v), (W[t], w)):
            for lit, val in zip(X, x):
                ex.append([lit[0] if val == 1 else -lit[0]]); ex.append([lit[1] if val == 2 else -lit[1]])
    return ex


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("fam"); ap.add_argument("n", type=int); ap.add_argument("r", type=int)
    ap.add_argument("--l", type=int); ap.add_argument("--cap", type=int, default=600); ap.add_argument("--out", default="work3")
    ap.add_argument("--norw", action="store_true"); ap.add_argument("--noforce", action="store_true")
    a = ap.parse_args()
    T, m = tensor3(a.fam, a.n, a.l); os.makedirs(a.out, exist_ok=True)
    cnf, U, V, W = build(T, a.r, rw=not a.norw, force=not a.noforce)
    path = os.path.join(a.out, f"F3_{a.fam}{a.n}{'_' + str(a.l) if a.l else ''}_r{a.r}.cnf"); cnf.write(path)
    st, wall, model = E.run(path, a.cap)
    rec = {"cell": f"F3:{a.fam}{a.n}{'_' + str(a.l) if a.l else ''}", "r": a.r, "vars": cnf.n, "clauses": len(cnf.cl), "status": st, "wall_s": round(wall, 2)}
    if st == "SAT": rec["model_valid"] = valid(T, decode(model, U, V, W))
    print(json.dumps(rec), flush=True)
