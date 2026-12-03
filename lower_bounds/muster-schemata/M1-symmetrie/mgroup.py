"""Symmetry group of M(n, l), n < l < 2n - 1, and a brute-force test of it.

Hypothesis H_M: M(n, l) is the restriction of the T_l trace form F(a, b, c) = [x^(l-1)] a b c on
A_l = F_q[x]/x^l to a, b in V = polynomials of degree < n. Every element (alpha, beta, gamma) of the
T_l group with alpha(V) = V and beta(V) = V restricts to a symmetry of M(n, l). The T_l group:
alpha(a) = sigma(p a), beta(b) = sigma(q b), gamma(c) = sigma(h c), sigma(y) = y(s(x)), h = (lambda p q)^-1,
tau(sigma(y)) = tau(lambda y). (Same convention as orbit_invariants.py.)

brute(): all (alpha, beta) in GL_n^2 admitting gamma, by one linear solve in (beta, gamma) per alpha.
"""
from __future__ import annotations

import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import m1lib as L  # noqa: E402


def tl_mul(a, b, l, q):
    c = [0] * l
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y and i + j < l:
                    c[i + j] += x * y
    return tuple(v % q for v in c)


def tl_subst(y, s, l, q):
    r = [0] * l
    p = tuple([1] + [0] * (l - 1))
    for k in range(l):
        if y[k]:
            r = [(a + y[k] * b) % q for a, b in zip(r, p)]
        p = tl_mul(p, s, l, q)
    return tuple(r)


def tl_inv(a, l, q):
    i0 = L.inv_mod(a[0], q)
    b = [i0] + [0] * (l - 1)
    for k in range(1, l):
        s = sum(a[j] * b[k - j] for j in range(1, k + 1))
        b[k] = (-i0 * s) % q
    return tuple(b)


def lam_of(s, l, q):
    """lambda with tau(sigma(y)) = tau(lambda y), tau = coefficient of x^(l-1)."""
    lam = [0] * l
    p = tuple([1] + [0] * (l - 1))
    for k in range(l):
        lam[l - 1 - k] = p[l - 1]
        p = tl_mul(p, s, l, q)
    return tuple(lam)


def mgroup(n: int, l: int, q: int) -> list[dict]:
    """All T_l elements (s, p, q) with alpha(V) = beta(V) = V; p, q up to the common scalar kernel."""
    out = []
    xs = [tuple([0] * k + [1] + [0] * (l - 1 - k)) for k in range(l)]
    for c1 in range(1, q):
        for rest in itertools.product(range(q), repeat=l - 2):
            s = tuple([0, c1] + list(rest))
            sx = [tl_subst(xs[j], s, l, q) for j in range(l)]  # sigma(x^j)
            # p must satisfy (sigma(p x^j))_k = 0 for j < n, n <= k < l; linear in p
            # sigma(p x^j) = sum_m p_m sigma(x^(m+j))
            rows = []
            for j in range(n):
                for k in range(n, l):
                    rows.append([sx[m + j][k] if m + j < l else 0 for m in range(l)])
            basis = L.kernel_basis(rows, l, q) if rows else [tuple(1 if i == m else 0 for i in range(l)) for m in range(l)]
            sols = []
            for co in itertools.product(range(q), repeat=len(basis)):
                p = tuple(sum(c * b[i] for c, b in zip(co, basis)) % q for i in range(l))
                if p[0] == 1:  # unit, normalised (scalar kernel)
                    sols.append(p)
            for p in sols:
                for qq in sols:
                    out.append({"s": s, "p": p, "q": qq})
    return out


def alpha_matrix(s, p, n, l, q):
    """Matrix (rows) of a -> sigma(p a) on V (columns = images of x^j, j < n)."""
    cols = []
    for j in range(n):
        e = tuple([0] * j + [1] + [0] * (l - 1 - j))
        img = tl_subst(tl_mul(p, e, l, q), s, l, q)
        assert all(x == 0 for x in img[n:]), "alpha does not preserve V"
        cols.append(img[:n])
    return tuple(tuple(cols[c][r] for c in range(n)) for r in range(n))


def act_m(cell: L.Cell, terms, g: dict, swap: bool = False):
    """Apply an H_M element to an M (or T) scheme in original coordinates."""
    q, n, l = cell.q, cell.n, cell.out
    s, p, qq = g["s"], g["p"], g["q"]
    lam = lam_of(s, l, q)
    h = tl_inv(tl_mul(lam, tl_mul(p, qq, l, q), l, q), l, q)
    A = alpha_matrix(s, p, n, l, q)
    B = alpha_matrix(s, qq, n, l, q)
    # w_new = lambda h sigma^-1(w): compute sigma^-1 via matrix inverse of sigma on A_l
    xs = [tuple([0] * k + [1] + [0] * (l - 1 - k)) for k in range(l)]
    Sm = [[tl_subst(xs[j], s, l, q)[i] for j in range(l)] for i in range(l)]
    Si = L.mat_inv(Sm, q)
    lh = tl_mul(lam, h, l, q)
    out = []
    for u, v, w in terms:
        if swap:
            u, v = v, u
        un = L.vecmat(u, A, q)
        vn = L.vecmat(v, B, q)
        wn = tl_mul(lh, L.matvec(Si, w, q), l, q)
        out.append((un, vn, wn))
    return out


def kernel_f2(rows, ncol):
    """Kernel basis over F2 with bitmask rows."""
    R = [sum(1 << i for i, x in enumerate(r) if x & 1) for r in rows]
    piv = []
    rk = 0
    for c in range(ncol):
        bit = 1 << c
        p = next((i for i in range(rk, len(R)) if R[i] & bit), None)
        if p is None:
            continue
        R[rk], R[p] = R[p], R[rk]
        for i in range(len(R)):
            if i != rk and R[i] & bit:
                R[i] ^= R[rk]
        piv.append(c)
        rk += 1
    pivset = set(piv)
    basis = []
    for fc in range(ncol):
        if fc in pivset:
            continue
        v = [0] * ncol
        v[fc] = 1
        for r, pc in enumerate(piv):
            if (R[r] >> fc) & 1:
                v[pc] = 1
        basis.append(tuple(v))
    return basis


def brute(n: int, l: int, q: int) -> set:
    cell = L.Cell(q, "M", n, l)
    # mu(e_i, e_j) = target
    G = []
    for ent in itertools.product(range(q), repeat=n * n):
        M = [list(ent[i * n:(i + 1) * n]) for i in range(n)]
        if L.rank_mod(M, q) == n:
            G.append(tuple(tuple(r) for r in M))
    res = set()
    nb, ng = n * n, l * l
    for A in G:
        acol = [tuple(A[r][c] for r in range(n)) for c in range(n)]
        # mu(alpha e_i, e_j') as vector of length l
        mu_ai = [[[0] * l for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for jp in range(n):
                vec = [0] * l
                for r in range(n):
                    if acol[i][r] and r + jp < l:
                        vec[r + jp] = (vec[r + jp] + acol[i][r]) % q
                mu_ai[i][jp] = vec
        # unknowns: beta[j'][j] (index j'*n + j), gamma[r][k] (index nb + r*l + k)
        rows = []
        for i in range(n):
            for j in range(n):
                for r in range(l):
                    row = [0] * (nb + ng)
                    k = i + j
                    if k < l:
                        row[nb + r * l + k] = 1
                    for jp in range(n):
                        c = mu_ai[i][jp][r]
                        if c:
                            row[jp * n + j] = (row[jp * n + j] - c) % q
                    rows.append(row)
        basis = kernel_f2(rows, nb + ng) if q == 2 else L.kernel_basis(rows, nb + ng, q)
        for co in itertools.product(range(q), repeat=len(basis)):
            x = [sum(c * b[i] for c, b in zip(co, basis)) % q for i in range(nb + ng)]
            Bm = [[x[jp * n + j] for j in range(n)] for jp in range(n)]
            Gm = [[x[nb + r * l + k] for k in range(l)] for r in range(l)]
            if L.rank_mod(Bm, q) == n and L.rank_mod(Gm, q) == l:
                res.add((A, tuple(tuple(r) for r in Bm)))
    return res


def generated(n: int, l: int, q: int) -> set:
    res = set()
    for g in mgroup(n, l, q):
        A = alpha_matrix(g["s"], g["p"], n, l, q)
        B = alpha_matrix(g["s"], g["q"], n, l, q)
        for c1 in range(1, q):
            for c2 in range(1, q):
                res.add((tuple(tuple((c1 * x) % q for x in r) for r in A),
                         tuple(tuple((c2 * x) % q for x in r) for r in B)))
    return res


if __name__ == "__main__":
    import time
    for n, l, q in [(3, 4, 2), (4, 5, 2), (4, 6, 2), (3, 4, 3), (4, 4, 2), (3, 3, 3)]:
        t = time.time()
        b = brute(n, l, q)
        g = generated(n, l, q)
        print(f"F{q}:M{n}_{l}", "brute", len(b), "H_M", len(g), "equal sets", b == g,
              round(time.time() - t, 1), "s", flush=True)
