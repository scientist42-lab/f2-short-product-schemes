"""M1 symmetry library for bilinear polynomial-product schemes over F2 and F3.

Cells: P_n (full product, 2n-1 outputs), T_n (mod x^n), C_n (mod x^n - 1), Cneg_n (mod x^n + 1),
M(n, l) (first l coefficients of the full product). A scheme is a list of terms (u, v, w):
u, v functionals on coefficient vectors of length n, w a vector of output length;
c = sum_t (u_t . a)(v_t . b) w_t.

Symmetry groups used here (derivation in the notes file M1-symmetrie.md):

* T, C, Cneg: A = F_q[x]/(f), f = x^n, x^n - 1, x^n + 1, with trace tau = coefficient of x^(n-1)
  (T) or of x^0 (C, Cneg). In dual coordinates (x_t, y_t, z_t) with u_t(a) = tau(x_t a),
  v_t(b) = tau(y_t b) and z_t = w_t a scheme is a decomposition tau(abc) = sum tau(x a) tau(y b) tau(z c).
  Group: slot permutations (S3, tau(abc) is symmetric), ring automorphisms sigma (all of them,
  enumerated by brute force), and units P, Q, H with P Q H = sigma(mu)^(-2), where
  tau(sigma(y)) = tau(mu y). Action (x, y, z) -> (P sigma(x), Q sigma(y), H sigma(z)).
* P: PGL2(F_q) substitutions a(x) -> (gx + d)^(n-1) a((ax + b)/(gx + d)) on both inputs, the
  matching substitution on the output (degree 2n-2), and the swap u <-> v.
* M(n, l): the subgroup of PGL2 fixing 0 (b = 0) survives, because its output matrix is lower
  triangular and keeps the ideal (x^l); plus the swap.
* Over F3 every term is a rank-one tensor: u, v are normalised to first nonzero entry 1 and w
  absorbs the scalar before term sets are compared (kernel of scalar triples removed).
"""
from __future__ import annotations

import itertools
import json
import re
from collections import Counter
from functools import lru_cache
from pathlib import Path

Vec = tuple[int, ...]
Term = tuple[Vec, Vec, Vec]


# ----------------------------------------------------------------------------- cells, loading


class Cell:
    """A product cell over F_q."""

    def __init__(self, q: int, fam: str, n: int, l: int | None = None) -> None:
        self.q, self.fam, self.n = q, fam, n
        if fam == "P":
            self.out = 2 * n - 1
        elif fam == "M":
            assert l is not None
            self.out = l
        else:
            self.out = n
        self.l = l if fam == "M" else None

    @property
    def name(self) -> str:
        if self.fam == "M":
            return f"M{self.n}_{self.l}"
        return f"{self.fam}{self.n}"

    @property
    def full(self) -> str:
        return f"F{self.q}:{self.name}"

    def target(self, i: int, j: int) -> list[int]:
        """Output vector of x^i * x^j."""
        q, n, out = self.q, self.n, self.out
        t = [0] * out
        k = i + j
        if self.fam in ("P", "T", "M"):
            if k < out:
                t[k] = 1
        elif self.fam == "C":
            t[k % n] = 1
        elif self.fam == "Cneg":
            if k < n:
                t[k] = 1
            else:
                t[k - n] = q - 1
        return t


def parse_problem(s: str) -> tuple[str, int, int | None]:
    m = re.fullmatch(r"M(\d+)_(\d+)", s)
    if m:
        return "M", int(m.group(1)), int(m.group(2))
    m = re.fullmatch(r"(Cneg|P|T|C)(\d+)", s)
    if m:
        return m.group(1), int(m.group(2)), None
    raise ValueError(f"unknown problem {s!r}")


class Scheme:
    def __init__(self, cell: Cell, terms: list[Term], path: str = "", tag: str = "") -> None:
        self.cell, self.terms, self.path, self.tag = cell, terms, path, tag

    @property
    def rank(self) -> int:
        return len(self.terms)


def _vec(row, q: int) -> Vec:
    return tuple(int(x) % q for x in row)


def _bits(x: int, length: int) -> Vec:
    return tuple((x >> i) & 1 for i in range(length))


def load(path: str | Path, cellname: str | None = None, tag: str = "") -> Scheme:
    """Load held JSON, problem JSON or the F2 txt format (rank line, then 'u v w' bitmasks)."""
    path = Path(path)
    if path.suffix == ".txt":
        if cellname is None:
            m = re.search(r"(?<![A-Za-z0-9])(M\d+_\d+|T\d+)(?![0-9])", path.name)
            if not m:
                raise ValueError(f"no cell in {path}")
            cellname = m.group(1)
        fam, n, l = parse_problem(cellname)
        cell = Cell(2, fam, n, l)
        lines = [ln for ln in path.read_text().split("\n") if ln.strip()]
        rank = int(lines[0])
        rows = [tuple(int(x) for x in ln.split()) for ln in lines[1:]]
        if len(rows) != rank:
            raise ValueError(f"{path}: rank {rank} vs {len(rows)} rows")
        terms = [(_bits(a, n), _bits(b, n), _bits(c, cell.out)) for a, b, c in rows]
        return Scheme(cell, terms, str(path), tag)
    d = json.loads(path.read_text())
    if "family" in d:
        q, fam, n, l = int(d["field"]), d["family"], int(d["n"]), d.get("l")
    else:
        fam, n, l = parse_problem(str(d["problem"]))
        q = int(d.get("field", 2))
    cell = Cell(q, fam, n, l)
    terms = [(_vec(a, q), _vec(b, q), _vec(c, q)) for a, b, c in zip(d["u"], d["v"], d["w"], strict=True)]
    for u, v, w in terms:
        if len(u) != n or len(v) != n or len(w) != cell.out:
            raise ValueError(f"{path}: wrong vector length")
    return Scheme(cell, terms, str(path), tag)


def to_json(s: Scheme) -> dict:
    c = s.cell
    return {"field": c.q, "family": c.fam, "n": c.n, "l": c.l, "rank": s.rank,
            "u": [list(t[0]) for t in s.terms], "v": [list(t[1]) for t in s.terms],
            "w": [list(t[2]) for t in s.terms]}


def check(cell: Cell, terms: list[Term]) -> bool:
    """Exact full-tensor test: sum_t u_t[i] v_t[j] w_t[k] == T[i][j][k] mod q for all i, j, k."""
    q, n, out = cell.q, cell.n, cell.out
    acc = [[[0] * out for _ in range(n)] for _ in range(n)]
    for u, v, w in terms:
        if len(u) != n or len(v) != n or len(w) != out:
            return False
        for i in range(n):
            ui = u[i]
            if not ui:
                continue
            for j in range(n):
                vj = v[j]
                if not vj:
                    continue
                c = ui * vj
                row = acc[i][j]
                for k in range(out):
                    if w[k]:
                        row[k] += c * w[k]
    for i in range(n):
        for j in range(n):
            t = cell.target(i, j)
            row = acc[i][j]
            for k in range(out):
                if (row[k] - t[k]) % q:
                    return False
    return True


# ----------------------------------------------------------------------------- linear algebra mod q


def inv_mod(a: int, q: int) -> int:
    return pow(a % q, -1, q)


def rank_mod(rows: list[list[int]], q: int) -> int:
    M = [list(r) for r in rows]
    if not M:
        return 0
    rk, ncol = 0, len(M[0])
    for c in range(ncol):
        p = next((i for i in range(rk, len(M)) if M[i][c] % q), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        iv = inv_mod(M[rk][c], q)
        M[rk] = [(x * iv) % q for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % q:
                f = M[i][c]
                M[i] = [(a - f * b) % q for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def mat_inv(M: list[list[int]], q: int) -> list[list[int]] | None:
    n = len(M)
    A = [list(M[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] % q), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        iv = inv_mod(A[c][c], q)
        A[c] = [(x * iv) % q for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] % q:
                f = A[i][c]
                A[i] = [(a - f * b) % q for a, b in zip(A[i], A[c])]
    return [row[n:] for row in A]


def matvec(M, a: Vec, q: int) -> Vec:
    return tuple(sum(m * x for m, x in zip(row, a)) % q for row in M)


def vecmat(a: Vec, M, q: int) -> Vec:
    """Row vector a times matrix M."""
    n = len(M[0])
    return tuple(sum(a[i] * M[i][j] for i in range(len(a))) % q for j in range(n))


def norm(v: Vec, q: int) -> tuple[Vec, int]:
    """Projective normal form (first nonzero entry 1) and the scalar c with v = c * normal."""
    if q == 2:
        return v, 1
    for x in v:
        if x:
            if x == 1:
                return v, 1
            iv = inv_mod(x, q)
            return tuple((y * iv) % q for y in v), x
    return v, 1


def term_key(t: Term, q: int) -> Term:
    """Normal form of the rank-one tensor u (x) v (x) w."""
    if q == 2:
        return t
    u, a = norm(t[0], q)
    v, b = norm(t[1], q)
    s = (a * b) % q
    return (u, v, tuple((x * s) % q for x in t[2]))


def scheme_key(terms: list[Term], q: int) -> tuple:
    return tuple(sorted(Counter(term_key(t, q) for t in terms).items()))


def swap_key(terms: list[Term], q: int) -> tuple:
    """Term-set key identical up to the swap u <-> v."""
    a = scheme_key(terms, q)
    b = scheme_key([(t[1], t[0], t[2]) for t in terms], q)
    return min(a, b)


# ----------------------------------------------------------------------------- algebra A = F_q[x]/(f)


class Alg:
    """A = F_q[x]/(f) for T (f = x^n), C (x^n - 1), Cneg (x^n + 1) with its trace form."""

    def __init__(self, q: int, fam: str, n: int) -> None:
        assert fam in ("T", "C", "Cneg")
        self.q, self.fam, self.n = q, fam, n
        self.c0 = {"T": 0, "C": 1, "Cneg": q - 1}[fam]  # x^n = c0
        self.tidx = n - 1 if fam == "T" else 0
        self.one = tuple([1] + [0] * (n - 1))
        self.zero = tuple([0] * n)
        xp = [self.one]
        X = tuple([0, 1] + [0] * (n - 2)) if n > 1 else (self.c0,)
        for _ in range(2 * n):
            xp.append(self.mul(xp[-1], X))
        self.xpow = xp
        self.G = [[xp[i + j][self.tidx] for j in range(n)] for i in range(n)]
        Gi = mat_inv(self.G, q)
        assert Gi is not None, "trace form degenerate"
        self.Ginv = Gi
        self._auts = None
        self._units = None

    def mul(self, a: Vec, b: Vec) -> Vec:
        n, q = self.n, self.q
        c = [0] * (2 * n - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        c[i + j] += ai * bj
        if self.c0:
            for k in range(2 * n - 2, n - 1, -1):
                if c[k]:
                    c[k - n] += c[k] * self.c0
        return tuple(x % q for x in c[:n])

    def scal(self, c: int, a: Vec) -> Vec:
        return tuple((c * x) % self.q for x in a)

    def mulmat(self, a: Vec) -> list[list[int]]:
        """Matrix of b -> a b (columns are a x^j)."""
        cols = [self.mul(a, self.xpow[j]) for j in range(self.n)]
        return [[cols[j][i] for j in range(self.n)] for i in range(self.n)]

    def rk(self, a: Vec) -> int:
        """dim of the ideal aA (G-invariant)."""
        if self.fam == "T":
            for i, x in enumerate(a):
                if x:
                    return self.n - i
            return 0
        return _rk_cached(self, a)

    def inv(self, a: Vec) -> Vec | None:
        q, n = self.q, self.n
        if self.fam == "T":
            if not a[0]:
                return None
            i0 = inv_mod(a[0], q)
            b = [i0] + [0] * (n - 1)
            for k in range(1, n):
                s = sum(a[j] * b[k - j] for j in range(1, k + 1))
                b[k] = (-i0 * s) % q
            return tuple(b)
        Mi = mat_inv(self.mulmat(a), q)
        if Mi is None:
            return None
        return tuple(Mi[i][0] for i in range(n))

    def is_unit(self, a: Vec) -> bool:
        if self.fam == "T":
            return bool(a[0])
        return self.inv(a) is not None

    def power(self, a: Vec, e: int) -> Vec:
        r, b = self.one, a
        while e:
            if e & 1:
                r = self.mul(r, b)
            b = self.mul(b, b)
            e >>= 1
        return r

    def to_dual(self, t: Term) -> Term:
        return (matvec(self.Ginv, t[0], self.q), matvec(self.Ginv, t[1], self.q), t[2])

    def from_dual(self, t: Term) -> Term:
        return (matvec(self.G, t[0], self.q), matvec(self.G, t[1], self.q), t[2])

    def check_dual(self, terms: list[Term]) -> bool:
        cell = Cell(self.q, self.fam, self.n)
        return check(cell, [self.from_dual(t) for t in terms])

    def _all_elements(self):
        import numpy as np
        n, q = self.n, self.q
        N = q ** n
        idx = np.arange(N, dtype=np.int64)
        A = np.zeros((N, n), dtype=np.int64)
        for i in range(n):
            A[:, i] = (idx // (q ** i)) % q
        return A

    def _vmul(self, A, B):
        import numpy as np
        n, q = self.n, self.q
        C = np.zeros((A.shape[0], 2 * n - 1), dtype=np.int64)
        for i in range(n):
            ai = A[:, i]
            for j in range(n):
                C[:, i + j] += ai * B[:, j]
        if self.c0:
            for k in range(2 * n - 2, n - 1, -1):
                C[:, k - n] += self.c0 * C[:, k]
        return C[:, :n] % q

    def factor(self) -> list[tuple[Vec, int]]:
        """Factorisation of f into monic irreducibles (trial division), as (coefficients low->high, exponent)."""
        q, n = self.q, self.n
        f = [(-self.c0) % q] + [0] * (n - 1) + [1]
        out = []

        def pdivmod(a, g):
            a = list(a)
            dg = len(g) - 1
            quo = [0] * max(len(a) - dg, 1)
            for k in range(len(a) - 1, dg - 1, -1):
                c = a[k] % q
                if c:
                    quo[k - dg] = c
                    for i in range(dg + 1):
                        a[k - dg + i] = (a[k - dg + i] - c * g[i]) % q
            rem = a[:dg]
            return quo, rem

        d = 1
        while len(f) > 1:
            if 2 * d > len(f) - 1:
                out.append((tuple(f), 1))
                break
            found = False
            for low in itertools.product(range(q), repeat=d):
                g = list(low) + [1]
                # irreducible test by trial division with lower degree monics
                irr = True
                for d2 in range(1, d // 2 + 1):
                    for low2 in itertools.product(range(q), repeat=d2):
                        if not any(pdivmod(g, list(low2) + [1])[1]):
                            irr = False
                            break
                    if not irr:
                        break
                if not irr:
                    continue
                e = 0
                while len(f) > 1:
                    quo, rem = pdivmod(f, g)
                    if any(rem):
                        break
                    f = quo
                    e += 1
                if e:
                    out.append((tuple(g), e))
                    found = True
            d += 1
        merged: dict = {}
        for g, e in out:
            merged[g] = merged.get(g, 0) + e
        return sorted(merged.items(), key=lambda ge: (len(ge[0]), ge[0]))

    def n_units(self) -> int:
        q = self.q
        r = 1
        for g, e in self.factor():
            d = len(g) - 1
            r *= q ** (d * e) - q ** (d * (e - 1))
        return r

    def units(self) -> list[Vec]:
        """All units, projectively normalised (first nonzero coefficient 1)."""
        if self._units is None:
            import numpy as np
            q, n = self.q, self.n
            A = self._all_elements()
            ok = A.any(axis=1)
            for g, e in self.factor():
                R = A.copy()
                dg = len(g) - 1
                garr = np.array(g, dtype=np.int64)
                for k in range(n - 1, dg - 1, -1):
                    c = R[:, k].copy()
                    for i in range(dg + 1):
                        R[:, k - dg + i] = (R[:, k - dg + i] - c * garr[i]) % q
                ok &= R[:, :dg].any(axis=1)
            # projective normalisation: first nonzero coefficient 1
            first = np.zeros(A.shape[0], dtype=np.int64)
            seen = np.zeros(A.shape[0], dtype=bool)
            for i in range(n):
                nz = (A[:, i] != 0) & ~seen
                first[nz] = A[nz, i]
                seen |= A[:, i] != 0
            ok &= first == 1
            self._units = [tuple(int(x) for x in row) for row in A[ok]]
            assert len(self._units) * (q - 1) == self.n_units(), (len(self._units), self.n_units())
        return self._units

    def auts(self) -> list[tuple[tuple, Vec, Vec]]:
        """All ring automorphisms: list of (matrix S with sigma(a) = S a, s = sigma(x), kappa)."""
        if self._auts is not None:
            return self._auts
        q, n = self.q, self.n
        cands = []
        if self.fam == "T":
            for c1 in range(1, q):
                for rest in itertools.product(range(q), repeat=max(n - 2, 0)):
                    cands.append(tuple([0, c1] + list(rest))[:n])
        else:
            import numpy as np
            A = self._all_elements()
            Pw = A.copy()
            for _ in range(n - 1):
                Pw = self._vmul(Pw, A)
            want = np.array([self.c0] + [0] * (n - 1), dtype=np.int64)
            hit = (Pw == want).all(axis=1)
            for row in A[hit]:
                cands.append(tuple(int(x) for x in row))
        out = []
        for s in cands:
            pw = [self.one]
            for _ in range(n - 1):
                pw.append(self.mul(pw[-1], s))
            S = tuple(tuple(pw[j][i] for j in range(n)) for i in range(n))
            if rank_mod([list(r) for r in S], q) < n:
                continue
            # check homomorphism: sigma(x)^n = c0 already; S is then a ring map F[x]/(f) -> A
            phi = tuple(pw[i][self.tidx] if i < n else 0 for i in range(n))
            mu = matvec(self.Ginv, phi, q)
            smu = matvec(S, mu, q)
            ismu = self.inv(smu)
            assert ismu is not None
            kappa = self.mul(ismu, ismu)
            out.append((S, s, kappa))
        # identity first
        out.sort(key=lambda e: (e[1] != tuple([0, 1] + [0] * (n - 2))[:n], e[1]))
        self._auts = out
        return out

    def act(self, terms: list[Term], pi, S, P: Vec, Q: Vec, kappa: Vec) -> list[Term]:
        """Apply (pi, sigma, P, Q, H = kappa / (P Q)) to dual terms."""
        H = self.mul(kappa, self.inv(self.mul(P, Q)))
        q = self.q
        out = []
        for t in terms:
            a, b, c = t[pi[0]], t[pi[1]], t[pi[2]]
            out.append((self.mul(P, matvec(S, a, q)), self.mul(Q, matvec(S, b, q)),
                        self.mul(H, matvec(S, c, q))))
        return out


_RK: dict = {}


def _rk_cached(alg: Alg, a: Vec) -> int:
    key = (alg.q, alg.fam, alg.n, a)
    r = _RK.get(key)
    if r is None:
        r = rank_mod(alg.mulmat(a), alg.q)
        _RK[key] = r
    return r


# ----------------------------------------------------------------------------- invariants (T, C, Cneg)


def term_inv(alg: Alg, t: Term) -> tuple:
    """G-invariant data of a dual term in fixed slot order."""
    x, y, z = t
    m = alg.mul
    return (alg.rk(x), alg.rk(y), alg.rk(z), alg.rk(m(x, y)), alg.rk(m(x, z)), alg.rk(m(y, z)),
            alg.rk(m(m(x, y), z)))


PERMS = list(itertools.permutations(range(3)))


def perm_inv(inv: tuple, pi) -> tuple:
    """Invariant of the term with slots permuted by pi (new slot k = old slot pi[k])."""
    r = (inv[0], inv[1], inv[2])
    pair = {(0, 1): inv[3], (1, 0): inv[3], (0, 2): inv[4], (2, 0): inv[4], (1, 2): inv[5], (2, 1): inv[5]}
    return (r[pi[0]], r[pi[1]], r[pi[2]], pair[(pi[0], pi[1])], pair[(pi[0], pi[2])],
            pair[(pi[1], pi[2])], inv[6])


def slot_profile(alg: Alg, terms: list[Term], k: int) -> tuple:
    """Sorted multiplicities of projective classes in slot k and pair profile (T: max val of x_i - c x_j)."""
    q = alg.q
    c = Counter(norm(t[k], q)[0] for t in terms)
    mult = tuple(sorted(c.values()))
    return mult


def scheme_invariant(alg: Alg, terms: list[Term]) -> tuple:
    """S3-canonical invariant: min over slot permutations of (sorted term invariants, slot profiles)."""
    invs = [term_inv(alg, t) for t in terms]
    prof = [slot_profile(alg, terms, k) for k in range(3)]
    best = None
    for pi in PERMS:
        key = (tuple(sorted(perm_inv(i, pi) for i in invs)), tuple(prof[pi[k]] for k in range(3)))
        if best is None or key < best:
            best = key
    return best


# ----------------------------------------------------------------------------- exact search (T, C, Cneg)


class SearchUndecided(Exception):
    pass


def solve_mod(rows: list[list[int]], rhs: list[int], q: int, ncol: int) -> list[Vec]:
    """All solutions of rows * z = rhs (mod q)."""
    M = [list(r) + [b % q] for r, b in zip(rows, rhs)]
    piv = []
    rk = 0
    for c in range(ncol):
        p = next((i for i in range(rk, len(M)) if M[i][c] % q), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        iv = inv_mod(M[rk][c], q)
        M[rk] = [(x * iv) % q for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % q:
                f = M[i][c]
                M[i] = [(a - f * b) % q for a, b in zip(M[i], M[rk])]
        piv.append(c)
        rk += 1
    for i in range(rk, len(M)):
        if M[i][ncol] % q:
            return []
    free = [c for c in range(ncol) if c not in piv]
    sols = []
    for vals in itertools.product(range(q), repeat=len(free)):
        z = [0] * ncol
        for c, v in zip(free, vals):
            z[c] = v
        for r, pc in enumerate(piv):
            z[pc] = (M[r][ncol] - sum(M[r][c] * z[c] for c in free)) % q
        sols.append(tuple(z))
    return sols


def multi_anchor_plan(alg: "Alg", Xk: Counter, Yk: Counter) -> list[tuple[Vec, list[Vec]]]:
    """Anchors a_1..a_m of slot X_k with trivial joint annihilator, each with its possible targets in Y_k
    (same multiplicity and same ideal dimension). P is then fixed by the targets of the anchors."""
    q, n = alg.q, alg.n
    elems = sorted(Xk.items(), key=lambda e: (-alg.rk(e[0]), e[1], e[0]))
    chosen = []
    rows: list[list[int]] = []
    for x, m in elems:
        Mx = alg.mulmat(x)
        if rank_mod(rows + Mx, q) > rank_mod(rows, q) if rows else True:
            chosen.append((x, m))
            rows = rows + Mx
            if rank_mod(rows, q) == n:
                break
    assert rank_mod(rows, q) == n, "slot does not determine P"
    plan = []
    for x, m in chosen:
        tg = [y for y, my in Yk.items() if my == m and alg.rk(y) == alg.rk(x)]
        plan.append((x, tg))
    return plan


def multi_anchor_cands(alg: "Alg", plan, sx) -> list[Vec]:
    """Units P (normalised) with P sigma(a_i) proportional to a target of a_i for every anchor."""
    q, n = alg.q, alg.n
    mats = [alg.mulmat(sx(x)) for x, _ in plan]
    out = set()
    scal = list(range(1, q))
    for choice in itertools.product(*[tg for _, tg in plan]):
        for cs in itertools.product(scal, repeat=len(plan) - 1):
            cvec = (1,) + cs
            rows, rhs = [], []
            for M, y, c in zip(mats, choice, cvec):
                rows += M
                rhs += [(c * v) % q for v in y]
            for z in solve_mod(rows, rhs, q, n):
                if any(z) and alg.is_unit(z):
                    out.add(norm(z, q)[0])
    return sorted(out)


def idempotents(alg: "Alg") -> list[Vec]:
    """Primitive idempotents of A (CRT components), by brute force over all elements."""
    if getattr(alg, "_idem", None) is not None:
        return alg._idem
    import numpy as np
    A = alg._all_elements()
    sq = alg._vmul(A, A)
    hit = (sq == A).all(axis=1) & A.any(axis=1)
    ids = [tuple(int(x) for x in r) for r in A[hit]]
    prim = []
    for e in ids:
        # primitive: no other nonzero idempotent f != e with e f = f
        if not any(f != e and alg.mul(e, f) == f for f in ids):
            prim.append(e)
    s = alg.zero
    for e in prim:
        s = tuple((a + b) % alg.q for a, b in zip(s, e))
    assert s == alg.one, "primitive idempotents do not sum to 1"
    alg._idem = sorted(prim)
    return alg._idem


def component(alg: "Alg", x: Vec) -> int | None:
    """Index of the single CRT component containing x, or None if x meets several."""
    hits = [i for i, e in enumerate(idempotents(alg)) if any(alg.mul(e, x))]
    return hits[0] if len(hits) == 1 else None


def is_block(alg: "Alg", terms: list[Term]) -> bool:
    """Every term lies in one CRT component in all three slots."""
    E = idempotents(alg)
    for t in terms:
        cs = {component(alg, x) for x in t}
        if len(cs) != 1 or None in cs:
            return False
        i = cs.pop()
        if any(comp_inv(alg, x, E[i]) is None for x in t):
            return False
    return True


def comp_inv(alg: "Alg", a: Vec, e: Vec) -> Vec | None:
    """Inverse of a inside the component with idempotent e (a e = a), as an element of e A."""
    one_minus = tuple((o - x) % alg.q for o, x in zip(alg.one, e))
    b = alg.inv(tuple((x + y) % alg.q for x, y in zip(a, one_minus)))
    if b is None:
        return None
    return alg.mul(b, e)


def search_block(alg: "Alg", X: list[Term], Y: list[Term], find_all: bool = False, auts=None) -> list[tuple]:
    """Exact search for block (CRT-diagonal) schemes. Per-component scalars act trivially on such schemes;
    each P_i is taken projectively per component. Returns (pi, sigma index, P, Q)."""
    q = alg.q
    auts = alg.auts() if auts is None else auts
    E = idempotents(alg)
    nc = len(E)
    Ykey = Counter(term_key(t, q) for t in Y)
    Yslot = [Counter(norm(t[k], q)[0] for t in Y) for k in range(3)]
    Ycomp = [{y: component(alg, y) for y in Yslot[k]} for k in range(3)]
    found = []
    for pi in PERMS:
        Xp = [(t[pi[0]], t[pi[1]], t[pi[2]]) for t in X]
        Xs = [Counter(norm(t[k], q)[0] for t in Xp) for k in range(3)]
        if any(sorted(Xs[k].values()) != sorted(Yslot[k].values()) for k in range(3)):
            continue
        Xcomp = [{x: component(alg, x) for x in Xs[k]} for k in range(3)]
        for si, (S, s, kappa) in enumerate(auts):
            # component permutation induced by sigma
            perm = {}
            for i, e in enumerate(E):
                se = matvec(S, e, q)
                perm[i] = E.index(se)
            per_slot = []
            ok_all = True
            for k in (0, 1):
                comps = {}
                for i in range(nc):
                    xs = [(x, m) for x, m in Xs[k].items() if Xcomp[k][x] == i]
                    j = perm[i]
                    ys = {y: m for y, m in Yslot[k].items() if Ycomp[k][y] == j}
                    if sorted(m for _, m in xs) != sorted(ys.values()):
                        ok_all = False
                        break
                    if not xs:
                        comps[j] = [E[j]]
                        continue
                    x0, m0 = min(xs, key=lambda e: (sum(1 for v in ys.values() if v == e[1]), e[0]))
                    sx0 = matvec(S, x0, q)
                    iv = comp_inv(alg, sx0, E[j])
                    cand = []
                    for y, my in ys.items():
                        if my != m0:
                            continue
                        Pj = norm(alg.mul(y, iv), q)[0]
                        good = True
                        for x, m in xs:
                            if ys.get(norm(alg.mul(Pj, matvec(S, x, q)), q)[0], 0) != m:
                                good = False
                                break
                        if good:
                            cand.append(Pj)
                    if not cand:
                        ok_all = False
                        break
                    comps[j] = cand
                if not ok_all:
                    break
                per_slot.append([comps[j] for j in range(nc)])
            if not ok_all:
                continue
            for combP in itertools.product(*per_slot[0]):
                P = alg.zero
                for c in combP:
                    P = tuple((a + b) % q for a, b in zip(P, c))
                for combQ in itertools.product(*per_slot[1]):
                    Qv = alg.zero
                    for c in combQ:
                        Qv = tuple((a + b) % q for a, b in zip(Qv, c))
                    H = alg.mul(kappa, alg.inv(alg.mul(P, Qv)))
                    img = [(alg.mul(P, matvec(S, t[0], q)), alg.mul(Qv, matvec(S, t[1], q)),
                            alg.mul(H, matvec(S, t[2], q))) for t in Xp]
                    if Counter(term_key(t, q) for t in img) == Ykey:
                        found.append((pi, si, P, Qv))
                        if not find_all:
                            return found
    return found


def search(alg: Alg, X: list[Term], Y: list[Term], find_all: bool = False,
           unit_enum_limit: int = 4000, auts=None) -> list[tuple]:
    """All (or the first) group elements g = (pi, sigma index, P, Q) with g(X) = Y as rank-one term multisets.

    P and Q are projectively normalised, so the scalar kernel is divided out.
    """
    q = alg.q
    if len(X) != len(Y):
        return []
    if alg.fam != "T" and alg.n_units() // (q - 1) > unit_enum_limit and is_block(alg, X) and is_block(alg, Y):
        return search_block(alg, X, Y, find_all, auts)
    auts = alg.auts() if auts is None else auts
    Yslot = [Counter(norm(t[k], q)[0] for t in Y) for k in range(3)]
    Ykey = Counter(term_key(t, q) for t in Y)
    Yinv = Counter(term_inv(alg, t) for t in Y)
    Xinv = [term_inv(alg, t) for t in X]
    # units of Y per slot grouped by multiplicity
    Yu = []
    for k in range(3):
        d: dict[int, list[Vec]] = {}
        for y, m in Yslot[k].items():
            if alg.is_unit(y):
                d.setdefault(m, []).append(y)
        Yu.append(d)
    found = []
    for pi in PERMS:
        if Counter(perm_inv(i, pi) for i in Xinv) != Yinv:
            continue
        Xp = [(t[pi[0]], t[pi[1]], t[pi[2]]) for t in X]
        Xs = [Counter(norm(t[k], q)[0] for t in Xp) for k in range(3)]
        if any(sorted(Xs[k].values()) != sorted(Yslot[k].values()) for k in range(3)):
            continue
        anchors = {}
        for k in range(3):
            us = [(m, x) for x, m in Xs[k].items() if alg.is_unit(x)]
            if us:
                # anchor: unit class whose multiplicity is rarest among Y units
                us.sort(key=lambda e: (len(Yu[k].get(e[0], [])), e[1]))
                anchors[k] = us[0]
        slots = sorted(range(3), key=lambda k: (k not in anchors, k))
        k1, k2, k3 = slots
        multi = {}
        for k in (k1, k2):
            if k not in anchors and alg.n_units() // (q - 1) > unit_enum_limit:
                multi[k] = multi_anchor_plan(alg, Xs[k], Yslot[k])
        for si, (S, s, kappa) in enumerate(auts):
            cache: dict[Vec, Vec] = {}

            def sx(x: Vec) -> Vec:
                r = cache.get(x)
                if r is None:
                    r = matvec(S, x, q)
                    cache[x] = r
                return r

            def slot_ok(k: int, F: Vec) -> bool:
                Yk = Yslot[k]
                for x, m in Xs[k].items():
                    if Yk.get(norm(alg.mul(F, sx(x)), q)[0], 0) != m:
                        return False
                return True

            def cands(k: int) -> list[Vec]:
                if k in anchors:
                    m0, x0 = anchors[k]
                    isx0 = alg.inv(sx(x0))
                    out = []
                    for y in Yu[k].get(m0, []):
                        F = norm(alg.mul(y, isx0), q)[0]
                        if slot_ok(k, F):
                            out.append(F)
                    return out
                if k in multi:
                    return [F for F in multi_anchor_cands(alg, multi[k], sx) if slot_ok(k, F)]
                return [F for F in alg.units() if slot_ok(k, F)]

            c1 = cands(k1)
            if not c1:
                continue
            c2 = cands(k2)
            if not c2:
                continue
            for F1 in c1:
                for F2 in c2:
                    F3 = alg.mul(kappa, alg.inv(alg.mul(F1, F2)))
                    if not slot_ok(k3, F3):
                        continue
                    fac = [None, None, None]
                    fac[k1], fac[k2], fac[k3] = F1, F2, F3
                    img = [tuple(alg.mul(fac[k], sx(t[k])) for k in range(3)) for t in Xp]
                    if Counter(term_key(t, q) for t in img) == Ykey:
                        # express as (pi, si, P, Q) with P for slot 0, Q for slot 1
                        P = norm(fac[0], q)[0]
                        Qn = norm(fac[1], q)[0]
                        found.append((pi, si, P, Qn))
                        if not find_all:
                            return found
    return found


def apply_found(alg: Alg, X: list[Term], g: tuple) -> list[Term]:
    pi, si, P, Q = g
    S, s, kappa = alg.auts()[si]
    return alg.act(X, pi, S, P, Q, kappa)


# ----------------------------------------------------------------------------- substitutions (P, M)


def poly_mul(a: list[int], b: list[int], q: int) -> list[int]:
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[i + j] += x * y
    return [x % q for x in c]


def poly_pow(a: list[int], e: int, q: int) -> list[int]:
    r = [1]
    for _ in range(e):
        r = poly_mul(r, a, q)
    return r


@lru_cache(maxsize=None)
def subst_matrix(q: int, g: tuple[int, int, int, int], d: int) -> tuple:
    """Matrix of f -> (gx + dd)^d f((ax + b)/(gx + dd)) on polynomials of degree <= d (columns = images of x^k)."""
    a, b, gg, dd = g
    cols = []
    for k in range(d + 1):
        p = poly_mul(poly_pow([b, a], k, q), poly_pow([dd, gg], d - k, q), q)
        p = (p + [0] * (d + 1))[: d + 1]
        cols.append(p)
    return tuple(tuple(cols[k][i] for k in range(d + 1)) for i in range(d + 1))


def pgl2(q: int) -> list[tuple[int, int, int, int]]:
    out = []
    for a, b, c, d in itertools.product(range(q), repeat=4):
        if (a * d - b * c) % q == 0:
            continue
        first = next(x for x in (a, b, c, d) if x)
        if first != 1:
            continue
        out.append((a, b, c, d))
    out.sort(key=lambda g: g != (1, 0, 0, 1))
    return out


def borel0(q: int) -> list[tuple[int, int, int, int]]:
    """PGL2 elements fixing 0 (b = 0): x -> a x / (g x + d)."""
    return [g for g in pgl2(q) if g[1] == 0]


def act_subst(cell: Cell, terms: list[Term], g, swap: bool = False) -> list[Term]:
    """Apply a substitution g (and optionally the swap) to a P, M or T scheme in original coordinates."""
    q, n = cell.q, cell.n
    Lin = [list(r) for r in subst_matrix(q, g, n - 1)]
    Li = mat_inv(Lin, q)
    assert Li is not None
    Lout = subst_matrix(q, g, 2 * n - 2)
    lo = cell.out
    Lo = [list(Lout[i][:lo]) for i in range(lo)]
    out = []
    for u, v, w in terms:
        if swap:
            u, v = v, u
        out.append((vecmat(u, Li, q), vecmat(v, Li, q), matvec(Lo, w, q)))
    return out


def small_group(cell: Cell) -> list[tuple]:
    """Group used for P (PGL2 x swap) and M (Borel at 0 x swap)."""
    gs = pgl2(cell.q) if cell.fam == "P" else borel0(cell.q)
    return [(g, sw) for g in gs for sw in (False, True)]


# ----------------------------------------------------------------------------- apolar length


def length(u: Vec, q: int) -> int:
    """Copy of laenge.py::length: smallest d with a nonzero kernel of the Hankel matrix (u_{i+j})."""
    n = len(u)
    for d in range(1, n):
        H = [[u[i + j] for j in range(d + 1)] for i in range(n - d)]
        if rank_mod(H, q) < d + 1:
            return d
    return n


def short_set(n: int, q: int, dmax: int = 2) -> set[Vec]:
    """All nonzero functionals of length <= dmax (union of kernels of binary forms of degree dmax).

    For dmax = 2 and n >= 3 equal to {u : length(u) <= 2}; checked against length() in the tests.
    """
    out = set()
    for g in itertools.product(range(q), repeat=dmax + 1):
        if not any(g):
            continue
        # u with sum_j g_j u_{i+j} = 0 for i = 0 .. n-1-dmax
        rows = [[0] * n for _ in range(n - dmax)]
        for i in range(n - dmax):
            for j in range(dmax + 1):
                rows[i][i + j] = g[j] % q
        # enumerate kernel by brute force on a basis
        basis = kernel_basis(rows, n, q)
        for coeffs in itertools.product(range(q), repeat=len(basis)):
            v = tuple(sum(c * b[i] for c, b in zip(coeffs, basis)) % q for i in range(n))
            if any(v):
                out.add(v)
    return out


def kernel_basis(rows: list[list[int]], n: int, q: int) -> list[Vec]:
    M = [list(r) for r in rows]
    piv = []
    rk = 0
    for c in range(n):
        p = next((i for i in range(rk, len(M)) if M[i][c] % q), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        iv = inv_mod(M[rk][c], q)
        M[rk] = [(x * iv) % q for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % q:
                f = M[i][c]
                M[i] = [(a - f * b) % q for a, b in zip(M[i], M[rk])]
        piv.append(c)
        rk += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for r, pc in enumerate(piv):
            v[pc] = (-M[r][fc]) % q
        basis.append(tuple(v))
    return basis
