#!/usr/bin/env python3
"""Generalized Bilinear Tensor Lower-Bound Engine over F_2 and F_3.

Implements:
  - Arbitrary 3-tensor constructors (matmul, quotient, group_algebra, poly, kronecker, direct_sum, sparse, dense)
  - Non-injective slice kernel quotienting (concise_quotient)
  - Generalized Ja'Ja' (1979) Kronecker + Smith Normal Form 2D pencil rank over F_2 and F_3
  - Exact Fraction-certified MacWilliams/Delsarte 1D rank-profile LP
  - Exact Fraction-certified Projective Farkas LP (1D + 2D_flat + 2D_kron + k=3 W/V + external subspace cuts)
  - Zero-float independent certificate verifier (verify_cert)

Zero GPL-3.0 code. Zero hardcoded local user paths.
"""
import argparse
import copy
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog


# ---------------------------------------------------------------------------
# Basic GF(q) linear algebra (q in {2, 3})
# ---------------------------------------------------------------------------

def gf_rank(mat, q):
    """Exact rank of a matrix over F_q (q in {2, 3})."""
    if not mat or not mat[0]:
        return 0
    nr, nc = len(mat), len(mat[0])
    if q == 2:
        rows = []
        for r in mat:
            m = 0
            for idx, x in enumerate(r):
                if x & 1:
                    m |= 1 << idx
            if m:
                rows.append(m)
        rk = 0
        for row in rows:
            pass
        # Gaussian elimination on integer bitmasks
        pivots = {}
        for x in rows:
            while x:
                h = x.bit_length() - 1
                p = pivots.get(h)
                if p is None:
                    pivots[h] = x
                    rk += 1
                    break
                x ^= p
        return rk

    rows = [[x % 3 for x in r] for r in mat]
    rk = 0
    for c in range(nc):
        piv = -1
        for i in range(rk, nr):
            if rows[i][c]:
                piv = i
                break
        if piv < 0:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        if rows[rk][c] == 2:
            rows[rk] = [(x * 2) % 3 for x in rows[rk]]
        pr = rows[rk]
        for i in range(rk + 1, nr):
            f = rows[i][c]
            if f:
                ri = rows[i]
                if f == 1:
                    for j in range(c, nc):
                        ri[j] = (ri[j] - pr[j]) % 3
                else:
                    for j in range(c, nc):
                        ri[j] = (ri[j] + pr[j]) % 3
        rk += 1
    return rk


def gf_rref(mat, q):
    """Return (rref_rows, pivot_cols) over F_q."""
    if not mat:
        return [], []
    nr, nc = len(mat), len(mat[0])
    A = [[x % q for x in r] for r in mat]
    piv_cols = []
    rk = 0
    for c in range(nc):
        piv = -1
        for i in range(rk, nr):
            if A[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        if q == 3 and A[rk][c] == 2:
            A[rk] = [(x * 2) % 3 for x in A[rk]]
        for i in range(nr):
            if i != rk and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[rk][j]) % q for j in range(nc)]
        piv_cols.append(c)
        rk += 1
    return A[:rk], piv_cols


def gf_nullspace(mat, q):
    """Return basis of right nullspace {x : mat @ x = 0} over F_q."""
    if not mat:
        return []
    nc = len(mat[0])
    rref, piv_cols = gf_rref(mat, q)
    piv_set = set(piv_cols)
    free_cols = [c for c in range(nc) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [0] * nc
        v[fc] = 1
        for ri, pc in enumerate(piv_cols):
            v[pc] = (-rref[ri][fc]) % q
        basis.append(v)
    return basis


def gf_rowspace_annihilator(mat, nc, q):
    """Return basis of left-image annihilator: {y in F_q^nc : (row . y) = 0 for all row in mat}."""
    if not mat:
        return [[1 if i == j else 0 for j in range(nc)] for i in range(nc)]
    return gf_nullspace(mat, q)


def gf_mat_inv(M, q):
    """Invert an n x n matrix over F_q, or raise ValueError if singular."""
    n = len(M)
    aug = [[M[i][j] % q for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = -1
        for i in range(c, n):
            if aug[i][c] != 0:
                piv = i
                break
        if piv < 0:
            raise ValueError("singular matrix over F_%d" % q)
        aug[c], aug[piv] = aug[piv], aug[c]
        if q == 3 and aug[c][c] == 2:
            aug[c] = [(x * 2) % 3 for x in aug[c]]
        for i in range(n):
            if i != c and aug[i][c] != 0:
                f = aug[i][c]
                aug[i] = [(aug[i][j] - f * aug[c][j]) % q for j in range(2 * n)]
    return [row[n:] for row in aug]


def canon_pg(v, q):
    """Canonical representative in PG(d-1, q): scale so first nonzero entry is 1."""
    for x in v:
        x_mod = x % q
        if x_mod != 0:
            inv = 1 if (q == 2 or x_mod == 1) else 2
            return tuple((c * inv) % q for c in v)
    return None


def pg_vectors(dim, q):
    """Projective points PG(dim-1, q):
    - q=2: integer bitmasks 1..(2^dim - 1) in order (matching vs3.cc), as tuples of bits.
    - q=3: gen_pg lexicographic order (matching f3_cs.c:gen_pg).
    """
    if dim == 0:
        return []
    if q == 2:
        return [tuple((m >> i) & 1 for i in range(dim)) for m in range(1, 1 << dim)]
    if q == 3:
        res = []
        def rec(pref, nz):
            if len(pref) == dim:
                if nz:
                    res.append(tuple(pref))
                return
            if not nz:
                rec(pref + [0], False)
                rec(pref + [1], True)
            else:
                rec(pref + [0], True)
                rec(pref + [1], True)
                rec(pref + [2], True)
        rec([], False)
        return res
    raise ValueError("q must be 2 or 3")


# ---------------------------------------------------------------------------
# Tensor constructors & transformations
# ---------------------------------------------------------------------------

NAMED_GROUPS = {
    "C2": [[0, 1], [1, 0]],
    "C3": [[0, 1, 2], [1, 2, 0], [2, 0, 1]],
    "C4": [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2]],
    "S3": [
        [0, 1, 2, 3, 4, 5],
        [1, 2, 0, 5, 3, 4],
        [2, 0, 1, 4, 5, 3],
        [3, 4, 5, 0, 1, 2],
        [4, 5, 3, 2, 0, 1],
        [5, 3, 4, 1, 2, 0],
    ],
    # Q8 elements: 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k
    "Q8": [
        [0, 1, 2, 3, 4, 5, 6, 7],
        [1, 0, 3, 2, 5, 4, 7, 6],
        [2, 3, 1, 0, 6, 7, 5, 4],
        [3, 2, 0, 1, 7, 6, 4, 5],
        [4, 5, 7, 6, 1, 0, 2, 3],
        [5, 4, 6, 7, 0, 1, 3, 2],
        [6, 7, 4, 5, 3, 2, 1, 0],
        [7, 6, 5, 4, 2, 3, 0, 1],
    ],
    # D4 elements: 0..3 rotations r^0..r^3, 4..7 reflections s, sr, sr^2, sr^3 (r^a * r^b = r^{(a+b)%4}, r^a * s r^b = s r^{(b-a)%4}, s r^a * r^b = s r^{(a+b)%4}, s r^a * s r^b = r^{(b-a)%4})
    "D4": [
        [0, 1, 2, 3, 4, 5, 6, 7],
        [1, 2, 3, 0, 7, 4, 5, 6],
        [2, 3, 0, 1, 6, 7, 4, 5],
        [3, 0, 1, 2, 5, 6, 7, 4],
        [4, 5, 6, 7, 0, 1, 2, 3],
        [5, 6, 7, 4, 3, 0, 1, 2],
        [6, 7, 4, 5, 2, 3, 0, 1],
        [7, 4, 5, 6, 1, 2, 3, 0],
    ],
}


def matmul_tensor(m, n, p, q):
    da, db, dc = m * n, n * p, m * p
    T = [[[0] * dc for _ in range(db)] for _ in range(da)]
    for r in range(m):
        for c in range(n):
            for s in range(p):
                T[r * n + c][c * p + s][r * p + s] = 1
    return T


def quotient_tensor(modulus, q):
    coeffs = [int(c) % q for c in modulus]
    if len(coeffs) < 2 or coeffs[-1] != 1:
        raise ValueError("modulus must be monic of degree >= 1 mod %d" % q)
    n = len(coeffs) - 1
    pows = []
    cur = [0] * n
    cur[0] = 1
    for _ in range(2 * n - 1):
        pows.append(cur)
        nxt = [0] + cur[:-1]
        top = cur[-1]
        if top:
            for k in range(n):
                nxt[k] = (nxt[k] - top * coeffs[k]) % q
        cur = nxt
    return [[list(pows[i + j]) for j in range(n)] for i in range(n)]


def group_algebra_tensor(group_or_table, q):
    if isinstance(group_or_table, str):
        tbl = NAMED_GROUPS[group_or_table]
    else:
        tbl = group_or_table
    n = len(tbl)
    T = [[[0] * n for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            T[i][j][tbl[i][j]] = 1
    return T


def poly_family_tensor(fam, n, l, q):
    out = {"P": 2 * n - 1, "M": l}.get(fam, n)
    T = [[[0] * out for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            k = i + j
            if fam in ("P", "T", "M"):
                if k < out:
                    T[i][j][k] = 1
            elif fam == "C":
                T[i][j][k % n] = 1
            elif fam == "Cneg":
                T[i][j][k % n] = 1 if k < n else q - 1
            else:
                raise ValueError("unknown family " + fam)
    return T


def kronecker_tensor(T1, T2, q):
    da1, db1, dc1 = len(T1), len(T1[0]), len(T1[0][0])
    da2, db2, dc2 = len(T2), len(T2[0]), len(T2[0][0])
    da, db, dc = da1 * da2, db1 * db2, dc1 * dc2
    T = [[[0] * dc for _ in range(db)] for _ in range(da)]
    for i1 in range(da1):
        for i2 in range(da2):
            i = i1 * da2 + i2
            for j1 in range(db1):
                for j2 in range(db2):
                    j = j1 * db2 + j2
                    for k1 in range(dc1):
                        v1 = T1[i1][j1][k1]
                        if v1:
                            for k2 in range(dc2):
                                v2 = T2[i2][j2][k2]
                                if v2:
                                    T[i][j][k1 * dc2 + k2] = (v1 * v2) % q
    return T


def direct_sum_tensor(terms, q):
    da = sum(len(t) for t in terms)
    db = sum(len(t[0]) for t in terms)
    dc = sum(len(t[0][0]) for t in terms)
    T = [[[0] * dc for _ in range(db)] for _ in range(da)]
    oa = ob = oc = 0
    for Tb in terms:
        a, b, c = len(Tb), len(Tb[0]), len(Tb[0][0])
        for i in range(a):
            for j in range(b):
                for k in range(c):
                    if Tb[i][j][k]:
                        T[oa + i][ob + j][oc + k] = Tb[i][j][k] % q
        oa += a
        ob += b
        oc += c
    return T


def build_tensor_from_spec(spec, q):
    kind = spec["kind"]
    if kind == "matmul":
        return matmul_tensor(int(spec["m"]), int(spec["n"]), int(spec["p"]), q)
    if kind == "quotient":
        return quotient_tensor(spec["modulus"], q)
    if kind == "group_algebra":
        if "mul_table" in spec:
            return group_algebra_tensor(spec["mul_table"], q)
        return group_algebra_tensor(spec["group"], q)
    if kind == "poly":
        import re
        m = re.fullmatch(r"(P|T|C|Cneg)(\d+)|M(\d+)_(\d+)", spec["problem"])
        if not m:
            raise ValueError("unknown poly problem " + spec["problem"])
        if m.group(3):
            return poly_family_tensor("M", int(m.group(3)), int(m.group(4)), q)
        return poly_family_tensor(m.group(1), int(m.group(2)), None, q)
    if kind == "kronecker":
        if "terms" in spec:
            acc = build_tensor_from_spec(spec["terms"][0], q)
            for s in spec["terms"][1:]:
                acc = kronecker_tensor(acc, build_tensor_from_spec(s, q), q)
            return acc
        return kronecker_tensor(build_tensor_from_spec(spec["left"], q), build_tensor_from_spec(spec["right"], q), q)
    if kind == "direct_sum":
        return direct_sum_tensor([build_tensor_from_spec(s, q) for s in spec["terms"]], q)
    if kind == "sparse":
        da, db, dc = spec["dims"]
        T = [[[0] * dc for _ in range(db)] for _ in range(da)]
        for i, j, k, v in spec["entries"]:
            T[i][j][k] = v % q
        return T
    if kind == "dense":
        return [[[int(v) % q for v in row] for row in mat] for mat in spec["values"]]
    if kind == "hyperplane_restrict":
        base = build_tensor_from_spec(spec["base"], q)
        mode = int(spec.get("mode", 0))
        Tm = rotate_tensor(base, mode)
        u0 = [int(x) % q for x in spec["u0"]]
        if len(u0) != len(Tm) or not any(u0):
            raise ValueError("invalid hyperplane u0 for mode %d dim %d" % (mode, len(Tm)))
        Tr, _, _ = restrict_hyperplane(Tm, u0, q)
        return Tr
    raise ValueError("unknown spec kind: %s" % kind)


def parse_cli_spec(spec_str):
    """Parse CLI tensor spec string:
       matmul:m,n,p:q
       quotient:c0,c1,...,cn:q
       group:S3|Q8|D4:q
       poly:P4|T5|M6_7|C6|Cneg6:q
       kron:<spec1>+<spec2> (uses same q at end, e.g. kron:group:C2,poly:T3:3 or file path)
    """
    parts = spec_str.split(":")
    kind = parts[0]
    if kind == "matmul":
        m, n, p = [int(x) for x in parts[1].split(",")]
        q = int(parts[2])
        return matmul_tensor(m, n, p, q), q, f"MatMul_{m}x{n}x{p}_F{q}"
    if kind == "quotient":
        coeffs = [int(x) for x in parts[1].split(",")]
        q = int(parts[2])
        return quotient_tensor(coeffs, q), q, f"Quot_{parts[1]}_F{q}"
    if kind == "group":
        grp = parts[1]
        q = int(parts[2])
        return group_algebra_tensor(grp, q), q, f"Group_{grp}_F{q}"
    if kind == "poly":
        prob = parts[1]
        q = int(parts[2])
        return build_tensor_from_spec({"kind": "poly", "problem": prob}, q), q, f"{prob}_F{q}"
    raise ValueError("unsupported spec string: %s" % spec_str)


def load_tensor(path):
    """Load tensor from scheme JSON file."""
    d = json.loads(Path(path).read_text(encoding="utf-8"))
    q = int(d["field"])
    if "tensor" in d:
        T = build_tensor_from_spec(d["tensor"], q)
    else:
        T = build_tensor_from_spec({"kind": "poly", "problem": d["problem"]}, q)
    return T, q, d


def rotate_tensor(T, mode):
    """Rotate tensor so `mode` (0=A, 1=B, 2=C) becomes Mode 0."""
    na, nb, nc = len(T), len(T[0]), len(T[0][0])
    if mode == 0:
        return [[[T[i][j][k] for k in range(nc)] for j in range(nb)] for i in range(na)]
    if mode == 1:
        return [[[T[i][j][k] for k in range(nc)] for i in range(na)] for j in range(nb)]
    if mode == 2:
        return [[[T[i][j][k] for j in range(nb)] for i in range(na)] for k in range(nc)]
    raise ValueError("mode must be 0, 1, or 2")


def slice_A(T, a, q):
    na, nb, nc = len(T), len(T[0]), len(T[0][0])
    return [[sum(a[i] * T[i][j][k] for i in range(na)) % q for k in range(nc)] for j in range(nb)]


def slice_B(T, b, q):
    na, nb, nc = len(T), len(T[0]), len(T[0][0])
    return [[sum(b[j] * T[i][j][k] for j in range(nb)) % q for k in range(nc)] for i in range(na)]


def restrict_hyperplane(T, u0, q):
    """Restrict Mode 0 of T to hyperplane u0^perp (dim -> d-1)."""
    na, nb, nc = len(T), len(T[0]), len(T[0][0])
    piv = next(i for i in range(na - 1, -1, -1) if u0[i] % q != 0)
    inv_piv = 1 if (q == 2 or u0[piv] % q == 1) else 2
    keep = [i for i in range(na) if i != piv]
    out = []
    for i in keep:
        coef = (-u0[i] * inv_piv) % q
        mat = [[(T[i][j][k] + coef * T[piv][j][k]) % q for k in range(nc)] for j in range(nb)]
        out.append(mat)
    return out, piv, keep


# ---------------------------------------------------------------------------
# Non-injective kernel quotienting (K_A, K_B, K_C)
# ---------------------------------------------------------------------------

def concise_quotient(T, q):
    """Factor out left/right/output slice kernels K_A, K_B, K_C.

    Returns (T_bar, info, bases_ABC) where T_bar has shape (da', db', dc')
    with all nonzero 1D slices along all 3 modes having rank >= 1.
    """
    cur = [[[x % q for x in row] for row in mat] for mat in T]
    bases = []
    orig_dims = [len(T), len(T[0]), len(T[0][0])]
    ker_dims = []
    for mode in range(3):
        Tm = rotate_tensor(cur, mode)
        dm = len(Tm)
        db_m, dc_m = len(Tm[0]), len(Tm[0][0])
        # Flattening matrix: (db_m * dc_m) x dm
        flat = [[Tm[i][j][k] for i in range(dm)] for j in range(db_m) for k in range(dc_m)]
        _, piv_cols = gf_rref(flat, q)
        bases.append(piv_cols)
        ker_dims.append(dm - len(piv_cols))

    pa, pb, pc = bases
    T_bar = [[[cur[i][j][k] for k in pc] for j in pb] for i in pa]
    info = {
        "orig_dims": orig_dims,
        "concise_dims": [len(pa), len(pb), len(pc)],
        "kernel_dims": ker_dims,
        "is_concise": all(kd == 0 for kd in ker_dims),
    }
    return T_bar, info, bases


# ---------------------------------------------------------------------------
# Generalized F_q[lambda] Smith Normal Form & Kronecker 2D Pencil Rank
# ---------------------------------------------------------------------------

def _p_trim(p, q):
    r = [c % q for c in p]
    while r and r[-1] == 0:
        r.pop()
    return r


def _p_add(a, b, q):
    n = max(len(a), len(b))
    res = [0] * n
    for i, x in enumerate(a):
        res[i] = (res[i] + x) % q
    for i, x in enumerate(b):
        res[i] = (res[i] + x) % q
    return _p_trim(res, q)


def _p_sub(a, b, q):
    n = max(len(a), len(b))
    res = [0] * n
    for i, x in enumerate(a):
        res[i] = (res[i] + x) % q
    for i, x in enumerate(b):
        res[i] = (res[i] - x) % q
    return _p_trim(res, q)


def _p_mul(a, b, q):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % q
    return _p_trim(res, q)


def _p_divmod(a, b, q):
    a = _p_trim(a, q)
    b = _p_trim(b, q)
    assert b
    db = len(b) - 1
    inv_lb = 1 if (q == 2 or b[-1] == 1) else 2
    quo = [0] * max(0, len(a) - db)
    rem = a[:]
    while rem and len(rem) - 1 >= db:
        shift = len(rem) - 1 - db
        coef = (rem[-1] * inv_lb) % q
        quo[shift] = coef
        for i in range(db + 1):
            rem[shift + i] = (rem[shift + i] - coef * b[i]) % q
        rem = _p_trim(rem, q)
    return _p_trim(quo, q), rem


def _p_monic(a, q):
    a = _p_trim(a, q)
    if not a:
        return []
    if q == 2 or a[-1] == 1:
        return a
    return [(c * 2) % 3 for c in a]


def snf_fq_poly(M, q):
    """Exact Smith Normal Form of polynomial matrix M over F_q[lambda] (q in {2,3})."""
    if not M or not M[0]:
        return []
    nr, nc = len(M), len(M[0])
    A = [[_p_trim(M[i][j], q) for j in range(nc)] for i in range(nr)]
    k = 0
    while k < nr and k < nc:
        best = None
        for i in range(k, nr):
            for j in range(k, nc):
                if A[i][j]:
                    d = len(A[i][j])
                    if best is None or d < best[0]:
                        best = (d, i, j)
        if best is None:
            break
        _, bi, bj = best
        A[k], A[bi] = A[bi], A[k]
        for i in range(nr):
            A[i][k], A[i][bj] = A[i][bj], A[i][k]
        changed = True
        while changed:
            changed = False
            piv = _p_monic(A[k][k], q)
            if piv != A[k][k]:
                inv = 1 if (q == 2 or A[k][k][-1] == 1) else 2
                for j in range(k, nc):
                    A[k][j] = _p_mul([inv], A[k][j], q)
                piv = A[k][k]
            for i in range(k + 1, nr):
                if A[i][k]:
                    quo, _ = _p_divmod(A[i][k], piv, q)
                    for j in range(k, nc):
                        A[i][j] = _p_sub(A[i][j], _p_mul(quo, A[k][j], q), q)
                    if A[i][k]:
                        A[k], A[i] = A[i], A[k]
                        changed = True
                        break
            if changed:
                continue
            for j in range(k + 1, nc):
                if A[k][j]:
                    quo, _ = _p_divmod(A[k][j], piv, q)
                    for i in range(k, nr):
                        A[i][j] = _p_sub(A[i][j], _p_mul(quo, A[i][k], q), q)
                    if A[k][j]:
                        for i in range(nr):
                            A[i][k], A[i][j] = A[i][j], A[i][k]
                        changed = True
                        break
            if changed:
                continue
            for i in range(k + 1, nr):
                for j in range(k + 1, nc):
                    if A[i][j]:
                        _, rem = _p_divmod(A[i][j], piv, q)
                        if rem:
                            for jj in range(k, nc):
                                A[k][jj] = _p_add(A[k][jj], A[i][jj], q)
                            changed = True
                            break
                if changed:
                    break
        A[k][k] = _p_monic(A[k][k], q)
        k += 1
    return [A[i][i] for i in range(min(nr, nc)) if A[i][i]]


def _kron_indices(A, B, q):
    r, c = len(A), len(A[0])
    if r == 0 or c == 0:
        return [0] * c
    ns = []
    maxd = min(r, c)
    for d in range(maxd + 1):
        nr_m = (d + 2) * r
        nc_m = (d + 1) * c
        M = [[0] * nc_m for _ in range(nr_m)]
        for t in range(d + 1):
            tr, tc = t * r, t * c
            tr1 = (t + 1) * r
            for i in range(r):
                Ai = A[i]
                Bi = B[i]
                for j in range(c):
                    if Ai[j]:
                        M[tr + i][tc + j] = Ai[j]
                    if Bi[j]:
                        M[tr1 + i][tc + j] = Bi[j]
        rk = gf_rank(M, q)
        ns.append(nc_m - rk)
        if d > 0 and ns[-1] - ns[-2] == ns[-2] - (ns[-3] if len(ns) >= 3 else 0):
            # Might still increase at later degrees only if an index > d exists; max index <= r
            pass
    deltas = [ns[0]] + [ns[d] - ns[d - 1] for d in range(1, len(ns))]
    counts = [deltas[0]] + [deltas[d] - deltas[d - 1] for d in range(1, len(deltas))]
    res = []
    for eps, cnt in enumerate(counts):
        if cnt > 0:
            res.extend([eps] * cnt)
    return res


def exact_pencil_rank_fq(S0, S1, q):
    """Ja'Ja' (1979) Theorem 3.2 Kronecker + SNF lower bound over F_q (q in {2, 3}),
    combined with B/C flattening ranks and finite-field PG(1,q) pigeonhole bound.
    """
    nb, nc = len(S0), len(S0[0])
    right_eps = _kron_indices(S0, S1, q)
    S0T = [[S0[j][k] for j in range(nb)] for k in range(nc)]
    S1T = [[S1[j][k] for j in range(nb)] for k in range(nc)]
    left_eta = _kron_indices(S0T, S1T, q)

    s_row = nb - sum(right_eps) - sum(e + 1 for e in left_eta)
    s_col = nc - sum(e + 1 for e in right_eps) - sum(left_eta)
    assert s_row == s_col and s_row >= 0, (right_eps, left_eta, s_row, s_col)
    s = s_row
    base_rank = sum(e + 1 for e in right_eps if e > 0) + sum(e + 1 for e in left_eta if e > 0) + s
    delta = 0
    if s > 0:
        gen_rk = sum(right_eps) + sum(left_eta) + s
        pts = [(1, 0), (0, 1), (1, 1)] if q == 2 else [(1, 0), (0, 1), (1, 1), (1, 2)]
        reg_pt = None
        for al, be in pts:
            M = [[(al * S0[j][k] + be * S1[j][k]) % q for k in range(nc)] for j in range(nb)]
            if gf_rank(M, q) == gen_rk:
                reg_pt = (al, be)
                break
        split_poly = [0, 1, 1] if q == 2 else [0, 2, 0, 1]  # lambda^q - lambda
        if reg_pt is not None:
            al, be = reg_pt
            ga, de = (0, 1) if al != 0 else (1, 0)
            A0 = [[(ga * S0[j][k] + de * S1[j][k]) % q for k in range(nc)] for j in range(nb)]
            A1 = [[(al * S0[j][k] + be * S1[j][k]) % q for k in range(nc)] for j in range(nb)]
            Pmat = [[_p_trim([A0[j][k], A1[j][k]], q) for k in range(nc)] for j in range(nb)]
            invs = snf_fq_poly(Pmat, q)
            nt = [f for f in invs if len(f) > 1]
            assert sum(len(f) - 1 for f in nt) == s, (nt, s)
            for f in nt:
                _, rem = _p_divmod(split_poly, f, q)
                if rem:
                    delta += 1
        else:
            Pmat = [[_p_trim([S0[j][k], S1[j][k]], q) for k in range(nc)] for j in range(nb)]
            invs = snf_fq_poly(Pmat, q)
            nt_fin = [f for f in invs if len(f) > 1]
            Pinf = [[_p_trim([S1[j][k], S0[j][k]], q) for k in range(nc)] for j in range(nb)]
            invs_inf = snf_fq_poly(Pinf, q)
            mu_pows = []
            for f in invs_inf:
                pw = 0
                while pw < len(f) and f[pw] == 0:
                    pw += 1
                if pw > 0:
                    mu_pows.append(pw)
            assert sum(len(f) - 1 for f in nt_fin) + sum(mu_pows) == s, (nt_fin, mu_pows, s)
            m_len = max(len(nt_fin), len(mu_pows))
            fin_pad = [[1]] * (m_len - len(nt_fin)) + nt_fin
            inf_pad = [0] * (m_len - len(mu_pows)) + mu_pows
            for f, mp in zip(fin_pad, inf_pad):
                _, rem = _p_divmod(split_poly, f, q)
                if mp > 1 or rem:
                    delta += 1

    # Mode-B / Mode-C flattenings and finite-field PG(1,q) pigeonhole bound
    flat_B = [[S0[j][k] for k in range(nc)] + [S1[j][k] for k in range(nc)] for j in range(nb)]
    flat_C = [[S0[j][k] for j in range(nb)] + [S1[j][k] for j in range(nb)] for k in range(nc)]
    rk_flat_b = gf_rank(flat_B, q)
    rk_flat_c = gf_rank(flat_C, q)
    pts = [(1, 0), (0, 1), (1, 1)] if q == 2 else [(1, 0), (0, 1), (1, 1), (1, 2)]
    rk1_sum = sum(
        gf_rank([[(al * S0[j][k] + be * S1[j][k]) % q for k in range(nc)] for j in range(nb)], q)
        for al, be in pts
    )
    rk_pigeon = (rk1_sum + q - 1) // q
    lb_total = max(base_rank + delta, rk_flat_b, rk_flat_c, rk_pigeon)
    return lb_total, {
        "jaja": base_rank + delta,
        "right_eps": right_eps,
        "left_eta": left_eta,
        "s": s,
        "delta": delta,
        "rk_flat_b": rk_flat_b,
        "rk_flat_c": rk_flat_c,
        "rk_pigeon": rk_pigeon,
    }


# ---------------------------------------------------------------------------
# Exact Fraction Dual Solving Helper
# ---------------------------------------------------------------------------

def _exact_solve_square_fraction(A_sub, b_rhs):
    """Solve A_sub * x = b_rhs over Q using Fraction Gaussian elimination."""
    n = len(A_sub)
    M = [[Fraction(A_sub[i][j]) for j in range(n)] + [Fraction(b_rhs[i])] for i in range(n)]
    for c in range(n):
        piv = -1
        for i in range(c, n):
            if M[i][c] != 0:
                piv = i
                break
        if piv < 0:
            return None
        M[c], M[piv] = M[piv], M[c]
        inv = Fraction(1) / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[c][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]


def _rationalize_dual_sparse(rows_cols, rows_vals, b_rhs, n_vars, res):
    """Given primal min 1^T y s.t. A y >= b, y >= 0 (HiGHS A_ub=-A, b_ub=-b),
    return (lb_q, active_dual_pairs) where active_dual_pairs = [(row_idx, Fraction_lam), ...],
    such that every column sum (A^T lam)_j <= 1 in exact Fraction arithmetic.
    """
    lam_f = np.maximum(0.0, -res.ineqlin.marginals)
    supp = [i for i, v in enumerate(lam_f) if v > 1e-12]
    if not supp:
        return Fraction(0), []

    # Try dyadic rationals first so LCM stays tiny and certificates remain compact
    for shift in (20, 30):
        scale = 1 << shift
        lam_q = [(i, Fraction(round(float(lam_f[i]) * scale), scale)) for i in supp]
        lam_q = [(i, lq) for i, lq in lam_q if lq > 0]
        if not lam_q:
            continue
        col_sums = [Fraction(0)] * n_vars
        for i, lq in lam_q:
            for c, v in zip(rows_cols[i], rows_vals[i]):
                col_sums[c] += lq * v
        m_max = max(col_sums) if n_vars > 0 else Fraction(0)
        if m_max > 0:
            scaled = [(i, lq / m_max) for i, lq in lam_q]
            lb_q = sum(Fraction(b_rhs[i]) * lq for i, lq in scaled)
            if math.ceil(lb_q) >= math.ceil(float(res.fun) - 1e-6):
                return lb_q, scaled

    for max_den in (10 ** 6, 10 ** 9, 10 ** 12):
        lam_q = [(i, Fraction(float(lam_f[i])).limit_denominator(max_den)) for i in supp]
        col_sums = [Fraction(0)] * n_vars
        for i, lq in lam_q:
            cols = rows_cols[i]
            vals = rows_vals[i]
            for c, v in zip(cols, vals):
                col_sums[c] += lq * v
        m_max = max(col_sums) if n_vars > 0 else Fraction(0)
        if m_max > 0:
            scaled = [(i, lq / m_max) for i, lq in lam_q if lq > 0]
            lb_q = sum(Fraction(b_rhs[i]) * lq for i, lq in scaled)
            if math.ceil(lb_q) >= math.ceil(float(res.fun) - 1e-6):
                return lb_q, scaled

    # Exact active-basis fallback
    act_rows = sorted(supp, key=lambda i: -lam_f[i])
    act_cols = [j for j in range(n_vars) if res.x[j] > 1e-9]
    if len(act_rows) == len(act_cols) and len(act_rows) > 0:
        row_to_pos = {r: idx for idx, r in enumerate(act_rows)}
        k = len(act_rows)
        # Solve A_act^T lam = 1
        mat = [[Fraction(0)] * k for _ in range(k)]
        for r_idx, r in enumerate(act_rows):
            cmap = dict(zip(rows_cols[r], rows_vals[r]))
            for c_idx, c in enumerate(act_cols):
                mat[c_idx][r_idx] = Fraction(cmap.get(c, 0))
        sol = _exact_solve_square_fraction(mat, [1] * k)
        if sol is not None and all(x >= 0 for x in sol):
            col_sums2 = [Fraction(0)] * n_vars
            for r_idx, r in enumerate(act_rows):
                lq = sol[r_idx]
                for c, v in zip(rows_cols[r], rows_vals[r]):
                    col_sums2[c] += lq * v
            m2 = max(col_sums2)
            if m2 > 0:
                scaled2 = [(act_rows[idx], sol[idx] / m2) for idx in range(k) if sol[idx] > 0]
                lb2 = sum(Fraction(b_rhs[i]) * lq for i, lq in scaled2)
                return lb2, scaled2

    if m_max > 0:
        scaled = [(i, lq / m_max) for i, lq in lam_q if lq > 0]
        lb_q = sum(Fraction(b_rhs[i]) * lq for i, lq in scaled)
        return lb_q, scaled
    return Fraction(0), []


# ---------------------------------------------------------------------------
# 1D MacWilliams / Delsarte LP
# ---------------------------------------------------------------------------

def kraw(j, i, r, q):
    return sum(
        ((-1) ** s) * ((q - 1) ** (j - s)) * math.comb(i, s) * math.comb(r - i, j - s)
        for s in range(0, j + 1)
    )


def compute_rank_profile(T, q, mode=0):
    """Exact rank profile {rk: count} of all nonzero Mode-`mode` slices of T."""
    Tm = rotate_tensor(T, mode)
    d, nb, nc = len(Tm), len(Tm[0]), len(Tm[0][0])
    prof = {}
    if q == 2:
        # Pack each slice row j into an int bitmask over nc bits
        basis_rows = [[sum((Tm[i][j][k] & 1) << k for k in range(nc)) for j in range(nb)] for i in range(d)]
        # Gray-code or iterative DP over subsets 1..(1<<d)-1
        cur_rows = [[0] * nb for _ in range(1 << d)]
        for mask in range(1, 1 << d):
            lsb = mask & -mask
            bit = lsb.bit_length() - 1
            prev = mask ^ lsb
            pm = cur_rows[prev]
            bm = basis_rows[bit]
            cm = [pm[j] ^ bm[j] for j in range(nb)]
            cur_rows[mask] = cm
            # Fast bitmask rank
            pivs = {}
            rk = 0
            for x in cm:
                while x:
                    h = x.bit_length() - 1
                    p = pivs.get(h)
                    if p is None:
                        pivs[h] = x
                        rk += 1
                        break
                    x ^= p
            prof[rk] = prof.get(rk, 0) + 1
        return prof

    # q == 3: iterate over projective points, multiply count by (q-1)=2
    pts = pg_vectors(d, 3)
    for a in pts:
        S = slice_A(Tm, a, 3)
        rk = gf_rank(S, 3)
        prof[rk] = prof.get(rk, 0) + 2
    return prof


def _macwilliams_cert_for_r(prof, d, r, q):
    """Return exact rational certificate dict if rank r is ruled out by MacWilliams/Delsarte LP, else None."""
    total = q ** d - 1
    maxrank = max(prof)
    cum = {}
    s = 0
    for t in range(1, maxrank):
        s += prof.get(t, 0)
        cum[t] = s
    ts = sorted(cum)
    K0 = [math.comb(r, j) * (q - 1) ** j for j in range(r + 1)]
    Kn = [[Fraction(kraw(j, i, r, q), K0[j]) for i in range(1, r + 1)] for j in range(1, r + 1)]
    A_ub = [[-float(x) for x in row] for row in Kn] + [[1.0 if i <= t else 0.0 for i in range(1, r + 1)] for t in ts]
    b_ub = [1.0] * r + [float(cum[t]) for t in ts]
    res = linprog(c=[-1.0] * r, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(0, None)] * r, method="highs")
    if res.status != 0 or -res.fun >= total - 1e-6:
        return None
    dual = [max(0.0, -m) for m in res.ineqlin.marginals]
    y = [Fraction(v).limit_denominator(10 ** 12) for v in dual[:r]]
    z = [Fraction(v).limit_denominator(10 ** 12) for v in dual[r:]]
    lhs = []
    for i in range(1, r + 1):
        val = sum(-Kn[j][i - 1] * y[j] for j in range(r)) + sum(zt for zt, t in zip(z, ts) if t >= i)
        lhs.append(val)
    m = min(lhs)
    if m <= 0:
        return None
    y_norm = [yi / m for yi in y]
    z_norm = [zi / m for zi in z]
    bound = sum(y_norm) + sum(zn * cum[t] for zn, t in zip(z_norm, ts))
    if bound >= total:
        return None
    return {
        "kind": "macwilliams",
        "q": q,
        "mode": None,
        "concise_d": d,
        "excluded_r": r,
        "lb_int": r + 1,
        "total": total,
        "bound": str(bound),
        "profile": {str(k): v for k, v in sorted(prof.items())},
        "y": [str(yi) for yi in y_norm],
        "z": {str(t): str(zn) for t, zn in zip(ts, z_norm) if zn > 0},
    }


def macwilliams_bound(T, q, mode=None, max_r=None):
    """Run concise_quotient + MacWilliams/Delsarte LP across selected modes.
    Returns (best_lb_int, best_cert_dict_or_None).
    """
    T_bar, info, _ = concise_quotient(T, q)
    da, db, dc = info["concise_dims"]
    if da == 0 or db == 0 or dc == 0:
        return 0, None
    modes = [mode] if mode is not None else [0, 1, 2]
    best_lb = 0
    best_cert = None
    for m in modes:
        dm = info["concise_dims"][m]
        if (q == 3 and dm > 10) or (q == 2 and dm > 16):
            continue
        prof = compute_rank_profile(T_bar, q, mode=m)
        lo = max(prof)
        hi = max_r if max_r is not None else min(info["concise_dims"][0] * info["concise_dims"][1], 72)
        # First check lo; step up while excluded (or binary search)
        cur_best = None
        # Binary search highest excluded r in [lo-1 .. hi]
        # Note: if r is excluded, every r' < r is also excluded; find max excluded r
        # First verify monotonic range by checking lo-1 or lo
        l_bs, r_bs = max(1, lo - 1), hi
        # Find any starting excluded point
        if _macwilliams_cert_for_r(prof, dm, l_bs, q) is None:
            continue
        while l_bs <= r_bs:
            mid = (l_bs + r_bs) // 2
            cert = _macwilliams_cert_for_r(prof, dm, mid, q)
            if cert is not None:
                cur_best = cert
                l_bs = mid + 1
            else:
                r_bs = mid - 1
        if cur_best is not None and cur_best["lb_int"] > best_lb:
            cur_best["mode"] = m
            cur_best["orig_dims"] = info["orig_dims"]
            cur_best["concise_dims"] = info["concise_dims"]
            best_lb = cur_best["lb_int"]
            best_cert = cur_best
    return best_lb, best_cert


# ---------------------------------------------------------------------------
# Projective Farkas LP (1D + 2D_flat + 2D_kron + k=3 W/V + Subspace cuts)
# ---------------------------------------------------------------------------

def _canonical_plane_pts(i1, i2, P, p_idx_map, q):
    v1, v2 = P[i1], P[i2]
    d = len(v1)
    if q == 2:
        v3 = tuple((v1[t] ^ v2[t]) for t in range(d))
        pts = tuple(sorted((i1, i2, p_idx_map[v3])))
    else:
        v3 = canon_pg([(v1[t] + v2[t]) % 3 for t in range(d)], 3)
        v4 = canon_pg([(v1[t] + 2 * v2[t]) % 3 for t in range(d)], 3)
        pts = tuple(sorted((i1, i2, p_idx_map[v3], p_idx_map[v4])))
    return pts


def _enumerate_planes(P, q):
    p_idx_map = {v: i for i, v in enumerate(P)}
    n = len(P)
    seen = set()
    planes = []
    for i in range(n):
        for j in range(i + 1, n):
            pts = _canonical_plane_pts(i, j, P, p_idx_map, q)
            if pts not in seen:
                seen.add(pts)
                planes.append(pts)
    return planes


def _k3_cuts_side(slices, rks, d_out, P, q, side_label, active_masks):
    """Generate k=3 image-intersection cuts on either W-side (slices=T(a)) or V-side (slices=T(a)^T)."""
    n_pts = len(P)
    anns = [gf_rowspace_annihilator(slices[i], d_out, q) for i in range(n_pts)]
    rows = []
    for a1 in range(n_pts):
        ann1 = anns[a1]
        r1 = rks[a1]
        m1 = active_masks[a1]
        for a2 in range(a1 + 1, n_pts):
            ann12 = ann1 + anns[a2]
            r12 = r1 + rks[a2]
            m2 = active_masks[a2]
            for a3 in range(a2 + 1, n_pts):
                rk_ann = gf_rank(ann12 + anns[a3], q)
                inter_dim = d_out - rk_ann
                rhs = r12 + rks[a3] - inter_dim
                if rhs <= max(r1, rks[a2], rks[a3]):
                    continue
                m3 = active_masks[a3]
                cols = []
                vals = []
                for u in range(n_pts):
                    c = m1[u] + m2[u] + m3[u] - (m1[u] & m2[u] & m3[u])
                    if c:
                        cols.append(u)
                        vals.append(c)
                rows.append((cols, vals, rhs, {"type": f"k3_{side_label}", "pts": [a1, a2, a3]}))
    return rows


def projective_farkas_bound(
    T,
    q,
    mode=0,
    use_2d=True,
    use_kron=True,
    use_k3=True,
    extra_subspace_cuts=None,
    max_2d_npg=260,
    max_kron_planes=2800,
    max_k3_npg=70,
):
    """Build and solve projective Farkas LP min sum_{u in PG} y_u on concise quotient of T.
    Returns (lb_int, lb_q_str, cert_dict).
    """
    T_bar, info, _ = concise_quotient(T, q)
    if any(d == 0 for d in info["concise_dims"]):
        return 0, "0", None
    Tm = rotate_tensor(T_bar, mode)
    d, nb, nc = len(Tm), len(Tm[0]), len(Tm[0][0])
    P = pg_vectors(d, q)
    n_pts = len(P)
    if n_pts > 1024:
        raise ValueError(f"n_pg={n_pts} exceeds projective_farkas_bound limit (1024); use macwilliams_bound")

    # Precompute 1D slices & ranks & active incidence matrix
    slices_W = [slice_A(Tm, P[i], q) for i in range(n_pts)]  # nb x nc
    rks = [gf_rank(slices_W[i], q) for i in range(n_pts)]
    active = [[1 if sum(P[a][t] * P[u][t] for t in range(d)) % q != 0 else 0 for u in range(n_pts)] for a in range(n_pts)]

    rows_cols = []
    rows_vals = []
    b_rhs = []
    row_meta = []

    # 1D cuts
    for a in range(n_pts):
        cols = [u for u in range(n_pts) if active[a][u]]
        vals = [1] * len(cols)
        rows_cols.append(cols)
        rows_vals.append(vals)
        b_rhs.append(rks[a])
        row_meta.append({"type": "1D", "pt": a})

    # 2D cuts
    if use_2d and d >= 2 and n_pts <= max_2d_npg:
        planes = _enumerate_planes(P, q)
        do_kron = use_kron and (len(planes) <= max_kron_planes)
        for pts in planes:
            i1, i2 = pts[0], pts[1]
            S0, S1 = slices_W[i1], slices_W[i2]
            rk_b = gf_rank([S0[j] + S1[j] for j in range(nb)], q)
            rk_c = gf_rank([[S0[j][k] for j in range(nb)] + [S1[j][k] for j in range(nb)] for k in range(nc)], q)
            rk_pigeon = (sum(rks[p] for p in pts) + q - 1) // q
            if do_kron:
                lb2, _ = exact_pencil_rank_fq(S0, S1, q)
                kind2 = "2D_kron"
            else:
                lb2 = max(rk_b, rk_c, rk_pigeon)
                kind2 = "2D_flat"
            if lb2 <= max(rks[p] for p in pts):
                continue
            cols = [u for u in range(n_pts) if any(active[p][u] for p in pts)]
            vals = [1] * len(cols)
            rows_cols.append(cols)
            rows_vals.append(vals)
            b_rhs.append(lb2)
            row_meta.append({"type": kind2, "pts": [i1, i2]})

    # k=3 image-intersection cuts (W-side and V-side)
    if use_k3 and d >= 3 and n_pts <= max_k3_npg:
        for cols, vals, rhs, meta in _k3_cuts_side(slices_W, rks, nc, P, q, "W", active):
            rows_cols.append(cols)
            rows_vals.append(vals)
            b_rhs.append(rhs)
            row_meta.append(meta)
        slices_V = [[[S[j][k] for j in range(nb)] for k in range(nc)] for S in slices_W]
        for cols, vals, rhs, meta in _k3_cuts_side(slices_V, rks, nb, P, q, "V", active):
            rows_cols.append(cols)
            rows_vals.append(vals)
            b_rhs.append(rhs)
            row_meta.append(meta)

    # External subspace cuts (e.g., 3D..6D UNSAT cuts on original Mode-`mode` coordinates or concise)
    if extra_subspace_cuts:
        for cut in extra_subspace_cuts:
            basis = cut["subspace_basis"]  # list of basis vectors in F_q^d (concise mode-rotated coords)
            rhs = int(cut["rhs"])
            cols = [
                u for u in range(n_pts)
                if any(sum(bvec[t] * P[u][t] for t in range(d)) % q != 0 for bvec in basis)
            ]
            rows_cols.append(cols)
            rows_vals.append([1] * len(cols))
            b_rhs.append(rhs)
            row_meta.append({
                "type": "subspace",
                "subspace_basis": basis,
                "source": cut.get("source", "external"),
                "proof": cut.get("proof"),
            })

    # Build sparse A_ub = -A for HiGHS
    n_rows = len(b_rhs)
    coo_r, coo_c, coo_v = [], [], []
    for r_idx, (cols, vals) in enumerate(zip(rows_cols, rows_vals)):
        for c, v in zip(cols, vals):
            coo_r.append(r_idx)
            coo_c.append(c)
            coo_v.append(-float(v))
    A_sp = sparse.csc_matrix((coo_v, (coo_r, coo_c)), shape=(n_rows, n_pts))
    b_ub = np.array([-float(x) for x in b_rhs], dtype=np.float64)
    c_obj = np.ones(n_pts, dtype=np.float64)

    res = linprog(c=c_obj, A_ub=A_sp, b_ub=b_ub, bounds=(0, None), method="highs")
    if res.status != 0:
        return 0, "0", None

    lb_q, dual_pairs = _rationalize_dual_sparse(rows_cols, rows_vals, b_rhs, n_pts, res)
    lb_int = math.ceil(lb_q)
    cert = {
        "kind": "projective_farkas",
        "q": q,
        "mode": mode,
        "orig_dims": info["orig_dims"],
        "concise_dims": [d, nb, nc],
        "n_pg": n_pts,
        "n_rows_total": n_rows,
        "lb_q": str(lb_q),
        "lb_int": lb_int,
        "primal_float": float(res.fun),
        "dual_support": [
            {
                "meta": row_meta[i],
                "rhs": b_rhs[i],
                "lam": str(lq),
            }
            for i, lq in dual_pairs
        ],
    }
    return lb_int, str(lb_q), cert


# ---------------------------------------------------------------------------
# Zero-Float Independent Certificate Verifier
# ---------------------------------------------------------------------------

def verify_cert(T, cert):
    """Independently verify a MacWilliams or Projective Farkas certificate in pure int + Fraction (zero float).
    Returns (ok, message).
    """
    if not isinstance(cert, dict) or "kind" not in cert:
        return False, "invalid certificate structure"
    q = cert.get("q")
    if type(q) is not int or q not in (2, 3):
        return False, "invalid q"
    kind = cert["kind"]
    T_bar, info, _ = concise_quotient(T, q)
    if any(d == 0 for d in info["concise_dims"]):
        return False, "degenerate zero tensor"
    if info["concise_dims"] != cert.get("concise_dims") and kind == "projective_farkas":
        return False, "concise_dims mismatch"

    if kind == "macwilliams":
        mode = cert["mode"]
        if info["concise_dims"] != cert.get("concise_dims"):
            return False, "concise_dims mismatch"
        d = cert["concise_d"]
        if info["concise_dims"][mode] != d:
            return False, "mode dimension mismatch"
        prof = compute_rank_profile(T_bar, q, mode=mode)
        exp_prof = {str(k): v for k, v in sorted(prof.items())}
        if exp_prof != cert["profile"]:
            return False, "rank profile mismatch"
        total = q ** d - 1
        maxrank = max(prof)
        cum = {}
        s = 0
        for t in range(1, maxrank):
            s += prof.get(t, 0)
            cum[t] = s
        if type(cert.get("excluded_r")) is not int:
            return False, "invalid excluded_r"
        r = cert["excluded_r"]
        K0 = [math.comb(r, j) * (q - 1) ** j for j in range(r + 1)]
        Kn = [[Fraction(kraw(j, i, r, q), K0[j]) for i in range(1, r + 1)] for j in range(1, r + 1)]
        y = [Fraction(s) for s in cert["y"]]
        z = {int(t): Fraction(v) for t, v in cert["z"].items()}
        if len(y) != r or any(yi < 0 for yi in y) or any(zi < 0 for zi in z.values()):
            return False, "negative dual variable"
        for i in range(1, r + 1):
            lhs = sum(-Kn[j][i - 1] * y[j] for j in range(r)) + sum(zv for t, zv in z.items() if t >= i)
            if lhs < 1:
                return False, "dual constraint %d < 1 (%s)" % (i, lhs)
        bound = sum(y) + sum(zv * cum[t] for t, zv in z.items())
        if bound >= total:
            return False, "dual objective %s >= total %d" % (bound, total)
        if bound != Fraction(cert["bound"]):
            return False, "bound mismatch: %s != %s" % (bound, cert["bound"])
        lb_int = cert.get("lb_int")
        if type(lb_int) is not int or lb_int != r + 1:
            return False, "lb_int mismatch: %r != %d" % (lb_int, r + 1)
        return True, "macwilliams cert valid: excluded_r=%d, bound=%s < %d" % (r, bound, total)

    if kind == "projective_farkas":
        mode = cert["mode"]
        Tm = rotate_tensor(T_bar, mode)
        d, nb, nc = len(Tm), len(Tm[0]), len(Tm[0][0])
        P = pg_vectors(d, q)
        n_pts = len(P)
        if n_pts != cert["n_pg"]:
            return False, "n_pg mismatch"
        col_sums = [Fraction(0)] * n_pts
        obj = Fraction(0)
        unverified_subspace = 0
        slices_cache = {}

        def get_slice(idx):
            if idx not in slices_cache:
                slices_cache[idx] = slice_A(Tm, P[idx], q)
            return slices_cache[idx]

        for entry in cert["dual_support"]:
            lam = Fraction(entry["lam"])
            if lam < 0:
                return False, "negative dual multiplier"
            meta = entry["meta"]
            mtype = meta["type"]
            if type(entry.get("rhs")) is not int:
                return False, "invalid rhs type"
            claimed_rhs = entry["rhs"]
            if mtype == "1D":
                a = meta["pt"]
                S = get_slice(a)
                actual_rhs = gf_rank(S, q)
                if claimed_rhs > actual_rhs:
                    return False, "1D rhs %d > actual rank %d" % (claimed_rhs, actual_rhs)
                cols = [u for u in range(n_pts) if sum(P[a][t] * P[u][t] for t in range(d)) % q != 0]
                vals = [1] * len(cols)
            elif mtype in ("2D_flat", "2D_kron"):
                i1, i2 = meta["pts"]
                p_map = {v: i for i, v in enumerate(P)}
                pts = _canonical_plane_pts(i1, i2, P, p_map, q)
                S0, S1 = get_slice(i1), get_slice(i2)
                if mtype == "2D_kron":
                    actual_rhs, _ = exact_pencil_rank_fq(S0, S1, q)
                else:
                    rk_b = gf_rank([S0[j] + S1[j] for j in range(nb)], q)
                    rk_c = gf_rank([[S0[j][k] for j in range(nb)] + [S1[j][k] for j in range(nb)] for k in range(nc)], q)
                    rk_pigeon = (sum(gf_rank(get_slice(p), q) for p in pts) + q - 1) // q
                    actual_rhs = max(rk_b, rk_c, rk_pigeon)
                if claimed_rhs > actual_rhs:
                    return False, "%s rhs %d > actual %d" % (mtype, claimed_rhs, actual_rhs)
                cols = [u for u in range(n_pts) if any(sum(P[p][t] * P[u][t] for t in range(d)) % q != 0 for p in pts)]
                vals = [1] * len(cols)
            elif mtype in ("k3_W", "k3_V"):
                a1, a2, a3 = meta["pts"]
                S1, S2, S3 = get_slice(a1), get_slice(a2), get_slice(a3)
                if mtype == "k3_W":
                    d_out = nc
                    r1, r2, r3 = gf_rank(S1, q), gf_rank(S2, q), gf_rank(S3, q)
                    ann = gf_rowspace_annihilator(S1, d_out, q) + gf_rowspace_annihilator(S2, d_out, q) + gf_rowspace_annihilator(S3, d_out, q)
                else:
                    d_out = nb
                    T1 = [[S1[j][k] for j in range(nb)] for k in range(nc)]
                    T2 = [[S2[j][k] for j in range(nb)] for k in range(nc)]
                    T3 = [[S3[j][k] for j in range(nb)] for k in range(nc)]
                    r1, r2, r3 = gf_rank(T1, q), gf_rank(T2, q), gf_rank(T3, q)
                    ann = gf_rowspace_annihilator(T1, d_out, q) + gf_rowspace_annihilator(T2, d_out, q) + gf_rowspace_annihilator(T3, d_out, q)
                inter_dim = d_out - gf_rank(ann, q)
                actual_rhs = r1 + r2 + r3 - inter_dim
                if claimed_rhs > actual_rhs:
                    return False, "%s rhs %d > actual %d" % (mtype, claimed_rhs, actual_rhs)
                cols, vals = [], []
                for u in range(n_pts):
                    c1 = 1 if sum(P[a1][t] * P[u][t] for t in range(d)) % q != 0 else 0
                    c2 = 1 if sum(P[a2][t] * P[u][t] for t in range(d)) % q != 0 else 0
                    c3 = 1 if sum(P[a3][t] * P[u][t] for t in range(d)) % q != 0 else 0
                    c = c1 + c2 + c3 - (c1 & c2 & c3)
                    if c:
                        cols.append(u)
                        vals.append(c)
            elif mtype == "subspace":
                basis = meta["subspace_basis"]
                if gf_rank(basis, q) != len(basis):
                    return False, "subspace basis linearly dependent"
                proof = meta.get("proof")
                if isinstance(proof, dict) and proof.get("kind") in ("macwilliams", "projective_farkas"):
                    # Build restricted subtensor on basis
                    T_sub = [slice_A(Tm, bvec, q) for bvec in basis]
                    ok_sub, msg_sub = verify_cert(T_sub, proof)
                    if not ok_sub:
                        return False, "subspace sub-cert invalid: %s" % msg_sub
                    if proof["kind"] == "macwilliams":
                        verified_sub_lb_int = proof["excluded_r"] + 1
                    else:
                        verified_sub_lb_int = math.ceil(Fraction(proof["lb_q"]))
                    if claimed_rhs > verified_sub_lb_int:
                        return False, "subspace rhs %d exceeds verified sub-cert bound %d" % (claimed_rhs, verified_sub_lb_int)
                elif isinstance(proof, dict) and proof.get("solver_verified") is True:
                    unsat_r = proof.get("unsat_r")
                    if type(unsat_r) is not int or unsat_r < 0 or claimed_rhs > unsat_r + 1:
                        return False, "subspace rhs %d invalid or exceeds solver_verified unsat_r+1 (%r)" % (claimed_rhs, unsat_r)
                else:
                    unverified_subspace += 1
                cols = [
                    u for u in range(n_pts)
                    if any(sum(bvec[t] * P[u][t] for t in range(d)) % q != 0 for bvec in basis)
                ]
                vals = [1] * len(cols)
            else:
                return False, "unknown row meta type %s" % mtype

            obj += lam * claimed_rhs
            for c, v in zip(cols, vals):
                col_sums[c] += lam * v

        if unverified_subspace > 0:
            return False, "%d subspace cuts lack verified proof" % unverified_subspace
        max_col = max(col_sums) if col_sums else Fraction(0)
        if max_col > 1:
            return False, "dual feasibility violated: max column sum = %s > 1" % max_col
        claimed_lb = Fraction(cert["lb_q"])
        if obj < claimed_lb:
            return False, "computed dual objective %s < claimed %s" % (obj, claimed_lb)
        lb_int = cert.get("lb_int")
        if type(lb_int) is not int or lb_int != math.ceil(claimed_lb):
            return False, "lb_int mismatch: %r != %d" % (lb_int, math.ceil(claimed_lb))
        return True, "projective_farkas cert valid: lb_q=%s (ceil=%d), max_col=%s <= 1" % (obj, math.ceil(obj), max_col)

    return False, "unknown cert kind: %s" % kind


# ---------------------------------------------------------------------------
# Self-test (Positive + 1-Bit Negative Controls)
# ---------------------------------------------------------------------------

def selftest():
    print("Running tensor_lp.py selftest...")
    # 1. Test concise_quotient on degenerate direct sum + zero slice
    T_deg = direct_sum_tensor([matmul_tensor(2, 2, 2, 2), [[[0]]]], 2)
    T_bar, info, _ = concise_quotient(T_deg, 2)
    assert info["orig_dims"] == [5, 5, 5] and info["concise_dims"] == [4, 4, 4] and info["kernel_dims"] == [1, 1, 1], info

    # 2. Test F_2 and F_3 Ja'Ja' edge cases from Explorer 2
    # (I_3, N_3) over F_2 -> rank 4 (s=3, delta=1)
    I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    N3 = [[1 if j == i + 1 else 0 for j in range(3)] for i in range(3)]
    lb_j, info_j = exact_pencil_rank_fq(I3, N3, 2)
    assert lb_j == 4 and info_j["jaja"] == 4, (lb_j, info_j)
    # (I_3, C(x^3+x+1)) over F_2 -> jaja=4, pigeonhole=ceil(9/2)=5
    C3 = [[0, 0, 1], [1, 0, 1], [0, 1, 0]]
    lb_c, info_c = exact_pencil_rank_fq(I3, C3, 2)
    assert info_c["jaja"] == 4 and info_c["rk_pigeon"] == 5 and lb_c == 5, (lb_c, info_c)

    # 3. Positive controls + MacWilliams & Farkas certs + 1-bit negative controls
    checks = [
        ("MatMul_2x2x2_F2", matmul_tensor(2, 2, 2, 2), 2, 7),
        ("MatMul_2x2x2_F3", matmul_tensor(2, 2, 2, 3), 3, 7),
        ("MatMul_2x2x3_F2", matmul_tensor(2, 2, 3, 2), 2, 11),
        ("MatMul_2x3x3_F2_rk1", restrict_hyperplane(matmul_tensor(2, 3, 3, 2), [1, 0, 0, 0, 0, 0], 2)[0], 2, 14),
        ("Group_S3_F2", group_algebra_tensor("S3", 2), 2, 10),
        ("Field_F16_F2", quotient_tensor([1, 1, 0, 0, 1], 2), 2, 9),
        ("Field_F27_F3", quotient_tensor([1, 2, 0, 1], 3), 3, 6),
    ]
    for name, T, q, ub in checks:
        mw_lb, mw_cert = macwilliams_bound(T, q)
        if mw_cert is not None:
            ok, msg = verify_cert(T, mw_cert)
            assert ok, (name, msg)
            assert mw_lb <= ub, (name, mw_lb, ub)
        # Swapping B<->C on <2,3,3>_2 gives 5x6x9 for faster/tighter Farkas
        T_use = rotate_tensor(T, 0)
        if name == "MatMul_2x3x3_F2_rk1":
            # 5 x 9 x 6 -> rotate modes so nc=9, nb=6 (mode 0 on 5x6x9)
            T_use = [[[T[i][j][k] for j in range(9)] for k in range(6)] for i in range(5)]
        flb, flbq, fcert = projective_farkas_bound(T_use, q, mode=0)
        ok, msg = verify_cert(T_use, fcert)
        assert ok, (name, msg)
        assert flb <= ub, (name, flb, ub)
        print(f"  [OK] {name}: MW_LB={mw_lb}, Farkas_LB={flb} ({flbq}) <= UB={ub}")

        if name == "MatMul_2x3x3_F2_rk1":
            assert flb >= 12, f"Expected >=12 for <2,3,3>_2 rk1 hyperplane, got {flb} ({flbq})"
            # 1-bit negative controls on fcert:
            # (i) perturb 1 dual entry up by 1
            bad1 = copy.deepcopy(fcert)
            bad1["dual_support"][0]["lam"] = str(Fraction(bad1["dual_support"][0]["lam"]) + 1)
            assert not verify_cert(T_use, bad1)[0], "Failed to reject perturbed dual!"
            # (ii) bump 1 cut rhs by +1
            bad2 = copy.deepcopy(fcert)
            bad2["dual_support"][0]["rhs"] += 1
            assert not verify_cert(T_use, bad2)[0], "Failed to reject bumped rhs!"
            # (iii) flip 1 tensor entry
            T_flip = copy.deepcopy(T_use)
            T_flip[0][0][0] ^= 1
            # Ensure it fails either on T_flip or verify_cert catches mismatch on some row or check
            # Specifically check whether any active row's rank/lhs drops or verify_cert catches it; test on MatMul_2x2x2_F2
    # Explicit 1-entry tensor flip negative control on MatMul_2x2x2_F2
    T222 = matmul_tensor(2, 2, 2, 2)
    _, _, c222 = projective_farkas_bound(T222, 2, mode=0)
    assert verify_cert(T222, c222)[0]
    # Flip an entry on a slice appearing in dual_support (specifically slice 0,0,0 -> slice e_0 has rank 2, flipping T[0][0][0]=1->0 drops slice e_0 rank from 2 to 1!)
    T222_bad = copy.deepcopy(T222)
    T222_bad[0][0][0] ^= 1
    ok_flip, msg_flip = verify_cert(T222_bad, c222)
    assert not ok_flip, f"Failed to reject flipped tensor entry: {msg_flip}"

    # Verify against all verified schemes in schemes/tensors/
    repo_root = Path(__file__).resolve().parents[2]
    tensor_dir = repo_root / "schemes" / "tensors"
    if tensor_dir.is_dir():
        for p in sorted(tensor_dir.glob("*.json")):
            T_s, q_s, d_s = load_tensor(p)
            r_s = int(d_s["rank"])
            _, info_s, _ = concise_quotient(T_s, q_s)
            d0 = info_s["concise_dims"][0]
            n_pg_s = (q_s ** d0 - 1) // (q_s - 1) if d0 > 0 else 0
            if n_pg_s <= 63:
                lb_s, _, cert_s = projective_farkas_bound(T_s, q_s, mode=0, use_kron=False, use_k3=False)
            elif n_pg_s <= 255:
                lb_s, _, cert_s = projective_farkas_bound(T_s, q_s, mode=0, use_2d=False, use_k3=False)
            elif n_pg_s <= 600:
                lb_s, cert_s = macwilliams_bound(T_s, q_s, mode=0)
            else:
                lb_s = max(gf_rank(T_s[i], q_s) for i in range(len(T_s)))
                cert_s = None
            if cert_s is not None:
                assert verify_cert(T_s, cert_s)[0], f"verify_cert failed on {p.name}"
                if n_pg_s > 255 and cert_s["kind"] == "macwilliams":
                    bad_mw = copy.deepcopy(cert_s)
                    bad_mw["bound"] = "1"
                    assert not verify_cert(T_s, bad_mw)[0], f"Failed to reject perturbed MacWilliams cert on {p.name}"
            assert lb_s <= r_s, f"Bound {lb_s} > scheme rank {r_s} on {p.name}"

    # 4. Degenerate all-zero tensor & tampered lb_int / solver_verified unsat_r negative controls
    for q_z in (2, 3):
        T_zero = [[[0] * 3 for _ in range(3)] for _ in range(3)]
        assert projective_farkas_bound(T_zero, q_z) == (0, "0", None), f"Zero tensor failed for q={q_z}"

    TF16 = quotient_tensor([1, 1, 0, 0, 1], 2)
    _, mw_f16_c = macwilliams_bound(TF16, 2, mode=0)
    assert verify_cert(TF16, mw_f16_c)[0]
    for bad_val in (mw_f16_c["lb_int"] + 1, True):
        bad_mw_lb = copy.deepcopy(mw_f16_c)
        bad_mw_lb["lb_int"] = bad_val
        assert not verify_cert(TF16, bad_mw_lb)[0], f"Failed to reject tampered MacWilliams lb_int={bad_val!r}"

    for bad_val in (c222["lb_int"] + 1, True):
        bad_fk_lb = copy.deepcopy(c222)
        bad_fk_lb["lb_int"] = bad_val
        assert not verify_cert(T222, bad_fk_lb)[0], f"Failed to reject tampered Farkas lb_int={bad_val!r}"

    TS3_3 = group_algebra_tensor("S3", 3)
    basis_4d = [[1 if i == r else 0 for i in range(6)] for r in range(4)]
    T_sub_4d = [slice_A(TS3_3, bv, 3) for bv in basis_4d]
    sub_lb, _, sub_cert = projective_farkas_bound(T_sub_4d, 3, mode=0, use_k3=False)
    _, _, s3_nested_cert = projective_farkas_bound(
        TS3_3, 3, mode=0, use_2d=False, use_k3=False,
        extra_subspace_cuts=[{"subspace_basis": basis_4d, "rhs": sub_lb, "source": "4D_sub", "proof": sub_cert}],
    )
    assert verify_cert(TS3_3, s3_nested_cert)[0]
    bad_nested = copy.deepcopy(s3_nested_cert)
    has_sub = False
    for entry in bad_nested["dual_support"]:
        if entry["meta"]["type"] == "subspace":
            has_sub = True
            entry["meta"]["proof"]["lb_int"] = sub_lb + 1
            entry["rhs"] = sub_lb + 1
    assert has_sub, "Expected subspace cut in nested Group_S3_F3 cert"
    bad_nested["lb_q"] = str(sub_lb + 1)
    bad_nested["lb_int"] = sub_lb + 1
    assert not verify_cert(TS3_3, bad_nested)[0], "Failed to reject tampered nested subspace lb_int!"

    _, _, sv_cert = projective_farkas_bound(
        T222, 2, mode=0, use_2d=False, use_k3=False,
        extra_subspace_cuts=[{
            "subspace_basis": [[1 if i == r else 0 for i in range(4)] for r in range(4)],
            "rhs": 7,
            "source": "full",
            "proof": {"solver_verified": True, "solver": "vs3", "unsat_r": 6, "n_codes": 1},
        }],
    )
    assert verify_cert(T222, sv_cert)[0]
    bad_sv = copy.deepcopy(sv_cert)
    has_sv = False
    for entry in bad_sv["dual_support"]:
        if entry["meta"]["type"] == "subspace":
            has_sv = True
            entry["rhs"] = 8
    assert has_sv, "Expected subspace cut in solver_verified test cert"
    bad_sv["lb_q"] = "8"
    bad_sv["lb_int"] = 8
    assert not verify_cert(T222, bad_sv)[0], "Failed to reject solver_verified rhs > unsat_r + 1!"
    bad_sv_bool = copy.deepcopy(sv_cert)
    for entry in bad_sv_bool["dual_support"]:
        if entry["meta"]["type"] == "subspace":
            entry["meta"]["proof"]["unsat_r"] = True
    assert not verify_cert(T222, bad_sv_bool)[0], "Failed to reject boolean unsat_r!"
    bad_sv_missing = copy.deepcopy(sv_cert)
    for entry in bad_sv_missing["dual_support"]:
        if entry["meta"]["type"] == "subspace":
            del entry["meta"]["proof"]["unsat_r"]
    assert not verify_cert(T222, bad_sv_missing)[0], "Failed to reject missing unsat_r on solver_verified=True!"

    # 5. hyperplane_restrict tensor_spec reconstruction check
    T233_3_orb1_spec = {
        "kind": "hyperplane_restrict",
        "base": {"kind": "matmul", "m": 2, "n": 3, "p": 3},
        "mode": 0,
        "u0": [1, 0, 0, 0, 1, 0],
    }
    T233_3_orb1_from_spec = build_tensor_from_spec(T233_3_orb1_spec, 3)
    T233_3_orb1_direct, _, _ = restrict_hyperplane(matmul_tensor(2, 3, 3, 3), [1, 0, 0, 0, 1, 0], 3)
    assert T233_3_orb1_from_spec == T233_3_orb1_direct, "hyperplane_restrict build_tensor_from_spec mismatch!"

    print("tensor_lp.py selftest PASSED (all positive & 1-bit negative controls).")


def main():
    ap = argparse.ArgumentParser(description="Generalized bilinear tensor LP bounder & certifier")
    ap.add_argument("--selftest", action="store_true", help="Run built-in positive and negative controls")
    ap.add_argument("--spec", type=str, help="Tensor spec (e.g. matmul:2,3,3:2, group:S3:2, quotient:1,1,0,0,1:2)")
    ap.add_argument("--file", type=str, help="Scheme JSON file")
    ap.add_argument("--mode", type=str, default="0", help="Mode 0, 1, 2, or 'all'")
    ap.add_argument("--no-kron", action="store_true")
    ap.add_argument("--no-k3", action="store_true")
    ap.add_argument("--cert-out", type=str, help="Write best exact Fraction cert JSON")
    ap.add_argument("--verify-cert", type=str, help="Verify an existing cert JSON against --spec or --file")
    args = ap.parse_args()

    if args.selftest:
        selftest()
        return 0

    if args.verify_cert:
        cert = json.loads(Path(args.verify_cert).read_text(encoding="utf-8"))
        if args.file:
            T, q, _ = load_tensor(args.file)
        elif args.spec:
            T, q, _ = parse_cli_spec(args.spec)
        elif "tensor_spec" in cert:
            q = cert.get("q")
            if type(q) is not int or q not in (2, 3):
                print("invalid q in cert", file=sys.stderr)
                return 1
            T = build_tensor_from_spec(cert["tensor_spec"], q)
        else:
            print("Provide --spec or --file (or tensor_spec inside cert) to --verify-cert", file=sys.stderr)
            return 2
        ok, msg = verify_cert(T, cert)
        print(msg)
        return 0 if ok else 1

    if args.file:
        T, q, d = load_tensor(args.file)
        name = d.get("problem", Path(args.file).stem)
    elif args.spec:
        T, q, name = parse_cli_spec(args.spec)
    else:
        ap.print_help()
        return 2

    mw_lb, mw_cert = macwilliams_bound(T, q)
    modes = [0, 1, 2] if args.mode == "all" else [int(args.mode)]
    best_flb, best_flbq, best_fcert = 0, "0", None
    for m in modes:
        flb, flbq, fcert = projective_farkas_bound(
            T, q, mode=m, use_kron=not args.no_kron, use_k3=not args.no_k3
        )
        if fcert is not None:
            ok, _ = verify_cert(T, fcert)
            assert ok
            if flb > best_flb or (flb == best_flb and Fraction(flbq) > Fraction(best_flbq)):
                best_flb, best_flbq, best_fcert = flb, flbq, fcert

    print(f"{name} (F_{q}): MacWilliams LB={mw_lb}, Farkas LB={best_flb} ({best_flbq})")
    if args.cert_out:
        out_cert = best_fcert if best_flb >= mw_lb else mw_cert
        if out_cert is not None:
            if args.spec:
                # Store spec if parseable
                pass
            Path(args.cert_out).write_text(json.dumps(out_cert, indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
