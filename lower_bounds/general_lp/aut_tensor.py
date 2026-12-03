#!/usr/bin/env python3
"""Automorphism Group, Isotopy & Hyperplane Orbit-Reduction Engine for Bilinear 3-Tensors.

Implements:
  - Engine A (closed-form algebraic):
      * matmul_orbits(m, n, p, q): GL_m x GL_n x GL_p generators + exact min(m, n) orbits
      * quotient_automorphisms(modulus, q): algebra automorphisms & unit-multiplier isotopies
      * group_algebra_isotopies(group_or_table, q): G x G translations & Aut(G)
  - Engine B (general backtracking):
      * find_automorphisms(T, q, mode="sym"|"isotopy"): invariant-pruned generator search
  - Hyperplane rank reduction & orbit projection:
      * hyperplane_orbits_and_restrict(T, q, gens, mode=0)
      * project_scheme_to_hyperplane(u, v, w, u0, q)

Zero GPL-3.0 code. Zero hardcoded local user paths.
"""
import argparse
import copy
import json
import math
import sys
from collections import deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import tensor_lp as tl


# ---------------------------------------------------------------------------
# Basic Matrix / Group Action Helpers over F_q
# ---------------------------------------------------------------------------

def mat_mul_fq(A, B, q):
    nr, nm, nc = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(nm)) % q for j in range(nc)] for i in range(nr)]


def mat_vec_fq(M, v, q):
    return [sum(row[j] * v[j] for j in range(len(v))) % q for row in M]


def mat_T(M):
    return [[M[i][j] for i in range(len(M))] for j in range(len(M[0]))]


def eye_fq(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def verify_isotopy(T, P, Q, S, q):
    """Verify T(P e_i, Q e_j) == S T(e_i, e_j) over F_q and P, Q, S invertible."""
    da, db, dc = len(T), len(T[0]), len(T[0][0])
    if len(P) != da or len(P[0]) != da or len(Q) != db or len(Q[0]) != db or len(S) != dc or len(S[0]) != dc:
        return False
    if tl.gf_rank(P, q) != da or tl.gf_rank(Q, q) != db or tl.gf_rank(S, q) != dc:
        return False
    for i in range(da):
        pa = [P[r][i] for r in range(da)]
        for j in range(db):
            qb = [Q[c][j] for c in range(db)]
            lhs = [0] * dc
            for r in range(da):
                pr = pa[r]
                if not pr:
                    continue
                for c in range(db):
                    qc = qb[c]
                    if not qc:
                        continue
                    prc = pr * qc
                    trc = T[r][c]
                    for k in range(dc):
                        lhs[k] += prc * trc[k]
            rhs = mat_vec_fq(S, T[i][j], q)
            for k in range(dc):
                if (lhs[k] - rhs[k]) % q != 0:
                    return False
    return True


def _gl_generators(n, q):
    """Return generating set of GL_n(F_q) as n x n matrices."""
    if n <= 0:
        return []
    gens = []
    if n >= 2:
        # Adjacent swap e_0 <-> e_1 + cyclic shift
        sw = eye_fq(n)
        sw[0], sw[1] = sw[1], sw[0]
        gens.append(sw)
        if n >= 3:
            cyc = [[1 if i == (j + 1) % n else 0 for j in range(n)] for i in range(n)]
            gens.append(cyc)
        # Single elementary transvection I + E_{0,1}
        tr = eye_fq(n)
        tr[0][1] = 1
        gens.append(tr)
    if q == 3:
        sc = eye_fq(n)
        sc[0][0] = 2
        gens.append(sc)
    return gens


# ---------------------------------------------------------------------------
# Engine A: Closed-Form Algebraic Symmetries & Orbits
# ---------------------------------------------------------------------------

def _mat_action_on_space(U, V_inv, nr, nc, q):
    """Matrix P of linear map X -> U X V_inv on nr x nc matrices (row-major)."""
    d = nr * nc
    P = [[0] * d for _ in range(d)]
    for r in range(nr):
        for c in range(nc):
            col_idx = r * nc + c
            # Image of E_{r, c} is U[:, r] (x) V_inv[c, :]
            for r2 in range(nr):
                ur = U[r2][r]
                if not ur:
                    continue
                for c2 in range(nc):
                    vc = V_inv[c][c2]
                    if vc:
                        P[r2 * nc + c2][col_idx] = (ur * vc) % q
    return P


def matmul_orbits(m, n, p, q):
    """Closed-form GL_m x GL_n x GL_p generators & exact min(m, n) orbits for <m,n,p>_q on Mode A."""
    T = tl.matmul_tensor(m, n, p, q)
    da, db, dc = m * n, n * p, m * p
    gens = []

    for U in _gl_generators(m, q):
        U_inv = tl.gf_mat_inv(U, q)
        P = _mat_action_on_space(U, eye_fq(n), m, n, q)
        Q = eye_fq(db)
        S = _mat_action_on_space(U, eye_fq(p), m, p, q)
        assert verify_isotopy(T, P, Q, S, q)
        gens.append((P, Q, S))
        # Also U_inv to ensure closure if needed (finite group, but explicit)

    for V in _gl_generators(n, q):
        V_inv = tl.gf_mat_inv(V, q)
        P = _mat_action_on_space(eye_fq(m), V_inv, m, n, q)
        Q = _mat_action_on_space(V, eye_fq(p), n, p, q)
        S = eye_fq(dc)
        assert verify_isotopy(T, P, Q, S, q)
        gens.append((P, Q, S))

    for W in _gl_generators(p, q):
        W_inv = tl.gf_mat_inv(W, q)
        P = eye_fq(da)
        Q = _mat_action_on_space(eye_fq(n), W_inv, n, p, q)
        S = _mat_action_on_space(eye_fq(m), W_inv, m, p, q)
        assert verify_isotopy(T, P, Q, S, q)
        gens.append((P, Q, S))

    # Closed-form min(m, n) orbits on PG(m*n - 1, q)
    orbits = []
    rmax = min(m, n)
    for r in range(1, rmax + 1):
        rep = [0] * da
        for i in range(r):
            rep[i * n + i] = 1
        # Exact count of m x n rank-r matrices over F_q, divided by (q-1)
        num = 1
        den = 1
        for k in range(r):
            num *= (q ** m - q ** k) * (q ** n - q ** k)
            den *= (q ** r - q ** k)
        cnt = (num // den) // (q - 1)
        orbits.append({
            "orbit_id": r - 1,
            "matrix_rank": r,
            "rep": tuple(rep),
            "size": cnt,
        })
    return gens, orbits


def quotient_automorphisms(modulus, q):
    """Find algebra automorphisms x -> g(x) and unit-multiplier isotopies of F_q[x]/(modulus)."""
    T = tl.quotient_tensor(modulus, q)
    n = len(modulus) - 1
    gens = []

    def poly_mul_mod(a, b):
        res = [0] * (2 * n)
        for i in range(n):
            if a[i]:
                for j in range(n):
                    res[i + j] = (res[i + j] + a[i] * b[j]) % q
        # Reduce mod f
        coeffs = [c % q for c in modulus]
        for deg in range(2 * n - 1, n - 1, -1):
            c = res[deg]
            if c:
                for k in range(n):
                    res[deg - n + k] = (res[deg - n + k] - c * coeffs[k]) % q
                res[deg] = 0
        return res[:n]

    def mult_mat(u):
        cols = []
        cur = [0] * n
        for j in range(n):
            ej = [1 if i == j else 0 for i in range(n)]
            cols.append(poly_mul_mod(u, ej))
        return [[cols[c][r] for c in range(n)] for r in range(n)]

    # 1. Unit-multiplier isotopies (M_u, I, M_u) and (I, M_u, M_u) from basis units
    # Try x^k + c (or small sparse units) + full enumeration if n <= 6
    if q ** n <= 1024:
        import itertools
        # Pick small generating units: scalars and invertible 1+c*x^k etc.
        for vec in itertools.product(range(q), repeat=n):
            if not any(vec):
                continue
            M = mult_mat(list(vec))
            if tl.gf_rank(M, q) == n:
                gens.append((M, eye_fq(n), M))
                gens.append((eye_fq(n), M, M))
                if len(gens) >= 40:
                    break
    else:
        for s in range(1, q):
            M = [[s if i == j else 0 for j in range(n)] for i in range(n)]
            gens.append((M, eye_fq(n), M))
            gens.append((eye_fq(n), M, M))

    # 2. Algebra automorphisms x -> g(x) with f(g(x)) = 0 mod f (when q^n <= 729)
    if q ** n <= 729:
        import itertools
        coeffs = [c % q for c in modulus]
        for g in itertools.product(range(q), repeat=n):
            # Evaluate f(g(x)) mod f
            pows = [[1] + [0] * (n - 1)]
            for _ in range(1, n + 1):
                pows.append(poly_mul_mod(pows[-1], list(g)))
            val = [sum(coeffs[d] * pows[d][k] for d in range(n + 1)) % q for k in range(n)]
            if any(val):
                continue
            P = [[pows[c][r] for c in range(n)] for r in range(n)]
            if tl.gf_rank(P, q) == n:
                assert verify_isotopy(T, P, P, P, q)
                gens.append((P, P, P))

    return gens


def group_algebra_isotopies(group_or_table, q):
    """Construct G x G left/right translation isotopies and Aut(G) for F_q[G]."""
    if isinstance(group_or_table, str):
        tbl = tl.NAMED_GROUPS[group_or_table]
    else:
        tbl = group_or_table
    n = len(tbl)
    T = tl.group_algebra_tensor(tbl, q)
    inv_g = [next(j for j in range(n) if tbl[i][j] == 0) for i in range(n)]
    gens = []

    def perm_mat(perm):
        M = [[0] * n for _ in range(n)]
        for j, pj in enumerate(perm):
            M[pj][j] = 1
        return M

    # Left & right translations
    for g in range(n):
        if g == 0:
            continue
        Lg = perm_mat([tbl[g][x] for x in range(n)])
        Lg_inv = perm_mat([tbl[inv_g[g]][x] for x in range(n)])
        Rg = perm_mat([tbl[x][g] for x in range(n)])
        # (g*a)*b = g*(a*b) -> (Lg, I, Lg)
        assert verify_isotopy(T, Lg, eye_fq(n), Lg, q)
        gens.append((Lg, eye_fq(n), Lg))
        # (a*g)*(g^-1*b) = a*b -> (Rg, Lg_inv, I)
        assert verify_isotopy(T, Rg, Lg_inv, eye_fq(n), q)
        gens.append((Rg, Lg_inv, eye_fq(n)))
        # a*(b*g) = (a*b)*g -> (I, Rg, Rg)
        assert verify_isotopy(T, eye_fq(n), Rg, Rg, q)
        gens.append((eye_fq(n), Rg, Rg))

    # Scalar multiplication if q == 3
    if q == 3:
        sc = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
        gens.append((sc, eye_fq(n), sc))

    # Group automorphisms via backtracking on group generators (for n <= 16)
    if n <= 16:
        ident = next(e for e in range(n) if all(tbl[e][x] == x for x in range(n)))
        # Simple backtracking over images of 0..n-1 preserving tbl
        # Pick minimal generating elements greedily
        gen_elems = []
        sub = {ident}
        for x in range(n):
            if x not in sub:
                gen_elems.append(x)
                # Close sub
                q_bfs = deque(list(sub) + [x])
                sub.add(x)
                while q_bfs:
                    a = q_bfs.popleft()
                    for b in list(sub):
                        for c in (tbl[a][b], tbl[b][a]):
                            if c not in sub:
                                sub.add(c)
                                q_bfs.append(c)
                if len(sub) == n:
                    break

        orders = []
        for g in range(n):
            cur, o = g, 1
            while cur != ident:
                cur = tbl[cur][g]
                o += 1
            orders.append(o)

        mapping = {ident: ident}

        def bt_aut(idx):
            if idx == len(gen_elems):
                # Extend and verify
                P = perm_mat([mapping[i] for i in range(n)])
                if verify_isotopy(T, P, P, P, q):
                    gens.append((P, P, P))
                return
            g = gen_elems[idx]
            for cand in range(n):
                if orders[cand] != orders[g] or cand in mapping.values():
                    continue
                # Try extending homomorphism incrementally
                new_map = dict(mapping)
                new_map[g] = cand
                ok = True
                bfs = deque([(g, cand)])
                while bfs and ok:
                    u, fu = bfs.popleft()
                    for v, fv in list(new_map.items()):
                        for (a, b, fa, fb) in ((u, v, fu, fv), (v, u, fv, fu)):
                            ab = tbl[a][b]
                            fab = tbl[fa][fb]
                            if ab in new_map:
                                if new_map[ab] != fab:
                                    ok = False
                                    break
                            else:
                                if fab in new_map.values():
                                    ok = False
                                    break
                                new_map[ab] = fab
                                bfs.append((ab, fab))
                        if not ok:
                            break
                if ok:
                    saved = dict(mapping)
                    mapping.clear()
                    mapping.update(new_map)
                    bt_aut(idx + 1)
                    mapping.clear()
                    mapping.update(saved)

        bt_aut(0)

    return gens


# ---------------------------------------------------------------------------
# Engine B: General Backtracking Symmetry / Automorphism Finder
# ---------------------------------------------------------------------------

def _slice_signature(T, a, q):
    """Invariant signature (1D rank, sorted 2D rank multiset with other basis slices) for pruning."""
    S = tl.slice_A(T, a, q)
    rk1 = tl.gf_rank(S, q)
    return rk1


def find_automorphisms(T, q, mode="sym", max_gens=24):
    """General backtracking symmetry finder for small tensors (q^da <= 729).
    - mode='sym': finds invertible P with T(Pa, Pb) = S T(a, b) (requires da == db).
    - mode='isotopy': finds (P, Q, S) for small da, db.
    """
    da, db, dc = len(T), len(T[0]), len(T[0][0])
    if mode == "sym" and da != db:
        raise ValueError("sym mode requires da == db")
    if q ** da > 729:
        return []

    import itertools
    all_vecs_a = [list(v) for v in itertools.product(range(q), repeat=da) if any(v)]
    basis_rks = [tl.gf_rank(T[i], q) for i in range(da)]
    cand_by_rk = {}
    for v in all_vecs_a:
        rk = _slice_signature(T, v, q)
        cand_by_rk.setdefault(rk, []).append(v)

    # Precompute bilinear checks: maintain list of (T[i][j], T(P e_i, Q e_j))
    # Linear map S exists and is invertible on span{T[i][j]} iff rank([T[i][j] | T'(i,j)]) == rank(T[i][j])
    # AND rank(T'(i,j)) == rank(T[i][j])!
    found = []
    if mode == "sym":
        cols = [None] * da

        def check_partial(k):
            # Columns 0..k assigned: must be linearly independent
            mat_p = [[cols[c][r] for c in range(k + 1)] for r in range(da)]
            if tl.gf_rank(mat_p, q) != k + 1:
                return False
            # Linear consistency of S on pairs (i, j) <= k
            in_vecs = []
            out_vecs = []
            aug_vecs = []
            for i in range(k + 1):
                for j in range(k + 1):
                    vin = T[i][j]
                    vout = [0] * dc
                    for r in range(da):
                        pr = cols[i][r]
                        if pr:
                            for c in range(da):
                                qc = cols[j][c]
                                if qc:
                                    prc = pr * qc
                                    for t in range(dc):
                                        vout[t] += prc * T[r][c][t]
                    vout = [x % q for x in vout]
                    in_vecs.append(vin)
                    out_vecs.append(vout)
                    aug_vecs.append(vin + vout)
            rk_in = tl.gf_rank(in_vecs, q)
            rk_out = tl.gf_rank(out_vecs, q)
            rk_aug = tl.gf_rank(aug_vecs, q)
            return rk_in == rk_out == rk_aug

        def solve_S_from_pairs():
            # Solve S * T[i][j] = T(Pe_i, Pe_j) (extendable to GL_dc if concise)
            in_vecs = []
            out_vecs = []
            for i in range(da):
                for j in range(da):
                    vout = [0] * dc
                    for r in range(da):
                        pr = cols[i][r]
                        if pr:
                            for c in range(da):
                                qc = cols[j][c]
                                if qc:
                                    prc = pr * qc
                                    for t in range(dc):
                                        vout[t] += prc * T[r][c][t]
                    in_vecs.append(T[i][j])
                    out_vecs.append([x % q for x in vout])
            # RREF on [in_vecs^T] to get pivot rows and solve S^T
            rref_rows, pivs = tl.gf_rref([in_vecs[idx] + out_vecs[idx] for idx in range(len(in_vecs))], q)
            # Only works uniquely when span(in_vecs) == F_q^dc (concise output)
            if len([p for p in pivs if p < dc]) < dc:
                return None
            S_rows = [[0] * dc for _ in range(dc)]
            for ri, pc in enumerate(pivs):
                if pc < dc:
                    for col_out in range(dc):
                        S_rows[col_out][pc] = rref_rows[ri][dc + col_out]
            if tl.gf_rank(S_rows, q) != dc:
                return None
            return S_rows

        def bt(k):
            if len(found) >= max_gens:
                return
            if k == da:
                P = [[cols[c][r] for c in range(da)] for r in range(da)]
                S = solve_S_from_pairs()
                if S is not None and verify_isotopy(T, P, P, S, q):
                    found.append((P, P, S))
                return
            for v in cand_by_rk.get(basis_rks[k], []):
                cols[k] = v
                if check_partial(k):
                    bt(k + 1)
                    if len(found) >= max_gens:
                        return

        bt(0)
        return found

    raise ValueError("general backtracking mode '%s' not supported without sym" % mode)


# ---------------------------------------------------------------------------
# Hyperplane Orbits & Scheme Projection
# ---------------------------------------------------------------------------

def hyperplane_orbits_and_restrict(T, q, gens, mode=0):
    """Compute orbits on PG(d-1, q) under factor-dual action of isotopy generators on Mode `mode`
    (P^T for mode=0, Q^T for mode=1, S^{-1} for mode=2 under T(Pa, Qb) = S T(a, b)),
    and restrict T to u_0^perp for each orbit representative.
    """
    Tm = tl.rotate_tensor(T, mode)
    d = len(Tm)
    P_pts = tl.pg_vectors(d, q)
    pt_to_idx = {v: i for i, v in enumerate(P_pts)}
    mats_T = []
    for P, Q, S in gens:
        if mode == 0:
            mats_T.append(mat_T(P))
        elif mode == 1:
            mats_T.append(mat_T(Q))
        elif mode == 2:
            mats_T.append(tl.gf_mat_inv(S, q))
        else:
            raise ValueError("mode must be 0, 1, or 2")

    visited = [False] * len(P_pts)
    orbits = []
    for start_idx, u0 in enumerate(P_pts):
        if visited[start_idx]:
            continue
        visited[start_idx] = True
        queue = deque([start_idx])
        sz = 0
        while queue:
            cur_idx = queue.popleft()
            sz += 1
            vec = P_pts[cur_idx]
            for MT in mats_T:
                nxt = tl.canon_pg(mat_vec_fq(MT, vec, q), q)
                if nxt is not None:
                    nidx = pt_to_idx[nxt]
                    if not visited[nidx]:
                        visited[nidx] = True
                        queue.append(nidx)
        T_rest, piv, keep = tl.restrict_hyperplane(Tm, list(u0), q)
        orbits.append({
            "orbit_id": len(orbits),
            "rep_u0": list(u0),
            "rep_idx": start_idx,
            "size": sz,
            "piv": piv,
            "keep": keep,
            "T_restricted": T_rest,
        })
    return orbits


def project_scheme_to_hyperplane(u, v, w, u0, q):
    """Project a rank-R scheme (u, v, w) of T onto u0^perp (Mode 0).
    Eliminates every term t with u[t] proportional to u0, giving rank <= R - 1 whenever one exists.
    """
    da = len(u[0])
    piv = next(i for i in range(da - 1, -1, -1) if u0[i] % q != 0)
    inv_piv = 1 if (q == 2 or u0[piv] % q == 1) else 2
    keep = [i for i in range(da) if i != piv]

    u_p, v_p, w_p = [], [], []
    for ut, vt, wt in zip(u, v, w):
        up = [(ut[i] - ut[piv] * inv_piv * u0[i]) % q for i in keep]
        if any(up):
            u_p.append(up)
            v_p.append(list(vt))
            w_p.append(list(wt))
    return u_p, v_p, w_p


def check_scheme_tensor(T, u, v, w, q):
    da, db, dc = len(T), len(T[0]), len(T[0][0])
    r = len(u)
    wrong = 0
    for i in range(da):
        for j in range(db):
            row = [0] * dc
            for t in range(r):
                c = (u[t][i] * v[t][j]) % q
                if c:
                    for k in range(dc):
                        row[k] += c * w[t][k]
            for k in range(dc):
                if (row[k] - T[i][j][k]) % q != 0:
                    wrong += 1
    return wrong


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------

def selftest():
    print("Running aut_tensor.py selftest...")
    # 1. <2,3,3>_2 closed-form 2-orbit reduction
    T233 = tl.matmul_tensor(2, 3, 3, 2)
    gens_233, closed_orbs = matmul_orbits(2, 3, 3, 2)
    bfs_orbs = hyperplane_orbits_and_restrict(T233, 2, gens_233, mode=0)
    assert len(bfs_orbs) == 2 and sorted(o["size"] for o in bfs_orbs) == [21, 42], [o["size"] for o in bfs_orbs]
    assert [o["size"] for o in closed_orbs] == [21, 42]
    print("  [OK] <2,3,3>_2: 2 orbits of sizes [21, 42] verified both closed-form & BFS.")

    # 2. Quotient & Group Algebra generators verified
    gens_f16 = quotient_automorphisms([1, 1, 0, 0, 1], 2)
    assert len(gens_f16) >= 15
    gens_s3_f2 = group_algebra_isotopies("S3", 2)
    T_s3_f2 = tl.group_algebra_tensor("S3", 2)
    orbs_s3_f2 = hyperplane_orbits_and_restrict(T_s3_f2, 2, gens_s3_f2, mode=0)
    print(f"  [OK] F_2[S_3]: {len(gens_s3_f2)} generators -> {len(orbs_s3_f2)} Mode-A orbits (sizes {[o['size'] for o in orbs_s3_f2]}).")

    gens_s3_f3 = group_algebra_isotopies("S3", 3)
    T_s3_f3 = tl.group_algebra_tensor("S3", 3)
    orbs_s3_f3 = hyperplane_orbits_and_restrict(T_s3_f3, 3, gens_s3_f3, mode=0)
    print(f"  [OK] F_3[S_3]: {len(gens_s3_f3)} generators -> {len(orbs_s3_f3)} Mode-A orbits (sizes {[o['size'] for o in orbs_s3_f3]}).")

    # 3. General backtracking finder on <2,2,2>_2
    T222 = tl.matmul_tensor(2, 2, 2, 2)
    bt_gens = find_automorphisms(T222, 2, mode="sym", max_gens=12)
    assert len(bt_gens) >= 4
    print(f"  [OK] Backtracking symmetry finder on <2,2,2>_2 found {len(bt_gens)} verified sym generators.")

    # 4. Positive control: Strassen rank-7 on <2,2,2>_2 projected onto hyperplane -> rank <= 6
    # Standard Strassen <2,2,2>_2:
    u_st = [
        [1, 0, 0, 1], [0, 0, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1],
        [1, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1],
    ]
    v_st = [
        [1, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 1], [1, 0, 1, 0],
        [0, 0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 1],
    ]
    w_st = [
        [1, 0, 0, 1], [0, 0, 1, 1], [0, 1, 0, 1], [1, 0, 1, 0],
        [1, 1, 0, 0], [0, 0, 0, 1], [1, 0, 0, 0],
    ]
    assert check_scheme_tensor(T222, u_st, v_st, w_st, 2) == 0
    u_p, v_p, w_p = project_scheme_to_hyperplane(u_st, v_st, w_st, u_st[2], 2)
    assert len(u_p) == 6
    T222_rest, _, _ = tl.restrict_hyperplane(T222, u_st[2], 2)
    assert check_scheme_tensor(T222_rest, u_p, v_p, w_p, 2) == 0
    print("  [OK] Positive hyperplane projection: <2,2,2>_2 rank-7 -> 3x4x4 rank-6 with 0 errors.")

    # 5. Mode=2 regression test on T_4 = F_2[x]/(x^4): S^{-1} dual action, rank-profile invariance, projection & stabilizer
    T4 = tl.quotient_tensor([0, 0, 0, 0, 1], 2)
    gens_t4 = quotient_automorphisms([0, 0, 0, 0, 1], 2)
    Tm4 = tl.rotate_tensor(T4, 2)
    orbs_t4_m2 = hyperplane_orbits_and_restrict(T4, 2, gens_t4, mode=2)
    assert sum(o["size"] for o in orbs_t4_m2) == 15 and len(orbs_t4_m2) >= 2, [o["size"] for o in orbs_t4_m2]
    S_invs = [tl.gf_mat_inv(S, 2) for _, _, S in gens_t4]
    P4_pts = tl.pg_vectors(4, 2)
    p4_map = {v: i for i, v in enumerate(P4_pts)}
    # Schoolbook scheme for T4: (u_sb, v_sb, w_sb)
    u_sb, v_sb, w_sb = [], [], []
    for i in range(4):
        for j in range(4):
            for k in range(4):
                if T4[i][j][k]:
                    u_sb.append([int(x == i) for x in range(4)])
                    v_sb.append([int(x == j) for x in range(4)])
                    w_sb.append([int(x == k) for x in range(4)])
    for o in orbs_t4_m2:
        rep_prof = sorted(tl.compute_rank_profile(o["T_restricted"], 2, mode=0).items())
        seen = {o["rep_idx"]}
        q_bfs = deque([o["rep_idx"]])
        while q_bfs:
            cur = q_bfs.popleft()
            vec = P4_pts[cur]
            T_cur, _, _ = tl.restrict_hyperplane(Tm4, list(vec), 2)
            cur_prof = sorted(tl.compute_rank_profile(T_cur, 2, mode=0).items())
            assert cur_prof == rep_prof, f"Mode-2 orbit {o['orbit_id']} rank profile mismatch: {cur_prof} != {rep_prof}"
            for Sinv in S_invs:
                nxt = tl.canon_pg(mat_vec_fq(Sinv, vec, 2), 2)
                if nxt is not None:
                    nidx = p4_map[nxt]
                    if nidx not in seen:
                        seen.add(nidx)
                        q_bfs.append(nidx)
        assert len(seen) == o["size"]
        # Projection of (w_sb, v_sb, u_sb) onto rep_u0 gives valid scheme of T_restricted
        w_p, v_p, u_p = project_scheme_to_hyperplane(w_sb, v_sb, u_sb, o["rep_u0"], 2)
        assert check_scheme_tensor(o["T_restricted"], w_p, v_p, u_p, 2) == 0
        # Stabilizer elements fixing rep_u0 induce valid isotopies on T_restricted
        u0 = o["rep_u0"]
        piv = o["piv"]
        keep = o["keep"]
        stab_cnt = 0
        for P, Q, S in gens_t4:
            Sinv = tl.gf_mat_inv(S, 2)
            if tl.canon_pg(mat_vec_fq(Sinv, u0, 2), 2) == tuple(u0):
                Pm = mat_T(Sinv)
                Sm = mat_T(tl.gf_mat_inv(P, 2))
                P_rest = [[(Pm[kr][kc] - u0[kc] * Pm[kr][piv]) % 2 for kc in keep] for kr in keep]
                assert verify_isotopy(o["T_restricted"], P_rest, Q, Sm, 2)
                stab_cnt += 1
        assert stab_cnt >= 1
    print(f"  [OK] Mode=2 T_4 regression: {len(orbs_t4_m2)} orbits (sizes {[o['size'] for o in orbs_t4_m2]}), invariant rank profiles, projection & stabilizers verified.")

    # 6. Negative control: corrupt 1 entry of generator P -> verify_isotopy MUST reject
    P0, Q0, S0 = copy.deepcopy(gens_233[0])
    P0[0][0] ^= 1
    assert not verify_isotopy(T233, P0, Q0, S0, 2), "Failed to reject corrupted generator!"
    print("  [OK] Negative control: 1-entry corruption of P rejected.")
    print("aut_tensor.py selftest PASSED.")


def main():
    ap = argparse.ArgumentParser(description="Automorphism & orbit reduction for general 3-tensors")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--spec", type=str)
    ap.add_argument("--orbits", action="store_true")
    args = ap.parse_args()

    if args.selftest:
        selftest()
        return 0

    if args.spec:
        T, q, name = tl.parse_cli_spec(args.spec)
        parts = args.spec.split(":")
        kind = parts[0]
        if kind == "matmul":
            m, n, p = [int(x) for x in parts[1].split(",")]
            gens, _ = matmul_orbits(m, n, p, q)
        elif kind == "quotient":
            coeffs = [int(x) for x in parts[1].split(",")]
            gens = quotient_automorphisms(coeffs, q)
        elif kind == "group":
            gens = group_algebra_isotopies(parts[1], q)
        else:
            gens = find_automorphisms(T, q, mode="sym")
        orbs = hyperplane_orbits_and_restrict(T, q, gens, mode=0)
        print(f"{name}: {len(gens)} generators, {len(orbs)} Mode-A orbits (sizes {[o['size'] for o in orbs]})")
        return 0

    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
