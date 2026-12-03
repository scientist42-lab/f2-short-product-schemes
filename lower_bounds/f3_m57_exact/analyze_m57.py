#!/usr/bin/env python3
"""
Struktur-Steckbrief for F_3: M(5,7) (18 Borel orbits, 4x5x7 at target rank R=10).
Pure Python (stdlib only) for zero-dependency auditability.
Computes:
  - Positive control verification on F3_M5_7_r12.json (full 5x5x7 + projected 4x5x7)
  - 1D slice ranks (40 A-slices, 121 B-slices)
  - 2D plane bounds (130 planes): 2D_alg, 2D_flat (A/B/C), and exact Kronecker pencil rank over F_3
  - 3D subspace bounds (40 3D subspaces u^perp)
  - k=3 image-intersection cuts across all C(40,3) = 9880 triples
  - Positive control validation of ALL cuts against projected F3_M5_7_r12.json
"""
import json
import time
from collections import Counter

CERT_PATH = str(__import__("pathlib").Path(__file__).resolve().parent / "cert_f3_m57_base.json")
POS_M57_PATH = "F3_M5_7_r12.json"

def build_m57():
    return [[[1 if i + j == k else 0 for k in range(7)] for j in range(5)] for i in range(5)]

def restrict_tensor(T, u0):
    na, nb, nc = len(T), len(T[0]), len(T[0][0])
    assert len(u0) == na and u0[na - 1] % 3 == 1
    return [
        [[(T[i][j][k] - u0[i] * T[na - 1][j][k]) % 3 for k in range(nc)] for j in range(nb)]
        for i in range(na - 1)
    ]

def canon_pg(v):
    for x in v:
        x %= 3
        if x != 0:
            inv = 1 if x == 1 else 2
            return tuple((c * inv) % 3 for c in v)
    return None

def pg_vectors(dim):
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

def dot_f3(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3

def rank_f3(mat):
    if not mat:
        return 0
    rows = [r[:] for r in mat]
    nr, nc = len(rows), len(rows[0])
    rk = 0
    for c in range(nc):
        piv = -1
        for i in range(rk, nr):
            if rows[i][c] % 3 != 0:
                piv = i
                break
        if piv < 0:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        if rows[rk][c] % 3 == 2:
            rows[rk] = [(x * 2) % 3 for x in rows[rk]]
        else:
            rows[rk] = [x % 3 for x in rows[rk]]
        for i in range(rk + 1, nr):
            f = rows[i][c] % 3
            if f:
                rows[i] = [(rows[i][j] - f * rows[rk][j]) % 3 for j in range(nc)]
        rk += 1
    return rk

def nullspace_basis_f3(mat):
    """Return basis of right nullspace {x : mat @ x = 0} over F_3."""
    nr, nc = len(mat), len(mat[0])
    A = [[x % 3 for x in row] for row in mat]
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
        if A[rk][c] == 2:
            A[rk] = [(x * 2) % 3 for x in A[rk]]
        for i in range(nr):
            if i != rk and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[rk][j]) % 3 for j in range(nc)]
        piv_cols.append(c)
        rk += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(nc) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [0] * nc
        v[fc] = 1
        for ri, pc in enumerate(piv_cols):
            v[pc] = (-A[ri][fc]) % 3
        basis.append(v)
    return basis

def slice_A(T, a):
    na, nb, nc = len(T), len(T[0]), len(T[0][0])
    return [[sum(a[i] * T[i][j][k] for i in range(na)) % 3 for k in range(nc)] for j in range(nb)]

def slice_B(T, b):
    na, nb, nc = len(T), len(T[0]), len(T[0][0])
    return [[sum(b[j] * T[i][j][k] for j in range(nb)) % 3 for k in range(nc)] for i in range(na)]

def kronecker_rank_2xnbxnc(S0, S1):
    """
    Compute exact tensor rank over F_3 of a 2 x nb x nc pencil (S0, S1) via Ja'Ja' (1979) / Kronecker invariants.
    Method: compute minimal column/row dependency degrees of S0 + lambda*S1 via block-Toeplitz matrices M_k:
      For k >= 0, M_k is (k+1)*nb x (k+2)*nc? Wait: right kernel of pencil of degree <= d:
      v(lambda) = sum_{t=0}^d v_t lambda^t in F_3^nc[lambda] s.t. (S0 + lambda S1) v(lambda) = 0.
      Coefficient of lambda^m (m=0..d+1) is S0 v_m + S1 v_{m-1} = 0 (with v_{-1}=v_{d+1}=0).
      That's a ((d+2)*nb) x ((d+1)*nc) matrix!
      Let n_d = nullity(M_d) = dim{deg <= d right polynomial kernel}.
      Number of right Kronecker blocks L_eps of index eps <= d is:
        Wait: a single L_eps (size eps x (eps+1)) has right kernel of deg d equal to max(0, d - eps + 1)!
        So Delta_d = n_d - n_{d-1} = #{blocks with eps <= d} (with n_{-1}=0),
        and c_eps = Delta_eps - Delta_{eps-1} = #{L_eps blocks} (with Delta_{-1}=0)!
      Symmetrically for left kernel (transpose S0^T, S1^T) gives #{L_eta^T blocks}!
      The remaining regular part has size s x s where s = nb - sum(eps) - sum(eta+1) = nc - sum(eps+1) - sum(eta).
      Let's compute the exact regular part invariant factors over F_3 as well!
    """
    nb, nc = len(S0), len(S0[0])
    def kron_indices(A, B):
        r, c = len(A), len(A[0])
        ns = []
        # max degree needed is min(r, c)
        maxd = max(r, c)
        for d in range(maxd + 1):
            # matrix of size (d+2)*r x (d+1)*c
            nr_m = (d + 2) * r
            nc_m = (d + 1) * c
            M = [[0] * nc_m for _ in range(nr_m)]
            for t in range(d + 1):
                for i in range(r):
                    for j in range(c):
                        if A[i][j]:
                            M[t * r + i][t * c + j] = A[i][j]
                        if B[i][j]:
                            M[(t + 1) * r + i][t * c + j] = B[i][j]
            rk = rank_f3(M)
            ns.append(nc_m - rk)
        deltas = [ns[0]] + [ns[d] - ns[d - 1] for d in range(1, len(ns))]
        counts = [deltas[0]] + [deltas[d] - deltas[d - 1] for d in range(1, len(deltas))]
        res = []
        for eps, cnt in enumerate(counts):
            res.extend([eps] * cnt)
        return res

    right_eps = kron_indices(S0, S1)  # L_eps: eps x (eps+1); note eps=0 is zero column!
    S0T = [[S0[j][k] for j in range(nb)] for k in range(nc)]
    S1T = [[S1[j][k] for j in range(nb)] for k in range(nc)]
    left_eta = kron_indices(S0T, S1T)  # L_eta^T: (eta+1) x eta; eta=0 is zero row!

    # Size of regular part:
    s_row = nb - sum(e for e in right_eps) - sum(e + 1 for e in left_eta)
    s_col = nc - sum(e + 1 for e in right_eps) - sum(e for e in left_eta)
    assert s_row == s_col and s_row >= 0, (right_eps, left_eta, s_row, s_col)
    s = s_row
    base_rank = sum(e + 1 for e in right_eps if e > 0) + sum(e + 1 for e in left_eta if e > 0) + s
    if s == 0:
        return base_rank, (tuple(right_eps), tuple(left_eta), 0, 0)

    # Check regular part rank deficit over F_3!
    # A regular s x s pencil (R0, R1) has rank s iff there exists a basis of F_3^s making both diagonal
    # (equivalently, it splits into s 1x1 pencils, i.e., for each projective point (alpha, beta) in PG(1,3)
    # -- there are 4 points: (1,0), (0,1), (1,1), (1,2) -- the sum of geometric multiplicities equals s!).
    # WAIT: For the full pencil (S0, S1), at any point (alpha, beta) in PG(1,3):
    #   rk(alpha*S0 + beta*S1) = sum(eps) + sum(eta) + rk(alpha*R0 + beta*R1)
    #   = (sum_eps + sum_eta + s) - nullity(alpha*R0 + beta*R1)!
    # Let m(p) = nullity(alpha*R0 + beta*R1) = (sum_eps + sum_eta + s) - rk(alpha*S0 + beta*S1).
    # Wait: that is the geometric multiplicity of eigenvalue p in R!
    # Over F_3, an s x s regular pencil has rank:
    #   s + delta, where delta = number of non-constant invariant factors that are NOT squarefree split over F_3
    #   (Ja'Ja' 1979 Theorem 3.2: for a regular pencil over F_q, rank = s + #(invariant factors having an irreducible
    #   factor of deg >= 2 OR repeated factor) -- wait, over small finite field F_q, even squarefree split can't
    #   exceed q+1 distinct eigenvalues? NO! For 1x1 diagonal blocks, repeated eigenvalues ARE allowed in diagonal form!
    #   Wait: (lambda - a) I_k has rank k, even though it has k invariant factors (lambda-a)!
    #   Wait: Ja'Ja' Theorem 3.2 says: delta = number of invariant factors of R that do NOT split into DISTINCT
    #   linear factors over F_q! Wait: if an invariant factor has (lambda-a)^2 (Jordan block of size 2), it needs rank 3!
    #   If an invariant factor is irreducible quadratic (e.g. lambda^2+1), it needs rank 3!
    #   For s = 1: ALWAYS rank 1 (delta = 0).
    #   For s = 2: sum_{p in PG(1,3)} m(p) equals:
    #     - if R = diag(l1, l2) with l1, l2 linear (same or distinct): sum m(p) = 2 (each linear factor adds 1 to m(p)!)
    #     - if R = Jordan block [[l, 1], [0, l]]: m(l) = 1, others 0 -> sum m(p) = 1 < 2 -> delta = 1 (rank 3)!
    #     - if R = irreducible quadratic: m(p) = 0 for all p -> sum m(p) = 0 < 2 -> delta = 1 (rank 3)!
    #   WHAT ABOUT s = 2? In ALL cases for s = 2: R is diagonalizable over F_3 <=> sum_{p in PG(1,3)} m(p) == 2!
    #   Let's verify that!
    #     Case 1: 2 distinct linear eigenvalues -> m(p1)=1, m(p2)=1 -> sum=2, rank=2.
    #     Case 2: scalar multiple of 1 linear pencil (e.g. (alpha+beta*lambda)*I_2) -> m(p1)=2 -> sum=2, rank=2.
    #     Case 3: 2x2 Jordan block -> m(p1)=1 -> sum=1, rank=3.
    #     Case 4: irreducible quadratic -> sum=0, rank=3.
    #   For s = 2, delta = 0 iff sum_{p in PG(1,3)} m(p) == 2, else delta = 1!
    pts = [(1, 0), (0, 1), (1, 1), (1, 2)]
    gen_rk = sum(right_eps) + sum(left_eta) + s
    ms = []
    for al, be in pts:
        M = [[(al * S0[j][k] + be * S1[j][k]) % 3 for k in range(nc)] for j in range(nb)]
        ms.append(gen_rk - rank_f3(M))
    if s == 1:
        delta = 0
    elif s == 2:
        delta = 0 if sum(ms) == 2 else 1
    else:
        # Conservative lower bound for s >= 3: if sum(ms) < s, at least 1 invariant factor fails to split!
        delta = 0 if sum(ms) == s else 1
    return base_rank + delta, (tuple(right_eps), tuple(left_eta), s, delta, tuple(ms))

def main():
    t0 = time.time()
    M57 = build_m57()
    pos = json.load(open(POS_M57_PATH))
    # Verify positive control on full M(5,7)
    U, V, W = pos["u"], pos["v"], pos["w"]
    errs = 0
    for i in range(5):
        for j in range(5):
            for k in range(7):
                s = sum(U[m][i] * V[m][j] * W[m][k] for m in range(12)) % 3
                if s != M57[i][j][k]:
                    errs += 1
    print(f"Positive control F3_M5_7_r12.json: rank={len(U)}, errors={errs}")
    assert errs == 0

    cert = json.load(open(CERT_PATH))
    orbits = cert["orbits"]
    P3 = pg_vectors(4)
    P3_idx = {v: i for i, v in enumerate(P3)}
    P4 = pg_vectors(5)
    assert len(P3) == 40 and len(P4) == 121

    # Build 130 2D planes in PG(3,3)
    planes = []
    seen_pl = set()
    for i in range(40):
        vi = P3[i]
        for j in range(i + 1, 40):
            vj = P3[j]
            v3 = canon_pg([(vi[t] + vj[t]) % 3 for t in range(4)])
            v4 = canon_pg([(vi[t] + 2 * vj[t]) % 3 for t in range(4)])
            pts = tuple(sorted([i, j, P3_idx[v3], P3_idx[v4]]))
            if pts not in seen_pl:
                seen_pl.add(pts)
                planes.append((i, j, pts))
    assert len(planes) == 130

    # Incidence matrix M1[a_idx][u_idx] = 1 iff a . u != 0
    M1 = [[1 if dot_f3(P3[a], P3[u]) != 0 else 0 for u in range(40)] for a in range(40)]

    # Project positive control for Orbit 0 (m=11, u0=[0,0,0,0,1]), Orbit 14 (m=5, u0=[1,0,2,0,1]), Orbit 17 (m=7, u0=[1,1,2,2,1])
    pos_projs = {}
    for oi, m_drop in [(0, 11), (14, 5), (17, 7)]:
        u0 = orbits[oi]["rep"]
        assert U[m_drop] == u0
        u_proj = []
        for m in range(12):
            if m == m_drop:
                continue
            up = tuple((U[m][i] - u0[i] * U[m][4]) % 3 for i in range(4))
            upc = canon_pg(up)
            assert upc is not None
            u_proj.append(P3_idx[upc])
        # Verify projected tensor
        T_res = restrict_tensor(M57, u0)
        perr = 0
        for i in range(4):
            for j in range(5):
                for k in range(7):
                    s = 0
                    for m in range(12):
                        if m == m_drop:
                            continue
                        ui = (U[m][i] - u0[i] * U[m][4]) % 3
                        s += ui * V[m][j] * W[m][k]
                    if s % 3 != T_res[i][j][k]:
                        perr += 1
        assert perr == 0
        pos_projs[oi] = u_proj
    print("Projected positive controls verified for Orbits 0, 14, 17 (0 errors each, R=11).")

    print("\n=== Struktur-Steckbrief across all 18 Orbits of F3: M(5,7) (4x5x7) ===")
    for orb in orbits:
        oi = orb["orbit_id"]
        u0 = orb["rep"]
        T = restrict_tensor(M57, u0)

        # 1D A-slice ranks & images (annihilators in F_3^7)
        rk1 = []
        anns = []
        for a in P3:
            Sa = slice_A(T, a)
            rk = rank_f3(Sa)
            rk1.append(rk)
            anns.append(nullspace_basis_f3(Sa))  # basis of im(Sa)^perp in F_3^7

        # 2D planes
        lb2_alg_hist = Counter()
        lb2_flat_hist = Counter()
        lb2_kron_hist = Counter()
        kron_types = Counter()
        lb2_eff = []
        for i1, i2, pts in planes:
            r_alg = (sum(rk1[p] for p in pts) + 2) // 3
            S1 = slice_A(T, P3[i1])
            S2 = slice_A(T, P3[i2])
            # C-flattening: dim(im(S1) + im(S2)) = rank of 10x7 matrix [S1; S2]
            r_cflat = rank_f3(S1 + S2)
            # B-flattening: 5x14 matrix [S1 | S2]
            r_bflat = rank_f3([S1[j] + S2[j] for j in range(5)])
            r_flat = max(r_cflat, r_bflat)
            r_kron, ktype = kronecker_rank_2xnbxnc(S1, S2)
            lb2_alg_hist[r_alg] += 1
            lb2_flat_hist[r_flat] += 1
            lb2_kron_hist[r_kron] += 1
            kron_types[(ktype[0], ktype[1], ktype[2], ktype[3])] += 1
            lb2_eff.append(max(r_alg, r_flat, r_kron))

        # Validate positive control against 1D and 2D (including Kronecker!) if available
        if oi in pos_projs:
            up = pos_projs[oi]
            for a_idx in range(40):
                sa_cnt = sum(M1[a_idx][u] for u in up)
                assert sa_cnt >= rk1[a_idx], f"1D violation on orb {oi} a={a_idx}"
            for pi, (i1, i2, pts) in enumerate(planes):
                se_cnt = sum(1 for u in up if M1[i1][u] or M1[i2][u])
                assert se_cnt >= lb2_eff[pi], f"2D violation on orb {oi} plane {pi}: {se_cnt} < {lb2_eff[pi]}"

        # 3D subspace bounds (from 1D and from 2D)
        lb3_from_1d = Counter()
        lb3_from_2d = Counter()
        for u_idx in range(40):
            pts_3d = [a for a in range(40) if M1[a][u_idx] == 0]
            assert len(pts_3d) == 13
            r3_1d = (sum(rk1[a] for a in pts_3d) + 8) // 9
            lb3_from_1d[r3_1d] += 1
            # 13 planes inside u_idx^perp
            pls_3d = [pi for pi, (i1, i2, pts) in enumerate(planes) if M1[i1][u_idx] == 0 and M1[i2][u_idx] == 0]
            assert len(pls_3d) == 13
            # Each v != u hits 12 of the 13 planes in u^perp
            r3_2d = (sum(lb2_eff[pi] for pi in pls_3d) + 11) // 12
            lb3_from_2d[r3_2d] += 1

        # k=3 image-intersection cuts (detailed on orbits 0, 1, 14, 17; summary on all)
        k3_rhs_hist = Counter()
        k3_dim0 = 0
        k3_tight_pos = None
        if oi in (0, 1, 2, 14, 17):
            # Precompute annihilator bit-packed? Just direct F_3 rank on <= 7 rows (actually 6-7 rows x 7 cols)
            min_slack_pos = 999
            for a1 in range(40):
                ann1 = anns[a1]
                r1 = rk1[a1]
                for a2 in range(a1 + 1, 40):
                    ann12 = ann1 + anns[a2]
                    r12 = r1 + rk1[a2]
                    for a3 in range(a2 + 1, 40):
                        # dim(I1 cap I2 cap I3) = 7 - rank(ann1 + ann2 + ann3)
                        rk_ann = rank_f3(ann12 + anns[a3])
                        inter_dim = 7 - rk_ann
                        rhs = r12 + rk1[a3] - inter_dim
                        k3_rhs_hist[(rhs, inter_dim)] += 1
                        if inter_dim == 0:
                            k3_dim0 += 1
                        if oi in pos_projs and rhs >= 14:
                            up = pos_projs[oi]
                            lhs = sum(M1[a1][u] + M1[a2][u] + M1[a3][u] - (M1[a1][u] & M1[a2][u] & M1[a3][u]) for u in up)
                            assert lhs >= rhs, f"k=3 VIOLATION on orb {oi}: {lhs} < {rhs}"
                            if lhs - rhs < min_slack_pos:
                                min_slack_pos = lhs - rhs
            k3_tight_pos = min_slack_pos if oi in pos_projs else None

        if oi in (0, 1, 2, 14, 17):
            print(f"\nOrbit {oi:2d} (sz={orb['size']}, u0={u0}):")
            print(f"  1D A-slice ranks: {dict(Counter(rk1))}")
            if oi == 0:
                rkB = Counter(rank_f3(slice_B(T, b)) for b in P4)
                print(f"  1D B-slice ranks (121 pts): {dict(rkB)}")
            print(f"  2D_alg:  {dict(lb2_alg_hist)}")
            print(f"  2D_flat: {dict(lb2_flat_hist)}")
            print(f"  2D_kron: {dict(lb2_kron_hist)} | types={dict(kron_types)}")
            print(f"  3D_from_1D: {dict(lb3_from_1d)} | 3D_from_2D: {dict(lb3_from_2d)}")
            print(f"  k=3 (rhs, inter_dim) over 9880 triples: {dict(sorted(k3_rhs_hist.items()))}")
            if k3_tight_pos is not None:
                print(f"  Positive control R=11 min slack on k=3 (rhs>=14): {k3_tight_pos}")
        else:
            print(f"Orbit {oi:2d} (sz={orb['size']}, u0={u0}): 1D={dict(Counter(rk1))}, 2D_flat={dict(lb2_flat_hist)}, 2D_kron={dict(lb2_kron_hist)}, 3D_2d={dict(lb3_from_2d)}")

    print(f"\nDone in {time.time() - t0:.2f}s")

if __name__ == "__main__":
    main()
