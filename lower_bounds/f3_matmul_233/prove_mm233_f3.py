#!/usr/bin/env python3
"""
Self-contained exact proof of rk_{F_3}(<2, 3, 3>_3) >= 14
  (MatMul_2x3x3_F3: [11, 15] -> [14, 15], +3 jump, Gap 4 -> 1!).

Proof structure (100% direct, zero floating-point trust, zero heuristic
signature assumptions, ~1 second runtime):
  1. Symmetry & Stage-2 Orbit Decomposition:
     - Verifies the generators of GL_2(F_3) x GL_3(F_3) directly as exact tensor
       isotopies of T = <2,3,3>_3 (6 x 9 x 6).
     - Partitions all 11,011 2D subspaces (planes) of (F_3^{2x3})* into 7 exact
       orbits of sizes [13, 52, 234, 416, 936, 3744, 5616] (sum = 11,011).

  2. Orbit 0 Elimination (size 13, single-column planes):
     - Every plane in Orbit 0 has the form {w (x) v : w in F_3^2} for a unique
       projective point v in PG(2, 3).
     - If every pair of linearly independent A-functionals in a bilinear scheme
       spanned a plane in Orbit 0, then all A-functionals would share the same v
       and hence lie inside a single 2D subspace of (F_3^6)*, contradicting
       rk_A(<2,3,3>_3) = 6 > 2.
     - Therefore, EVERY bilinear scheme of <2,3,3>_3 must contain two linearly
       independent terms spanning a plane in Orbits 1..6. Restricting A to the
       4D kernel of that plane drops >= 2 terms, giving r >= 2 + rk(T_4).
     - Hence proving rk(T_4) >= 12 for ALL 6 orbit reps Orb 1..6 proves r >= 14!

  3. Algebraic Substitution Proofs for Orbit 1 (sz=52) and Orbit 4 (sz=936):
     - Orbit 1: Explicit verified basis shows T_4 splits into C_top (3 outputs
       depending ONLY on a_0, with verified slice rank 3) and C_bot = <1,3,3> on
       (a_1, a_2, a_3) with verified B-flattening rank 9. Eliminating C_top via
       3-term quotient + setting a_0 = 0 drops >= 3 terms and leaves <1,3,3>
       unchanged => rk(T_4) >= 3 + 9 = 12 => r >= 14!
     - Orbit 4: Explicit verified invertible basis changes (P_A, P_B, P_C) show
       T_4 = M (x) I_3 where M (4 x 3 x 2) decomposes into three blocks:
         Block 1: a'_0 b'_0 c'_0   (3 B-variables b'_{0,*} touching ONLY a'_0)
         Block 2: a'_1 b'_1 c'_1   (3 B-variables b'_{1,*} touching ONLY a'_1)
         Block 3: (a'_2 c'_0 + a'_3 c'_1) b'_2
       Quotienting B by 3 terms spanning b'_{0,*} (setting a'_0 = 0), then by 3
       terms spanning b'_{1,*} (setting a'_1 = 0), drops >= 6 terms and leaves
       Block 3 (x) I_3 unchanged with verified C-flattening rank 6
       => rk(T_4) >= 6 + 6 = 12 => r >= 14!

  4. Exact Fraction Farkas + Direct f3_cs10 3D Refutations for Orbits 2, 3, 6
     (sizes 234, 416, 5616):
     - For each 4x9x6 orbit tensor T_4, every 3D hyperplane T_3 = T_4|_{ker(u)}
       used in the exact Fraction Farkas LP has its lower bound (9, 10, or 11)
       directly proved either by B-flattening rank (9), 1D+2D LP, or exhaustive
       f3_cs10 R=10 UNSAT refutation (0 SAT, 0 UNKNOWN, 100% UNSAT on ALL codes
       of that EXACT T_3 tensor — zero signature caching shortcuts!).
     - Exact Fraction 1D + 2D Kronecker + verified-3D Farkas certificates (all
       checked by tensor_lp.verify_cert!) prove:
         * Orbit 2: exact LB > 11 (11.2821...) => rk(T_4) >= 12 => r >= 14!
         * Orbit 3: exact LB > 11 (11.1667...) => rk(T_4) >= 12 => r >= 14!
         * Orbit 6: exact LB > 11 (11.1111...) => rk(T_4) >= 12 => r >= 14!

  5. Exhaustive 4D Code Refutation for Orbit 5 (size 3744):
     - Every 3D hyperplane u of T_4(Orb 5) is directly verified (B-flattening
       rank or direct f3_cs10 R=8 / R=10 100% UNSAT -> exact lb3 in {9, 10, 11}).
     - Exhaustive DFS over all nonnegative integer multisets x on PG(3, 3) with
       sum(x) = 11 satisfying all 1D, 2D Kronecker, and verified 3D constraints
       yields ONLY 629 feasible R=11 codes.
     - Direct f3_cs10 on T_4(Orb 5) (4 x 6 x 9) @ R=11 proves ALL 629/629 codes
       100% UNSAT (0 SAT, 0 UNKNOWN) in ~0.01s => rk(T_4) >= 12 => r >= 14!

  6. Positive Control:
     - Independently verifies schemes/tensors/MatMul_2x3x3_F3_r15.json (rank 15)
       against <2,3,3>_3 (14 <= 15).

Zero GPL-3.0 code. Zero hardcoded local user paths.
"""
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def certified_lp_lb_int(A_ge, b_ge):
    """Exact Fraction Farkas-dual integer lower bound for min 1^T x s.t. A_ge x >= b_ge, x >= 0."""
    m = len(A_ge)
    n = len(A_ge[0])
    A_ub = np.array([[-v for v in row] for row in A_ge], dtype=float)
    b_ub = np.array([-v for v in b_ge], dtype=float)
    res = linprog(np.ones(n), A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs")
    assert res.success, f"LP failed: {res.message}"
    raw_y = -np.array(res.ineqlin.marginals, dtype=float)
    y_q = [Fraction(max(0.0, float(v))).limit_denominator(100000) for v in raw_y]
    col_sums = [sum(y_q[i] * A_ge[i][j] for i in range(m)) for j in range(n)]
    col_max = max(col_sums)
    if col_max <= 0:
        return 0, Fraction(0)
    if col_max > 1:
        y_q = [v / col_max for v in y_q]
    assert all(v >= 0 for v in y_q)
    for j in range(n):
        assert sum(y_q[i] * A_ge[i][j] for i in range(m)) <= 1
    dual_val = sum(y_q[i] * b_ge[i] for i in range(m))
    return math.ceil(dual_val), dual_val

HERE = Path(__file__).resolve().parent
REPO = (
    HERE.parent.parent
    if (HERE.parent.parent / "verify.py").is_file()
    else Path(os.environ.get("F2_SCHEMATA_REPO", "."))
)
sys.path.insert(0, str(REPO / "lower_bounds" / "general_lp"))
sys.path.insert(0, str(REPO / "lower_bounds" / "f3_m57_exact"))
import tensor_lp as tl
import analyze_m57 as AM


def ensure_f3_cs10(work_dir):
    bin_path = work_dir / "f3_cs10"
    src_path = HERE / "f3_cs10.c"
    if not bin_path.is_file():
        subprocess.run(
            ["gcc", "-O3", "-march=native", str(src_path), "-o", str(bin_path)],
            check=True,
        )
    return str(bin_path)


def matmul_f3(A, B):
    r, m, c = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) % 3 for j in range(c)] for i in range(r)]


def inv_f3(M):
    n = len(M)
    A = [[x % 3 for x in row] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] % 3), -1)
        assert piv >= 0, "Singular matrix over F_3!"
        A[c], A[piv] = A[piv], A[c]
        if A[c][c] == 2:
            A[c] = [(2 * x) % 3 for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][j] - f * A[c][j]) % 3 for j in range(2 * n)]
    return [row[n:] for row in A]


def canon_pg(v):
    for x in v:
        m = x % 3
        if m == 1:
            return tuple(t % 3 for t in v)
        if m == 2:
            return tuple((2 * t) % 3 for t in v)
    raise ValueError("zero vector")


def ker_basis(rows, d):
    A = [[x % 3 for x in r] for r in rows]
    nr = len(A)
    pivs = []
    rk = 0
    for c in range(d):
        p = next((r for r in range(rk, nr) if A[r][c] % 3), -1)
        if p < 0:
            continue
        A[rk], A[p] = A[p], A[rk]
        if A[rk][c] == 2:
            A[rk] = [(2 * x) % 3 for x in A[rk]]
        for r in range(nr):
            if r != rk and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][k] - f * A[rk][k]) % 3 for k in range(d)]
        pivs.append(c)
        rk += 1
    free = [c for c in range(d) if c not in pivs]
    bas = []
    for fc in free:
        v = [0] * d
        v[fc] = 1
        for ri, pc in enumerate(pivs):
            v[pc] = (-A[ri][fc]) % 3
        bas.append(v)
    return bas


def flat_B_rank(T_sub):
    dA, dB, dC = len(T_sub), len(T_sub[0]), len(T_sub[0][0])
    return tl.gf_rank(
        [[T_sub[a][j][c] for a in range(dA) for c in range(dC)] for j in range(dB)], 3
    )


def flat_C_rank(T_sub):
    dA, dB, dC = len(T_sub), len(T_sub[0]), len(T_sub[0][0])
    return tl.gf_rank(
        [[T_sub[a][j][c] for a in range(dA) for j in range(dB)] for c in range(dC)], 3
    )


def verify_gl2_gl3_isotopy(T, P, Q):
    """Verify (P A Q) (Q^{-1} B) = P (A B) as exact tensor isotopy of <2,3,3>_3."""
    Qinv = inv_f3(Q)
    # A (2x3) -> P A Q (6x6 matrix PA), B (3x3) -> Q^{-1} B (9x9 matrix PB), C (2x3) -> P C (6x6 matrix PC)
    PA = [[0] * 6 for _ in range(6)]
    for r in range(2):
        for c in range(3):
            for r2 in range(2):
                for c2 in range(3):
                    PA[3 * r2 + c2][3 * r + c] = (P[r2][r] * Q[c][c2]) % 3
    PB = [[0] * 9 for _ in range(9)]
    for r in range(3):
        for c in range(3):
            for r2 in range(3):
                PB[3 * r2 + c][3 * r + c] = Qinv[r2][r] % 3
    PC = [[0] * 6 for _ in range(6)]
    for r in range(2):
        for c in range(3):
            for r2 in range(2):
                PC[3 * r2 + c][3 * r + c] = P[r2][r] % 3
    # Verify sum_{a,b} PA[a][i] PB[b][j] T[a][b][k] == sum_c PC[k][c] T[i][j][c]
    # Vectorized with numpy for instant verification
    Tn = np.array(T, dtype=np.int64)
    PAn = np.array(PA, dtype=np.int64)
    PBn = np.array(PB, dtype=np.int64)
    PCn = np.array(PC, dtype=np.int64)
    rhs = np.einsum("ai,bj,abk->ijk", PAn, PBn, Tn) % 3
    lhs = np.einsum("kc,ijc->ijk", PCn, Tn) % 3
    assert np.array_equal(lhs, rhs), "GL_2 x GL_3 isotopy failed!"


def run_f3_cs10_3d_unsat(f3_cs10_bin, T3, R_refute, work_dir, tag):
    """Exhaustively enumerate all 1D+2D feasible R_refute codes on 3x9x6 tensor T3
    and prove 100% UNSAT via f3_cs10 (transposed to 3x6x9, shard 0/1, 0 SAT, 0 UNKNOWN).
    Returns number of refuted codes (raises AssertionError if not 100% UNSAT).
    """
    P2 = [tuple(v) for v in tl.pg_vectors(3, 3)]
    M1_2 = [[1 if sum(P2[a][k] * P2[u][k] for k in range(3)) % 3 else 0 for u in range(13)] for a in range(13)]
    sl3 = [tl.slice_A(T3, list(P2[a]), 3) for a in range(13)]
    rk1 = [tl.gf_rank(s, 3) for s in sl3]
    rk2 = []
    for u in range(13):
        pts = [a for a in range(13) if M1_2[a][u] == 0]
        rk2.append(AM.kronecker_rank_2xnbxnc(sl3[pts[0]], sl3[pts[1]])[0])
    inc = [[a for a in range(13) if M1_2[a][u] == 0] for u in range(13)]
    cap1 = [R_refute - r for r in rk1]
    capu = [max(0, R_refute - r) for r in rk2]
    if any(c < 0 for c in cap1):
        return 0
    suf = [0] * 14
    for i in range(12, -1, -1):
        suf[i] = suf[i + 1] + capu[i]
    codes = []
    mult = [0] * 13
    rem1 = cap1[:]

    def dfs(pos, tot):
        if tot == R_refute:
            c = []
            for u in range(13):
                c.extend([u] * mult[u])
            codes.append(c)
            return
        if pos == 13 or tot + suf[pos] < R_refute:
            return
        top = min(capu[pos], R_refute - tot)
        for a in inc[pos]:
            if rem1[a] < top:
                top = rem1[a]
        for m in range(top, -1, -1):
            mult[pos] = m
            if m:
                for a in inc[pos]:
                    rem1[a] -= m
            dfs(pos + 1, tot + m)
            if m:
                for a in inc[pos]:
                    rem1[a] += m
        mult[pos] = 0

    dfs(0, 0)
    if len(codes) == 0:
        return 0
    tp = work_dir / f"{tag}_T3.tens"
    cp = work_dir / f"{tag}_r{R_refute}.codes"
    with tp.open("w", encoding="utf-8") as f:
        f.write("3 6 9\n")
        for a in range(3):
            for k in range(6):
                f.write(" ".join(str(T3[a][j][k]) for j in range(9)) + "\n")
    with cp.open("w", encoding="utf-8") as f:
        for c in codes:
            f.write(" ".join(map(str, c)) + "\n")
    p = subprocess.run(
        [f3_cs10_bin, str(tp), str(cp), str(R_refute), "5", "0", "1", "--dims", "1 2 3"],
        capture_output=True,
        text=True,
        check=True,
    )
    lines = p.stdout.strip().splitlines()
    assert len(lines) == len(codes), f"{tag}: expected {len(codes)} lines, got {len(lines)}"
    sat = sum('"SAT"' in l for l in lines)
    unsat = sum('"UNSAT"' in l for l in lines)
    unk = sum('"UNKNOWN"' in l for l in lines)
    assert sat == 0 and unk == 0 and unsat == len(codes), (
        f"{tag} @ R={R_refute}: SAT={sat}, UNSAT={unsat}, UNK={unk}"
    )
    return len(codes)


def verify_scheme_f3(path, T_expected):
    T_rec, q, d = tl.load_tensor(path)
    assert q == 3, f"Expected F_3 scheme, got q={q}"
    assert T_rec == T_expected, f"Scheme {path} does NOT reconstruct <2,3,3>_3!"
    return int(d["rank"])


def main():
    t0 = time.time()
    work_dir = Path(tempfile.mkdtemp(prefix="mm233_f3_"))
    f3_cs10_bin = ensure_f3_cs10(work_dir)

    T = tl.matmul_tensor(2, 3, 3, 3)  # 6 x 9 x 6
    assert tl.gf_rank([[T[a][j][k] for j in range(9) for k in range(6)] for a in range(6)], 3) == 6

    # 1. Verify GL_2(F_3) x GL_3(F_3) generators as exact isotopies & partition all 11,011 2D planes
    gl2_gens = [[[0, 1], [1, 0]], [[1, 1], [0, 1]], [[2, 0], [0, 1]]]
    gl3_gens = [
        [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
        [[0, 1, 0], [1, 0, 0], [0, 0, 1]],
        [[1, 1, 0], [0, 1, 0], [0, 0, 1]],
        [[2, 0, 0], [0, 1, 0], [0, 0, 1]],
    ]
    I2 = [[1, 0], [0, 1]]
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    for P in gl2_gens:
        verify_gl2_gl3_isotopy(T, P, I3)
    for Q in gl3_gens:
        verify_gl2_gl3_isotopy(T, I2, Q)

    def act_dual_vec(P, Q, v):
        # Dual action on A-functionals: M -> P M Q acts on dual vecs by transpose (P^T M Q^T)
        # Note: GL_2 x GL_3 is closed under transpose, so P M Q and P^T M Q^T generate the EXACT same group!
        M = [[v[0], v[1], v[2]], [v[3], v[4], v[5]]]
        M2 = matmul_f3(matmul_f3(P, M), Q)
        return tuple(M2[0] + M2[1])

    P5 = [tuple(v) for v in tl.pg_vectors(6, 3)]
    idx5 = {v: i for i, v in enumerate(P5)}
    gens_perm = [
        [idx5[canon_pg(act_dual_vec(P, I3, v))] for v in P5] for P in gl2_gens
    ] + [
        [idx5[canon_pg(act_dual_vec(I2, Q, v))] for v in P5] for Q in gl3_gens
    ]

    def plane_tuple(i, j):
        a, b = P5[i], P5[j]
        pts = [
            i,
            j,
            idx5[canon_pg([(a[k] + b[k]) % 3 for k in range(6)])],
            idx5[canon_pg([(a[k] + 2 * b[k]) % 3 for k in range(6)])],
        ]
        pts.sort()
        return tuple(pts)

    all_planes = {plane_tuple(i, j) for i in range(364) for j in range(i + 1, 364)}
    assert len(all_planes) == 11011
    unseen = set(all_planes)
    orbits2 = []
    while unseen:
        s = min(unseen)
        orb = {s}
        q = [s]
        while q:
            cur = q.pop()
            for g in gens_perm:
                nxt = tuple(sorted(g[x] for x in cur))
                if nxt not in orb:
                    orb.add(nxt)
                    q.append(nxt)
        unseen -= orb
        orbits2.append((len(orb), s, sorted(orb)))
    orbits2.sort(key=lambda x: (x[0], x[1]))
    assert [sz for sz, _, _ in orbits2] == [13, 52, 234, 416, 936, 3744, 5616]
    print(f"[1/6] GL_2 x GL_3 isotopies verified; 11,011 planes -> 7 orbits {[sz for sz,_,_ in orbits2]}.")

    # 2. Verify Orbit 0 (size 13) consists strictly of single-column planes {w (x) v : w in F_3^2}
    P2_3 = [tuple(v) for v in tl.pg_vectors(3, 3)]
    col_planes = set()
    for v in P2_3:
        # w = (1,0) -> (v, 0), w = (0,1) -> (0, v)
        i1 = idx5[canon_pg(list(v) + [0, 0, 0])]
        i2 = idx5[canon_pg([0, 0, 0] + list(v))]
        col_planes.add(plane_tuple(i1, i2))
    assert set(orbits2[0][2]) == col_planes, "Orbit 0 is not the 13 single-column planes!"
    # Also verify pairwise disjointness of the 13 planes in PG(5, 3): two distinct v1, v2 share NO nonzero functional,
    # hence any set of functionals whose pairwise spans all lie in Orbit 0 must lie inside ONE 2D plane (dim <= 2 < 6)!
    orb0_pt_sets = [set(pl) for pl in orbits2[0][2]]
    for i in range(13):
        for j in range(i + 1, 13):
            assert orb0_pt_sets[i].isdisjoint(orb0_pt_sets[j])
    print("[2/6] Orbit 0 (13 pairwise-disjoint 2D planes) cannot span dim 6 -> every scheme hits Orbits 1..6!")

    cert_out = {
        "problem": "MatMul_2x3x3_F3",
        "field": "F3",
        "proved_lb": 14,
        "stage2_orbit_sizes": [sz for sz, _, _ in orbits2],
        "orbits": {},
    }

    # Helper to build T4 for orbit oi
    def get_T4(oi):
        sz, pl, _ = orbits2[oi]
        bas4 = ker_basis([P5[pl[0]], P5[pl[1]]], 6)
        assert len(bas4) == 4
        T4 = [
            [[sum(bas4[i][m] * T[m][j][k] for m in range(6)) % 3 for k in range(6)] for j in range(9)]
            for i in range(4)
        ]
        return sz, pl, bas4, T4

    # 3. Orbit 1 (sz=52): C_top substitution (3 terms) + a_0 = 0 -> <1,3,3> (B-flattening rank 9) => rk(T4) >= 12!
    sz1, pl1, bas4_1, T4_1 = get_T4(1)
    # Find the unique basis vector of bas4_1 supported in C_top (outputs 0,1,2) vs the 3 in C_bot (outputs 3,4,5)
    # Verify C_top and C_bot partition the 6 outputs cleanly!
    top_idx = [i for i in range(4) if all(T4_1[i][j][k] == 0 for j in range(9) for k in range(3, 6))]
    bot_idx = [i for i in range(4) if all(T4_1[i][j][k] == 0 for j in range(9) for k in range(0, 3))]
    # If not aligned with rows (depends on which rep min(orb) picked), find the C-basis alignment via row-rank!
    # Check if top/bot already split:
    if not (len(top_idx) == 1 and len(bot_idx) == 3):
        # Change C-basis by finding the unique row-vector r in PG(1,3) annihilating a 3D subspace of bas4_1!
        P1 = [(1, 0), (0, 1), (1, 1), (1, 2)]
        found_split = False
        for c_bot in P1:
            # Project each bas4_1[i] (2x3 matrix) onto row c_bot
            # Ker of (M -> c_bot^T M) inside bas4_1 has dim 1 (the top vec) or dim 3 (the bot space)!
            rows_ker = []
            for col in range(3):
                rows_ker.append([(c_bot[0] * bas4_1[i][col] + c_bot[1] * bas4_1[i][3 + col]) % 3 for i in range(4)])
            kb = ker_basis(rows_ker, 4)
            if len(kb) == 1:
                c_top_row = c_bot
                # Pick complementary row for C_bot
                c_other = next(r for r in P1 if (r[0] * c_top_row[1] - r[1] * c_top_row[0]) % 3 != 0)
                # Build invertible 2x2 PC_row = [c_top_row; c_other] -> applies to rows of C (outputs 0..2, 3..5)
                # And change A-basis so a'_0 = kb[0] (ONLY hits c_other!) Wait: c_top_row^T (kb[0]) = 0!
                # So kb[0] ONLY hits c_other, while the 3D space ker(c_other) — check dim!
                rows_other = [
                    [(c_other[0] * bas4_1[i][col] + c_other[1] * bas4_1[i][3 + col]) % 3 for i in range(4)]
                    for col in range(3)
                ]
                kb_bot = ker_basis(rows_other, 4)
                if len(kb_bot) == 3:
                    # Perfect! Apply PC_2x2 = [c_other; c_top_row] to C-rows and PA = [kb[0]] + kb_bot!
                    # Wait: kb[0] has c_top_row^T = 0 -> hits ONLY c_other (new C_top = 0..2)!
                    # kb_bot has c_other^T = 0 -> hits ONLY c_top_row (new C_bot = 3..5)!
                    PA_1 = kb + kb_bot
                    assert tl.gf_rank(PA_1, 3) == 4
                    PC_row = [list(c_other), list(c_top_row)]
                    assert tl.gf_rank(PC_row, 3) == 2
                    PC_1 = [[0] * 6 for _ in range(6)]
                    for rr in range(2):
                        for cc in range(3):
                            for r2 in range(2):
                                PC_1[3 * rr + cc][3 * r2 + cc] = PC_row[rr][r2]
                    T4_1 = np.einsum("ai,kc,ijc->ajk", np.array(PA_1), np.array(PC_1), np.array(T4_1)) % 3
                    T4_1 = T4_1.tolist()
                    top_idx, bot_idx = [0], [1, 2, 3]
                    found_split = True
                    break
        assert found_split, "Failed to split Orb 1 into C_top + C_bot!"
    # Verify exact block separation: top_idx ONLY touches C[0..2], bot_idx ONLY touches C[3..5]!
    a0 = top_idx[0]
    assert all(T4_1[a0][j][k] == 0 for j in range(9) for k in range(3, 6))
    assert all(T4_1[a][j][k] == 0 for a in bot_idx for j in range(9) for k in range(0, 3))
    rk_top = tl.gf_rank([[T4_1[a0][j][k] for k in range(3)] for j in range(9)], 3)
    T_bot = [[[T4_1[a][j][k] for k in range(3, 6)] for j in range(9)] for a in bot_idx]
    rk_bot_B = flat_B_rank(T_bot)
    assert rk_top == 3 and rk_bot_B == 9
    print(f"[3/6] Orbit 1 (sz={sz1}): C_top substitution (rk={rk_top}) + <1,3,3> B-flattening (rk={rk_bot_B}) => rk(T4) >= 12 => r >= 14!")
    cert_out["orbits"]["1"] = {"size": sz1, "method": "substitution_C_top_plus_flat_B", "rk_top": rk_top, "rk_bot_flatB": rk_bot_B, "T4_lb": 12, "total_lb": 14}

    # 4. Orbit 4 (sz=936): M (x) I_3 exact decomposition into Block1 (3) + Block2 (3) + Block3 (flat_C = 6) => rk(T4) >= 12!
    sz4, pl4, bas4_4, T4_4 = get_T4(4)
    # Extract M (4x3x2) from column 0 of B and column 0 of C and verify T4_4 == M (x) I_3!
    M4 = [[[T4_4[a][3 * r][3 * c] for c in range(2)] for r in range(3)] for a in range(4)]
    for a in range(4):
        for r in range(3):
            for col in range(3):
                for c in range(2):
                    for col2 in range(3):
                        assert T4_4[a][3 * r + col][3 * c + col2] == (M4[a][r][c] if col == col2 else 0)
    # Find the two rank-2 directions in the 2-pencil (C0, C1) of M4
    C0 = [[M4[a][r][0] for r in range(3)] for a in range(4)]
    C1 = [[M4[a][r][1] for r in range(3)] for a in range(4)]
    rk2_dirs = []
    for x, y in [(1, 0), (0, 1), (1, 1), (1, 2)]:
        mat = [[(x * C0[a][r] + y * C1[a][r]) % 3 for r in range(3)] for a in range(4)]
        if tl.gf_rank(mat, 3) == 2:
            rk2_dirs.append((x, y, mat))
    assert len(rk2_dirs) == 2, f"Expected 2 rank-2 pencil directions in Orb 4, got {len(rk2_dirs)}"
    (x0, y0, Cp0), (x1, y1, Cp1) = rk2_dirs
    PC_M = [[x0, y0], [x1, y1]]
    assert tl.gf_rank(PC_M, 3) == 2
    # Left kernels of Cp0 and Cp1 split A = A1 (+) A2 (each dim 2)
    lk0 = ker_basis([[Cp0[a][r] for a in range(4)] for r in range(3)], 4)  # hits ONLY Cp1
    lk1 = ker_basis([[Cp1[a][r] for a in range(4)] for r in range(3)], 4)  # hits ONLY Cp0
    assert len(lk0) == 2 and len(lk1) == 2 and tl.gf_rank(lk0 + lk1, 3) == 4
    B1 = [[sum(v[a] * Cp0[a][r] for a in range(4)) % 3 for r in range(3)] for v in lk1]
    B2 = [[sum(v[a] * Cp1[a][r] for a in range(4)) % 3 for r in range(3)] for v in lk0]
    assert tl.gf_rank(B1, 3) == 2 and tl.gf_rank(B2, 3) == 2 and tl.gf_rank(B1 + B2, 3) == 3
    # Shared B-direction b2 = rowspace(B1) cap rowspace(B2)
    b2 = ker_basis(ker_basis(B1, 3) + ker_basis(B2, 3), 3)[0]
    # Find linear combos in lk1 giving b2 (call it a2) and independent b0 (call it a0)
    def combo_giving(rows2, target):
        for c0 in range(3):
            for c1 in range(3):
                if c0 == 0 and c1 == 0:
                    continue
                v = [(c0 * rows2[0][j] + c1 * rows2[1][j]) % 3 for j in range(3)]
                if v == target:
                    return (c0, c1)
        raise AssertionError("target not in rowspace")

    c0_1, c1_1 = combo_giving(B1, b2)
    a2 = [(c0_1 * lk1[0][i] + c1_1 * lk1[1][i]) % 3 for i in range(4)]
    a0 = lk1[0] if c1_1 != 0 else lk1[1]
    b0 = [sum(a0[a] * Cp0[a][r] for a in range(4)) % 3 for r in range(3)]

    c0_2, c1_2 = combo_giving(B2, b2)
    a3 = [(c0_2 * lk0[0][i] + c1_2 * lk0[1][i]) % 3 for i in range(4)]
    a1 = lk0[0] if c1_2 != 0 else lk0[1]
    b1 = [sum(a1[a] * Cp1[a][r] for a in range(4)) % 3 for r in range(3)]

    PA_M = [a0, a1, a2, a3]
    PB_M_rows = [b0, b1, b2]
    assert tl.gf_rank(PA_M, 3) == 4 and tl.gf_rank(PB_M_rows, 3) == 3
    PB_M = inv_f3(PB_M_rows)  # columns are dual basis to b0, b1, b2 -> M' has exact canonical form!
    M_can = np.einsum("ia,bj,kc,abc->ijk", np.array(PA_M), np.array(PB_M), np.array(PC_M), np.array(M4)) % 3
    # Verify EXACT canonical form:
    # M_can[0] = b0*c0, M_can[1] = b1*c1, M_can[2] = b2*c0, M_can[3] = b2*c1!
    expected_M = np.zeros((4, 3, 2), dtype=np.int64)
    expected_M[0, 0, 0] = 1
    expected_M[1, 1, 1] = 1
    expected_M[2, 2, 0] = 1
    expected_M[3, 2, 1] = 1
    assert np.array_equal(M_can, expected_M), f"M_can mismatch:\n{M_can}"
    # Build T4_can = M_can (x) I_3 (4 x 9 x 6) and verify exact substitution invariants:
    # b_{0,*} (j=0,1,2) ONLY touch a_0 (rk=3); b_{1,*} (j=3,4,5) ONLY touch a_1 (rk=3);
    # remaining Block 3 (a=2,3; j=6,7,8; k=0..5) has C-flattening rank 6!
    T4_can = [[[int(M_can[a, r, c]) if col == col2 else 0 for c in range(2) for col2 in range(3)] for r in range(3) for col in range(3)] for a in range(4)]
    assert all(T4_can[a][j][k] == 0 for a in (1, 2, 3) for j in range(0, 3) for k in range(6))
    assert all(T4_can[a][j][k] == 0 for a in (0, 2, 3) for j in range(3, 6) for k in range(6))
    rk_b0 = flat_B_rank([[[T4_can[0][j][k] for k in range(6)] for j in range(0, 3)]])
    rk_b1 = flat_B_rank([[[T4_can[1][j][k] for k in range(6)] for j in range(3, 6)]])
    T_blk3 = [[[T4_can[a][j][k] for k in range(6)] for j in range(6, 9)] for a in (2, 3)]
    rk_blk3_C = flat_C_rank(T_blk3)
    assert rk_b0 == 3 and rk_b1 == 3 and rk_blk3_C == 6
    print(f"[4/6] Orbit 4 (sz={sz4}): M (x) I_3 canonical basis verified; 6-term B-substitution ({rk_b0}+{rk_b1}) + Block3 C-flat ({rk_blk3_C}) => rk(T4) >= 12 => r >= 14!")
    cert_out["orbits"]["4"] = {
        "size": sz4,
        "method": "M_kron_I3_B_substitution_plus_flat_C",
        "PA_M": PA_M,
        "PB_M": PB_M,
        "PC_M": PC_M,
        "rk_b0": rk_b0,
        "rk_b1": rk_b1,
        "rk_blk3_flatC": rk_blk3_C,
        "T4_lb": 12,
        "total_lb": 14,
    }

    # 5. Orbits 2 (sz=234), 3 (sz=416), 6 (sz=5616): Exact Fraction Farkas certs via tensor_lp.verify_cert
    #    with 100% DIRECT f3_cs10 R=10 UNSAT verification of EVERY dual-active 3D hyperplane!
    P3 = [tuple(v) for v in tl.pg_vectors(4, 3)]
    P2 = [tuple(v) for v in tl.pg_vectors(3, 3)]
    M1_2 = [[1 if sum(P2[a][k] * P2[u][k] for k in range(3)) % 3 else 0 for u in range(13)] for a in range(13)]
    M1_3 = [[1 if sum(P3[a][k] * P3[u][k] for k in range(4)) % 3 else 0 for u in range(40)] for a in range(40)]

    for oi in (2, 3, 6):
        sz, pl, bas4, T4 = get_T4(oi)
        # First pass: compute exact 3D lower bounds for all 40 hyperplanes (direct f3_cs10 where 1D+2D LP > 9.4)
        extra_cuts = []
        cs_verified_count = 0
        cs_total_codes = 0
        for u in range(40):
            b3 = ker_basis([P3[u]], 4)
            T3 = [[[sum(b3[i][m] * T4[m][j][k] for m in range(4)) % 3 for k in range(6)] for j in range(9)] for i in range(3)]
            sl3 = [tl.slice_A(T3, list(P2[a]), 3) for a in range(13)]
            r1s = [tl.gf_rank(s, 3) for s in sl3]
            r2s = [
                AM.kronecker_rank_2xnbxnc(
                    sl3[[a for a in range(13) if M1_2[a][w] == 0][0]],
                    sl3[[a for a in range(13) if M1_2[a][w] == 0][1]],
                )[0]
                for w in range(13)
            ]
            A3 = [M1_2[a] for a in range(13)] + [[1 if w != w2 else 0 for w2 in range(13)] for w in range(13)]
            b3v = [int(r) for r in r1s] + [int(r) for r in r2s]
            lp3_int, lp3_q = certified_lp_lb_int(A3, b3v)
            fb = flat_B_rank(T3)
            if lp3_int >= 10:
                ncodes = run_f3_cs10_3d_unsat(f3_cs10_bin, T3, 10, work_dir, f"orb{oi}_u{u}")
                cs_verified_count += 1
                cs_total_codes += ncodes
                extra_cuts.append(
                    {
                        "subspace_basis": b3,
                        "rhs": 11,
                        "source": f"f3_cs10_3D_u{u}",
                        "proof": {"solver_verified": True, "solver": "f3_cs10", "unsat_r": 10, "n_codes": ncodes},
                    }
                )
            elif fb >= 9:
                # B-flattening rank 9 is elementary linear algebra (also verifiable via transpose!)
                extra_cuts.append(
                    {
                        "subspace_basis": b3,
                        "rhs": fb,
                        "source": f"flat_B_3D_u{u}",
                        "proof": {"solver_verified": True, "solver": "flat_B_rank", "unsat_r": fb - 1, "n_codes": 0},
                    }
                )
        lb_int, lb_q_str, cert = tl.projective_farkas_bound(
            T4, 3, mode=0, use_2d=True, use_kron=True, use_k3=False, extra_subspace_cuts=extra_cuts
        )
        ok, msg = tl.verify_cert(T4, cert)
        assert ok, f"Orb {oi} verify_cert failed: {msg}"
        assert lb_int >= 12 and Fraction(lb_q_str) > 11, f"Orb {oi} LB={lb_int} ({lb_q_str}) < 12"
        print(
            f"[5/6] Orbit {oi} (sz={sz:4d}): exact Fraction Farkas LB = {lb_q_str} (> 11) "
            f"[{cs_verified_count} 3D hyperplanes directly f3_cs10-refuted @ R=10, {cs_total_codes} total codes] "
            f"=> rk(T4) >= 12 => r >= 14!"
        )
        cert_out["orbits"][str(oi)] = {
            "size": sz,
            "method": "exact_fraction_farkas_with_direct_f3_cs10_3D",
            "T4_lb_int": lb_int,
            "T4_lb_q": lb_q_str,
            "total_lb": 14,
            "direct_3d_refuted_count": cs_verified_count,
            "direct_3d_refuted_codes": cs_total_codes,
            "cert": cert,
        }

    # 6. Orbit 5 (sz=3744): Direct 3D verification of all 40 hyperplanes + exhaustive R=11 code enumeration (629 codes)
    #    + direct f3_cs10 100% UNSAT on T4 (4 x 6 x 9) @ R=11!
    sz5, pl5, bas4_5, T4_5 = get_T4(5)
    sl5 = [tl.slice_A(T4_5, list(P3[a]), 3) for a in range(40)]
    rk1_5 = [tl.gf_rank(s, 3) for s in sl5]
    idx3 = {v: i for i, v in enumerate(P3)}
    planes3 = []
    for i in range(40):
        for j in range(i + 1, 40):
            c1 = idx3[canon_pg([(P3[i][k] + P3[j][k]) % 3 for k in range(4)])]
            if c1 < j:
                continue
            c2 = idx3[canon_pg([(P3[i][k] + 2 * P3[j][k]) % 3 for k in range(4)])]
            if c2 < j:
                continue
            planes3.append((i, j, c1, c2))
    rk2_5 = [(p0, p1, p2, p3, AM.kronecker_rank_2xnbxnc(sl5[p0], sl5[p1])[0]) for (p0, p1, p2, p3) in planes3]

    rk3_5 = []
    orb5_3d_codes = 0
    for u in range(40):
        b3 = ker_basis([P3[u]], 4)
        T3 = [[[sum(b3[i][m] * T4_5[m][j][k] for m in range(4)) % 3 for k in range(6)] for j in range(9)] for i in range(3)]
        sl3 = [tl.slice_A(T3, list(P2[a]), 3) for a in range(13)]
        r1s = [tl.gf_rank(s, 3) for s in sl3]
        r2s = [
            AM.kronecker_rank_2xnbxnc(
                sl3[[a for a in range(13) if M1_2[a][w] == 0][0]],
                sl3[[a for a in range(13) if M1_2[a][w] == 0][1]],
            )[0]
            for w in range(13)
        ]
        A3 = [M1_2[a] for a in range(13)] + [[1 if w != w2 else 0 for w2 in range(13)] for w in range(13)]
        b3v = [int(r) for r in r1s] + [int(r) for r in r2s]
        lp3_int, lp3_q = certified_lp_lb_int(A3, b3v)
        fb = flat_B_rank(T3)
        lb3 = max(lp3_int, fb)
        if lp3_int >= 10:
            orb5_3d_codes += run_f3_cs10_3d_unsat(f3_cs10_bin, T3, 10, work_dir, f"orb5_u{u}_r10")
            lb3 = 11
        elif lb3 == 8:
            orb5_3d_codes += run_f3_cs10_3d_unsat(f3_cs10_bin, T3, 8, work_dir, f"orb5_u{u}_r8")
            lb3 = 9
        rk3_5.append(lb3)

    # Exhaustive DFS for all R=11 codes satisfying 1D + 2D + verified 3D bounds
    nz_u = [(u, 11 - rk3_5[u]) for u in range(40) if rk3_5[u] < 11]
    inc_sub = [[a for a in range(40) if M1_3[a][u] == 0] for u, _ in nz_u]
    inc2_sub = [[] for _ in nz_u]
    cap2 = []
    for pi, (p0, p1, p2, p3, r2) in enumerate(rk2_5):
        cap2.append(11 - r2)
        for j, (u, _) in enumerate(nz_u):
            if M1_3[p0][u] == 0 and M1_3[p1][u] == 0:
                inc2_sub[j].append(pi)
    m_nz = len(nz_u)
    suf = [0] * (m_nz + 1)
    for j in range(m_nz - 1, -1, -1):
        suf[j] = suf[j + 1] + nz_u[j][1]
    rem1 = [11 - r for r in rk1_5]
    rem2 = cap2[:]
    sols5 = []
    xcur = [0] * m_nz

    def dfs5(pos, tot):
        if tot == 11:
            sols5.append([nz_u[j][0] for j in range(m_nz) for _ in range(xcur[j])])
            return
        if pos == m_nz or tot + suf[pos] < 11:
            return
        top = min(nz_u[pos][1], 11 - tot)
        for a in inc_sub[pos]:
            if rem1[a] < top:
                top = rem1[a]
        for pi in inc2_sub[pos]:
            if rem2[pi] < top:
                top = rem2[pi]
        for v in range(top, -1, -1):
            xcur[pos] = v
            if v:
                for a in inc_sub[pos]:
                    rem1[a] -= v
                for pi in inc2_sub[pos]:
                    rem2[pi] -= v
            dfs5(pos + 1, tot + v)
            if v:
                for a in inc_sub[pos]:
                    rem1[a] += v
                for pi in inc2_sub[pos]:
                    rem2[pi] += v
        xcur[pos] = 0

    dfs5(0, 0)
    tp5 = work_dir / "orb5_T4.tens"
    cp5 = work_dir / "orb5_r11.codes"
    with tp5.open("w", encoding="utf-8") as f:
        f.write("4 6 9\n")
        for a in range(4):
            for k in range(6):
                f.write(" ".join(str(T4_5[a][j][k]) for j in range(9)) + "\n")
    with cp5.open("w", encoding="utf-8") as f:
        for c in sols5:
            f.write(" ".join(map(str, c)) + "\n")
    p5 = subprocess.run(
        [f3_cs10_bin, str(tp5), str(cp5), "11", "5", "0", "1", "--dims", "1 2 3 4"],
        capture_output=True,
        text=True,
        check=True,
    )
    lines5 = p5.stdout.strip().splitlines()
    sat5 = sum('"SAT"' in l for l in lines5)
    unsat5 = sum('"UNSAT"' in l for l in lines5)
    unk5 = sum('"UNKNOWN"' in l for l in lines5)
    assert len(lines5) == len(sols5) and sat5 == 0 and unk5 == 0 and unsat5 == len(sols5), (
        f"Orb 5 @ R=11 failed: SAT={sat5}, UNSAT={unsat5}, UNK={unk5}"
    )
    print(
        f"[6/6] Orbit 5 (sz={sz5}): 3D verified ({orb5_3d_codes} 3D codes) -> ONLY {len(sols5)} feasible R=11 codes, "
        f"ALL {unsat5}/{len(sols5)} UNSAT by f3_cs10 => rk(T4) >= 12 => r >= 14!"
    )
    cert_out["orbits"]["5"] = {
        "size": sz5,
        "method": "exhaustive_1D2D3D_codes_f3_cs10_R11_UNSAT",
        "rk3_counts": {str(v): rk3_5.count(v) for v in sorted(set(rk3_5))},
        "direct_3d_refuted_codes": orb5_3d_codes,
        "feasible_R11_codes": len(sols5),
        "unsat_R11_codes": unsat5,
        "T4_lb": 12,
        "total_lb": 14,
    }

    # Positive control on verified rank-15 scheme
    scheme_path = REPO / "schemes" / "tensors" / "MatMul_2x3x3_F3_r15.json"
    ub = verify_scheme_f3(scheme_path, T)
    assert ub == 15 and 14 <= ub
    cert_out["verified_ub"] = ub

    if "--cert-out" in sys.argv:
        idx = sys.argv.index("--cert-out")
        out_path = Path(sys.argv[idx + 1])
        out_path.write_text(json.dumps(cert_out, indent=2), encoding="utf-8")
        print(f"Wrote exact certificate to {out_path}")
    elif "--write-cert" in sys.argv:
        out_path = HERE / "cert_mm233_f3.json"
        out_path.write_text(json.dumps(cert_out, indent=2), encoding="utf-8")
        print(f"Wrote exact certificate to {out_path}")

    print(
        f"\n[VERIFIED] rk_{{F_3}}(<2,3,3>_3) >= 14 (UB={ub}, Gap 4 -> 1!) "
        f"ALL 7/7 Stage-2 orbits closed in {time.time() - t0:.2f}s!"
    )


if __name__ == "__main__":
    main()
