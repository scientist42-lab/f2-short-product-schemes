#!/usr/bin/env python3
r"""
Self-contained exact proof that rk_{F_2}(<2, 3, 4>) >= 18
(MatMul_2x3x4_F2: [17, 20] -> [18, 20], +1 LB, Gap 3 -> 2!).

Proof structure (zero floating-point trust; exact Fraction Farkas + 3-row-cut pigeonhole):
  1. Construct the 6x12x8 matrix multiplication tensor T = <2, 3, 4>_2.
     Dual functionals on the 2x3 matrix mode A (63 nonzero elements) decompose under the
     exact isotopy group GL_2(F_2) x GL_3(F_2) (generating set verified directly on T!)
     into exactly TWO orbits:
       - Orbit A: 21 rank-1 matrices (u = a c^T, a in F_2^2\{0}, c in F_2^3\{0}),
       - Orbit B: 42 rank-2 matrices (rep u_B = E_{00} + E_{11} = [1,0,0,0,1,0]).
  2. Suppose T admits a rank-r scheme with r <= 17.
     Case B (at least one term uses a rank-2 functional in Orbit B):
       By verified GL_2 x GL_3 isotopy, WLOG u_1 = u_B.
       Restricting A to ker(u_B) kills term 1 and yields a 5x12x8 tensor T_5 of rank <= r - 1 <= 16.
       An exact Fraction 1D + 2D-Kronecker + 3D-flattening Farkas certificate
       (verified by tensor_lp.verify_cert) proves:
         rk_{F_2}(T_5) >= ceil(8650788 / 524291) = ceil(16.49997...) = 17 > 16.
       Contradiction! Hence NO term of a rank-17 scheme may lie in Orbit B.
     Case A (all r terms use rank-1 functionals u_t = a_t c_t^T in Orbit A):
       Partition the r terms by their nonzero row-vector a_t in {(1,0), (0,1), (1,1)},
       with counts n_1 + n_2 + n_3 = r.
       For each of the 3 nonzero a in F_2^2\{0}, consider the 3D row-annihilator subspace
         R_a = { X in F_2^{2x3} : a^T X = 0 } (isomorphic to <1, 3, 4>_2).
       Every rank-1 functional u = a c^T vanishes identically on R_a (verified directly!),
       so at most r - n_a terms remain active on R_a.
       Yet the B-flattening of T|_{R_a} has exact GF(2)-rank 12 (verified directly for all 3 a!).
       Therefore r - n_a >= 12 for each a in {1, 2, 3}.
       Summing over all 3 values of a:
         3 r - (n_1 + n_2 + n_3) = 2 r >= 36  =>  r >= 18 > 17.
       Contradiction!
  3. Therefore rk_{F_2}(<2, 3, 4>) >= 18.
  4. Positive control: verifies schemes/tensors/MatMul_2x3x4_F2_r20.json directly against T.

Zero GPL-3.0 code. Zero hardcoded local paths.
"""
import json
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = (
    HERE.parent.parent
    if (HERE.parent.parent / "verify.py").is_file()
    else Path(os.environ.get("F2_SCHEMATA_REPO", "."))
)
sys.path.insert(0, str(REPO / "lower_bounds" / "general_lp"))
import tensor_lp as tl


def inv_f2(M):
    n = len(M)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c]), -1)
        assert p >= 0
        A[c], A[p] = A[p], A[c]
        for r in range(n):
            if r != c and A[r][c]:
                A[r] = [A[r][j] ^ A[c][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def verify_isotopy_f2(T, PA, PB, PC):
    nA, nB, nC = len(T), len(T[0]), len(T[0][0])
    for i in range(nA):
        for j in range(nB):
            for k in range(nC):
                lhs = 0
                for c in range(nC):
                    if PC[k][c] and T[i][j][c]:
                        lhs ^= 1
                rhs = 0
                for a in range(nA):
                    if PA[a][i]:
                        for b in range(nB):
                            if PB[b][j] and T[a][b][k]:
                                rhs ^= 1
                if lhs != rhs:
                    return False
    return True


def kron_f2(P, Q):
    r1, c1 = len(P), len(P[0])
    r2, c2 = len(Q), len(Q[0])
    return [
        [P[i1][j1] & Q[i2][j2] for j1 in range(c1) for j2 in range(c2)]
        for i1 in range(r1)
        for i2 in range(r2)
    ]


def mat_rk23(mask):
    r0 = mask & 7
    r1 = (mask >> 3) & 7
    if r0 == 0 and r1 == 0:
        return 0
    if r0 == 0 or r1 == 0 or r0 == r1:
        return 1
    return 2


def main():
    t0 = time.time()
    T = tl.matmul_tensor(2, 3, 4, 2)
    I2 = [[1, 0], [0, 1]]
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]

    # 1. Verify GL_2(F_2) x GL_3(F_2) isotopy generators directly on <2,3,4>_2!
    # Action on matrices: A' = L A R, B' = R^{-1} B, C' = L C -> A' B' = L A B = C'!
    # Tensor indexing in tensor_lp.matmul_tensor(2, 3, 4, 2):
    #   A: (i, j) -> 3*i + j (0..5), B: (j, k) -> 4*j + k (0..11), C: (i, k) -> 4*i + k (0..7).
    # Verify isotopy: PA = L \otimes R^T, PB = (R^{-1}) \otimes I_4, PC = L \otimes I_4!
    gl2_gens = [[[0, 1], [1, 0]], [[1, 1], [0, 1]]]
    gl3_gens = [
        [[0, 1, 0], [1, 0, 0], [0, 0, 1]],
        [[1, 0, 0], [0, 0, 1], [0, 1, 0]],
        [[1, 1, 0], [0, 1, 0], [0, 0, 1]],
    ]
    dual_gens = []
    for L in gl2_gens:
        PA = kron_f2(L, I3)
        PB = kron_f2(I3, I4)
        PC = kron_f2(L, I4)
        assert verify_isotopy_f2(T, PA, PB, PC), f"GL2 isotopy failed for L={L}"
        # Dual action on u is PA^T
        dual_gens.append([[PA[j][i] for j in range(6)] for i in range(6)])
    for R in gl3_gens:
        Rinv = inv_f2(R)
        RT = [[R[j][i] for j in range(3)] for i in range(3)]
        PA = kron_f2(I2, RT)
        PB = kron_f2(Rinv, I4)
        PC = kron_f2(I2, I4)
        assert verify_isotopy_f2(T, PA, PB, PC), f"GL3 isotopy failed for R={R}"
        dual_gens.append([[PA[j][i] for j in range(6)] for i in range(6)])

    # Verify orbit partition of all 63 nonzero dual functionals into {21 rk1, 42 rk2}
    def apply_mat6(M, mask):
        out = 0
        for i in range(6):
            s = 0
            for j in range(6):
                if M[i][j] and ((mask >> j) & 1):
                    s ^= 1
            if s:
                out |= 1 << i
        return out

    unseen = set(range(1, 64))
    orbits = []
    while unseen:
        rep = min(unseen)
        q = [rep]
        orb = {rep}
        while q:
            cur = q.pop()
            for M in dual_gens:
                nxt = apply_mat6(M, cur)
                if nxt not in orb:
                    orb.add(nxt)
                    q.append(nxt)
        unseen -= orb
        orbits.append((len(orb), mat_rk23(rep), sorted(orb)))
    orbits.sort()
    assert len(orbits) == 2
    assert orbits[0][0] == 21 and orbits[0][1] == 1
    assert orbits[1][0] == 42 and orbits[1][1] == 2

    # 2. Orbit B (42 rank-2 functionals): rep u_B = E_{00} + E_{11} = [1,0,0,0,1,0] (mask = 17)
    uB_mask = 1 | (1 << 4)
    assert uB_mask in orbits[1][2]
    uB = [(uB_mask >> i) & 1 for i in range(6)]
    T5, basis5, _ = tl.restrict_hyperplane(T, uB, 2)
    assert len(T5) == 5
    lb5, lq5, cert5 = tl.projective_farkas_bound(
        T5, 2, mode=0, use_2d=True, use_kron=True, use_k3=True
    )
    ok5, msg5 = tl.verify_cert(T5, cert5)
    assert ok5 and lb5 >= 17 and Fraction(lq5) > 16, f"T5 Farkas failed: {ok5} {msg5} {lq5}"

    # 3. Orbit A (21 rank-1 functionals): 3-row-cut pigeonhole!
    rk1_masks = orbits[0][2]
    row_cuts = []
    # For each nonzero a = (a0, a1) in F_2^2\{0}, row-annihilator R_a = {X in F_2^{2x3} : a^T X = 0}
    # If a = (1,0): row 0 = 0 (basis E_{10}, E_{11}, E_{12})
    # If a = (0,1): row 1 = 0 (basis E_{00}, E_{01}, E_{02})
    # If a = (1,1): row 0 = row 1 (basis E_{00}+E_{10}, E_{01}+E_{11}, E_{02}+E_{12})
    cut_defs = [
        ([1, 0], [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]),
        ([0, 1], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]),
        ([1, 1], [[1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 0, 1]]),
    ]
    killed_counts = {m: 0 for m in rk1_masks}
    for a_vec, bas3 in cut_defs:
        # Verify B-flattening rank of T|_{R_a} is 12!
        # Flatten along A and C: 12 rows (B-dim) x (3 * 8 = 24 cols)
        B_flat = []
        for j in range(12):
            row = []
            for bv in bas3:
                S = tl.slice_A(T, bv, 2)
                row.extend(S[j])
            B_flat.append(row)
        brk = tl.gf_rank(B_flat, 2)
        assert brk == 12, f"Row cut {a_vec} expected B-flattening rank 12, got {brk}"
        killed_here = []
        for m in rk1_masks:
            u = [(m >> i) & 1 for i in range(6)]
            if all(sum(u[i] & bv[i] for i in range(6)) % 2 == 0 for bv in bas3):
                killed_here.append(m)
                killed_counts[m] += 1
        assert len(killed_here) == 7
        row_cuts.append(
            {
                "row_vec_a": a_vec,
                "R_a_basis": bas3,
                "B_flattening_rank": brk,
                "killed_rk1_count": len(killed_here),
            }
        )
    # Every rank-1 functional is killed by EXACTLY 1 of the 3 row-cuts!
    assert all(cnt == 1 for cnt in killed_counts.values())
    # Therefore 3*r - sum(n_a) = 2*r >= 3 * 12 = 36 => r >= 18!

    # 4. Positive control: verify schemes/tensors/MatMul_2x3x4_F2_r20.json
    scheme_path = REPO / "schemes" / "tensors" / "MatMul_2x3x4_F2_r20.json"
    T_rec, q_rec, d_rec = tl.load_tensor(scheme_path)
    assert q_rec == 2 and T_rec == T and int(d_rec["rank"]) == 20

    elapsed = time.time() - t0
    print(
        f"[VERIFIED] MatMul_2x3x4_F2 >= 18 (UB=20, Gap 2): "
        f"GL_2 x GL_3 verified (5 gens) -> 2 orbits (21 rk1, 42 rk2); "
        f"Orb B T_5 Farkas exact Fraction = {lq5} ({float(Fraction(lq5)):.4f} > 16 => rk(T_5)>=17 => r>=18); "
        f"Orb A rk1-only 3 row-cuts (each B-flat rk=12, each rk1 killed on 1/3) => 2r >= 36 => r >= 18 "
        f"in {elapsed:.2f}s!"
    )
    cert = {
        "problem": "MatMul_2x3x4_F2",
        "field": "F2",
        "dims": [6, 12, 8],
        "proved_lb": 18,
        "verified_ub": 20,
        "method": "GL_2 x GL_3 2-orbit collapse + Orbit B 5D exact Fraction Farkas (rk>=17) + Orbit A 3-row-cut pigeonhole (2r>=36)",
        "verified_isotopy_generators": 5,
        "orbit_A_rk1_size": 21,
        "orbit_B_rk2_size": 42,
        "orbit_B_rep": uB,
        "orbit_B_T5_basis": basis5,
        "orbit_B_T5_lb_int": lb5,
        "orbit_B_T5_lb_q": lq5,
        "orbit_B_T5_farkas_cert": cert5,
        "orbit_A_row_cuts": row_cuts,
        "positive_control_scheme": "schemes/tensors/MatMul_2x3x4_F2_r20.json",
    }
    out_path = HERE / "cert_mm234_f2_ge18.json"
    if "--cert-out" in sys.argv:
        out_path = Path(sys.argv[sys.argv.index("--cert-out") + 1])
        out_path.write_text(json.dumps(cert, indent=2), encoding="utf-8")
        print(f"Wrote certificate to {out_path}")
    elif "--write-cert" in sys.argv:
        out_path.write_text(json.dumps(cert, indent=2), encoding="utf-8")
        print(f"Wrote certificate to {out_path}")


if __name__ == "__main__":
    main()
