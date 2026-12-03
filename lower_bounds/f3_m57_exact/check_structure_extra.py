#!/usr/bin/env python3
"""
Extra structural checks:
1. Exact Kronecker canonical form (exact invariant factors over F_3[lambda]) for s=3 and s=5 planes of M(5,7) Orbit 0.
2. Check k=4 image-intersection cuts on M(5,7) Orbit 0.
3. Export Orbit 0 (and all 18 orbits) tensors + exact 2D Kronecker bounds for enum_f3.c.
4. Verify positive control F3_M6_7_r14.json and construct/verify the order-486 automorphism group of F3: M(6,7).
"""
import json
import os
import sys
import time
from collections import deque, Counter

from pathlib import Path

OUT_DIR = str(Path(__file__).resolve().parent)
REPO_DIR = Path(__file__).resolve().parent.parent.parent
CERT_PATH = str(Path(__file__).resolve().parent / "cert_f3_m57_base.json")
POS_M57_PATH = str(REPO_DIR / "schemes" / "F3" / "M5_7_r12.json")
POS_M67_PATH = str(REPO_DIR / "schemes" / "F3" / "M6_7_r14.json")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from analyze_m57 import (
    build_m57, restrict_tensor, pg_vectors, canon_pg, dot_f3, rank_f3, slice_A, kronecker_rank_2xnbxnc
)

# --- Polynomial arithmetic over F_3[x] for exact Smith Normal Form ---
def p_trim(p):
    p = [c % 3 for c in p]
    while p and p[-1] == 0:
        p.pop()
    return p

def p_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % 3
    for i in range(len(b)):
        res[i] = (res[i] + b[i]) % 3
    return p_trim(res)

def p_sub(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % 3
    for i in range(len(b)):
        res[i] = (res[i] - b[i]) % 3
    return p_trim(res)

def p_mul(a, b):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % 3
    return p_trim(res)

def p_divmod(a, b):
    a = p_trim(a)
    b = p_trim(b)
    assert b
    db = len(b) - 1
    inv_lb = 1 if b[-1] == 1 else 2
    q = [0] * max(0, len(a) - db)
    r = a[:]
    while len(r) - 1 >= db and r:
        shift = len(r) - 1 - db
        coef = (r[-1] * inv_lb) % 3
        q[shift] = coef
        for i in range(db + 1):
            r[shift + i] = (r[shift + i] - coef * b[i]) % 3
        r = p_trim(r)
    return p_trim(q), r

def p_monic(a):
    a = p_trim(a)
    if not a:
        return []
    inv = 1 if a[-1] == 1 else 2
    return [(c * inv) % 3 for c in a]

def snf_f3_poly(M):
    """Exact Smith Normal Form of polynomial matrix M over F_3[lambda]. Returns list of nonzero monic invariant factors."""
    nr, nc = len(M), len(M[0])
    A = [[p_trim(M[i][j]) for j in range(nc)] for i in range(nr)]
    k = 0
    while k < nr and k < nc:
        # Find nonzero entry of smallest degree in A[k:, k:]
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
        # Eliminate row k and col k until all divisible
        changed = True
        while changed:
            changed = False
            # Make pivot monic
            piv = A[k][k]
            if piv[-1] == 2:
                for j in range(k, nc):
                    A[k][j] = p_mul([2], A[k][j])
                piv = A[k][k]
            # Eliminate col k
            for i in range(k + 1, nr):
                if A[i][k]:
                    q, r = p_divmod(A[i][k], piv)
                    for j in range(k, nc):
                        A[i][j] = p_sub(A[i][j], p_mul(q, A[k][j]))
                    if A[i][k]:
                        A[k], A[i] = A[i], A[k]
                        changed = True
                        break
            if changed:
                continue
            # Eliminate row k
            for j in range(k + 1, nc):
                if A[k][j]:
                    q, r = p_divmod(A[k][j], piv)
                    for i in range(k, nr):
                        A[i][j] = p_sub(A[i][j], p_mul(q, A[i][k]))
                    if A[k][j]:
                        for i in range(nr):
                            A[i][k], A[i][j] = A[i][j], A[i][k]
                        changed = True
                        break
            if changed:
                continue
            # Check divisibility of submatrix A[k+1:, k+1:]
            for i in range(k + 1, nr):
                for j in range(k + 1, nc):
                    if A[i][j]:
                        _, r = p_divmod(A[i][j], piv)
                        if r:
                            for jj in range(k, nc):
                                A[k][jj] = p_add(A[k][jj], A[i][jj])
                            changed = True
                            break
                if changed:
                    break
        A[k][k] = p_monic(A[k][k])
        k += 1
    return [A[i][i] for i in range(min(nr, nc)) if A[i][i]]

def exact_pencil_rank_f3(S0, S1):
    """Exact tensor rank over F_3 of pencil S0 + lambda*S1 using Ja'Ja' (1979) Theorem 3.2."""
    # First get Kronecker minimal indices
    base_approx, info = kronecker_rank_2xnbxnc(S0, S1)
    right_eps, left_eta, s = info[0], info[1], info[2]
    base_rank = sum(e + 1 for e in right_eps if e > 0) + sum(e + 1 for e in left_eta if e > 0) + s
    if s == 0:
        return base_rank, info, []
    # Find a point (al, be) in PG(1,3) that is NOT an eigenvalue of the regular part (so infinite elementary divisors don't hide)
    # Better: check BOTH S0 + lambda*S1 AND S1 + lambda*S0 (or a regular change of basis)
    # Pick a point (al, be) where rk(al*S0 + be*S1) == gen_rk if one exists; if all 4 points are eigenvalues, we handle inf separately!
    nb, nc = len(S0), len(S0[0])
    gen_rk = sum(right_eps) + sum(left_eta) + s
    pts = [(1, 0), (0, 1), (1, 1), (1, 2)]
    reg_pt = None
    for idx, (al, be) in enumerate(pts):
        M = [[(al * S0[j][k] + be * S1[j][k]) % 3 for k in range(nc)] for j in range(nb)]
        if rank_f3(M) == gen_rk:
            reg_pt = (al, be)
            break
    if reg_pt is not None:
        # Change basis so S1' = al*S0 + be*S1 is non-singular on regular part -> NO infinite elementary divisors!
        al, be = reg_pt
        # Pick second independent vector (ga, de)
        ga, de = (0, 1) if al != 0 else (1, 0)
        A0 = [[(ga * S0[j][k] + de * S1[j][k]) % 3 for k in range(nc)] for j in range(nb)]
        A1 = [[(al * S0[j][k] + be * S1[j][k]) % 3 for k in range(nc)] for j in range(nb)]
        Pmat = [[p_trim([A0[j][k], A1[j][k]]) for k in range(nc)] for j in range(nb)]
        invs = snf_f3_poly(Pmat)
        # Non-trivial invariant factors are those of degree >= 1
        nt = [f for f in invs if len(f) > 1]
        assert sum(len(f) - 1 for f in nt) == s, (nt, s)
        # An invariant factor f splits into DISTINCT linear factors over F_3 iff f divides x^3 - x = [0, 2, 0, 1]!
        # Wait: since reg_pt is not a root, finite roots are in F_3 = {0, 1, 2}. So f splits into distinct linear factors
        # over F_3 iff f | (x^3 - x) (which has degree 3, roots 0, 1, 2)!
        # Wait: what if all 4 points in PG(1,3) could be roots (impossible here since reg_pt is NOT a root!)?
        # Indeed, since infinity is not a root, every linear factor of f is (x - r) for r in F_3, so distinct linear
        # factors over F_3 <=> f divides (x^3 - x)!
        x3mx = [0, 2, 0, 1]
        delta = 0
        for f in nt:
            _, rem = p_divmod(x3mx, f)
            if rem:
                delta += 1
        return base_rank + delta, info, nt
    else:
        # Every point in PG(1,3) is a root! Compute finite SNF for S0 + lambda*S1 AND at infinity (S1 + mu*S0)
        Pmat = [[p_trim([S0[j][k], S1[j][k]]) for k in range(nc)] for j in range(nb)]
        invs = snf_f3_poly(Pmat)
        nt_fin = [f for f in invs if len(f) > 1]
        # At infinity, reverse polynomials: S1 + mu*S0
        Pinf = [[p_trim([S1[j][k], S0[j][k]]) for k in range(nc)] for j in range(nb)]
        invs_inf = snf_f3_poly(Pinf)
        # Power of mu in each invariant factor from the end gives infinite elementary divisor degrees
        mu_pows = []
        for f in invs_inf:
            pw = 0
            while pw < len(f) and f[pw] == 0:
                pw += 1
            if pw > 0:
                mu_pows.append(pw)
        # Match from largest invariant factor downwards
        m = max(len(nt_fin), len(mu_pows))
        # Pad from front
        fin_pad = [[1]] * (m - len(nt_fin)) + nt_fin
        inf_pad = [0] * (m - len(mu_pows)) + mu_pows
        x3mx = [0, 2, 0, 1]
        delta = 0
        for f, mp in zip(fin_pad, inf_pad):
            # Splits into distinct linear factors over PG(1,3) iff mp <= 1 AND f | (x^3 - x)
            _, rem = p_divmod(x3mx, f)
            if mp > 1 or rem:
                delta += 1
        return base_rank + delta, info, (nt_fin, mu_pows)

def _write_if_changed(path, content):
    path_obj = Path(path)
    if path_obj.is_file():
        try:
            if path_obj.read_text() == content:
                return False
        except OSError:
            pass
    with open(path_obj, "w") as f:
        f.write(content)
    return True

def write_tensor_file(path, T):
    na, nb, nc = len(T), len(T[0]), len(T[0][0])
    lines = [f"{na} {nb} {nc}\n"]
    for i in range(na):
        for j in range(nb):
            lines.append(" ".join(str(T[i][j][k] % 3) for k in range(nc)) + "\n")
    _write_if_changed(path, "".join(lines))

def check_m67_aut486():
    print("\n=== Step 3 preview: F3: M(6,7) Positive Control & Automorphism Group ===")
    M67 = [[[1 if i + j == k else 0 for k in range(7)] for j in range(6)] for i in range(6)]
    pos67 = json.load(open(POS_M67_PATH))
    U, V, W = pos67["u"], pos67["v"], pos67["w"]
    errs = 0
    for i in range(6):
        for j in range(6):
            for k in range(7):
                s = sum(U[m][i] * V[m][j] * W[m][k] for m in range(len(U))) % 3
                if s != M67[i][j][k]:
                    errs += 1
    print(f"Positive control F3_M6_7_r14.json: rank={len(U)}, errors={errs}")
    assert errs == 0

    # Check A-slice ranks of M(6,7):
    a_rks = [rank_f3(slice_A(M67, [1 if t == i else 0 for t in range(6)])) for i in range(6)]
    print(f"M(6,7) basis A-slice ranks: {a_rks} (slice x^5 has rank {a_rks[5]} >= 1 -> 2*3^5 = 486 nonzero u5, normalized u5=1 -> 243 hyperplanes!)")

    # Find automorphism group of M(6,7) over F_3 acting transitively on all 243 hyperplanes u[5]=1 (or 486 with u[5] in {1,2})!
    # Look at polynomial ring F_3[x]/(x^7) restricted to deg <= 5!
    # Wait: for M(6,7), a(x) * b(x) mod x^7 where deg(a), deg(b) <= 5!
    # Notice: in F_3[x]/(x^7), x^6 has coeff a_1 b_5 + a_2 b_4 + ... + a_5 b_1, while a_5 * b_j = 0 for j >= 2!
    # An algebra automorphism of F_3[x]/(x^7) is x -> c_1 x + c_2 x^2 + ... + c_6 x^6 (c_1 in {1,2}),
    # wait: that preserves deg <= 5 ONLY if x^6 doesn't appear in images of 1, x, ..., x^5!
    # Wait: what about linear transformations P on F_3^6 (columns = images of 1, x, ..., x^5) such that
    # T(P a, P b) = R T(a, b) for some R in GL(7, 3) (just like w1b_m67/build_aut32.py)?!
    # Let's solve for ALL symmetric automorphisms P (A = B = P^T) preserving M(6,7) where P is lower-triangular or general!
    # Actually: in build_aut32.py for F_2 M(6,7), look at the 5 generators:
    #   g0: e_0 -> e_0 + e_5   (adds c*x^5 to 1! Since x^5 * x^j = 0 for j>=2, wait: (1 + c x^5)*1 = 1 + c x^5, (1+c x^5)*x = x + c x^6, (1+c x^5)*x^j = x^j for j>=2! That's STILL a function of i+j ONLY if... wait: 1*x = x + c x^6, what about x*1 = x + c x^6, matches! What about x^0*x^2 = x^2 and x^1*x^1 = x^2, matches!! Because (1+c x^5)^2 = 1 + 2c x^5 (mod x^7), wait: for F_2, 2c=0! For F_3, 2c != 0, so (1 + c x^5)^2 = 1 + 2 c x^5! Let's check!)
    # WAIT A SECOND! Over F_3, (1 + c x^5)^2 = 1 + 2 c x^5, while 1 * x^5 = x^5! We want R(1) = 1 + 2 c x^5, R(x) = x + c x^6, R(x^k) = x^k (k>=2)!
    # Let's check ALL pairs (i, j) with P(e_0) = e_0 + c e_5, P(e_t) = e_t (t>=1):
    #   i=0,j=0 (k=0): (1+c x^5)(1+c x^5) = 1 + 2c x^5  -> R(0) = 1 + 2c x^5
    #   i=0,j=1 (k=1): (1+c x^5) x = x + c x^6          -> R(1) = x + c x^6
    #   i=1,j=0 (k=1): x (1+c x^5) = x + c x^6          -> matches R(1)!
    #   i=0,j=2 (k=2): (1+c x^5) x^2 = x^2              -> R(2) = x^2
    #   i=1,j=1 (k=2): x * x = x^2                      -> matches R(2)!
    #   all k >= 3: no term has i=0, j=k with k<=5? WAIT: i=0, j=3 gives (1+c x^5) x^3 = x^3! IT STILL MATCHES!!
    # WHOA!! Because x^5 * x^j = 0 (mod x^7) for ALL j >= 2!
    # Let's check EVERY P = I + delta (lower-triangular in e_5, or general) over F_3 systematically!

    def mul_poly7(a, b):
        res = [0] * 7
        for i in range(6):
            if a[i]:
                for j in range(6):
                    if b[j] and i + j < 7:
                        res[i + j] = (res[i + j] + a[i] * b[j]) % 3
        return tuple(res)

    def solve_C_for_P_f3(P):
        # P is 6x6, cols[c] = P e_c
        cols = [[P[r][c] % 3 for r in range(6)] for c in range(6)]
        R_cols = {}
        for i in range(6):
            for j in range(6):
                val = mul_poly7(cols[i], cols[j])
                k = i + j
                if k >= 7:
                    if any(val):
                        return None
                else:
                    if k in R_cols:
                        if R_cols[k] != val:
                            return None
                    else:
                        R_cols[k] = val
        R = [[R_cols[c][r] for c in range(7)] for r in range(7)]
        if rank_f3(R) < 7:
            return None
        return R

    # Search for unipotent / diagonal generators!
    # General ansatz for P: P(e_t) = e_t + sum_{r > t} p_{r,t} e_r (strictly lower triangular + diag = 1)
    #Wait: for t=5: P(e_5) = d5 * e_5 (since x^5 * x^j = 0 for j>=2, wait: P(e_5)*P(e_2) must be 0 -> P(e_5) in span(e_5)!)
    # Let's find ALL lower-triangular matrices P with P[i][i] = 1 (or diagonal) that satisfy solve_C_for_P_f3(P) != None!
    # Notice: P(e_5) = alpha_5 e_5.
    # For P(e_t) = sum_{r>=t} p_{r,t} e_r:
    #   From i+j >= 7 => P(e_i)*P(e_j) = 0 mod x^7:
    #     e_5 * e_2 = 0 => P(e_5) must have deg >= 5 (i.e. only e_5)
    #     e_4 * e_3 = 0 => min_deg(P(e_4)) + min_deg(P(e_3)) >= 7, so lower-triangular automatically satisfies this!
    # Let's build columns from t=5 down to t=0 by backtracking!
    sols = []
    cols = [None] * 6
    def bt(t):
        if t < 0:
            P = [[cols[c][r] for c in range(6)] for r in range(6)]
            R = solve_C_for_P_f3(P)
            if R is not None:
                sols.append((P, R))
            return
        # Lower triangular with diag = 1: entries 0..t-1 are 0, entry t is 1, entries t+1..5 are in {0,1,2}
        # For t=5: only 1 choice
        # For t=4: 3 choices
        # Check consistency with already-chosen cols >= t!
        nfree = 5 - t
        for mask in range(3 ** nfree):
            col = [0] * 6
            col[t] = 1
            x = mask
            for r in range(t + 1, 6):
                col[r] = x % 3
                x //= 3
            cols[t] = col
            # Quick incremental check on pairs (i, j) with i, j >= t
            ok = True
            R_check = {}
            for i in range(t, 6):
                for j in range(i, 6):
                    k = i + j
                    val = mul_poly7(cols[i], cols[j])
                    if k >= 7:
                        if any(val):
                            ok = False
                            break
                    else:
                        if k in R_check:
                            if R_check[k] != val:
                                ok = False
                                break
                        else:
                            R_check[k] = val
                if not ok:
                    break
            if ok:
                bt(t - 1)
    bt(5)
    print(f"Lower-triangular unipotent symmetric automorphisms P (diag=1) of M(6,7) over F_3: {len(sols)}")
    # Check images of e_5 under A = P^T (bottom row of A is last col of P? Wait: (P^T e_5)[i] = P[5][i] = bottom row of P!)
    imgs = set(tuple(P[5][i] for i in range(6)) for P, _ in sols)
    print(f"Distinct hyperplanes u = A @ e_5 hit by unipotent group: {len(imgs)} / 243 (all have u[5]=1? {all(v[5]==1 for v in imgs)})")
    # Also include scaling x -> 2x (which scales e_5 -> 2 e_5, giving 2 * 243 = 486!)
    print(f"With x -> alpha*x (alpha in {{1,2}}): order = {2 * len(sols)}, hitting {2 * len(imgs)} / 486 nonzero u[5] vectors!")

def main():
    t0 = time.time()
    M57 = build_m57()
    cert = json.load(open(CERT_PATH))
    orbits = cert["orbits"]
    P3 = pg_vectors(4)
    P3_idx = {v: i for i, v in enumerate(P3)}
    planes = []
    seen = set()
    for i in range(40):
        vi = P3[i]
        for j in range(i + 1, 40):
            vj = P3[j]
            v3 = canon_pg([(vi[t] + vj[t]) % 3 for t in range(4)])
            v4 = canon_pg([(vi[t] + 2 * vj[t]) % 3 for t in range(4)])
            pts = tuple(sorted([i, j, P3_idx[v3], P3_idx[v4]]))
            if pts not in seen:
                seen.add(pts)
                planes.append((i, j, pts))

    print("=== Exact Smith Normal Form Kronecker Ranks on M(5,7) Orbit 0, 1, 8, 12, 14, 17 ===")
    for oi in [0, 1, 8, 12, 14, 17]:
        T = restrict_tensor(M57, orbits[oi]["rep"])
        hist = Counter()
        specials = []
        for pi, (i1, i2, pts) in enumerate(planes):
            S1 = slice_A(T, P3[i1])
            S2 = slice_A(T, P3[i2])
            rk, info, nt = exact_pencil_rank_f3(S1, S2)
            hist[rk] += 1
            if info[2] >= 3 or rk >= 8:
                specials.append((pi, rk, info[0], info[1], info[2], nt))
        print(f"Orbit {oi:2d}: exact 2D_kron hist = {dict(sorted(hist.items()))}")
        if oi == 0:
            for sp in specials:
                print(f"  plane {sp[0]:3d}: exact_rk={sp[1]}, eps={sp[2]}, eta={sp[3]}, s={sp[4]}, inv_factors={sp[5]}")

    # Export Orbit 0 tensor and all 18 orbit tensors + exact 2D Kronecker bounds
    tensors_dir = Path(OUT_DIR) / "tensors"
    if not tensors_dir.is_dir():
        os.makedirs(tensors_dir, exist_ok=True)
    for orb in orbits:
        oi = orb["orbit_id"]
        T = restrict_tensor(M57, orb["rep"])
        write_tensor_file(f"{OUT_DIR}/tensors/m57_orb{oi:02d}.tens", T)
        # Export exact 2D Kronecker bounds for each orbit
        kron_lines = []
        for pi, (i1, i2, pts) in enumerate(planes):
            S1 = slice_A(T, P3[i1])
            S2 = slice_A(T, P3[i2])
            rk, _, _ = exact_pencil_rank_f3(S1, S2)
            kron_lines.append(f"{i1} {i2} {rk}\n")
        _write_if_changed(f"{OUT_DIR}/tensors/m57_orb{oi:02d}_kron2d.txt", "".join(kron_lines))

    # Also export 2x5x7 subtensor of Orbit 0 (for mandatory positive/negative control R=7 SAT, R=6 UNSAT)
    T0 = restrict_tensor(M57, orbits[0]["rep"])
    write_tensor_file(f"{OUT_DIR}/tensors/m57_orb00_2x5x7.tens", T0[:2])

    # Check M(6,7) positive control & order-486 group
    check_m67_aut486()
    print(f"\nTotal elapsed: {time.time() - t0:.2f}s")

if __name__ == "__main__":
    main()
