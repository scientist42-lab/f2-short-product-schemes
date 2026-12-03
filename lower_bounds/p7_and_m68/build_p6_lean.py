#!/usr/bin/env python3
"""
Independently verify p6_farkas_cert.json in pure Python (second verifier!),
run positive & negative controls on P6_r17.json, compute exact F2 inverse witnesses
modulo S_3 for all used 2D_rank and k=3 cuts, and generate:
  - ausbau/lean/P6CertData.lean
  - ausbau/lean/P6Kernel.lean
  - ausbau/lean/P6Controls.lean
"""
import argparse, json, os, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
CERT_PATH = str(HERE / "p6_farkas_cert.json")
P6R17_PATH = str(REPO / "schemes" / "F2" / "P6_r17.json")
LEAN_DIR = str(REPO / "lean" / "p4_p5_p6_kernel")

def par(x): return x.bit_count() & 1
def deg(p): return p.bit_length() - 1
def pmod(a, b):
    db = deg(b)
    while a and deg(a) >= db:
        a ^= b << (deg(a) - db)
    return a
def pgcd(a, b):
    while b: a, b = b, pmod(a, b)
    return a
def pdiv(a, b):
    db = deg(b); q = 0
    while a and deg(a) >= db:
        s = deg(a) - db; q ^= 1 << s; a ^= b << s
    return q
def is_irred(p):
    d = deg(p)
    if d <= 0: return False
    for q in range(2, 1 << (d // 2 + 1)):
        if deg(q) < d and pmod(p, q) == 0: return False
    return True

IRRED5 = [p for p in range(32, 64) if is_irred(p)]
assert IRRED5 == [37, 41, 47, 55, 59, 61]

def rev6(x):
    r = 0
    for i in range(6):
        if (x >> i) & 1: r |= 1 << (5 - i)
    return r
def sh6A(a):
    r = 0
    for i in range(6):
        if (a >> i) & 1:
            for k in range(i + 1):
                if (i & k) == k: r ^= 1 << k
    return r
def sh6T(x):
    r = 0
    for i in range(6):
        s = 0
        for k in range(i + 1):
            if ((i & k) == k) and ((x >> k) & 1): s ^= 1
        if s: r |= 1 << i
    return r

def s3U(g, x):
    if g == 0: return x
    if g == 1: return rev6(x)
    if g == 2: return sh6T(x)
    if g == 3: return rev6(sh6T(x))
    if g == 4: return sh6T(rev6(x))
    return rev6(sh6T(rev6(x)))

def s3A(g, a):
    if g == 0: return a
    if g == 1: return rev6(a)
    if g == 2: return sh6A(a)
    if g == 3: return sh6A(rev6(a))
    if g == 4: return rev6(sh6A(a))
    return rev6(sh6A(rev6(a)))

# Verify adjointness <s3U(g, x), a> == <x, s3A(g, a)>!
for g in range(6):
    for x in range(64):
        for a in range(64):
            assert par(s3U(g, x) & a) == par(x & s3A(g, a))

# Compute exact annihilator basis ANN[a] (5 vectors in F2^11) matching P6Core.lean!
ANN = [[0]*5]
for a in range(1, 64):
    piv = [0]*11
    for j in range(6):
        v = a << j
        for b in range(10, -1, -1):
            if (v >> b) & 1:
                if piv[b]: v ^= piv[b]
                else:
                    for c in range(b - 1, -1, -1):
                        if ((v >> c) & 1) and piv[c]: v ^= piv[c]
                    for c in range(b + 1, 11):
                        if piv[c] and ((piv[c] >> b) & 1): piv[c] ^= v
                    piv[b] = v
                    break
    basis = []
    for f in range(11):
        if not piv[f]:
            v = 1 << f
            for p in range(11):
                if piv[p] and ((piv[p] >> f) & 1): v |= 1 << p
            basis.append(v)
    assert len(basis) == 5
    for y in basis:
        for j in range(6):
            assert par(y & (a << j)) == 0
    ANN.append(basis)

def f2_right_inv(rows_d_by_11):
    """Given d linearly independent rows (11-bit ints), find d 11-bit ints R
       such that par(rows[i] & R[j]) == (i == j)."""
    d = len(rows_d_by_11)
    # Solve for each j in 0..d-1: M * r_j = e_j over F2 (11 unknowns, d equations)
    # Gaussian elimination on M (d x 11) with augmented identity (d x d):
    M = rows_d_by_11[:]
    piv_col = [-1]*d
    # Wait: just find pivot columns of M, pick free vars = 0, solve M * r_j = e_j!
    # Standard RREF on d x 11 augmented with d x d RHS:
    A = M[:]
    B = [1 << i for i in range(d)]
    pcols = []
    r = 0
    for c in range(11):
        piv = -1
        for i in range(r, d):
            if (A[i] >> c) & 1: piv = i; break
        if piv < 0: continue
        A[r], A[piv] = A[piv], A[r]
        B[r], B[piv] = B[piv], B[r]
        for i in range(d):
            if i != r and ((A[i] >> c) & 1):
                A[i] ^= A[r]; B[i] ^= B[r]
        pcols.append(c)
        r += 1
    assert r == d, f"Rank {r} < {d}!"
    R = [0]*d
    for j in range(d):
        vec = 0
        for row_i, col_c in enumerate(pcols):
            if (B[row_i] >> j) & 1:
                vec |= 1 << col_c
        R[j] = vec
    for i in range(d):
        for j in range(d):
            assert par(rows_d_by_11[i] & R[j]) == (1 if i == j else 0)
    return R

def witness_2d(a, b, d):
    """Find d linearly independent slice columns from {a<<j, b<<j} and their right-inverse R."""
    picks = []
    vecs = []
    piv = [0]*11
    for is_b, poly in [(False, a), (True, b)]:
        for j in range(6):
            v = poly << j
            w = v
            for bit in range(10, -1, -1):
                if (w >> bit) & 1:
                    if piv[bit]: w ^= piv[bit]
                    else: piv[bit] = w; break
            if w != 0:
                picks.append((is_b, j))
                vecs.append(v)
                if len(picks) == d: break
        if len(picks) == d: break
    assert len(picks) == d, f"2D ({a},{b}) rank {len(picks)} < {d}"
    R = f2_right_inv(vecs)
    return picks, R

def witness_k3(a1, a2, a3):
    """Select 11 linearly independent annihilators from ANN[a1], ANN[a2], ANN[a3] and compute 11x11 inverse Yinv."""
    polys = [a1, a2, a3]
    sel = []
    Y = []
    piv = [0]*11
    for s in range(3):
        for q in range(5):
            v = ANN[polys[s]][q]
            w = v
            for bit in range(10, -1, -1):
                if (w >> bit) & 1:
                    if piv[bit]: w ^= piv[bit]
                    else: piv[bit] = w; break
            if w != 0:
                sel.append((s, q))
                Y.append(v)
                if len(sel) == 11: break
        if len(sel) == 11: break
    assert len(sel) == 11, f"k3 ({a1},{a2},{a3}) dim != 0 (ann rank {len(sel)})"
    # We need Yinv (11 x 11) such that Yinv * Y = I_11, i.e., for each k, q:
    # xor_{p=0..10} Yinv[k]_p * Y[p]_q == (k == q).
    # Equivalently, if Y_T[q] is column q of Y, then par(Yinv[k] & Y_T[q]) == (k == q)!
    # Wait: let's invert the 11x11 matrix Y directly (row operations on [Y | I] -> [I | Yinv])!
    # Wait: [Y | I] -> row ops give L * Y = I, so L = Yinv!
    # Check: (L * Y)[k, q] = sum_p L[k, p] * Y[p, q] = (k == q)! YES!
    M = Y[:]
    Inv = [1 << k for k in range(11)]
    for col in range(11):
        piv_r = -1
        for r in range(col, 11):
            if (M[r] >> col) & 1: piv_r = r; break
        assert piv_r >= 0
        M[col], M[piv_r] = M[piv_r], M[col]
        Inv[col], Inv[piv_r] = Inv[piv_r], Inv[col]
        for r in range(11):
            if r != col and ((M[r] >> col) & 1):
                M[r] ^= M[col]
                Inv[r] ^= Inv[col]
    # Verify (Inv * Y)[k, q] == (k == q)
    for k in range(11):
        for q in range(11):
            s = 0
            for p in range(11):
                if ((Inv[k] >> p) & 1) and ((Y[p] >> q) & 1): s ^= 1
            assert s == (1 if k == q else 0)
    return sel, Inv

def comb5(B5, c):
    a = 0
    for k in range(5):
        if (c >> k) & 1: a ^= B5[k]
    return a
def proj5(B5, x):
    w = 0
    for k in range(5):
        if par(x & B5[k]): w |= 1 << k
    return w

def canon_2d(a, b, d):
    best = None
    for g in range(6):
        sa, sb = s3A(g, a), s3A(g, b)
        sc = sa ^ sb
        for x, y in [(sa, sb), (sb, sa), (sa, sc), (sc, sa), (sb, sc), (sc, sb)]:
            cand = (x, y, d)
            if best is None or cand < best: best = cand
    return best

def canon_k3(a, b, c):
    best = None
    for g in range(6):
        vals = sorted([s3A(g, a), s3A(g, b), s3A(g, c)])
        cand = tuple(vals)
        if best is None or cand < best: best = cand
    return best

def main():
    t0 = time.time()
    cert = json.load(open(CERT_PATH))
    orbits = cert["orbits"]
    assert len(orbits) == 15

    # 1. INDEPENDENT PYTHON VERIFICATION OF ALL 15 ORBITS!
    killed = [False]*64
    canon2d_set = set()
    canonk3_set = set()
    total_leaves = 0

    for oi, orb in enumerate(orbits):
        u0 = orb["u0"]
        B5 = orb["B5"]
        alive_w = orb["alive_w"]
        rows = orb["rows"]
        tree = orb["tree"]
        assert proj5(B5, u0) == 0
        assert len(set(alive_w)) == len(alive_w)
        # Check coverage of non-killed x in 1..63
        alive_set = set(alive_w)
        for x in range(1, 64):
            w = proj5(B5, x)
            if w != 0 and w not in alive_set:
                assert killed[x], f"Orbit {u0}: x={x} w={w} not alive and not killed!"
        # Build A5 -> c lookup
        a_to_c = {comb5(B5, c): c for c in range(1, 32)}
        assert len(a_to_c) == 31
        row_cols = []
        orbit_rows_c = []
        for kind, a1, a2, a3, rhs in rows:
            c1 = a_to_c[a1]
            c2 = a_to_c[a2] if kind in (2, 3, 4) else 0
            c3 = a_to_c[a3] if kind == 4 else 0
            if kind == 1:
                lb = 10 if a1 in IRRED5 else 6
                assert rhs <= lb
                col = [par(w & c1) for w in alive_w]
            elif kind == 2:
                assert a3 == (a1 ^ a2)
                l1 = 10 if a1 in IRRED5 else 6
                l2 = 10 if a2 in IRRED5 else 6
                l3 = 10 if a3 in IRRED5 else 6
                assert rhs <= (l1 + l2 + l3 + 1) // 2
                col = [1 if (par(w & c1) or par(w & c2)) else 0 for w in alive_w]
            elif kind == 3:
                g = pgcd(a1, a2)
                d1 = max(deg(pdiv(a1, g)), deg(pdiv(a2, g)))
                assert rhs <= 6 + d1
                canon2d_set.add(canon_2d(a1, a2, rhs))
                col = [1 if (par(w & c1) or par(w & c2)) else 0 for w in alive_w]
            elif kind == 4:
                assert rhs <= 18
                canonk3_set.add(canon_k3(a1, a2, a3))
                col = []
                for w in alive_w:
                    p1, p2, p3 = par(w & c1), par(w & c2), par(w & c3)
                    col.append(p1 + p2 + p3 - (p1 & p2 & p3))
            else:
                raise ValueError(kind)
            row_cols.append((rhs, col))
            orbit_rows_c.append((kind, c1, c2, c3, rhs))
        orb["_rows_c"] = orbit_rows_c

        w_to_idx = {w: idx for idx, w in enumerate(alive_w)}
        nv = len(alive_w)
        leaves_here = 0
        def check_node(nd, lo, hi):
            nonlocal leaves_here
            if "L" in nd:
                leaves_here += 1
                D = nd["L"]
                ys = nd["y"]
                cols = [0]*nv
                rhs_sum = 0
                for r_idx, wt in ys:
                    assert wt >= 0 and 0 <= r_idx < len(row_cols)
                    r_rhs, r_col = row_cols[r_idx]
                    rhs_sum += wt * r_rhs
                    for j in range(nv): cols[j] += wt * r_col[j]
                lhs = D * 15
                rhs = rhs_sum
                for j in range(nv):
                    if cols[j] > D: lhs += (cols[j] - D) * hi[j]
                    else: rhs += (D - cols[j]) * lo[j]
                assert lhs < rhs, f"Farkas failed at u0={u0}: lhs={lhs} >= rhs={rhs}"
            else:
                j = w_to_idx[nd["v"]]
                sp = nd["s"]
                hi1 = hi[:]; hi1[j] = sp
                check_node(nd["l"], lo, hi1)
                lo2 = lo[:]; lo2[j] = sp + 1
                check_node(nd["r"], lo2, hi)
        check_node(tree, [0]*nv, [15]*nv)
        total_leaves += leaves_here
        # Kill full S_3 orbit of u0!
        for x in range(1, 64):
            if any(s3U(g, x) == u0 for g in range(6)):
                killed[x] = True

    assert all(killed[1:64]), "Not all 63 variables killed!"
    canon2d_list = sorted(canon2d_set)
    canonk3_list = sorted(canonk3_set)
    idx2d = {e: i for i, e in enumerate(canon2d_list)}
    idxk3 = {e: i for i, e in enumerate(canonk3_list)}

    def find_ref_2d(a, b, d):
        c = canon_2d(a, b, d)
        i = idx2d[c]
        e1, e2, _ = c
        for g in range(6):
            sa, sb = s3A(g, e1), s3A(g, e2)
            sc = sa ^ sb
            if (a, b) in [(sa, sb), (sb, sa), (sa, sc), (sc, sa), (sb, sc), (sc, sb)]:
                return i, g
        raise AssertionError(f"2D ref not found for {(a,b,d)}")

    def find_ref_k3(a1, a2, a3):
        c = canon_k3(a1, a2, a3)
        i = idxk3[c]
        e1, e2, e3 = c
        for g in range(6):
            s1, s2, s3 = s3A(g, e1), s3A(g, e2), s3A(g, e3)
            if sorted([a1, a2, a3]) == sorted([s1, s2, s3]):
                return i, g
        raise AssertionError(f"k3 ref not found for {(a1,a2,a3)}")

    for orb in orbits:
        B5 = orb["B5"]
        new_rc = []
        for kind, c1, c2, c3, rhs in orb["_rows_c"]:
            if kind == 3:
                ri, rg = find_ref_2d(comb5(B5, c1), comb5(B5, c2), rhs)
            elif kind == 4:
                ri, rg = find_ref_k3(comb5(B5, c1), comb5(B5, c2), comb5(B5, c3))
            else:
                ri, rg = 0, 0
            new_rc.append((kind, c1, c2, c3, rhs, ri, rg))
        orb["_rows_c"] = new_rc

    print(f"[PYTHON INDEPENDENT AUDIT PASSED] 15/15 orbits, {total_leaves} leaves, 63/63 vars killed!")
    print(f"  S_3-canonical 2D_rank reps = {len(canon2d_list)}, S_3-canonical k3 reps = {len(canonk3_list)}")

    # 2. POSITIVE CONTROL: Verify P6_r17.json exactly!
    p6r17 = json.load(open(P6R17_PATH))
    assert p6r17["rank"] == 17
    for i in range(6):
        for j in range(6):
            for k in range(11):
                s = 0
                for t in range(17):
                    s ^= (p6r17["u"][t][i] & p6r17["v"][t][j] & p6r17["w"][t][k])
                assert s == (1 if i + j == k else 0)
    print("[POSITIVE CONTROL PASSED] P6_r17.json verified 396/396 tensor entries exact!")

    # 3. Compute exact F2 inverse witnesses for all S_3-canonical 2D and k3 reps!
    wit2d = []
    for a, b, d in canon2d_list:
        picks, R = witness_2d(a, b, d)
        wit2d.append((a, b, d, picks, R))
    witk3 = []
    for a1, a2, a3 in canonk3_list:
        sel, Yinv = witness_k3(a1, a2, a3)
        witk3.append((a1, a2, a3, sel, Yinv))
    print(f"  Computed & verified {len(wit2d)} 2D witnesses and {len(witk3)} k3 witnesses in {time.time()-t0:.2f}s!")

    # 4. Generate P6CertData.lean!
    def tree_leaves(nd):
        return 1 if "L" in nd else (tree_leaves(nd["l"]) + tree_leaves(nd["r"]))

    def emit_tree_defs(f, prefix, nd, w_to_idx, counter):
        if "L" in nd:
            ys = ",".join(f"({r},{w})" for r, w in nd["y"])
            return f"FTree.leaf {nd['L']} [{ys}]"
        j = w_to_idx[nd["v"]]
        ls = emit_tree_defs(f, prefix, nd["l"], w_to_idx, counter)
        rs = emit_tree_defs(f, prefix, nd["r"], w_to_idx, counter)
        expr = f"FTree.branch {j} {nd['s']} ({ls}) ({rs})"
        if tree_leaves(nd) >= 12:
            cid = counter[0]; counter[0] += 1
            name = f"{prefix}_n{cid}"
            f.write(f"def {name} : FTree := {expr}\n")
            return name
        return expr

    with open(f"{LEAN_DIR}/P6CertData.lean", "w") as f:
        f.write("import P6Core\n\n")
        f.write("/-! Auto-generated exact Farkas + F2-inverse certificates for `P6 >= 17`. -/\n\n")
        f.write("open P6Kernel\n\nnamespace P6Kernel\n\n")
        f.write("def wit2DList : List (Nat × Nat × Nat × List (Bool × Nat) × List Nat) := [\n")
        for idx, (a, b, d, picks, R) in enumerate(wit2d):
            pk_s = ",".join(f"({'true' if ib else 'false'},{j})" for ib, j in picks)
            r_s = ",".join(str(x) for x in R)
            comma = "," if idx + 1 < len(wit2d) else ""
            f.write(f"  ({a},{b},{d},[{pk_s}],[{r_s}]){comma}\n")
        f.write("]\n\n")
        f.write("def ok2DList : List (Nat × Nat × Nat) := wit2DList.map (fun e => (e.1, e.2.1, e.2.2.1))\n\n")

        # Split witK3List into chunks of 50 so kernel `decide` stays light and fast!
        CHUNK = 50
        n_chunks = (len(witk3) + CHUNK - 1) // CHUNK
        for ci in range(n_chunks):
            sub = witk3[ci*CHUNK:(ci+1)*CHUNK]
            f.write(f"def witK3Chunk{ci} : List (Nat × Nat × Nat × List (Nat × Nat) × List Nat) := [\n")
            for idx, (a1, a2, a3, sel, Yinv) in enumerate(sub):
                sel_s = ",".join(f"({s},{q})" for s, q in sel)
                y_s = ",".join(str(x) for x in Yinv)
                comma = "," if idx + 1 < len(sub) else ""
                f.write(f"  ({a1},{a2},{a3},[{sel_s}],[{y_s}]){comma}\n")
            f.write("]\n\n")
        chunks_list = ", ".join(f"witK3Chunk{ci}" for ci in range(n_chunks))
        f.write(f"def witK3Chunks : List (List (Nat × Nat × Nat × List (Nat × Nat) × List Nat)) := [{chunks_list}]\n")
        f.write("def okK3Chunks : List (List (Nat × Nat × Nat)) := witK3Chunks.map (fun ch => ch.map (fun e => (e.1, e.2.1, e.2.2.1)))\n\n")

        for oi, orb in enumerate(orbits):
            u0 = orb["u0"]
            B5 = orb["B5"]
            alive_w = orb["alive_w"]
            w_to_idx = {w: idx for idx, w in enumerate(alive_w)}
            f.write(f"def orb{oi}_u0 : Nat := {u0}\n")
            f.write(f"def orb{oi}_aliveW : List Nat := [{','.join(str(x) for x in alive_w)}]\n")
            rc = orb["_rows_c"]
            f.write(f"def orb{oi}_nr : Nat := {len(rc)}\n")
            nrc = (len(rc) + 31) // 32
            for rci in range(nrc):
                sub = rc[rci*32:(rci+1)*32]
                f.write(f"def orb{oi}_rc{rci} : List OrbitRow := [\n")
                for ri, (kind, c1, c2, c3, rhs, refi, refg) in enumerate(sub):
                    comma = "," if ri + 1 < len(sub) else ""
                    f.write(f"  ⟨{kind},{c1},{c2},{c3},{rhs},{refi},{refg}⟩{comma}\n")
                f.write("]\n")
            rcl = ", ".join(f"orb{oi}_rc{rci}" for rci in range(nrc))
            f.write(f"def orb{oi}_rowChunks : List (List OrbitRow) := [{rcl}]\n")
            root_expr = emit_tree_defs(f, f"orb{oi}", orb["tree"], w_to_idx, [0])
            f.write(f"def orb{oi}_tree : FTree := {root_expr}\n\n")
        f.write("end P6Kernel\n")

    # 5. Generate P6Kernel.lean!
    with open(f"{LEAN_DIR}/P6Kernel.lean", "w") as f:
        f.write("""import Meaning
import P4Kernel
import P5Kernel
import P6Irred5
import P6Core
import P6CertData

/-!
# Complete Pure Lean-4-Kernel Proof of `P6 >= 17` (`P6_no_scheme_16`)

- ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms, ZERO Mathlib.
- Uses `Meaning.IsScheme3` and `IsScheme` verbatim from `Meaning.lean`.
- Proves:
  1. `P6_no_scheme_16`: `∀ u v w, ¬ IsScheme3 (P 6) 16 u v w`
  2. `P6_no_scheme_16_fixed`: `∀ u v w, ¬ IsScheme (P 6) 16 u v w`
  3. `P6_no_scheme_le16`: `∀ r ≤ 16, ∀ u v w, ¬ IsScheme3 (P 6) r u v w`
  4. `P6_no_scheme_15`: `∀ u v w, ¬ IsScheme3 (P 6) 15 u v w`
-/

open Meaning P4Kernel P5Kernel P6Kernel

set_option maxRecDepth 2000
set_option maxHeartbeats 4000000

namespace P6Kernel

/-! ### Step A: Verify all S_3-canonical 2D rank witnesses -/

theorem wit2D_all_ok :
    wit2DList.all (fun e => check2D e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem ok2D_holds : ∀ e ∈ ok2DList,
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → e.2.2 ≤ (active2 u e.1 e.2.1).length := by
  intro e he
  unfold ok2DList at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have hchk := List.all_eq_true.mp wit2D_all_ok x hx
  exact fun u v w hs => P6_2d_cut_of_check hs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 hchk

/-! ### Step B: Verify all S_3-canonical k=3 dim-0 witnesses (chunked for fast kernel reduction) -/
""")
        for ci in range(n_chunks):
            f.write(f"""
theorem witK3Chunk{ci}_ok :
    witK3Chunk{ci}.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide
""")
        f.write("""
theorem witK3Chunks_all_ok :
    witK3Chunks.all (fun ch => ch.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) = true := by
  unfold witK3Chunks
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
""")
        if n_chunks == 1:
            f.write("  exact witK3Chunk0_ok\n")
        else:
            # Right-nested conjunction from List.all_cons!
            expr = f"witK3Chunk{n_chunks-1}_ok"
            for ci in range(n_chunks - 2, -1, -1):
                expr = f"⟨witK3Chunk{ci}_ok, {expr}⟩"
            f.write(f"  exact {expr}\n")

        f.write("""
theorem okK3_holds : ∀ ch ∈ okK3Chunks, ∀ e ∈ ch,
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → 18 ≤ sumList (List.finRange 16) (fun t => k3Term (u t) e.1 e.2.1 e.2.2) := by
  intro ch hch e he
  unfold okK3Chunks at hch
  obtain ⟨wch, hwch, rfl⟩ := List.mem_map.mp hch
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp witK3Chunks_all_ok wch hwch) x hx
  exact fun u v w hs => P6_k3_cut_of_check hs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 hchk

/-! ### Step C: Cascading S_3-orbit elimination (15 orbits, 518 exact Farkas leaves) -/

def killed0 (_ : Nat) : Bool := false
theorem killed0_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed0 (mask6 (u t)) = false := fun _ _ _ _ _ => rfl
""")
        for oi, orb in enumerate(orbits):
            b0, b1, b2, b3, b4 = orb["B5"]
            f.write(f"""
theorem orb{oi}_check :
    checkOrbitStep orb{oi}_u0 {b0} {b1} {b2} {b3} {b4} killed{oi} orb{oi}_aliveW ok2DList okK3Chunks orb{oi}_nr orb{oi}_rowChunks orb{oi}_tree = true := by
  decide

theorem orb{oi}_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb{oi}_u0 :=
  kill_orbit_of_check orb{oi}_u0 {b0} {b1} {b2} {b3} {b4} killed{oi} orb{oi}_aliveW ok2DList okK3Chunks orb{oi}_nr orb{oi}_rowChunks orb{oi}_tree
    ok2D_holds okK3_holds killed{oi}_holds orb{oi}_check

def killed{oi+1} (x : Nat) : Bool :=
  killed{oi} x || (List.range 6).any (fun g => s3U g x == orb{oi}_u0)

theorem killed{oi+1}_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed{oi+1} (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed{oi+1}
  rw [killed{oi}_holds u v w hs t, kill_s3_orbit orb{oi}_u0 (fun u' v' w' hs' t' => (orb{oi}_elim u' v' w' hs' t').2) u v w hs t]
  rfl
""")
        f.write("""
theorem killed15_all_nz : (List.range 63).all (fun i => killed15 (i + 1)) = true := by
  decide

/-- MAIN THEOREM: `P 6` admits NO bilinear scheme of rank 16 over F2 (`rk(P_6) >= 17`). -/
theorem P6_no_scheme_16 (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool)
    (h : IsScheme3 (P 6) 16 u v w) : False := by
  let t0 : Fin 16 := ⟨0, by decide⟩
  have hnz : mask6 (u t0) ≠ 0 := (orb0_elim u v w h t0).1
  have hlt : mask6 (u t0) < 64 := mask6_lt (u t0)
  have hpos : 0 < mask6 (u t0) := by omega
  have htrue : killed15 (mask6 (u t0)) = true := by
    have h1 := List.all_eq_true.mp killed15_all_nz (mask6 (u t0) - 1) (List.mem_range.mpr (by omega))
    have heq : mask6 (u t0) - 1 + 1 = mask6 (u t0) := by omega
    rwa [heq] at h1
  have hfalse : killed15 (mask6 (u t0)) = false := killed15_holds u v w h t0
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

theorem P6_no_scheme_16_fixed (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool)
    (h : IsScheme (P 6) 16 u v w) : False :=
  P6_no_scheme_16 u v w ((isScheme_iff _ _ _ _ _).mp h)

theorem P6_no_scheme_le16 {r : Nat} (hr : r ≤ 16)
    (u v : Fin r → Fin 6 → Bool) (w : Fin r → Fin 11 → Bool)
    (h : IsScheme3 (P 6) r u v w) : False := by
  obtain ⟨u', v', w', h16⟩ := IsScheme3_pad h hr
  exact P6_no_scheme_16 u' v' w' h16

theorem P6_no_scheme_15 (u v : Fin 15 → Fin 6 → Bool) (w : Fin 15 → Fin 11 → Bool)
    (h : IsScheme3 (P 6) 15 u v w) : False :=
  P6_no_scheme_le16 (by decide) u v w h

theorem P6_no_scheme_15_fixed (u v : Fin 15 → Fin 6 → Bool) (w : Fin 15 → Fin 11 → Bool)
    (h : IsScheme (P 6) 15 u v w) : False :=
  P6_no_scheme_15 u v w ((isScheme_iff _ _ _ _ _).mp h)

end P6Kernel

#print axioms P6Kernel.P6_no_scheme_16
#print axioms P6Kernel.P6_no_scheme_16_fixed
#print axioms P6Kernel.P6_no_scheme_le16
#print axioms P6Kernel.P6_no_scheme_15
""")

    # 6. Generate P6Controls.lean (positive control P6_r17 + negative controls / bug injection)!
    u17 = [sum(bit << i for i, bit in enumerate(row)) for row in p6r17["u"]]
    v17 = [sum(bit << i for i, bit in enumerate(row)) for row in p6r17["v"]]
    w17 = [sum(bit << k for k, bit in enumerate(row)) for row in p6r17["w"]]
    with open(f"{LEAN_DIR}/P6Controls.lean", "w") as f:
        f.write(f"""import Meaning
import P4Kernel
import P6Core
import P6CertData
import P6Kernel

/-!
# Positive and Negative Controls for `P6Kernel` (Pure Lean-4 Kernel)

1. Positive control (`P6_r17_valid`): real verified rank-17 scheme `P6_r17.json` satisfies
   `IsScheme (P 6) 17 u17 v17 w17` (proving `rk(P_6) = 17` is SHARP!).
2. Bug injection 1 (`P6_r17_corrupted_fails`): flipping 1 bit of `w17[0]` makes `IsScheme (P 6) 17` false.
3. Bug injection 2 (`neg_ctrl_k3_corrupted`): flipping 1 bit of a `k=3` inverse witness makes `checkK3 = false`.
4. Bug injection 3 (`neg_ctrl_farkas_corrupted`): dropping the Farkas weights in orbit 0 makes `checkOrbitStep = false`.
-/

open Meaning P4Kernel P6Kernel

namespace P6Controls

def u17Mask : List Nat := [{','.join(str(x) for x in u17)}]
def v17Mask : List Nat := [{','.join(str(x) for x in v17)}]
def w17Mask : List Nat := [{','.join(str(x) for x in w17)}]

def u17 (t : Fin 17) (i : Fin 6) : Bool := (u17Mask.getD t.val 0).testBit i.val
def v17 (t : Fin 17) (j : Fin 6) : Bool := (v17Mask.getD t.val 0).testBit j.val
def w17 (t : Fin 17) (k : Fin 11) : Bool := (w17Mask.getD t.val 0).testBit k.val

/-- Positive control: `P 6` DOES admit a rank-17 scheme (hence `rk(P_6) = 17` exactly!). -/
theorem P6_r17_valid : IsScheme (P 6) 17 u17 v17 w17 := by
  unfold IsScheme P u17 v17 w17
  decide

/-- Bug injection 1: corrupting 1 bit of `w17` destroys `IsScheme (P 6) 17`. -/
def w17Bad (t : Fin 17) (k : Fin 11) : Bool :=
  if t.val == 0 && k.val == 0 then !w17 t k else w17 t k

theorem P6_r17_corrupted_fails : ¬ IsScheme (P 6) 17 u17 v17 w17Bad := by
  intro h
  have hbad := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  have hdec : (List.finRange 17).foldl (fun acc t => acc ^^ (u17 t ⟨1, by decide⟩ && v17 t ⟨0, by decide⟩ && w17Bad t ⟨0, by decide⟩)) false ≠
      P 6 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ := by decide
  exact hdec hbad

/-- Bug injection 2: corrupting 1 bit of a k=3 witness inverse makes `checkK3` return `false`. -/
theorem neg_ctrl_k3_corrupted :
    match witK3Chunk0 with
    | (a1, a2, a3, sel, y0 :: ys) :: _ => checkK3 a1 a2 a3 sel ((y0 ^^^ 1) :: ys) = false
    | _ => False := by
  dsimp only [witK3Chunk0]
  decide

/-- Bug injection 3: corrupting orbit 0's Farkas certificate makes `checkOrbitStep` return `false`. -/
theorem neg_ctrl_farkas_corrupted :
    checkOrbitStep orb0_u0 {orbits[0]['B5'][0]} {orbits[0]['B5'][1]} {orbits[0]['B5'][2]} {orbits[0]['B5'][3]} {orbits[0]['B5'][4]}
      killed0 orb0_aliveW ok2DList okK3Chunks orb0_nr orb0_rowChunks (FTree.leaf 1 []) = false := by
  decide

end P6Controls

#print axioms P6Controls.P6_r17_valid
#print axioms P6Controls.P6_r17_corrupted_fails
#print axioms P6Controls.neg_ctrl_k3_corrupted
#print axioms P6Controls.neg_ctrl_farkas_corrupted
""")
    print(f"Wrote P6CertData.lean, P6Kernel.lean, P6Controls.lean to {LEAN_DIR}/!")

if __name__ == "__main__":
    main()
