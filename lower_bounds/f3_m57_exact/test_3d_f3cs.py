#!/usr/bin/env python3
"""
Solve ALL 40 3D slices T_0|_{u^perp} (3x5x7 over F_3) of Orbit 0 at R=8 (and R=9!) using our C solver f3_cs!
If a 3x5x7 slice is UNSAT at R=8 across ALL valid PG(2,3) u-multisets, then rk_{F_3}(T_0|_{u^perp}) >= 9,
which PROVES mult[u] <= 10 - 9 = 1 (no duplicate u_t allowed!) for Orbit 0 at R=10!
If UNSAT at R=9, then mult[u] == 0 (u is completely forbidden!).
"""
import json
import os
import subprocess
import time
from collections import Counter
from analyze_m57 import build_m57, restrict_tensor, pg_vectors, canon_pg, dot_f3, rank_f3, slice_A
from check_structure_extra import exact_pencil_rank_f3, write_tensor_file

OUT_DIR = str(__import__("pathlib").Path(__file__).resolve().parent)

def kernel_basis_3_of_4(u):
    p = next(i for i in range(4) if u[i] % 3 != 0)
    inv = 1 if u[p] % 3 == 1 else 2
    un = [(c * inv) % 3 for c in u]
    basis = []
    for i in range(4):
        if i == p:
            continue
        v = [0, 0, 0, 0]
        v[i] = 1
        v[p] = (-un[i]) % 3
        basis.append(v)
    return basis

def restrict_3d(T4, u):
    basis = kernel_basis_3_of_4(u)
    nb, nc = len(T4[0]), len(T4[0][0])
    return [
        [[sum(b[i] * T4[i][j][k] for i in range(4)) % 3 for k in range(nc)] for j in range(nb)]
        for b in basis
    ]

P2 = pg_vectors(3)
P2_idx = {v: i for i, v in enumerate(P2)}
assert len(P2) == 13
M1_2 = [[1 if dot_f3(P2[a], P2[u]) != 0 else 0 for u in range(13)] for a in range(13)]

# 13 lines (2D planes) in PG(2,3): each is u^perp for one u in PG(2,3)!
LINES_2 = []
for u in range(13):
    pts = [a for a in range(13) if M1_2[a][u] == 0]
    assert len(pts) == 4
    LINES_2.append((u, pts))

def enum_3d_codes(T3, R):
    """Exact enumeration of all PG(2,3) u-multisets of size R passing 1D + 2D_kron bounds for 3x5x7 tensor T3."""
    rk1 = [rank_f3(slice_A(T3, P2[a])) for a in range(13)]
    # Exact 2D plane bounds (each plane is u^perp, so |S_E| = R - mult[u] >= lb2[u] => mult[u] <= R - lb2[u]!)
    capu = [R] * 13
    lb2_list = []
    for u, pts in LINES_2:
        r_alg = (sum(rk1[p] for p in pts) + 2) // 3
        S1 = slice_A(T3, P2[pts[0]])
        S2 = slice_A(T3, P2[pts[1]])
        r_kron, _, _ = exact_pencil_rank_f3(S1, S2)
        lb2 = max(r_alg, r_kron)
        lb2_list.append(lb2)
        capu[u] = max(0, R - lb2)
    # 1D caps: sum_{u perp a} mult[u] <= R - rk1[a]
    cap1 = [R - rk1[a] for a in range(13)]
    orth1 = [[u for u in range(13) if M1_2[a][u] == 0] for a in range(13)]

    if any(c < 0 for c in cap1) or sum(capu) < R:
        return [], rk1, lb2_list, capu

    res = []
    mult = [0] * 13
    rem1 = cap1[:]
    inc = [[a for a in range(13) if M1_2[a][u] == 0] for u in range(13)]
    suf = [0] * 14
    for i in range(12, -1, -1):
        suf[i] = suf[i + 1] + capu[i]

    def dfs(pos, tot):
        if tot == R:
            code = []
            for u in range(13):
                code.extend([u] * mult[u])
            res.append(code)
            return
        if pos == 13 or tot + suf[pos] < R:
            return
        top = min(capu[pos], R - tot)
        for a in inc[pos]:
            if rem1[a] < top:
                top = rem1[a]
        for c in range(top, -1, -1):
            mult[pos] = c
            if c:
                for a in inc[pos]: rem1[a] -= c
            dfs(pos + 1, tot + c)
            if c:
                for a in inc[pos]: rem1[a] += c
        mult[pos] = 0

    dfs(0, 0)
    return res, rk1, lb2_list, capu

def solve_3d_rank(T3, R, tag, timeout_per_code=2.0):
    codes, rk1, lb2, capu = enum_3d_codes(T3, R)
    if not codes:
        return "UNSAT_U", 0, 0, 0.0, None
    tpath = f"{OUT_DIR}/tmp_3d_{tag}.tens"
    cpath = f"{OUT_DIR}/tmp_3d_{tag}_r{R}.codes"
    write_tensor_file(tpath, T3)
    with open(cpath, "w") as f:
        for c in codes:
            f.write(" ".join(map(str, c)) + "\n")
    t0 = time.time()
    p = subprocess.run(
        [f"{OUT_DIR}/f3_cs", tpath, cpath, str(R), str(timeout_per_code), "0", "1", "--dims", "1 2 3"],
        capture_output=True, text=True, check=True
    )
    dt = time.time() - t0
    os.remove(tpath)
    os.remove(cpath)
    rows = [json.loads(l) for l in p.stdout.splitlines() if l.strip().startswith("{")]
    verdicts = Counter(r["a"] for r in rows)
    tot_nodes = sum(r["n"] for r in rows)
    if verdicts.get("SAT", 0) > 0:
        return "SAT", len(codes), tot_nodes, dt, verdicts
    if verdicts.get("UNKNOWN", 0) > 0:
        return "UNKNOWN", len(codes), tot_nodes, dt, verdicts
    return "UNSAT", len(codes), tot_nodes, dt, verdicts

def main():
    t0 = time.time()
    M57 = build_m57()
    T0 = restrict_tensor(M57, [0, 0, 0, 0, 1])
    P3 = pg_vectors(4)
    print("=== Solving ALL 40 3D slices T_0|_{u^perp} (3x5x7) at R=8 using f3_cs ===")
    r8_results = []
    capu_exact = []
    for u_idx, u in enumerate(P3):
        T3 = restrict_3d(T0, u)
        st, nc, nn, dt, vd = solve_3d_rank(T3, 8, f"u{u_idx:02d}")
        r8_results.append((u_idx, u, st, nc, nn, dt))
        cap = 1 if st in ("UNSAT", "UNSAT_U") else 2
        capu_exact.append(cap)
        print(f"  u={u_idx:2d} {u}: R=8 -> {st:7s} (codes={nc:3d}, nodes={nn:6d}, {dt:.4f}s) => capu={cap}")

    print(f"\nSummary at R=8 across all 40 3D slices: {Counter(x[2] for x in r8_results)}")
    print(f"Exact capu histogram (from R=8): {Counter(capu_exact)} (elapsed {time.time()-t0:.2f}s)")

    # Save exact capu file for Orbit 0!
    cap_path = f"{OUT_DIR}/tensors/m57_orb00_capu3d.txt"
    with open(cap_path, "w") as f:
        f.write(" ".join(map(str, capu_exact)) + "\n")

    # Also test R=9 on the first 3 slices that were UNSAT at R=8 (just to confirm R=9 is SAT or check if any are UNSAT at R=9!)
    print("\n=== Probing R=9 on sample UNSAT@8 3D slices (positive control & rank=10 check) ===")
    for u_idx in [0, 1, 4, 13, 39]:
        u = P3[u_idx]
        T3 = restrict_3d(T0, u)
        # Note: at R=9 there may be more codes; stop at first SAT! Let's check code count first.
        codes9, _, lb2, capu9 = enum_3d_codes(T3, 9)
        print(f"  u={u_idx:2d} {u}: R=9 has {len(codes9)} codes (max lb2={max(lb2)}, capu9={capu9})")
        if codes9:
            # Test first 30 codes for quick SAT check
            tpath = f"{OUT_DIR}/tmp_3d_r9_u{u_idx}.tens"
            cpath = f"{OUT_DIR}/tmp_3d_r9_u{u_idx}.codes"
            write_tensor_file(tpath, T3)
            with open(cpath, "w") as f:
                for c in codes9[:50]: f.write(" ".join(map(str, c)) + "\n")
            p = subprocess.run([f"{OUT_DIR}/f3_cs", tpath, cpath, "9", "0.5", "0", "1", "--dims", "1 2 3"],
                               capture_output=True, text=True, check=True)
            os.remove(tpath); os.remove(cpath)
            rows = [json.loads(l) for l in p.stdout.splitlines() if l.strip().startswith("{")]
            print(f"    first 50 codes at R=9: {Counter(r['a'] for r in rows)}")

if __name__ == "__main__":
    main()
