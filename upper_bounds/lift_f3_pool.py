#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT
Copyright (c) 2026 Scientist42

lift_f3_pool.py — Multi-Objective F_3 Sparsity-Flip + Aut(MatMul) Sandwich +
Support-Preserving Hensel Lifting (Z / Z[1/2] / Q) + CSE Add-Count Optimizer.

Orchestrates flip_sparse_f3.c across F_3 polynomial and MatMul schemes, tests every
diverse sparse representative in the pool for exact lifting over Z, dyadic Z[1/2],
and Q (via support-preserving / gauge-fixed Hensel lifting up to mod 3^16 + exact
Fraction verification), and saves verified lifted schemes with exact CSE add counts.
"""
import argparse
import json
import math
import os
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent


def to_bal(x: int) -> int:
    r = x % 3
    return -1 if r == 2 else r


def eval_scheme_Z(U, V, W):
    r = len(U)
    na, nb, nc = len(U[0]), len(V[0]), len(W[0])
    T = [[[0] * nc for _ in range(nb)] for _ in range(na)]
    for t in range(r):
        ut, vt, wt = U[t], V[t], W[t]
        for i in range(na):
            ui = ut[i]
            if ui == 0:
                continue
            for j in range(nb):
                uij = ui * vt[j]
                if uij == 0:
                    continue
                row = T[i][j]
                for k in range(nc):
                    wk = wt[k]
                    if wk != 0:
                        row[k] += uij * wk
    return T


def build_target_tensor_Z(d: dict, U, V, W):
    na, nb, nc = len(U[0]), len(V[0]), len(W[0])
    T = [[[0] * nc for _ in range(nb)] for _ in range(na)]
    tmeta = d.get("tensor")
    if isinstance(tmeta, dict) and tmeta.get("kind") == "matmul":
        m, n, p = tmeta["m"], tmeta["n"], tmeta["p"]
        for i in range(m):
            for j in range(n):
                for k in range(p):
                    T[i * n + j][j * p + k][i * p + k] = 1
        return T
    fam = d.get("family")
    n = d.get("n")
    if fam == "P":
        for i in range(n):
            for j in range(n):
                T[i][j][i + j] = 1
        return T
    if fam == "T":
        for i in range(n):
            for j in range(n):
                if i + j < n:
                    T[i][j][i + j] = 1
        return T
    if fam == "C":
        for i in range(n):
            for j in range(n):
                T[i][j][(i + j) % n] += 1
        return T
    if fam == "Cneg":
        for i in range(n):
            for j in range(n):
                if i + j < n:
                    T[i][j][i + j] += 1
                else:
                    T[i][j][i + j - n] -= 1
        return T
    if fam == "M":
        S0 = eval_scheme_Z(U, V, W)
        for off in range(na + nb):
            ok = True
            for i in range(na):
                for j in range(nb):
                    for k in range(nc):
                        val = 1 if (i + j == k + off) else 0
                        if (S0[i][j][k] - val) % 3 != 0:
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    break
            if ok:
                for i in range(na):
                    for j in range(nb):
                        k = i + j - off
                        if 0 <= k < nc:
                            T[i][j][k] = 1
                return T
    raise ValueError(f"Unsupported scheme target: {d.get('problem')}")


def build_jacobian_restricted(U0, V0, W0, active_vars):
    r = len(U0)
    na, nb, nc = len(U0[0]), len(V0[0]), len(W0[0])
    off_v = r * na
    off_w = r * (na + nb)
    vmap = {v: idx for idx, v in enumerate(active_vars)}
    nvars = len(active_vars)
    nrows = na * nb * nc
    rows = [[0] * nvars for _ in range(nrows)]
    for t in range(r):
        ut = [x % 3 for x in U0[t]]
        vt = [x % 3 for x in V0[t]]
        wt = [x % 3 for x in W0[t]]
        for i in range(na):
            ui = ut[i]
            vi_id = vmap.get(t * na + i)
            for j in range(nb):
                vj = vt[j]
                uij = (ui * vj) % 3
                vj_id = vmap.get(off_v + t * nb + j)
                for k in range(nc):
                    wk = wt[k]
                    row = rows[(i * nb + j) * nc + k]
                    if vi_id is not None:
                        vw = (vj * wk) % 3
                        if vw:
                            row[vi_id] = (row[vi_id] + vw) % 3
                    if vj_id is not None:
                        uw = (ui * wk) % 3
                        if uw:
                            row[vj_id] = (row[vj_id] + uw) % 3
                    if uij:
                        vk_id = vmap.get(off_w + t * nc + k)
                        if vk_id is not None:
                            row[vk_id] = (row[vk_id] + uij) % 3
    return rows


def rref_f3_ops(rows, nvars):
    m = len(rows)
    M = [r[:] for r in rows]
    ops = []
    pivots = []
    r_idx = 0
    for c in range(nvars):
        piv = -1
        for i in range(r_idx, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r_idx:
            M[r_idx], M[piv] = M[piv], M[r_idx]
            ops.append((0, r_idx, piv, 0))
        if M[r_idx][c] == 2:
            row = M[r_idx]
            for j in range(c, nvars):
                row[j] = (row[j] * 2) % 3
            ops.append((1, r_idx, 2, 0))
        prow = M[r_idx]
        for i in range(m):
            if i != r_idx and M[i][c] != 0:
                f = M[i][c]
                mrow = M[i]
                if f == 1:
                    for j in range(c, nvars):
                        mrow[j] = (mrow[j] - prow[j]) % 3
                    ops.append((2, i, r_idx, 2))
                else:
                    for j in range(c, nvars):
                        mrow[j] = (mrow[j] + prow[j]) % 3
                    ops.append((2, i, r_idx, 1))
        pivots.append((r_idx, c))
        r_idx += 1
    return ops, pivots, r_idx


def apply_solve(ops, pivots, rank, nvars, rhs):
    b = [x % 3 for x in rhs]
    for kind, a, c, f in ops:
        if kind == 0:
            b[a], b[c] = b[c], b[a]
        elif kind == 1:
            b[a] = (b[a] * c) % 3
        else:
            b[a] = (b[a] + f * b[c]) % 3
    for i in range(rank, len(b)):
        if b[i] != 0:
            return None
    x = [0] * nvars
    for ri, ci in pivots:
        x[ci] = b[ri]
    return x


def rational_reconstruct(a: int, m: int):
    a %= m
    if a == 0:
        return Fraction(0, 1)
    r0, r1 = m, a
    t0, t1 = 0, 1
    bound = math.isqrt(m // 2)
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    if abs(r1) <= bound and 0 < t1 <= bound and math.gcd(abs(r1), t1) == 1:
        return Fraction(r1, t1)
    return None


def verify_scheme_Q(U, V, W, T_Z):
    r = len(U)
    na, nb, nc = len(U[0]), len(V[0]), len(W[0])
    for i in range(na):
        for j in range(nb):
            for k in range(nc):
                s = Fraction(0)
                for t in range(r):
                    u = U[t][i]
                    if u:
                        v = V[t][j]
                        if v:
                            w = W[t][k]
                            if w:
                                s += u * v * w
                if s != T_Z[i][j][k]:
                    return False
    return True


def normalize_Q_terms(Uq, Vq, Wq):
    r = len(Uq)
    Un, Vn, Wn = [], [], []
    for t in range(r):
        def int_prim(vec):
            ld = 1
            for f in vec:
                ld = math.lcm(ld, f.denominator)
            ints = [int(f * ld) for f in vec]
            g = 0
            for x in ints:
                g = math.gcd(g, abs(x))
            if g == 0:
                g = 1
            # Make first nonzero positive
            for x in ints:
                if x != 0:
                    if x < 0:
                        ints = [-y for y in ints]
                        g = -g
                    break
            return [Fraction(x // abs(g), 1) for x in ints], Fraction(g, ld)
        ui, su = int_prim(Uq[t])
        vi, sv = int_prim(Vq[t])
        scale = su * sv
        Un.append(ui)
        Vn.append(vi)
        Wn.append([f * scale for f in Wq[t]])
    return Un, Vn, Wn


def is_pow2(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def cse_add_count(mat, is_w=False):
    """Exact greedy 2-term CSE add count on arbitrary Fraction/int matrix (counts adds/subs; shifts free)."""
    if is_w:
        rows = [[mat[t][k] for t in range(len(mat))] for k in range(len(mat[0]))]
    else:
        rows = [row[:] for row in mat]
    # For CSE on general signed integers/fractions: group identical coefficient ratios!
    # First normalize each row's nonzero entries by abs coeff (for unit pairs +/-1, full greedy CSE)
    exprs = []
    for row in rows:
        d = {}
        for idx, v in enumerate(row):
            if v != 0:
                d[idx] = v
        exprs.append(d)
    naive = sum(max(0, len(d) - 1) for d in exprs)
    adds = 0
    next_var = len(rows[0])
    while True:
        counts = {}
        for d in exprs:
            keys = sorted(d.keys())
            L = len(keys)
            for a_i in range(L):
                ka = keys[a_i]
                va = d[ka]
                for b_i in range(a_i + 1, L):
                    kb = keys[b_i]
                    vb = d[kb]
                    if va == vb:
                        pair = (ka, kb, 1)
                    elif va == -vb:
                        pair = (ka, kb, -1)
                    else:
                        continue
                    counts[pair] = counts.get(pair, 0) + 1
        if not counts:
            break
        best_pair, best_cnt = max(counts.items(), key=lambda kv: kv[1])
        if best_cnt < 2:
            break
        ka, kb, rel = best_pair
        adds += 1
        for d in exprs:
            if ka in d and kb in d:
                va, vb = d[ka], d[kb]
                if (rel == 1 and va == vb) or (rel == -1 and va == -vb):
                    del d[ka]
                    del d[kb]
                    d[next_var] = va
        next_var += 1
    adds += sum(max(0, len(d) - 1) for d in exprs)
    return naive, adds


def try_lift_candidate(U0, V0, W0, T_Z, max_k=16):
    # 1. Direct exact Z ternary?
    if eval_scheme_Z(U0, V0, W0) == T_Z:
        Uq = [[Fraction(x) for x in row] for row in U0]
        Vq = [[Fraction(x) for x in row] for row in V0]
        Wq = [[Fraction(x) for x in row] for row in W0]
        Un, Vn, Wn = normalize_Q_terms(Uq, Vq, Wq)
        return {"ring": "Z", "lcm_denom": 1, "max_abs_coeff": 1, "mode": "direct_ternary", "k": 0, "U": Un, "V": Vn, "W": Wn}

    r = len(U0)
    na, nb, nc = len(U0[0]), len(V0[0]), len(W0[0])
    off_v = r * na
    off_w = r * (na + nb)
    all_vars = list(range(r * (na + nb + nc)))

    for mode in ("support_and_gauge", "support_only", "gauge_only"):
        if mode == "support_and_gauge":
            active = []
            for t in range(r):
                lu = False
                for i in range(na):
                    if U0[t][i] != 0:
                        if not lu:
                            lu = True
                        else:
                            active.append(t * na + i)
                lv = False
                for j in range(nb):
                    if V0[t][j] != 0:
                        if not lv:
                            lv = True
                        else:
                            active.append(off_v + t * nb + j)
                for k in range(nc):
                    if W0[t][k] != 0:
                        active.append(off_w + t * nc + k)
        elif mode == "support_only":
            active = []
            for t in range(r):
                for i in range(na):
                    if U0[t][i] != 0:
                        active.append(t * na + i)
                for j in range(nb):
                    if V0[t][j] != 0:
                        active.append(off_v + t * nb + j)
                for k in range(nc):
                    if W0[t][k] != 0:
                        active.append(off_w + t * nc + k)
        else:
            locked = set()
            for t in range(r):
                for i in range(na):
                    if U0[t][i] != 0:
                        locked.add(t * na + i)
                        break
                for j in range(nb):
                    if V0[t][j] != 0:
                        locked.add(off_v + t * nb + j)
                        break
            active = [v for v in all_vars if v not in locked]

        rows = build_jacobian_restricted(U0, V0, W0, active)
        ops, pivots, jac_rank = rref_f3_ops(rows, len(active))
        U = [row[:] for row in U0]
        V = [row[:] for row in V0]
        W = [row[:] for row in W0]
        ok_chain = True
        for k in range(1, max_k):
            mod_cur = 3 ** k
            S = eval_scheme_Z(U, V, W)
            rhs = []
            all_zero = True
            for i in range(na):
                for j in range(nb):
                    for m_idx in range(nc):
                        d = T_Z[i][j][m_idx] - S[i][j][m_idx]
                        if d != 0:
                            all_zero = False
                        rhs.append((d // mod_cur) % 3)
            if all_zero:
                Uq = [[Fraction(x) for x in row] for row in U]
                Vq = [[Fraction(x) for x in row] for row in V]
                Wq = [[Fraction(x) for x in row] for row in W]
                Un, Vn, Wn = normalize_Q_terms(Uq, Vq, Wq)
                assert verify_scheme_Q(Un, Vn, Wn, T_Z)
                mc = max(max(abs(f.numerator) for row in M for f in row) for M in (Un, Vn, Wn))
                return {"ring": "Z", "lcm_denom": 1, "max_abs_coeff": mc, "mode": mode, "k": k, "U": Un, "V": Vn, "W": Wn}
            sol = apply_solve(ops, pivots, jac_rank, len(active), rhs)
            if sol is None:
                ok_chain = False
                break
            for idx, val in enumerate(sol):
                if val == 0:
                    continue
                step = to_bal(val) * mod_cur
                gv = active[idx]
                if gv < off_v:
                    U[gv // na][gv % na] += step
                elif gv < off_w:
                    gv2 = gv - off_v
                    V[gv2 // nb][gv2 % nb] += step
                else:
                    gv3 = gv - off_w
                    W[gv3 // nc][gv3 % nc] += step
            if k + 1 in (6, 10, 14, 16):
                mod_next = 3 ** (k + 1)
                ok_rec = True
                Uq, Vq, Wq = [], [], []
                for mat, dst in ((U, Uq), (V, Vq), (W, Wq)):
                    for row in mat:
                        qr = []
                        for x in row:
                            fr = rational_reconstruct(x, mod_next)
                            if fr is None:
                                ok_rec = False
                                break
                            qr.append(fr)
                        if not ok_rec:
                            break
                        dst.append(qr)
                    if not ok_rec:
                        break
                if ok_rec and verify_scheme_Q(Uq, Vq, Wq, T_Z):
                    Un, Vn, Wn = normalize_Q_terms(Uq, Vq, Wq)
                    assert verify_scheme_Q(Un, Vn, Wn, T_Z)
                    ld = 1
                    mc = 0
                    for M in (Un, Vn, Wn):
                        for row in M:
                            for fr in row:
                                ld = math.lcm(ld, fr.denominator)
                                mc = max(mc, abs(fr.numerator))
                    ring = "Z" if ld == 1 else ("Z[1/2]" if is_pow2(ld) else f"Z[1/{ld}]")
                    return {"ring": ring, "lcm_denom": ld, "max_abs_coeff": mc, "mode": mode, "k": k + 1, "U": Un, "V": Vn, "W": Wn}
        if not ok_chain:
            continue
    return None


def score_lift(res, cse_adds):
    # Prioritize: 1) Z (ring_pri=0) > Z[1/2] (1) > other Q (2), 2) lcm_denom, 3) cse_adds, 4) max_abs_coeff
    rpri = 0 if res["ring"] == "Z" else (1 if res["ring"] == "Z[1/2]" else 2)
    return (rpri, res["lcm_denom"], cse_adds, res["max_abs_coeff"])


def compile_binary(bin_path: Path):
    src = HERE / "flip_sparse_f3.c"
    cmd = ["gcc", "-O3", "-march=native", "-pthread", str(src), "-o", str(bin_path)]
    subprocess.run(cmd, check=True)


def run_target(bin_path: Path, scheme_path: Path, sec: float, threads: int, out_dir: Path):
    d = json.loads(scheme_path.read_text())
    U_orig = [[to_bal(x) for x in row] for row in d["u"]]
    V_orig = [[to_bal(x) for x in row] for row in d["v"]]
    W_orig = [[to_bal(x) for x in row] for row in d["w"]]
    T_Z = build_target_tensor_Z(d, U_orig, V_orig, W_orig)
    orig_nnz = sum(x != 0 for M in (U_orig, V_orig, W_orig) for row in M for x in row)
    orig_naive = sum(cse_add_count(M, is_w=(i == 2))[0] for i, M in enumerate((U_orig, V_orig, W_orig)))
    orig_cse = sum(cse_add_count(M, is_w=(i == 2))[1] for i, M in enumerate((U_orig, V_orig, W_orig)))

    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as tf:
        pool_path = Path(tf.name)
    try:
        subprocess.run(
            [str(bin_path), "--in", str(scheme_path), "--out", str(pool_path),
             "--sec", str(sec), "--threads", str(threads)],
            check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True
        )
        pool_data = json.loads(pool_path.read_text())
    finally:
        if pool_path.exists():
            pool_path.unlink()

    pool = pool_data["pool"]
    best_lift = None
    best_key = None
    best_sparse_nnz = pool[0]["nnz"]
    best_sparse_rank = pool[0]["rank"]

    # Test original scheme PLUS up to top 24 sparsest distinct pool entries for Hensel lifting!
    candidates = [{"rank": d["rank"], "nnz": orig_nnz, "u": U_orig, "v": V_orig, "w": W_orig}] + pool[:24]
    for entry in candidates:
        Uc, Vc, Wc = entry["u"], entry["v"], entry["w"]
        res = try_lift_candidate(Uc, Vc, Wc, T_Z, max_k=16)
        if res is None:
            continue
        na_u, cs_u = cse_add_count(res["U"], False)
        na_v, cs_v = cse_add_count(res["V"], False)
        na_w, cs_w = cse_add_count(res["W"], True)
        res["nnz"] = sum(x != 0 for M in (res["U"], res["V"], res["W"]) for row in M for x in row)
        res["naive_adds"] = na_u + na_v + na_w
        res["cse_adds"] = cs_u + cs_v + cs_w
        res["rank"] = entry["rank"]
        k = (entry["rank"],) + score_lift(res, res["cse_adds"])
        if best_key is None or k < best_key:
            best_key = k
            best_lift = res

    summary = {
        "source": str(scheme_path.relative_to(REPO)),
        "problem": d.get("problem", scheme_path.stem),
        "orig_rank": d["rank"],
        "orig_nnz": orig_nnz,
        "orig_naive_adds": orig_naive,
        "orig_cse_adds": orig_cse,
        "best_sparse_rank": best_sparse_rank,
        "best_sparse_nnz": best_sparse_nnz,
        "pool_size": len(pool),
        "lifted": best_lift is not None,
    }
    if best_lift is not None:
        summary.update({
            "lifted_rank": best_lift["rank"],
            "ring": best_lift["ring"],
            "lcm_denom": best_lift["lcm_denom"],
            "max_abs_coeff": best_lift["max_abs_coeff"],
            "lift_mode": best_lift["mode"],
            "hensel_k": best_lift["k"],
            "lifted_nnz": best_lift["nnz"],
            "lifted_naive_adds": best_lift["naive_adds"],
            "lifted_cse_adds": best_lift["cse_adds"],
        })
        if out_dir is not None:
            out_dir.mkdir(parents=True, exist_ok=True)
            tag = "Z" if best_lift["ring"] == "Z" else ("Z_dyadic" if best_lift["ring"] == "Z[1/2]" else f"Q_d{best_lift['lcm_denom']}")
            out_file = out_dir / f"{d.get('problem', scheme_path.stem)}_{tag}_r{best_lift['rank']}.json"
            payload = {
                "problem": d.get("problem", scheme_path.stem),
                "source_f3": str(scheme_path.relative_to(REPO)),
                "ring": best_lift["ring"],
                "lcm_denom": best_lift["lcm_denom"],
                "max_abs_coeff": best_lift["max_abs_coeff"],
                "rank": best_lift["rank"],
                "nnz": best_lift["nnz"],
                "naive_adds": best_lift["naive_adds"],
                "cse_adds": best_lift["cse_adds"],
                "lift_mode": best_lift["mode"],
                "u": [[str(x) for x in row] for row in best_lift["U"]],
                "v": [[str(x) for x in row] for row in best_lift["V"]],
                "w": [[str(x) for x in row] for row in best_lift["W"]],
            }
            out_file.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
            summary["saved_file"] = str(out_file)
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sec", type=float, default=3.0)
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--out-dir", type=str, default="/tmp/lifted_schemes")
    ap.add_argument("--report", type=str, default="/tmp/lift_f3_report.json")
    args = ap.parse_args()

    bin_path = Path(tempfile.gettempdir()) / "flip_sparse_f3"
    compile_binary(bin_path)

    targets = [
        # MatMul schemes (SL_m x SL_n x SL_p sandwich + 2->3 plus + Hensel!)
        REPO / "schemes/tensors/MatMul_2x2x2_F3_r7.json",
        REPO / "schemes/tensors/MatMul_2x2x3_F3_r11.json",
        REPO / "schemes/tensors/MatMul_2x3x3_F3_r15.json",
        REPO / "schemes/tensors/MatMul_3x3x3_F3_r23.json",
        # Key polynomial & PQC/Winograd tiles (including previously unlifted ones!)
        REPO / "schemes/F3/Cneg3_r5.json",
        REPO / "schemes/F3/Cneg4_r6.json",   # Counterexample control!
        REPO / "schemes/F3/Cneg5_r10.json",
        REPO / "schemes/F3/Cneg6_r14.json",
        REPO / "schemes/F3/P3_r6.json",
        REPO / "schemes/F3/P4_r9.json",
        REPO / "schemes/F3/P5_r12.json",
        REPO / "schemes/F3/P6_r15.json",
        REPO / "schemes/F3/T4_r8.json",
        REPO / "schemes/F3/T5_r10.json",
        REPO / "schemes/F3/T6_r13.json",
        REPO / "schemes/F3/T7_r16.json",
        REPO / "schemes/F3/M4_5_r8.json",
        REPO / "schemes/F3/M4_6_r9.json",
        REPO / "schemes/F3/M5_6_r11.json",
        REPO / "schemes/F3/M5_7_r12.json",
        REPO / "schemes/F3/M6_7_r14.json",
        REPO / "schemes/F3/M6_10_r15.json",
    ]

    out_dir = Path(args.out_dir)
    results = []
    t0 = time.time()
    print(f"Running flip_sparse_f3 + Hensel pipeline on {len(targets)} targets ({args.sec}s x {args.threads}T each)...")
    for p in targets:
        res = run_target(bin_path, p, args.sec, args.threads, out_dir)
        results.append(res)
        if res["lifted"]:
            print(
                f"  [LIFTED] {res['problem']:14s} r={res['lifted_rank']:2d} | "
                f"nnz {res['orig_nnz']:3d}->{res['lifted_nnz']:3d} | "
                f"CSE adds {res['orig_cse_adds']:3d}->{res['lifted_cse_adds']:3d} | "
                f"ring={res['ring']:7s} (d={res['lcm_denom']}, max|c|={res['max_abs_coeff']}, {res['lift_mode']})"
            )
        else:
            print(
                f"  [UNLIFT] {res['problem']:14s} r={res['orig_rank']:2d} | "
                f"nnz {res['orig_nnz']:3d}->{res['best_sparse_nnz']:3d} (pool={res['pool_size']})"
            )

    Path(args.report).write_text(json.dumps({"elapsed_sec": round(time.time() - t0, 2), "results": results}, indent=2) + "\n")
    n_z = sum(1 for r in results if r.get("ring") == "Z")
    n_d = sum(1 for r in results if r.get("ring") == "Z[1/2]")
    n_q = sum(1 for r in results if r["lifted"] and r["ring"] not in ("Z", "Z[1/2]"))
    print(f"\nSUMMARY ({time.time()-t0:.1f}s): Z={n_z}, Z[1/2]={n_d}, other-Q={n_q}, total_lifted={n_z+n_d+n_q}/{len(results)}")


if __name__ == "__main__":
    main()
