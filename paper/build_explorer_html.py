#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT
Copyright (c) 2026 Scientist42

Deterministically generates the self-contained static GitHub Pages explorer
(docs/index.html) directly from repository JSON artifacts:
  - table.json (all 105 polynomial cells)
  - schemes/tensors/*.json (31 generalized tensor schemes)
  - schemes/lifted_Z/lift_f3_report.json (13 characteristic-0 lifted schemes)
  - benchmarks/scalar_int64_results.json (scalar int64_t C99 benchmarks and rho_min ratios)

Every linked repository path is verified to exist on disk at generation time.
"""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
GH_BLOB = "https://github.com/scientist42-lab/f2-short-product-schemes/blob/main/"
GH_REPO = "https://github.com/scientist42-lab/f2-short-product-schemes"


def verify_path(rel: str) -> str:
    p = REPO / rel
    if not p.exists():
        raise FileNotFoundError(f"Referenced repository path does not exist: {rel}")
    return rel


def classify_poly_tier(lb_kind: str) -> str:
    s = lb_kind.lower()
    if "pure lean-4 kernel proof" in s:
        return "T1"
    if "pure lean-4" in s and any(k in s for k in ("unsat", "refutation", "vs3", "dual-checked", "from field_f81", "from f2:m(6,7)", "from f3:m(6,7)", "from f3:cneg8", "from f3:t", "from f3:m(")):
        return "T1+T3"
    if "pure lean-4" in s:
        return "T1"
    if "lrat" in s or "rank-profile lp" in s:
        return "T2"
    if "substitution step" in s or "6d borel-orbit" in s:
        return "T3"
    if "published" in s or "code table" in s or "derived" in s:
        return "Lit"
    return "T3"


def load_polynomial_rows():
    data = json.loads((REPO / "table.json").read_text(encoding="utf-8"))
    out = []
    for row in data["rows"]:
        sf = verify_path(row["scheme_file"])
        ub_pub = row.get("upper_bound_published")
        rank = row["scheme_rank"]
        below_pub = (ub_pub is not None) and (rank < ub_pub)
        tier = classify_poly_tier(row["lower_bound_kind"])
        out.append({
            "cell": row["cell"],
            "field": row["field"],
            "family": row["family"],
            "n": row["n"],
            "l": row["l"],
            "lb": row["lower_bound"],
            "ub": rank,
            "gap": row["gap"],
            "status": row["status"],
            "ub_pub": ub_pub,
            "below_pub": below_pub,
            "lb_kind": row["lower_bound_kind"],
            "tier": tier,
            "scheme_file": sf,
        })
    assert len(out) == 105
    return out


def load_generalized_tensors():
    meta = [
        ("MatMul_2x2x2_F2_r7.json", "<2,2,2>_2", "Matrix", 7, "exact", "T1",
         "Pure Lean 4 kernel (MatMulKernel.lean, 27p <= 8r)",
         "lean/p4_p5_p6_kernel/MatMulKernel.lean"),
        ("MatMul_2x2x2_F3_r7.json", "<2,2,2>_3", "Matrix", 7, "exact", "T1",
         "Pure Lean 4 kernel (MatMulKernel.lean)",
         "lean/p4_p5_p6_kernel/MatMulKernel.lean"),
        ("MatMul_2x2x3_F2_r11.json", "<2,2,3>_2", "Matrix", 11, "exact", "T1",
         "Pure Lean 4 kernel (MatMulKernel.lean, 27p <= 8r)",
         "lean/p4_p5_p6_kernel/MatMulKernel.lean"),
        ("MatMul_2x2x3_F3_r11.json", "<2,2,3>_3", "Matrix", 11, "exact", "T2/T3",
         "Exact rational Fraction LP + 3D UNSAT cert (f3_cs)",
         "lower_bounds/general_lp/work/certs/MatMul_2x2x3_F3_cert.json"),
        ("MatMul_2x2x4_F2_r14.json", "<2,2,4>_2", "Matrix", 14, "exact", "T1",
         "Pure Lean 4 kernel (MatMulKernel.lean, 27p <= 8r)",
         "lean/p4_p5_p6_kernel/MatMulKernel.lean"),
        ("MatMul_2x3x3_F2_r15.json", "<2,3,3>_2", "Matrix", 15, "exact", "T3",
         "2 GL_2 x GL_3 orbits + vs3.cc UNSAT cert",
         "lower_bounds/general_lp/work/certs/MatMul_2x3x3_F2_cert.json"),
        ("Field_F16_F2_r9.json", "F_16 / F_2", "Field", 9, "exact", "T2/T3",
         "Exact 3D-slice UNSAT (vs3) + Fraction LP cert",
         "lower_bounds/general_lp/work/certs/Field_F16_F2_cert.json"),
        ("Field_F27_F3_r6.json", "F_27 / F_3", "Field", 6, "exact", "T1",
         "Pure Lean 4 DivisionDirectSum.lean (F3_F27_exact_6: [5,3,3]_3 + witness)",
         "lean/core/DivisionDirectSum.lean"),
        ("Field_F81_F3_r9.json", "F_81 / F_3", "Field", 9, "exact", "T3",
         "Order-320 isotopy group F_81^* rtimes Gal(F_81/F_3), 189,540 orbit u-codes UNSAT@8 (Lean >= 8)",
         "lower_bounds/f3_f81_exact/cert_f81_exact9.json"),
        ("Field_F32_F2_r13.json", "F_32 / F_2", "Field", 13, "exact", "T2/T3",
         "Exact 3D-slice UNSAT (vs3) + Fraction LP cert",
         "lower_bounds/general_lp/work/certs/Field_F32_F2_cert.json"),
        ("Group_V4_F3_r4.json", "F_3[V_4]", "Group", 4, "exact", "T1",
         "Pure Lean 4 DivisionDirectSum.lean (F3_Group_V4_exact_4, ~= F_3^4)",
         "lean/core/DivisionDirectSum.lean"),
        ("Group_V4_F2_r8.json", "F_2[V_4]", "Group", 8, "exact", "T1",
         "Pure Lean 4 DivisionDirectSum.lean (F2_Group_V4_exact_8, zero-search I^2 peel + 6 Jordan conjugations, 12(r-1)>=78)",
         "lean/core/DivisionDirectSum.lean"),
        ("Group_S3_F2_r10.json", "F_2[S_3]", "Group", 10, "exact", "T1",
         "Pure Lean 4 DivisionDirectSum.lean (F2_Group_S3_exact_10, ~= T_2 (+) M_2(F_2))",
         "lean/core/DivisionDirectSum.lean"),
        ("Group_S3_F3_r12.json", "F_3[S_3]", "Group", 12, "exact", "T3",
         "2-step J^2 Radical-Ideal Ladder: 5 isotopy orbits UNSAT@9 (4.14 s)",
         "lower_bounds/f3_s3_exact/cert_group_s3_f3_exact12.json"),
        ("Quot_F9y3_F3_r14.json", "F_9[y]/(y^3)", "Quotient", 14, "exact", "T1+T3",
         "Isomorphic to F3:Cneg6 = 14; Lean F3Cneg6Symmetry + 4D/5D refutation",
         "lower_bounds/f3_cneg6_exact/cert_f3_cneg6_complete.json"),
        ("Group_C2xC2xC2_F3_r8.json", "F_3[C_2^3]", "Group", 8, "exact", "T1",
         "Pure Lean 4 DivisionDirectSum.lean (F3_Group_C2_3_exact_8, ~= F_3^8)",
         "lean/core/DivisionDirectSum.lean"),
        ("Group_C4xC2_F3_r10.json", "F_3[C_4 x C_2]", "Group", 10, "exact", "T1",
         "Pure Lean 4 DivisionDirectSum.lean (F3_Group_C4xC2_exact_10, ~= F_3^4 (+) F_9^2)",
         "lean/core/DivisionDirectSum.lean"),
        ("Group_D4_F3_r11.json", "F_3[D_4]", "Group", 11, "exact", "T1",
         "Pure Lean 4 DivisionDirectSum.lean (F3_Group_D4_exact_11, ~= F_3^4 (+) M_2(F_3))",
         "lean/core/DivisionDirectSum.lean"),
        ("Group_Q8_F3_r11.json", "F_3[Q_8]", "Group", 11, "exact", "T1",
         "Pure Lean 4 DivisionDirectSum.lean (F3_Group_Q8_exact_11, ~= F_3^4 (+) M_2(F_3))",
         "lean/core/DivisionDirectSum.lean"),
        ("Group_Q8_F2_r20.json", "F_2[Q_8]", "Group", 20, "exact", "T1+T3",
         "3-step I^3 Ladder: 148 orbits, 421,652 4D@15 & 840,576 5D@16 UNSAT (Lean >= 18)",
         "lower_bounds/f2_group_algebras/cert_f2_q8_exact20.json"),
        ("Group_D4_F2_r20.json", "F_2[D_4]", "Group", 20, "exact", "T1+T3",
         "3-step I^3 Ladder + order-512 Aut_alg: 1 orbit W_5*, 85,955 survivors UNSAT in 7.37 s via 128-unit vs3_sym (Lean >= 17)",
         "lower_bounds/f2_group_algebras/cert_f2_d4_exact20.json"),
        ("Group_C4xC2_F2_r21.json", "F_2[C_4 x C_2]", "Group", 20, "open", "T3",
         "3-step I^3 Ladder: 1 canonical 5D orbit (full |Stab|=8), 716 canonical UNSAT@16 in 3.30 s via 128-unit vs3_sym",
         "lower_bounds/f2_group_algebras/cert_f2_abelian_ord8.json"),
        ("Group_C2xC2xC2_F2_r21.json", "F_2[C_2^3]", "Group", 19, "open", "T3",
         "3-step zI Ladder: 1 canonical 5D orbit (|Stab|=384), 0 feasible codes@15 + verified rank-16 witness on V_5",
         "lower_bounds/f2_group_algebras/cert_f2_abelian_ord8.json"),
        ("MatMul_2x3x3_F3_r15.json", "<2,3,3>_3", "Matrix (subsumed)", 14, "open", "T3 sanity",
         "Sanity check: 7 GL_2 x GL_3 orbits (440/39, 45/4, 100/9 Farkas + 110,473 3D + 133 R=11 f3_cs10; subsumed by Wang = 15 & Blaeser 2003)",
         "lower_bounds/f3_matmul_233/cert_mm233_f3.json"),
        ("MatMul_2x3x4_F2_r20.json", "<2,3,4>_2", "Matrix (subsumed)", 18, "open", "T1+T2 sanity",
         "Sanity check: 2 orbits (exact Farkas 8,650,788/524,291 + Lean MatMul234_F2_rk1_only_ge_18; subsumed by Tsyganov et al. 2026 >= 20)",
         "lower_bounds/f2_matmul_234/cert_mm234_f2_ge18.json"),
        ("MatMul_3x3x3_F2_r23.json", "<3,3,3>_2", "Matrix (subsumed)", 16, "open", "T2 sanity",
         "Sanity check: exact 3D-slice / MacWilliams cert (subsumed by Tomar 2026 = 23 & Wang 2026b >= 21)",
         "lower_bounds/general_lp/work/certs/MatMul_3x3x3_F2_cert.json"),
        ("MatMul_3x3x3_F3_r23.json", "<3,3,3>_3", "Matrix (subsumed)", 15, "open", "T2+T3 sanity",
         "Sanity check: 3 orbits (MacWilliams >= 14 + 13 row-cuts; subsumed by Blaeser 2003 >= 19)",
         "lower_bounds/f3_matmul_333/cert_mm333_f3_ge15.json"),
        ("MatMul_4x4x4_F2_r47.json", "<4,4,4>_2", "Matrix (subsumed)", 28, "open", "T2 sanity",
         "Sanity check: MacWilliams (28); Apache-2.0 AlphaTensor UB (subsumed by Blaeser 2003 >= 44)",
         "lower_bounds/general_lp/work/certs/MatMul_4x4x4_F2_cert.json"),
        ("DirectSum_MatMul222_F2_r14.json", "<2,2,2>_2 (+) <2,2,2>_2", "Composition", None, "composition", "T4",
         "Direct-sum structural composition",
         "schemes/tensors/DirectSum_MatMul222_F2_r14.json"),
        ("Kron_F9_T3_F3_r15.json", "F_9 (x) T_3", "Composition", None, "composition", "T4",
         "Kronecker structural composition",
         "schemes/tensors/Kron_F9_T3_F3_r15.json"),
        ("Kron_MatMul222_F2_r49.json", "<2,2,2>_2 (x) <2,2,2>_2", "Composition", None, "composition", "T4",
         "Kronecker structural composition",
         "schemes/tensors/Kron_MatMul222_F2_r49.json"),
    ]
    rows = []
    seen = set()
    for fname, label, cat, lb, status, tier, method, proof_path in meta:
        sf = verify_path(f"schemes/tensors/{fname}")
        pp = verify_path(proof_path)
        obj = json.loads((REPO / sf).read_text(encoding="utf-8"))
        rank = obj.get("rank", len(obj.get("u", obj.get("U", []))))
        field = obj["field"]
        rows.append({
            "label": label,
            "category": cat,
            "field": field,
            "lb": lb,
            "ub": rank,
            "gap": (rank - lb) if lb is not None else None,
            "status": status,
            "tier": tier,
            "method": method,
            "scheme_file": sf,
            "proof_file": pp,
        })
        seen.add(fname)
    disk_files = {p.name for p in (REPO / "schemes/tensors").glob("*.json")}
    assert seen == disk_files, f"Mismatch in schemes/tensors: {seen ^ disk_files}"
    return rows


def load_lean_modules():
    mods = [
        ("Challenge.lean / Solution.lean", 16, "lake comparator", "lean/Challenge.lean",
         "16 frozen headline statements: F2: P4>=9, P5>=13, P6=17 (518 Farkas leaves), P7>=20 (5D W_0^perp + 13 S_3-orbits), M(5,6)=12, T6=14, M67->TH (Aut_32), universal Lemma 2.3, F3: P6=15 (303 leaves), sharpness witnesses"),
        ("ChallengeExtensions.lean / SolutionExtensions.lean", 44, "lake comparator (ext)", "lean/ChallengeExtensions.lean",
         "44 comparator-audited extension headline theorems across F3:P7..P11, DivisionDirectSum, DirectSumMatroid, GroupAlgebraLadder, MatMulKernel, and CRT reductions"),
        ("F3PolyIrredCore.lean", 165, "leanchecker", "lean/core/F3PolyIrredCore.lean",
         "F_3 Euclidean division, modular Hankel-rank bound, RREF fiber-rank inequality, ternary Plotkin/Singleton bounds, k-irred 2D/3D elimination, PGL_2(F_3) x {+-1} invariance"),
        ("F3P7P9Bounds.lean", 197, "leanchecker", "lean/core/F3P7P9Bounds.lean",
         "F3: P7 >= 17 (90 leaves + 5-row Farkas) and F3: P9 >= 22 (810 leaves + 5-row Farkas) via rank-6 invariant quotients"),
        ("F3P10Bounds.lean", 101, "leanchecker", "lean/core/F3P10Bounds.lean",
         "F3: P10 >= 25 (2,187 leaves + a_kill) via 3D 9-irred + rank-6 quotient"),
        ("F3P11Bounds.lean", 109, "leanchecker", "lean/core/F3P11Bounds.lean",
         "F3: P11 >= 27 (7,290 leaves + a_kill), lowering overall repository max_gap from 9 to 8"),
        ("BilinearGeneralizations.lean", 195, "leanchecker", "lean/core/BilinearGeneralizations.lean",
         "Generic FieldOps abstraction (F_2/F_3), subst_rank_ge, universal Lemma 2.3, restriction monotonicity, Kronecker submultiplicativity, direct-sum additivity, MatMul S_3-duality, T_{q^k} ~= C_{q^k}"),
        ("MatMulKernel.lean", 87, "leanchecker", "lean/p4_p5_p6_kernel/MatMulKernel.lean",
         "Unified MatMul22_f2_lower_bound (27p <= 8r): exact <2,2,2>_2=7, <2,2,2>_3=7, <2,2,3>_2=11, <2,2,4>_2=14, upper-bound witnesses, 7 negative controls"),
        ("GroupAlgebraLadder.lean", 42, "leanchecker", "lean/core/GroupAlgebraLadder.lean",
         "5-step F_2 Radical-Ideal Elimination Ladder: F2[Q8] >= 18, F2[D4] >= 17, rank-20 witnesses, single-bit negative controls, <2,3,4>_2 rk1-only >= 18"),
        ("DivisionDirectSum.lean", 61, "leanchecker", "lean/core/DivisionDirectSum.lean",
         "Universal finite-dimensional division-algebra Matroid-Union additivity over F_3 (unconditional +2d for all d>=3: F_27=6, F_81>=8, F_243>=10, F3:C8=11, C11/Cneg11>=21), all 5 order-8 F_3[G] exact, F_3[V_4]=4, F_2[S_3]=10, zero-search F_2[V_4]=8"),
        ("DirectSumMatroid.lean", 14, "leanchecker", "lean/core/DirectSumMatroid.lean",
         "Zero-Mathlib Edmonds Matroid-Union Theorem over F_3, +8 additivity on F_81/F_3 (Cneg8>=17, C10>=19, Cneg10>=20), +3 additivity on F_9 and T_2 (F2: C10 -> F_16[y]/(y^2)), CRT tensor isomorphisms"),
        ("F3Lemma23.lean", 19, "leanchecker", "lean/core/F3Lemma23.lean",
         "Universal Lemma 2.3 over F_3 (T_n >= M(n-1,n) + 2), lifting F3: M(6,7)=14 -> T7=16 and T8..T11"),
        ("F3AlgebraCascade.lean", 17, "leanchecker", "lean/core/F3AlgebraCascade.lean",
         "Unit/F_9 direct-sum drops, explicit CRT & algebra isomorphisms (C7, Cneg7, C9, Cneg9, C10, Cneg10), truncation monotonicity"),
        ("F3M67Symmetry.lean", 15, "leanchecker", "lean/p4_p5_p6_kernel/F3M67Symmetry.lean",
         "Order-243 unipotent collapse F3_M67_reduce_to_TH, sharpness witnesses, 2 negative controls"),
        ("F3Cneg6Symmetry.lean", 6, "leanchecker", "lean/core/F3Cneg6Symmetry.lean",
         "Two-stage reduction of F3: Cneg6 (~= F_9[y]/(y^3)): 648 units to T5, order-288 group H to 4 canonical 4x6x6 orbits"),
        ("F3F729Symmetry.lean", 5, "leanchecker", "lean/core/F3F729Symmetry.lean",
         "Two-stage reduction of F_729: 364 projective units and order-2,184 group G to 9 canonical 4x6x6 orbits + C7, Cneg7 bridges"),
    ]
    out = []
    total = 0
    for name, count, audit, path, desc in mods:
        verify_path(path)
        total += count
        out.append({"name": name, "theorems": count, "audit": audit, "path": path, "desc": desc})
    assert total == 1093, f"Expected 1093 (60 headline + 1033 ext) theorems, got {total}"
    return out


def load_lifting_and_benchmarks():
    lift = json.loads((REPO / "schemes/lifted_Z/lift_f3_report.json").read_text(encoding="utf-8"))
    bench = json.loads((REPO / "benchmarks/scalar_int64_results.json").read_text(encoding="utf-8"))
    bench_map = {r["problem"]: r for r in bench["results"]}

    lifted_rows = []
    for r in lift["results"]:
        if not r.get("lifted"):
            continue
        sf = verify_path(r["saved_file"])
        src = verify_path(r["source"])
        prob = r["problem"]
        br = bench_map[prob]
        m_sb = br["sb_mults"]
        rk = r["lifted_rank"]
        a_sb = br["sb_adds"]
        a_cse = br["scheme_cse_adds"]
        rho_min = br["rho_min"]
        lifted_rows.append({
            "problem": prob,
            "ring": r["ring"],
            "rank": rk,
            "lcm_denom": r["lcm_denom"],
            "max_abs": r["max_abs_coeff"],
            "orig_nnz": r["orig_nnz"],
            "lifted_nnz": r["lifted_nnz"],
            "sb_adds": a_sb,
            "lifted_cse": a_cse,
            "sb_mults": m_sb,
            "rho_min": round(rho_min, 2),
            "unmasked_cpu": br["int64_speedup_x"],
            "saved_file": sf,
            "source_file": src,
        })
    assert len(lifted_rows) == 13
    return {
        "lifted": lifted_rows,
        "n_targets": lift["n_targets"],
        "n_lifted": lift["n_lifted"],
        "n_exact_Z": lift["n_exact_Z"],
        "n_dyadic": lift["n_dyadic_Z_half"],
    }


def build_blueprint_nodes():
    # Matches paper/make_blueprint_graphic.py 1-to-1
    nodes = [
        # Layer 1
        {
            "id": "L1_sym", "layer": 1, "title": "Tensor Rank & Symmetries", "tag": "Sec 2.1–2.3",
            "accent": "#1e3a5f", "bg": "#ffffff",
            "lines": ["Def 2.1: IsScheme3 / IsScheme3F3", "Lem 2.2: PGL_2(F_q) on P_n (S_3 / S_4)", "Lem 2.3: T_n >= M(n-1,n) + 2 (F_2/F_3)"],
            "deps": [], "feeds": ["L2_farkas", "L2_jordan", "L3_f2poly", "L3_f3poly"],
            "tier": "Tier 1 (Pure Lean 4)",
            "statement": "Formal bilinear rank definitions over F_2 and F_3, isotopy invariance under algebra automorphisms and unit scalings, and universal Lemma 2.3 (T_n >= M(n-1,n) + 2 via explicit unit inversion).",
            "intuition": "Every valid scheme can be normalized by setting a nonzero left linear form to zero (dropping rank by >= 1). Automorphisms collapse thousands of hyperplanes into a handful of canonical orbits.",
            "links": [
                ("lean/Spec.lean", "lean/Spec.lean"),
                ("lean/core/Lemma23.lean", "lean/core/Lemma23.lean"),
                ("lean/core/F3Lemma23.lean", "lean/core/F3Lemma23.lean"),
                ("lean/core/BilinearGeneralizations.lean", "lean/core/BilinearGeneralizations.lean"),
            ],
        },
        {
            "id": "L1_cuts", "layer": 1, "title": "Four-Level Subspace-Cut Hierarchy", "tag": "Sec 2.2",
            "accent": "#2b6cb0", "bg": "#ffffff",
            "lines": ["L1: 1D slice + coding; L2: 2D Kron", "L3: 3D/4D subtensors + k=3 cuts", "L4: Rational LP + Nat-Farkas B&B"],
            "deps": [], "feeds": ["L2_farkas", "L2_f3pn", "L2_jordan", "L2_p7"],
            "tier": "Tier 1–2 (Lean + Exact LP)",
            "statement": "Restricting the first input to 1D lines, 2D pencils (Kronecker-Weierstrass rank), and 3D/4D subspaces yields linear inequalities on active left-factor multiplicities m_u, closed by rational Farkas multipliers.",
            "intuition": "Instead of trusting any floating-point LP solver, Farkas' lemma turns an infeasible LP into a short list of positive integer weights that prove an arithmetic contradiction inside the Lean 4 kernel.",
            "links": [
                ("lower_bounds/general_lp/tensor_lp.py", "lower_bounds/general_lp/tensor_lp.py"),
                ("lean/core/F3PolyIrredCore.lean", "lean/core/F3PolyIrredCore.lean"),
            ],
        },
        {
            "id": "L1_peel", "layer": 1, "title": "Algebraic Peeling & Additivity", "tag": "Sec 2.3",
            "accent": "#0f766e", "bg": "#ffffff",
            "lines": ["Prop 2.4: Radical-Ideal Ladder K <= J", "Thm 2.5: Division-Alg Matroid Union", "Uncond. +2d (d>=3): F_27, F_81, F_243"],
            "deps": [], "feeds": ["L2_jordan", "L3_f2poly", "L3_f3poly", "L3_groups"],
            "tier": "Tier 1 (Pure Lean 4)",
            "statement": "Proposition 2.4 peels powers of the Jacobson radical in non-commutative group algebras and local rings; Theorem 2.5 formalizes Edmonds' Matroid-Union Theorem over F_3 (0 Mathlib) generalized to arbitrary finite-dimensional division algebras D/F_3, yielding unconditional +2d direct-sum additivity for all d >= 3.",
            "intuition": "Radical peeling removes a rigid outer shell before completion search starts; Edmonds' Matroid Union certifies that CRT blocks T (+) D cannot secretly share multiplications beyond exact rank bounds.",
            "links": [
                ("lean/core/DivisionDirectSum.lean", "lean/core/DivisionDirectSum.lean"),
                ("lean/core/DirectSumMatroid.lean", "lean/core/DirectSumMatroid.lean"),
                ("lean/core/GroupAlgebraLadder.lean", "lean/core/GroupAlgebraLadder.lean"),
                ("lean/core/F3AlgebraCascade.lean", "lean/core/F3AlgebraCascade.lean"),
            ],
        },
        # Layer 2
        {
            "id": "L2_farkas", "layer": 2, "title": "Cascading Nat-Farkas", "tag": "Tier 1",
            "accent": "#0f766e", "bg": "#e6f4f1",
            "lines": ["F_2: P_4>=9, P_5>=13, P_6=17", "F_3: P_6=15 (303 leaves)", "518 leaves, 0 v/w search"],
            "deps": ["L1_sym", "L1_cuts"], "feeds": ["L3_f2poly"],
            "tier": "Tier 1 (Frozen Comparator)",
            "statement": "Pure Lean 4 kernel proofs of rk_{F_2}(P_4)>=9, P_5>=13, P_6=17 (15 S_3-orbits, 518 exact Nat Farkas leaves) and rk_{F_3}(P_6)=15 (23 S_4-orbits, 303 exact Nat Farkas leaves), zero v/w backtracking.",
            "intuition": "Irreducible quintics supply coding-theoretic cuts (|S_f|>=10 over F_2, >=11 over F_3) strong enough that exact integer Farkas certificates refute every rank-16 / rank-14 multiset directly in Lean's kernel.",
            "links": [
                ("lean/Challenge.lean", "lean/Challenge.lean"),
                ("lean/p4_p5_p6_kernel/P6Kernel.lean", "lean/p4_p5_p6_kernel/P6Kernel.lean"),
                ("lean/p4_p5_p6_kernel/F3P6Kernel.lean", "lean/p4_p5_p6_kernel/F3P6Kernel.lean"),
            ],
        },
        {
            "id": "L2_f3pn", "layer": 2, "title": "F_3 Rank-6 Quotients", "tag": "Tier 1",
            "accent": "#0f766e", "bg": "#e6f4f1",
            "lines": ["F_3: P_7>=17, P_9>=22", "F_3: P_10>=25, P_11>=27", "572 thms; max gap 9 -> 8"],
            "deps": ["L1_cuts"], "feeds": ["L3_f3poly"],
            "tier": "Tier 1 (leanchecker)",
            "statement": "572 pure Lean 4 theorems proving rk_{F_3}(P_7)>=17, P_9>=22, P_10>=25, and P_11>=27 via 2D/3D k-irreducible subspace elimination and rank-6 invariant quotients, lowering the global repository max gap from 9 to 8.",
            "intuition": "Modulo higher-degree irreducibles, polynomial products collapse into low-dimensional quotients whose active-support counts satisfy explicit ternary Plotkin and Singleton bounds.",
            "links": [
                ("lean/core/F3PolyIrredCore.lean", "lean/core/F3PolyIrredCore.lean"),
                ("lean/core/F3P7P9Bounds.lean", "lean/core/F3P7P9Bounds.lean"),
                ("lean/core/F3P10Bounds.lean", "lean/core/F3P10Bounds.lean"),
                ("lean/core/F3P11Bounds.lean", "lean/core/F3P11Bounds.lean"),
            ],
        },
        {
            "id": "L2_jordan", "layer": 2, "title": "Jordan & Algebra Kernels", "tag": "Tier 1",
            "accent": "#0f766e", "bg": "#e6f4f1",
            "lines": ["F_2: M(5,6)=12, T_6=14, V_4=8, S_3=10", "<2,2,p>_2, <2,2,2>_3; F_3 ord-8 G", "F_3: C_8=11, C_11>=21; F_2[Q_8,D_4]"],
            "deps": ["L1_sym", "L1_cuts", "L1_peel"], "feeds": ["L3_groups", "L3_matmul"],
            "tier": "Tier 1 (Comparator + leanchecker)",
            "statement": "Pure Lean 4 proofs of F2: M(5,6)=12, T_6=14, F_2[V_4]=8, F_2[S_3]=10, exact matrix kernels <2,2,2>_{2,3}=7, <2,2,3>_2=11, <2,2,4>_2=14 (27p <= 8r), all five order-8 F_3[G] algebras plus F_3[V_4]=4, F_3: C_8=11, C_11, C_11^- >= 21, and the 5-step F_2 Radical-Ideal Ladder giving F_2[Q_8]>=18 and F_2[D_4]>=17.",
            "intuition": "Structural linear algebra (Jordan normal form, Wedderburn-Artin, 2x2 matrix blocks, Jacobson radical chains) turns algebraic lower bounds into self-contained kernel proofs that also anchor the Tier-3 exact closures below.",
            "links": [
                ("lean/p4_p5_p6_kernel/M56Kernel.lean", "lean/p4_p5_p6_kernel/M56Kernel.lean"),
                ("lean/p4_p5_p6_kernel/MatMulKernel.lean", "lean/p4_p5_p6_kernel/MatMulKernel.lean"),
                ("lean/core/GroupAlgebraLadder.lean", "lean/core/GroupAlgebraLadder.lean"),
                ("lean/core/DivisionDirectSum.lean", "lean/core/DivisionDirectSum.lean"),
            ],
        },
        {
            "id": "L2_p7", "layer": 2, "title": "P_7 >= 20 & W_0^perp Wall", "tag": "T1 + Wall",
            "accent": "#991b1b", "bg": "#fef2f2",
            "lines": ["5D W_0^perp: 2,342 + 410 lvs", "Prop 3.7: rk(P_7|W_0^perp) <= 20", "0.3 ms 2D-pencil SAT wall"],
            "deps": ["L1_cuts"], "feeds": ["L3_f2poly"],
            "tier": "Tier 1 + Barrier Certificate",
            "statement": "Pure Lean 4 proof of rk_{F_2}(P_7)>=20 via 5D W_0^perp Stage-1 Farkas (2,342 leaves) + 13 S_3-orbit Stage-2 trees (410 dead leaves), paired with Proposition 3.7: three verified rank-20 schemes on W_0^perp and a 0.3 ms SAT proof that all 651 2D output-functional subspaces of F_64 = F_2[x]/(f) (4 orbits) are SAT at rank 9.",
            "intuition": "This locates the exact methodological wall: W_0^perp alone cannot push F2: P_7 past 20, and 2D quotient-field pencil cuts cannot isolate the |S_f|=11 barrier schemes.",
            "links": [
                ("lean/p4_p5_p6_kernel/P7Kernel.lean", "lean/p4_p5_p6_kernel/P7Kernel.lean"),
                ("lower_bounds/p7_and_m68/v0perp_s20_sat_schemes.json", "lower_bounds/p7_and_m68/v0perp_s20_sat_schemes.json"),
                ("lower_bounds/p7_and_m68/verify_p7_ge20_python.py", "lower_bounds/p7_and_m68/verify_p7_ge20_python.py"),
            ],
        },
        # Layer 3
        {
            "id": "L3_f2poly", "layer": 3, "title": "F_2 Polynomial Closures", "tag": "T1 + T3",
            "accent": "#1e3a5f", "bg": "#eef2f7",
            "lines": ["M(6,7)=16 -> T_7=18 (+9)", "M(6,10)=17 (44 6D leaves)", "M(6,8)>=16, C_10>=24 (+3 T_2)", "25 / 49 F_2 cells exact"],
            "deps": ["L1_sym", "L1_peel", "L2_farkas", "L2_p7"], "feeds": ["L4_flip", "L4_mod2"],
            "tier": "Tier 1 + Tier 3 (Dual Solvers)",
            "statement": "Closes F2: M(6,7)=16 -> T_7=18 (+9 cascading bounds; 404.2M vs3 + 2.34M cs2_fast12), M(6,10)=17 (63-var 6D Borel Farkas), M(6,8)>=16 (108.1M dual-refuted), and C_10>=24 (Lean +3 T_2 additivity + 482,250 5D@17 lifts UNSAT).",
            "intuition": "Two independent solver chains plus pure-Lean symmetry/additivity reductions close 25 of 49 F_2 polynomial cells.",
            "links": [
                ("lean/p4_p5_p6_kernel/M67Symmetry.lean", "lean/p4_p5_p6_kernel/M67Symmetry.lean"),
                ("lower_bounds/m67_exact/m67_32hyp_vs3_cert.json", "lower_bounds/m67_exact/m67_32hyp_vs3_cert.json"),
                ("lower_bounds/m610_exact/verify_m610_cert.py", "lower_bounds/m610_exact/verify_m610_cert.py"),
                ("lower_bounds/f2_c10_exact/cert_f2_c10_ge24.json", "lower_bounds/f2_c10_exact/cert_f2_c10_ge24.json"),
            ],
        },
        {
            "id": "L3_f3poly", "layer": 3, "title": "F_3 Polynomial Closures", "tag": "T1 + T3",
            "accent": "#1e3a5f", "bg": "#eef2f7",
            "lines": ["M(5,7..8)=12, M(6,7)=14->T_7", "C_6^-=14, F_729>=14 -> C_7/C_7^-", "Matroid Union: C_8^-, C_10, C_10^-", "28 / 56 F_3 cells exact"],
            "deps": ["L1_sym", "L1_peel", "L2_f3pn", "L3_groups"], "feeds": ["L4_mod2", "L4_lift"],
            "tier": "Tier 1 + Tier 3 (Clean-Room Audited)",
            "statement": "Closes F3: M(5,7)=M(5,8)=12 (18 orbits + 45.3M Orb-00 lift check), M(6,7)=14 -> T_7=16 (+16 Lean cascades; 139.2M raw 4D codes UNSAT), C_6^- = F_9[y]/(y^3) = 14 (2.83M 5D lifts UNSAT), F_729 >= 14 => C_7, C_7^- >= 15 (33.9M raw 4D codes UNSAT), and Matroid-Union lifts C_8^- >= 17, C_10 >= 19, C_10^- >= 20.",
            "intuition": "Pure Lean 4 automorphism and CRT cascade theorems shrink each target to canonical 4D/5D subproblems where exact 3D-SAT tables prune millions of multisets to zero survivors.",
            "links": [
                ("lower_bounds/f3_m57_exact/cert_f3_m67_complete.json", "lower_bounds/f3_m57_exact/cert_f3_m67_complete.json"),
                ("lower_bounds/f3_cneg6_exact/cert_f3_cneg6_complete.json", "lower_bounds/f3_cneg6_exact/cert_f3_cneg6_complete.json"),
                ("lower_bounds/f3_f729_exact/cert_f729_ge14.json", "lower_bounds/f3_f729_exact/cert_f729_ge14.json"),
                ("lean/core/DirectSumMatroid.lean", "lean/core/DirectSumMatroid.lean"),
            ],
        },
        {
            "id": "L3_groups", "layer": 3, "title": "Group Algebras & Fields", "tag": "T1 + T3",
            "accent": "#2b6cb0", "bg": "#e8f1fa",
            "lines": ["F_81=9, F_3[S_3]=12; 24/28 ord<=8", "F_2[Q_8]=20 (148 orb), D_4=20 (1)", "F_2[C_4xC_2][20,21], C_2^3[19,21]", "21 / 31 tensors exact"],
            "deps": ["L1_peel", "L2_jordan"], "feeds": ["L3_f3poly"],
            "tier": "Tier 1 + Tier 3",
            "statement": "Exact closures of F_81/F_3 = 9 (189,540 codes UNSAT@8), F_3[S_3] = 12 (J^2 ladder, 5 orbits, 4.14 s), F_2[Q_8] = 20 (I^3 ladder, 148 orbits, 840,576 5D@16 lifts UNSAT), and F_2[D_4] = 20 (order-512 Aut_alg collapses all 4,096 5D complements to 1 canonical orbit W_5*; 31 exact Fraction B&B nodes; 85,955 survivors UNSAT in 7.37 s via standalone 128-unit vs3_sym.cc, 200/200 vanilla UNSAT).",
            "intuition": "In F_2[D_4], right-multiplying the second factor by any of 128 units r and the output by r^-1 preserves all left factors (a(br)r^-1 = ab), pruning 128-fold duplicate completion branches with zero loss of completeness.",
            "links": [
                ("lower_bounds/f2_group_algebras/prove_d4_exact20.py", "lower_bounds/f2_group_algebras/prove_d4_exact20.py"),
                ("lower_bounds/f2_group_algebras/cert_f2_d4_exact20.json", "lower_bounds/f2_group_algebras/cert_f2_d4_exact20.json"),
                ("lower_bounds/f2_group_algebras/cert_f2_q8_exact20.json", "lower_bounds/f2_group_algebras/cert_f2_q8_exact20.json"),
                ("lower_bounds/f3_s3_exact/cert_group_s3_f3_exact12.json", "lower_bounds/f3_s3_exact/cert_group_s3_f3_exact12.json"),
            ],
        },
        {
            "id": "L3_matmul", "layer": 3, "title": "MatMul & Sanity Checks", "tag": "T1–T3",
            "accent": "#2b6cb0", "bg": "#e8f1fa",
            "lines": ["<2,3,3>_2 = 15 (2 orbits)", "<2,3,4>_2 rk1 >= 18 (T1 Lean)", "31 tensors (21 exact)", "+5 subsumed MM sanity checks"],
            "deps": ["L2_jordan"], "feeds": ["L4_lift"],
            "tier": "Tier 1–3",
            "statement": "Verifies <2,3,3>_2 = 15 and <2,3,4>_2 rk1-only >= 18 in Lean 4, alongside 5 self-contained solver sanity checks (<2,3,3>_3 >= 14, <2,3,4>_2 >= 18, <3,3,3>_2 >= 16, <3,3,3>_3 >= 15, <4,4,4>_2 >= 28) recorded separately as subsumed by prior literature in Table 8.",
            "intuition": "GL_m x GL_n isotopy reduces matrix multiplication to canonical rank-stratified orbits, where exact rational LP duals and row-cut pigeonhole bounds combine cleanly.",
            "links": [
                ("lower_bounds/f2_matmul_234/cert_mm234_f2_ge18.json", "lower_bounds/f2_matmul_234/cert_mm234_f2_ge18.json"),
                ("lower_bounds/f3_matmul_233/cert_mm233_f3.json", "lower_bounds/f3_matmul_233/cert_mm233_f3.json"),
                ("lower_bounds/f3_matmul_333/cert_mm333_f3_ge15.json", "lower_bounds/f3_matmul_333/cert_mm333_f3_ge15.json"),
            ],
        },
        # Layer 4
        {
            "id": "L4_flip", "layer": 4, "title": "Atomic 2->3 Flip-Graph Search", "tag": "Tier 4",
            "accent": "#334155", "bg": "#ffffff",
            "lines": ["Escapes eq_pairs=0 (1 vs 3.66M)", "91.3B CUDA L4 steps (0 drops)", "29/23 < pub UB; extra: T_12..T_14"],
            "deps": ["L3_f2poly"], "feeds": [],
            "tier": "Tier 4 (verify.py --selftest)",
            "statement": "Atomic 2 -> 3 plus-transitions with Gaussian reduction and shared atomic Bloom hashing escape zero-pair deadlocks (1 vs 3,656,911 distinct states in 15 s on F2: M(6,9) in flip_f2; 16 vs 3,417,810 in flip_comm), backed by a 91.3-billion-step CUDA L4 tightness survey (0 rank drops across 61 open targets).",
            "intuition": "Standard flip graphs stall whenever no two products share a common factor (eq_pairs = 0). Atomic 2 -> 3 splits create temporary shared factors and immediately unlock millions of reachable schemes.",
            "links": [
                ("upper_bounds/flip_f2.c", "upper_bounds/flip_f2.c"),
                ("upper_bounds/flip_f3.c", "upper_bounds/flip_f3.c"),
                ("schemes/F2_extra/T12_r42.json", "schemes/F2_extra/T12_r42.json"),
            ],
        },
        {
            "id": "L4_mod2", "layer": 4, "title": "Mod-2 Rational-Lifting Obstruction", "tag": "Exact",
            "accent": "#b45309", "bg": "#fef6dc",
            "lines": ["Prop 6.1: rk_Z(T) >= rk_{F_2}(T mod 2)", "Blocks 26/56 F_3 (13 new + 4 SAT + 9 prior)", "C_4^- heuristic vs rk_Q = 7 proof"],
            "deps": ["L3_f2poly", "L3_f3poly"], "feeds": ["L4_lift"],
            "tier": "Exact Algebraic Obstruction",
            "statement": "Proposition 6.1: Because every integer scheme reduces modulo 2, any F_3 scheme with Sch_{F_3} < LB_{F_2} (26 of 56 polynomial cells: 13 newly proved F_2 walls + 4 Tier-2 SAT/LRAT + 9 prior/coding/re-certified walls, using C_n^- == C_n mod 2) admits no division-free lift over Z; any rational lift must invert 2.",
            "intuition": "Our certified F_2 lower bounds act as an exact arithmetic filter telling us in advance which F_3 schemes can lift to pure integers and which necessarily require dyadic denominators (1/2) or fail over Q (such as C_4^- via sqrt(-2) in Q_3 \\ Q).",
            "links": [
                ("schemes/lifted_Z/lift_f3_report.json", "schemes/lifted_Z/lift_f3_report.json"),
                ("upper_bounds/lift_f3_pool.py", "upper_bounds/lift_f3_pool.py"),
            ],
        },
        {
            "id": "L4_lift", "layer": 4, "title": "Char-0 Lifting & Cost Model", "tag": "Tier 4",
            "accent": "#0f766e", "bg": "#e6f4f1",
            "lines": ["13 lifted: 7 Z, 5 Z[1/2], 1 Z[1/5]", "rho_min in [1.87, 14.00] exact", "int64_t: 0.18x-0.63x (unmasked mod-C99: 0.40x-0.92x)"],
            "deps": ["L3_f3poly", "L3_matmul", "L4_mod2"], "feeds": [],
            "tier": "Tier 4 (234/234 mutants)",
            "statement": "Sparsity-flip + 3-adic Hensel lifting (rational reconstruction bound < 4.64e3) certifies 13 characteristic-0 schemes (7 exact Z including MatMul_3x3x3 pure {-1,0,+1} nnz 302 -> 142, 5 dyadic Z[1/2], 1 Z[1/5]). Exact break-even cost ratios rho_min = (A_CSE - A_SB)/(M_SB - r) lie in [1.87, 14.00], explaining scalar int64_t slowdowns (0.18x-0.63x; unmasked modular C99: 0.40x-0.92x) via FMA pipelines (rho ~ 1), register pressure, and Roofline bandwidth limits.",
            "intuition": "Low-rank bilinear schemes trade multiplications for extra additions: on flat FMA CPUs where rho ~ 1 < rho_min, runtime is slower; savings require multiplication-dominated regimes where rho >> rho_min.",
            "links": [
                ("upper_bounds/verify_lifted_Z.py", "upper_bounds/verify_lifted_Z.py"),
                ("schemes/lifted_Z/lift_f3_report.json", "schemes/lifted_Z/lift_f3_report.json"),
            ],
        },
    ]
    by_id = {nd["id"]: nd for nd in nodes}
    for nd in nodes:
        for _, rel in nd["links"]:
            verify_path(rel)
        for d in nd["deps"]:
            assert nd["id"] in by_id[d]["feeds"], f"Asymmetric blueprint edge: {nd['id']} deps {d}"
        for f in nd["feeds"]:
            assert nd["id"] in by_id[f]["deps"], f"Asymmetric blueprint edge: {nd['id']} feeds {f}"
    return nodes


HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Interactive Blueprint &amp; 105-Cell Explorer — Certified Bilinear Rank Bounds over F₂ and F₃</title>
<style>
  :root {
    --bg: #ffffff;
    --surface: #f8fafc;
    --surface-2: #f1f5f9;
    --border: #cbd5e1;
    --border-soft: #e2e8f0;
    --ink: #0f172a;
    --muted: #475569;
    --muted-2: #64748b;
    --navy: #1e3a5f;
    --navy-bg: #eef2f7;
    --teal: #0f766e;
    --teal-bg: #e6f4f1;
    --blue: #2b6cb0;
    --blue-bg: #e8f1fa;
    --ochre: #b45309;
    --ochre-bg: #fef6dc;
    --crimson: #991b1b;
    --crimson-bg: #fef2f2;
    --font-sans: 'IBM Plex Sans', -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif;
    --font-mono: 'IBM Plex Mono', ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  }
  * { box-sizing: border-box; }
  html, body {
    margin: 0; padding: 0;
    background: var(--bg); color: var(--ink);
    font-family: var(--font-sans);
    font-size: 14.5px; line-height: 1.5;
    -webkit-font-smoothing: antialiased;
  }
  a { color: var(--blue); text-decoration: none; }
  a:hover { text-decoration: underline; }
  code, .mono { font-family: var(--font-mono); font-size: 0.9em; }

  .wrap { max-width: 1260px; margin: 0 auto; padding: 24px 20px 56px; }

  /* Masthead */
  header.masthead {
    border-bottom: 1px solid var(--border);
    padding-bottom: 18px; margin-bottom: 18px;
  }
  .eyebrow {
    font-family: var(--font-mono); font-size: 11.5px; letter-spacing: 0.04em;
    text-transform: uppercase; color: var(--navy); font-weight: 600;
  }
  h1 {
    margin: 6px 0 8px; font-size: 23px; font-weight: 700;
    letter-spacing: -0.015em; color: var(--ink); line-height: 1.25;
  }
  .lead {
    margin: 0 0 14px; color: var(--muted); max-width: 960px; font-size: 14px;
  }
  .top-links {
    display: flex; flex-wrap: wrap; gap: 8px; align-items: center;
  }
  .btn-link {
    display: inline-flex; align-items: center; gap: 6px;
    padding: 5px 11px; border-radius: 4px;
    border: 1px solid var(--border); background: var(--surface);
    color: var(--ink); font-size: 12.5px; font-weight: 600;
  }
  .btn-link:hover { background: var(--navy-bg); border-color: var(--navy); text-decoration: none; }
  .btn-link.primary { background: var(--navy); color: #ffffff; border-color: var(--navy); }
  .btn-link.primary:hover { background: #162c48; }

  /* Hairline summary strip (academic table style, not SaaS KPI cards) */
  .summary-strip {
    display: grid; grid-template-columns: repeat(4, minmax(0, 1fr));
    border: 1px solid var(--border-soft); border-radius: 4px;
    background: var(--surface); margin-bottom: 20px;
  }
  .summary-item {
    padding: 10px 14px; border-right: 1px solid var(--border-soft);
  }
  .summary-item:last-child { border-right: none; }
  .summary-label { font-size: 11px; text-transform: uppercase; letter-spacing: 0.04em; color: var(--muted-2); font-weight: 600; }
  .summary-val { font-family: var(--font-mono); font-size: 16px; font-weight: 700; color: var(--navy); margin-top: 2px; }
  .summary-sub { font-size: 11.5px; color: var(--muted); margin-top: 1px; }

  /* Tabs */
  nav.tabs {
    display: flex; flex-wrap: wrap; gap: 4px;
    border-bottom: 1px solid var(--border); margin-bottom: 20px;
  }
  nav.tabs button {
    appearance: none; background: transparent; border: 1px solid transparent;
    border-bottom: none; padding: 9px 15px; cursor: pointer;
    font-family: var(--font-sans); font-size: 13.5px; font-weight: 600;
    color: var(--muted); border-radius: 4px 4px 0 0; margin-bottom: -1px;
  }
  nav.tabs button:hover { color: var(--ink); background: var(--surface); }
  nav.tabs button.active {
    color: var(--navy); background: var(--bg);
    border-color: var(--border); border-bottom-color: var(--bg);
  }
  .panel { display: none; }
  .panel.active { display: block; }

  /* Blueprint Layout */
  .bp-layout {
    display: grid; grid-template-columns: minmax(0, 1fr) 355px; gap: 18px; align-items: start;
  }
  .bp-band {
    background: var(--surface); border: 1px solid var(--border-soft);
    border-radius: 5px; padding: 12px 14px; margin-bottom: 12px;
  }
  .bp-band-head {
    display: flex; justify-content: space-between; align-items: baseline;
    margin-bottom: 10px; border-bottom: 1px solid var(--border-soft); padding-bottom: 6px;
  }
  .bp-band-title { font-weight: 700; font-size: 12.5px; color: var(--navy); text-transform: uppercase; letter-spacing: 0.03em; }
  .bp-band-sub { font-size: 12px; color: var(--muted-2); }
  .bp-grid-3 { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 10px; }
  .bp-grid-4 { display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 10px; }
  .bp-node {
    text-align: left; width: 100%; cursor: pointer;
    border-radius: 4px; border: 1px solid var(--border);
    border-left-width: 4px; padding: 9px 10px;
    background: #ffffff; transition: box-shadow 0.12s ease, opacity 0.12s ease, transform 0.12s ease;
    font-family: var(--font-sans);
  }
  .bp-node:hover { box-shadow: 0 2px 8px rgba(15, 23, 42, 0.09); }
  .bp-node.selected { box-shadow: 0 0 0 2px var(--navy); }
  .bp-node.dimmed { opacity: 0.42; }
  .bp-node.related { box-shadow: 0 0 0 1.5px var(--blue); }
  .bp-node-top { display: flex; justify-content: space-between; align-items: flex-start; gap: 6px; margin-bottom: 5px; }
  .bp-node-title { font-size: 12.5px; font-weight: 700; line-height: 1.25; }
  .bp-tag {
    font-family: var(--font-mono); font-size: 9.5px; font-weight: 700;
    padding: 1px 5px; border-radius: 3px; border: 1px solid currentColor;
    background: #ffffff; white-space: nowrap; flex-shrink: 0;
  }
  .bp-lines { list-style: none; margin: 0; padding: 0; font-family: var(--font-mono); font-size: 10.6px; color: #334155; }
  .bp-lines li { margin-top: 2px; line-height: 1.35; }

  /* Inspector Drawer */
  .inspector {
    position: sticky; top: 16px;
    border: 1px solid var(--border); border-radius: 5px;
    background: var(--bg); padding: 16px;
  }
  .inspector h2 { margin: 4px 0 8px; font-size: 16.5px; color: var(--ink); line-height: 1.3; }
  .badge {
    display: inline-block; font-family: var(--font-mono); font-size: 11px; font-weight: 600;
    padding: 2px 7px; border-radius: 3px; border: 1px solid var(--border);
    background: var(--surface); color: var(--navy);
  }
  .badge.exact { background: var(--teal-bg); color: var(--teal); border-color: #99d5cc; }
  .badge.open { background: var(--ochre-bg); color: var(--ochre); border-color: #ebd08f; }
  .badge.comp { background: var(--surface-2); color: var(--muted); }
  .badge.lean { background: var(--blue-bg); color: var(--blue); border-color: #a6c8e8; }
  .badge.wall { background: var(--crimson-bg); color: var(--crimson); border-color: #e6b3b3; }
  .insp-sec { margin-top: 12px; padding-top: 10px; border-top: 1px solid var(--border-soft); }
  .insp-label { font-size: 11px; font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em; color: var(--muted-2); margin-bottom: 4px; }
  .insp-text { margin: 0; font-size: 13px; color: var(--ink); }
  .insp-links { list-style: none; margin: 6px 0 0; padding: 0; }
  .insp-links li { margin-bottom: 5px; font-family: var(--font-mono); font-size: 11.8px; word-break: break-all; }
  .dep-chips { display: flex; flex-wrap: wrap; gap: 5px; margin-top: 5px; }
  .dep-chip {
    font-family: var(--font-mono); font-size: 11px; padding: 2px 7px;
    border-radius: 3px; border: 1px solid var(--border); background: var(--surface);
    color: var(--navy); cursor: pointer;
  }
  .dep-chip:hover { background: var(--navy-bg); }

  /* Controls & Filters */
  .controls {
    display: flex; flex-wrap: wrap; gap: 10px; align-items: center;
    padding: 10px 12px; background: var(--surface);
    border: 1px solid var(--border-soft); border-radius: 4px; margin-bottom: 14px;
  }
  .ctrl-group { display: inline-flex; align-items: center; gap: 6px; font-size: 12.5px; color: var(--muted); }
  .ctrl-group label { font-weight: 600; color: var(--ink); }
  select, input[type="search"] {
    font-family: var(--font-sans); font-size: 12.8px;
    padding: 4px 8px; border: 1px solid var(--border); border-radius: 4px;
    background: #ffffff; color: var(--ink);
  }
  .pill-btn {
    padding: 4px 9px; font-size: 12px; font-weight: 600; cursor: pointer;
    border: 1px solid var(--border); border-radius: 4px; background: #ffffff; color: var(--muted);
  }
  .pill-btn.active { background: var(--navy); color: #ffffff; border-color: var(--navy); }
  .count-pill {
    margin-left: auto; font-family: var(--font-mono); font-size: 12px;
    color: var(--navy); font-weight: 600;
  }

  /* 105-Cell Grid */
  .grid-section { margin-bottom: 16px; }
  .grid-section h3 { font-size: 14px; margin: 0 0 8px; color: var(--navy); }
  .cell-grid {
    display: grid; grid-template-columns: repeat(auto-fill, minmax(112px, 1fr)); gap: 7px;
  }
  .cell-card {
    border: 1px solid var(--border); border-radius: 4px; padding: 7px 8px;
    cursor: pointer; text-align: left; background: #ffffff;
    font-family: var(--font-sans); transition: box-shadow 0.1s ease;
  }
  .cell-card:hover { box-shadow: 0 2px 6px rgba(15, 23, 42, 0.08); }
  .cell-card.selected { box-shadow: 0 0 0 2px var(--navy); }
  .cell-card.st-exact { background: var(--teal-bg); border-color: #99d5cc; }
  .cell-card.st-gap1 { background: var(--ochre-bg); border-color: #e6c982; }
  .cell-card.st-open { background: #ffffff; border-color: var(--border); }
  .cell-card.lean-ring { border-left: 3.5px solid var(--navy); }
  .cell-top { display: flex; justify-content: space-between; align-items: center; gap: 4px; }
  .cell-name { font-family: var(--font-mono); font-size: 11.8px; font-weight: 700; color: var(--ink); }
  .cell-star { font-size: 10px; font-family: var(--font-mono); color: var(--blue); font-weight: 700; }
  .cell-bounds { font-family: var(--font-mono); font-size: 12.2px; font-weight: 600; margin-top: 3px; color: var(--ink); }
  .cell-meta { font-size: 10.5px; color: var(--muted); margin-top: 2px; display: flex; justify-content: space-between; }

  .comp-layout { display: grid; grid-template-columns: minmax(0, 1fr) 330px; gap: 18px; align-items: start; }

  /* Tables */
  .tbl-wrap { overflow-x: auto; border: 1px solid var(--border-soft); border-radius: 4px; }
  table { width: 100%; border-collapse: collapse; font-size: 13px; background: #ffffff; }
  th {
    text-align: left; padding: 8px 10px; background: var(--surface);
    border-bottom: 1px solid var(--border); font-size: 11.5px;
    text-transform: uppercase; letter-spacing: 0.03em; color: var(--muted);
    white-space: nowrap;
  }
  td { padding: 7px 10px; border-bottom: 1px solid var(--border-soft); vertical-align: top; }
  tr:last-child td { border-bottom: none; }
  tr:hover td { background: #fafcff; }
  td.num, th.num { text-align: right; font-family: var(--font-mono); }
  .neg { color: var(--crimson); font-weight: 600; }
  .pos { color: var(--teal); font-weight: 700; }

  .section-sub { font-size: 16px; font-weight: 700; color: var(--navy); margin: 22px 0 10px; }
  .note-box {
    background: var(--surface); border-left: 3px solid var(--navy);
    padding: 10px 14px; margin-bottom: 14px; font-size: 13px; color: var(--muted);
    border-radius: 0 4px 4px 0;
  }

  footer {
    margin-top: 36px; padding-top: 16px; border-top: 1px solid var(--border-soft);
    font-size: 12.2px; color: var(--muted);
  }

  @media (max-width: 980px) {
    .bp-layout, .comp-layout { grid-template-columns: 1fr; }
    .inspector { position: static; }
    .bp-grid-4 { grid-template-columns: repeat(2, minmax(0, 1fr)); }
    .bp-grid-3 { grid-template-columns: 1fr; }
    .summary-strip { grid-template-columns: repeat(2, minmax(0, 1fr)); }
    .summary-item { border-bottom: 1px solid var(--border-soft); }
  }
</style>
</head>
<body>
<div class="wrap">
  <header class="masthead">
    <div class="eyebrow">Interactive Companion &middot; L0 Proof Blueprint &amp; Verified Artifacts</div>
    <h1>Certified Bilinear Rank Bounds and Multiplication Schemes over F<sub>2</sub> and F<sub>3</sub></h1>
    <p class="lead">
      Interactive explorer generated directly from <code>table.json</code>, verified scheme files in <code>schemes/</code>,
      Lean 4.36.0 kernel modules in <code>lean/</code>, and C99 benchmark logs in <code>benchmarks/</code>.
      Click any blueprint node or table cell to inspect its verification tier, exact bounds, and source artifacts on GitHub.
    </p>
    <div class="top-links">
      <a class="btn-link primary" href="__GH_BLOB__paper/main.pdf" target="_blank" rel="noopener">Manuscript PDF</a>
      <a class="btn-link" href="__GH_REPO__" target="_blank" rel="noopener">GitHub Repository</a>
      <a class="btn-link" href="__GH_BLOB__REPRODUCE.md" target="_blank" rel="noopener">REPRODUCE.md</a>
      <a class="btn-link" href="__GH_BLOB__TABLE.md" target="_blank" rel="noopener">TABLE.md</a>
      <a class="btn-link" href="__GH_BLOB__formalization.yaml" target="_blank" rel="noopener">formalization.yaml</a>
    </div>
  </header>

  <section class="summary-strip" aria-label="Verified repository metrics">
    <div class="summary-item">
      <div class="summary-label">Polynomial Compendium</div>
      <div class="summary-val">53 / 105 exact</div>
      <div class="summary-sub">25/49 F<sub>2</sub>, 28/56 F<sub>3</sub> &middot; max gap 8 &middot; 29 &lt; UB read</div>
    </div>
    <div class="summary-item">
      <div class="summary-label">Pure Lean 4 Kernel</div>
      <div class="summary-val">60 comparator thms</div>
      <div class="summary-sub">26 targets &middot; 1,033 pub. ext. &middot; 2,279 thms/lemmas</div>
    </div>
    <div class="summary-item">
      <div class="summary-label">Generalized Tensors</div>
      <div class="summary-val">21 / 31 exact</div>
      <div class="summary-sub">24/28 ord-&le;8 groups &middot; F<sub>2</sub>[D<sub>4</sub>,Q<sub>8</sub>]=20, F<sub>3</sub>[S<sub>3</sub>]=12</div>
    </div>
    <div class="summary-item">
      <div class="summary-label">Char-0 Lifting &amp; Cost Model</div>
      <div class="summary-val">13 lifted schemes</div>
      <div class="summary-sub">7 Z, 5 Z[1/2], 1 Z[1/5] &middot; &rho;<sub>min</sub> &isin; [1.87, 14.00]</div>
    </div>
  </section>

  <nav class="tabs" role="tablist">
    <button id="tab-blueprint" class="active" data-panel="blueprint" role="tab">1. L0 Proof-Dependency Blueprint</button>
    <button id="tab-compendium" data-panel="compendium" role="tab">2. 105-Cell Polynomial Explorer</button>
    <button id="tab-tensors" data-panel="tensors" role="tab">3. Generalized Tensors (31) &amp; Lean 4 Suite</button>
    <button id="tab-lifting" data-panel="lifting" role="tab">4. Char-0 Lifting (13) &amp; &rho;<sub>min</sub> Cost Model</button>
  </nav>

  <!-- PANEL 1: L0 BLUEPRINT -->
  <section id="panel-blueprint" class="panel active">
    <div class="note-box">
      <strong>How to read this blueprint:</strong> Four vertical layers mirror Sections 2&ndash;6 of <code>paper/main.pdf</code>.
      Click any node to highlight its direct upstream dependencies and downstream consequences and inspect its exact Lean 4 modules, solver certificates, and proof intuition.
    </div>
    <div class="bp-layout">
      <div id="bp-layers"></div>
      <aside class="inspector" id="bp-inspector" aria-live="polite"></aside>
    </div>
  </section>

  <!-- PANEL 2: 105-CELL EXPLORER -->
  <section id="panel-compendium" class="panel">
    <div class="controls">
      <div class="ctrl-group">
        <label for="f-field">Field:</label>
        <select id="f-field">
          <option value="all">All (105)</option>
          <option value="2">F_2 (49)</option>
          <option value="3">F_3 (56)</option>
        </select>
      </div>
      <div class="ctrl-group">
        <label for="f-family">Family:</label>
        <select id="f-family">
          <option value="all">All</option>
          <option value="P">P_n (Full)</option>
          <option value="T">T_n (Truncated)</option>
          <option value="M">M(n,l) (Intermediate)</option>
          <option value="C">C_n (Cyclic)</option>
          <option value="Cneg">C_n^- (Negacyclic)</option>
        </select>
      </div>
      <div class="ctrl-group">
        <label for="f-status">Filter:</label>
        <select id="f-status">
          <option value="all">All statuses</option>
          <option value="exact">Exact (Gap = 0)</option>
          <option value="open">Open (Gap &gt; 0)</option>
          <option value="gap1">Open Frontier (Gap = 1)</option>
          <option value="below">Below Published UB Read (29)</option>
          <option value="lean">Pure Lean 4 (T1 / T1+T3)</option>
        </select>
      </div>
      <div class="ctrl-group">
        <label for="f-search">Search:</label>
        <input type="search" id="f-search" placeholder="e.g. Cneg6, M6_7, Matroid...">
      </div>
      <div class="ctrl-group">
        <button type="button" class="pill-btn active" id="view-grid">Grid</button>
        <button type="button" class="pill-btn" id="view-table">Table</button>
      </div>
      <span class="count-pill" id="comp-count">105 / 105 cells</span>
    </div>
    <div class="comp-layout">
      <div>
        <div id="comp-grid-view"></div>
        <div id="comp-table-view" style="display:none;"></div>
      </div>
      <aside class="inspector" id="cell-inspector" aria-live="polite"></aside>
    </div>
  </section>

  <!-- PANEL 3: TENSORS & LEAN SUITE -->
  <section id="panel-tensors" class="panel">
    <div class="controls">
      <div class="ctrl-group">
        <label for="t-status">Status:</label>
        <select id="t-status">
          <option value="all">All (31)</option>
          <option value="exact">Exact (21)</option>
          <option value="open">Open Interval (7)</option>
          <option value="composition">Structural Composition (3)</option>
        </select>
      </div>
      <div class="ctrl-group">
        <label for="t-field">Field:</label>
        <select id="t-field">
          <option value="all">All</option>
          <option value="2">F_2</option>
          <option value="3">F_3</option>
        </select>
      </div>
      <span class="count-pill" id="tensor-count">31 / 31 tensors</span>
    </div>
    <div class="tbl-wrap">
      <table>
        <thead>
          <tr>
            <th>Tensor</th>
            <th>Category</th>
            <th>Field</th>
            <th class="num">[LB, UB]</th>
            <th>Status</th>
            <th>Tier</th>
            <th>Lower-Bound Proof / Certificate</th>
            <th>Artifacts</th>
          </tr>
        </thead>
        <tbody id="tensor-tbody"></tbody>
      </table>
    </div>

    <h3 class="section-sub">Pure Lean 4.36.0 Kernel Suite (60 Comparator-Audited Headline Theorems Across 26 Lake Targets)</h3>
    <div class="note-box">
      Zero Mathlib, zero <code>native_decide</code>, zero <code>bv_decide</code>, zero <code>sorry</code> outside <code>lean/Challenge.lean</code> &amp; <code>lean/ChallengeExtensions.lean</code>; axioms strictly within <code>[propext, Classical.choice, Quot.sound]</code>.
      Audited by <code>lake build &amp;&amp; lake check</code>, dual <code>lake comparator</code> (16 frozen + 44 extension), and <code>lake env leanchecker</code> across all 14 extension modules (1,033 public aux / 2,279 total proof theorems/lemmas).
    </div>
    <div class="tbl-wrap">
      <table>
        <thead>
          <tr>
            <th>Module</th>
            <th class="num">Theorems</th>
            <th>Audit Mechanism</th>
            <th>Formalized Scope</th>
          </tr>
        </thead>
        <tbody id="lean-tbody"></tbody>
      </table>
    </div>
  </section>

  <!-- PANEL 4: CHAR-0 LIFTING & COST MODEL -->
  <section id="panel-lifting" class="panel">
    <div class="note-box">
      <strong>Mod-2 Rational-Lifting Obstruction (Prop. 6.1):</strong> <strong>26 / 56</strong> F<sub>3</sub> polynomial schemes satisfy Sch<sub>F3</sub> &lt; LB<sub>F2</sub> (13 newly proved F<sub>2</sub> walls + 4 Tier-2 SAT/LRAT + 9 prior/coding/re-certified walls) and admit no division-free lift over Z.
      Of 22 F<sub>3</sub> lifting targets tested via sparsity-flip + 3-adic Hensel lifting (rational bound &lt; 4.64e3), <strong>13 schemes</strong> lift cleanly over Z (7), Z[1/2] (5), or Z[1/5] (1), rejecting 234/234 single-entry mutants over exact Q.
      Table 9 reports exact multiplication-to-addition break-even cost ratios &rho;<sub>min</sub> = (A<sub>CSE</sub> &minus; A<sub>SB</sub>) / (M<sub>SB</sub> &minus; r) &isin; [1.87, 14.00] alongside scalar <code>int64_t</code> speedups (0.18&times;&ndash;0.63&times;; unmasked modular C99 kernels below: 0.40&times;&ndash;0.92&times;).
    </div>
    <div class="controls">
      <div class="ctrl-group">
        <label for="l-ring">Coefficient Ring:</label>
        <select id="l-ring">
          <option value="all">All (13)</option>
          <option value="Z">Exact Z (7)</option>
          <option value="Z[1/2]">Dyadic Z[1/2] (5)</option>
          <option value="Z[1/5]">Z[1/5] (1)</option>
        </select>
      </div>
      <span class="count-pill" id="lift-count">13 / 13 schemes</span>
    </div>
    <div class="tbl-wrap">
      <table>
        <thead>
          <tr>
            <th>Scheme</th>
            <th>Ring</th>
            <th class="num">&Delta;</th>
            <th class="num">r / M<sub>SB</sub></th>
            <th class="num">nnz (orig &rarr; lift)</th>
            <th class="num">A<sub>SB</sub> &rarr; A<sub>CSE</sub></th>
            <th class="num">&rho;<sub>min</sub></th>
            <th class="num">Unmasked CPU</th>
            <th>Artifact</th>
          </tr>
        </thead>
        <tbody id="lift-tbody"></tbody>
      </table>
    </div>
  </section>

  <footer>
    <strong>Tooling &amp; Licenses:</strong> Developed by Scientist42 with AI coding assistance under human direction; every claim rests on the machine-checked artifacts linked above.
    Code &amp; manuscript: MIT License (zero GPL-3.0); schemes &amp; data: CC0 1.0 (except <code>MatMul_4x4x4_F2_r47.json</code>, Apache-2.0 AlphaTensor provenance).
    Generated by <a href="__GH_BLOB__paper/build_explorer_html.py" target="_blank" rel="noopener"><code>paper/build_explorer_html.py</code></a>.
  </footer>
</div>

<script>
const GH_BLOB = "__GH_BLOB__";
const DATA = __PAYLOAD_JSON__;

function esc(s) {
  return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
}

function ghLink(rel, label) {
  return '<a href="' + GH_BLOB + encodeURI(rel) + '" target="_blank" rel="noopener">' + esc(label || rel) + '</a>';
}

/* ---------- TABS ---------- */
const tabBtns = Array.from(document.querySelectorAll("nav.tabs button"));
function activateTab(name, updateHash) {
  tabBtns.forEach(b => b.classList.toggle("active", b.dataset.panel === name));
  document.querySelectorAll("section.panel").forEach(p => p.classList.toggle("active", p.id === "panel-" + name));
  if (updateHash) history.replaceState(null, "", "#" + name);
}
tabBtns.forEach(b => b.addEventListener("click", () => activateTab(b.dataset.panel, true)));
if (location.hash && document.getElementById("panel-" + location.hash.slice(1))) {
  activateTab(location.hash.slice(1), false);
}

/* ---------- PANEL 1: L0 BLUEPRINT ---------- */
const LAYER_META = [
  { id: 1, title: "Layer 1 — Sec. 2: Foundations", sub: "Definitions, subspace-cut hierarchy & universal reductions", cols: 3 },
  { id: 2, title: "Layer 2 — Sec. 3: Pure Lean 4 Kernel Suite", sub: "60 comparator-audited headline theorems across 26 targets, 0 Mathlib", cols: 4 },
  { id: 3, title: "Layer 3 — Sec. 4–5: Exact Hybrid Closures", sub: "Pure-Lean reductions + dual-checked solvers & certificates", cols: 4 },
  { id: 4, title: "Layer 4 — Sec. 6: Upper Bounds & Lifting", sub: "Atomic 2->3 flips, Mod-2 obstruction & rho_min cost model", cols: 3 },
];
const nodeById = Object.fromEntries(DATA.blueprint.map(n => [n.id, n]));
let selectedNodeId = "L1_peel";

function renderBlueprint() {
  const container = document.getElementById("bp-layers");
  const sel = nodeById[selectedNodeId];
  const relSet = new Set([selectedNodeId, ...sel.deps, ...sel.feeds]);

  container.innerHTML = LAYER_META.map(layer => {
    const nodes = DATA.blueprint.filter(n => n.layer === layer.id);
    const gridCls = layer.cols === 4 ? "bp-grid-4" : "bp-grid-3";
    const cards = nodes.map(n => {
      const isSel = n.id === selectedNodeId;
      const isRel = !isSel && relSet.has(n.id);
      const isDim = !relSet.has(n.id);
      const cls = "bp-node" + (isSel ? " selected" : "") + (isRel ? " related" : "") + (isDim ? " dimmed" : "");
      return '<button type="button" class="' + cls + '" data-nid="' + n.id + '" ' +
        'style="background:' + n.bg + ';border-color:' + n.accent + ';">' +
        '<div class="bp-node-top">' +
          '<span class="bp-node-title" style="color:' + n.accent + '">' + esc(n.title) + '</span>' +
          '<span class="bp-tag" style="color:' + n.accent + '">' + esc(n.tag) + '</span>' +
        '</div>' +
        '<ul class="bp-lines">' + n.lines.map(l => '<li>' + esc(l) + '</li>').join("") + '</ul>' +
      '</button>';
    }).join("");
    return '<div class="bp-band">' +
      '<div class="bp-band-head">' +
        '<span class="bp-band-title">' + esc(layer.title) + '</span>' +
        '<span class="bp-band-sub">' + esc(layer.sub) + '</span>' +
      '</div>' +
      '<div class="' + gridCls + '">' + cards + '</div>' +
    '</div>';
  }).join("");

  container.querySelectorAll(".bp-node").forEach(el => {
    el.addEventListener("click", () => {
      selectedNodeId = el.dataset.nid;
      renderBlueprint();
    });
  });

  const insp = document.getElementById("bp-inspector");
  const depHtml = sel.deps.length
    ? '<div class="dep-chips">' + sel.deps.map(d => '<button type="button" class="dep-chip" data-jump="' + d + '">&uarr; ' + esc(nodeById[d].title) + '</button>').join("") + '</div>'
    : '<p class="insp-text" style="color:var(--muted)">Foundational layer (no upstream blueprint prerequisites).</p>';
  const feedHtml = sel.feeds.length
    ? '<div class="dep-chips">' + sel.feeds.map(d => '<button type="button" class="dep-chip" data-jump="' + d + '">&darr; ' + esc(nodeById[d].title) + '</button>').join("") + '</div>'
    : '<p class="insp-text" style="color:var(--muted)">Terminal application / synthesis layer.</p>';

  insp.innerHTML =
    '<span class="badge" style="color:' + sel.accent + ';border-color:' + sel.accent + '">' + esc(sel.tier) + '</span>' +
    '<h2>' + esc(sel.title) + '</h2>' +
    '<div class="insp-sec"><div class="insp-label">Formal Statement &amp; Scope</div><p class="insp-text">' + esc(sel.statement) + '</p></div>' +
    '<div class="insp-sec"><div class="insp-label">Proof Intuition</div><p class="insp-text">' + esc(sel.intuition) + '</p></div>' +
    '<div class="insp-sec"><div class="insp-label">Depends On</div>' + depHtml + '</div>' +
    '<div class="insp-sec"><div class="insp-label">Feeds Into</div>' + feedHtml + '</div>' +
    '<div class="insp-sec"><div class="insp-label">L3 Machine-Checked Artifacts</div>' +
      '<ul class="insp-links">' + sel.links.map(([lbl, rel]) => '<li>&rarr; ' + ghLink(rel, lbl) + '</li>').join("") + '</ul>' +
    '</div>';

  insp.querySelectorAll("[data-jump]").forEach(btn => {
    btn.addEventListener("click", () => {
      selectedNodeId = btn.dataset.jump;
      renderBlueprint();
    });
  });
}

/* ---------- PANEL 2: 105-CELL EXPLORER ---------- */
let selectedCellKey = "F3:Cneg6";
let compViewMode = "grid";

function getFilteredCells() {
  const fld = document.getElementById("f-field").value;
  const fam = document.getElementById("f-family").value;
  const st = document.getElementById("f-status").value;
  const q = document.getElementById("f-search").value.trim().toLowerCase();
  return DATA.polynomials.filter(r => {
    if (fld !== "all" && String(r.field) !== fld) return false;
    if (fam !== "all" && r.family !== fam) return false;
    if (st === "exact" && r.status !== "exact") return false;
    if (st === "open" && r.status !== "open") return false;
    if (st === "gap1" && r.gap !== 1) return false;
    if (st === "below" && !r.below_pub) return false;
    if (st === "lean" && !r.tier.startsWith("T1")) return false;
    if (q) {
      const hay = (r.cell + " " + r.lb_kind + " " + r.scheme_file + " " + r.tier).toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });
}

function renderCellInspector(cell) {
  const insp = document.getElementById("cell-inspector");
  if (!cell) {
    insp.innerHTML = '<p class="insp-text" style="color:var(--muted)">No matching cells for current filters.</p>';
    return;
  }
  const stBadge = cell.status === "exact"
    ? '<span class="badge exact">EXACT (Gap = 0)</span>'
    : '<span class="badge open">OPEN (Gap = ' + cell.gap + ')</span>';
  const tierBadge = '<span class="badge lean" style="margin-left:6px">' + esc(cell.tier) + '</span>';
  const pubStr = cell.ub_pub !== null
    ? cell.ub_pub + (cell.below_pub ? ' (strictly improved by -' + (cell.ub_pub - cell.ub) + ')' : ' (matched)')
    : 'not tabulated in prior read';
  insp.innerHTML =
    stBadge + tierBadge +
    '<h2>' + esc(cell.cell) + '</h2>' +
    '<div class="insp-sec"><div class="insp-label">Certified Bounds</div>' +
      '<p class="insp-text mono" style="font-size:15px;font-weight:700;">LB = ' + cell.lb + ' &nbsp;&le;&nbsp; rk &nbsp;&le;&nbsp; UB = ' + cell.ub + '</p>' +
      '<p class="insp-text" style="margin-top:4px;color:var(--muted)">Published UB read: ' + esc(pubStr) + '</p>' +
    '</div>' +
    '<div class="insp-sec"><div class="insp-label">Lower-Bound Proof Provenance</div><p class="insp-text">' + esc(cell.lb_kind) + '</p></div>' +
    '<div class="insp-sec"><div class="insp-label">Verified Explicit Scheme (Tier 4)</div>' +
      '<ul class="insp-links"><li>&rarr; ' + ghLink(cell.scheme_file, cell.scheme_file) + '</li></ul>' +
      '<p class="insp-text" style="margin-top:6px;font-size:12px;color:var(--muted)">Checked via <code>python3 -I verify.py --selftest ' + esc(cell.scheme_file) + '</code> (exact tensor recomputation + 18/18 mutant rejections).</p>' +
    '</div>';
}

function renderCompendium() {
  const rows = getFilteredCells();
  document.getElementById("comp-count").textContent = rows.length + " / 105 cells";
  if (rows.length && !rows.some(r => r.cell === selectedCellKey)) {
    selectedCellKey = rows[0].cell;
  }
  const activeCell = rows.find(r => r.cell === selectedCellKey) || null;
  renderCellInspector(activeCell);

  const gridEl = document.getElementById("comp-grid-view");
  const tblEl = document.getElementById("comp-table-view");
  gridEl.style.display = compViewMode === "grid" ? "block" : "none";
  tblEl.style.display = compViewMode === "table" ? "block" : "none";

  if (compViewMode === "grid") {
    const groups = [
      { field: 2, label: "F_2 Polynomial Cells (" + rows.filter(r => r.field === 2).length + ")" },
      { field: 3, label: "F_3 Polynomial Cells (" + rows.filter(r => r.field === 3).length + ")" },
    ];
    gridEl.innerHTML = groups.map(g => {
      const sub = rows.filter(r => r.field === g.field);
      if (!sub.length) return "";
      const cards = sub.map(r => {
        const stCls = r.status === "exact" ? "st-exact" : (r.gap === 1 ? "st-gap1" : "st-open");
        const leanCls = r.tier.startsWith("T1") ? " lean-ring" : "";
        const selCls = r.cell === selectedCellKey ? " selected" : "";
        const shortName = r.cell.replace(/^F[23]:/, "");
        const bText = r.status === "exact" ? "= " + r.ub : "[" + r.lb + ", " + r.ub + "]";
        return '<button type="button" class="cell-card ' + stCls + leanCls + selCls + '" data-cell="' + esc(r.cell) + '">' +
          '<div class="cell-top">' +
            '<span class="cell-name">' + esc(shortName) + '</span>' +
            (r.below_pub ? '<span class="cell-star" title="Strictly below published UB read">&lt;UB</span>' : '') +
          '</div>' +
          '<div class="cell-bounds">' + esc(bText) + '</div>' +
          '<div class="cell-meta"><span>' + esc(r.tier) + '</span><span>g=' + r.gap + '</span></div>' +
        '</button>';
      }).join("");
      return '<div class="grid-section"><h3>' + esc(g.label) + '</h3><div class="cell-grid">' + cards + '</div></div>';
    }).join("");

    gridEl.querySelectorAll(".cell-card").forEach(btn => {
      btn.addEventListener("click", () => {
        selectedCellKey = btn.dataset.cell;
        renderCompendium();
      });
    });
  } else {
    tblEl.innerHTML = '<div class="tbl-wrap"><table><thead><tr>' +
      '<th>Cell</th><th class="num">LB</th><th class="num">UB</th><th class="num">Gap</th>' +
      '<th class="num">Pub UB</th><th>Tier</th><th>Lower-Bound Method</th><th>Scheme</th>' +
      '</tr></thead><tbody>' +
      rows.map(r => '<tr data-cell="' + esc(r.cell) + '" style="cursor:pointer;' + (r.cell === selectedCellKey ? 'background:#eef2f7;' : '') + '">' +
        '<td class="mono"><strong>' + esc(r.cell) + '</strong></td>' +
        '<td class="num">' + r.lb + '</td>' +
        '<td class="num">' + r.ub + (r.below_pub ? ' *' : '') + '</td>' +
        '<td class="num">' + r.gap + '</td>' +
        '<td class="num">' + (r.ub_pub !== null ? r.ub_pub : '&mdash;') + '</td>' +
        '<td><span class="badge ' + (r.tier.startsWith("T1") ? "lean" : "") + '">' + esc(r.tier) + '</span></td>' +
        '<td>' + esc(r.lb_kind) + '</td>' +
        '<td class="mono">' + ghLink(r.scheme_file, "JSON") + '</td>' +
      '</tr>').join("") +
      '</tbody></table></div>';

    tblEl.querySelectorAll("tbody tr").forEach(tr => {
      tr.addEventListener("click", () => {
        selectedCellKey = tr.dataset.cell;
        renderCompendium();
      });
    });
  }
}

["f-field", "f-family", "f-status", "f-search"].forEach(id => {
  document.getElementById(id).addEventListener("input", renderCompendium);
  document.getElementById(id).addEventListener("change", renderCompendium);
});
document.getElementById("view-grid").addEventListener("click", () => {
  compViewMode = "grid";
  document.getElementById("view-grid").classList.add("active");
  document.getElementById("view-table").classList.remove("active");
  renderCompendium();
});
document.getElementById("view-table").addEventListener("click", () => {
  compViewMode = "table";
  document.getElementById("view-table").classList.add("active");
  document.getElementById("view-grid").classList.remove("active");
  renderCompendium();
});

/* ---------- PANEL 3: TENSORS & LEAN SUITE ---------- */
function renderTensors() {
  const st = document.getElementById("t-status").value;
  const fld = document.getElementById("t-field").value;
  const rows = DATA.tensors.filter(r => {
    if (st !== "all" && r.status !== st) return false;
    if (fld !== "all" && String(r.field) !== fld) return false;
    return true;
  });
  document.getElementById("tensor-count").textContent = rows.length + " / " + DATA.tensors.length + " tensors";
  document.getElementById("tensor-tbody").innerHTML = rows.map(r => {
    const bnd = r.status === "exact" ? "<strong>= " + r.ub + "</strong>" :
      (r.lb !== null ? "[" + r.lb + ", " + r.ub + "]" : "UB " + r.ub);
    const stBadge = r.status === "exact" ? '<span class="badge exact">exact</span>' :
      (r.status === "open" ? '<span class="badge open">gap ' + r.gap + '</span>' : '<span class="badge comp">comp</span>');
    return '<tr>' +
      '<td class="mono"><strong>' + esc(r.label) + '</strong></td>' +
      '<td>' + esc(r.category) + '</td>' +
      '<td class="mono">F_' + r.field + '</td>' +
      '<td class="num">' + bnd + '</td>' +
      '<td>' + stBadge + '</td>' +
      '<td><span class="badge ' + (r.tier.startsWith("T1") ? "lean" : "") + '">' + esc(r.tier) + '</span></td>' +
      '<td>' + esc(r.method) + '</td>' +
      '<td class="mono">' + ghLink(r.scheme_file, "Scheme") + ' &middot; ' + ghLink(r.proof_file, "Proof") + '</td>' +
    '</tr>';
  }).join("");
}
document.getElementById("t-status").addEventListener("change", renderTensors);
document.getElementById("t-field").addEventListener("change", renderTensors);

document.getElementById("lean-tbody").innerHTML = DATA.lean.map(m =>
  '<tr>' +
    '<td class="mono">' + ghLink(m.path, m.name) + '</td>' +
    '<td class="num"><strong>' + m.theorems + '</strong></td>' +
    '<td class="mono">' + esc(m.audit) + '</td>' +
    '<td>' + esc(m.desc) + '</td>' +
  '</tr>'
).join("");

/* ---------- PANEL 4: LIFTING & COST MODEL ---------- */
function renderLifting() {
  const ring = document.getElementById("l-ring").value;
  const rows = DATA.lifting.lifted.filter(r => ring === "all" || r.ring === ring);
  document.getElementById("lift-count").textContent = rows.length + " / " + DATA.lifting.lifted.length + " schemes";
  document.getElementById("lift-tbody").innerHTML = rows.map(r =>
    '<tr>' +
      '<td class="mono"><strong>' + esc(r.problem) + '</strong></td>' +
      '<td class="mono">' + esc(r.ring) + '</td>' +
      '<td class="num">' + r.lcm_denom + '</td>' +
      '<td class="num">' + r.rank + ' / ' + r.sb_mults + '</td>' +
      '<td class="num">' + r.orig_nnz + ' &rarr; <strong>' + r.lifted_nnz + '</strong></td>' +
      '<td class="num">' + r.sb_adds + ' &rarr; ' + r.lifted_cse + '</td>' +
      '<td class="num">' + r.rho_min.toFixed(2) + '</td>' +
      '<td class="num neg">' + r.unmasked_cpu.toFixed(2) + '&times;</td>' +
      '<td class="mono">' + ghLink(r.saved_file, "JSON") + '</td>' +
    '</tr>'
  ).join("");
}
document.getElementById("l-ring").addEventListener("change", renderLifting);

/* Initial render */
renderBlueprint();
renderCompendium();
renderTensors();
renderLifting();
</script>
</body>
</html>
"""


def build_html() -> str:
    payload = {
        "blueprint": build_blueprint_nodes(),
        "polynomials": load_polynomial_rows(),
        "tensors": load_generalized_tensors(),
        "lean": load_lean_modules(),
        "lifting": load_lifting_and_benchmarks(),
    }
    payload_json = json.dumps(payload, separators=(",", ":"), ensure_ascii=True)
    # Prevent closing </script> injection inside JSON payload
    payload_json = payload_json.replace("</", "<\\/")
    html = (
        HTML_TEMPLATE
        .replace("__GH_BLOB__", GH_BLOB)
        .replace("__GH_REPO__", GH_REPO)
        .replace("__PAYLOAD_JSON__", payload_json)
    )
    for bad_prefix in ("/" + "home/", "/" + "Users/"):
        assert bad_prefix not in html, f"Local path leaked into generated HTML: {bad_prefix}"
    return html


def main():
    ap = argparse.ArgumentParser(description="Build static GitHub Pages interactive explorer (docs/index.html).")
    ap.add_argument("--out", type=str, default=str(REPO / "docs/index.html"))
    args = ap.parse_args()
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    html = build_html()
    out_path.write_text(html, encoding="utf-8")
    print(f"Wrote {out_path} ({len(html):,} bytes; 105 polynomials, 31 tensors, 16 Lean groups, 13 lifted schemes)")


if __name__ == "__main__":
    main()
