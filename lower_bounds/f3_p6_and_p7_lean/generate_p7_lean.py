#!/usr/bin/env python3
"""
Generate pure Lean-4 certificate modules for F_2: rk(P_7) >= 20:
  - lean/p4_p5_p6_kernel/P7CertData1.lean  (Stage-1 rows + depth-split subtrees + trunk)
  - lean/p4_p5_p6_kernel/P7CertData2.lean  (Stage-2 13 orbit v-branching trees)
  - lean/p4_p5_p6_kernel/P7Kernel.lean     (Main theorem P7_no_scheme_19 & P7_no_scheme_19_fixed)
  - lean/p4_p5_p6_kernel/P7Controls.lean   (Positive control F2_P7_r22 + 3 bug-injection negative controls)

ZERO native_decide, ZERO sorry, ZERO Mathlib!
"""
import json
from pathlib import Path
import os
import sys

CERT_PATH = str(Path(__file__).resolve().parent / "p7_farkas_cert.json")
POS_PATH = str(Path(__file__).resolve().parents[2] / "schemes/F2/P7_r22.json")
LEAN_DIR = str(Path(__file__).resolve().parents[2] / "lean/p4_p5_p6_kernel")

def fmt_nat_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"

def fmt_pair_list(ps):
    return "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"

def fmt_s1_row(r):
    k = r["kind"]
    rhs = r["rhs"]
    if k == 1:
        return f"S1Row.k1 {rhs} {r['a_idx']}"
    elif k == 2:
        a1, a2, a3 = r["plane"]
        return f"S1Row.k2 {rhs} {a1} {a2} {a3}"
    elif k == 3:
        a1, a2, a3 = r["plane"]
        return f"S1Row.k3 {rhs} {a1} {a2} {a3} {fmt_pair_list(r['picks'])} {fmt_nat_list(r['R'])}"
    elif k == 4:
        c1, c2, c3 = r["dual_cosets"]
        return f"S1Row.k4 {rhs} {c1} {c2} {c3}"
    elif k in (6, 7):
        return f"S1Row.k67 {rhs} {fmt_nat_list(r['slices'])} {r['dcap']} {fmt_pair_list(r['picks'])} {fmt_nat_list(r['R'])}"
    elif k == 8:
        grps = "[" + ", ".join(fmt_nat_list(g) for g in r["groups"]) + "]"
        decs = "[" + ", ".join("[" + ", ".join(fmt_nat_list(p) for p in d) + "]" for d in r["decomps"]) + "]"
        return f"S1Row.k8 {rhs} {r['a0']} {grps} {r['need']} {fmt_nat_list(r['psis'])} {fmt_nat_list(r['v_masks'])} {decs}"
    else:
        raise ValueError(f"Unknown kind {k}")

def count_s1_nodes(nd):
    if "L" in nd or "S" in nd:
        return 1
    return 1 + count_s1_nodes(nd["l"]) + count_s1_nodes(nd["r"])

def split_s1_tree(nd, lo, hi, target=250, subs=None):
    """Replace subtrees of size <= target with S1Tree.sub idx; collect (lo, hi, nd) in subs."""
    if subs is None:
        subs = []
    n = count_s1_nodes(nd)
    if n <= target or "L" in nd or "S" in nd:
        idx = len(subs)
        subs.append((lo[:], hi[:], nd))
        return {"SUB": idx}, subs
    v, s = nd["v"], nd["s"]
    hiL = hi[:]; hiL[v] = s
    loR = lo[:]; loR[v] = s + 1
    l_tr, subs = split_s1_tree(nd["l"], lo, hiL, target, subs)
    r_tr, subs = split_s1_tree(nd["r"], loR, hi, target, subs)
    return {"v": v, "s": s, "l": l_tr, "r": r_tr}, subs

def fmt_s1_tree(nd):
    if "SUB" in nd:
        return f"S1Tree.sub {nd['SUB']}"
    if "L" in nd:
        ys = fmt_pair_list(nd["y"])
        return f"S1Tree.farkas {nd['L']} {ys}"
    if "S" in nd:
        orb_id, g_idx = nd["ref"]
        return f"S1Tree.sol {fmt_nat_list(nd['S'])} {orb_id} {g_idx}"
    return f"S1Tree.branch {nd['v']} {nd['s']} ({fmt_s1_tree(nd['l'])}) ({fmt_s1_tree(nd['r'])})"

def fmt_prune_wit(pw):
    return f"⟨{fmt_nat_list(pw['e'])}, {fmt_nat_list(pw['c'])}, {fmt_nat_list(pw['a'])}, {fmt_nat_list(pw['b'])}⟩"

def fmt_s2_tree(nd):
    assert "D" not in nd, "Expected 0 dead leaves in P7 Stage-2 cert!"
    ps = "[" + ", ".join(fmt_prune_wit(pw) for pw in nd["p"]) + "]"
    chs = "[" + ", ".join(f"({cv}, {fmt_s2_tree(ch)})" for cv, ch in nd["ch"]) + "]"
    return f"S2Tree.branch {nd['t']} {nd['u']} {nd['lo']} {ps} {chs}"

def main():
    cert = json.load(open(CERT_PATH))
    rows = cert["stage1"]["rows"]
    nr = len(rows)
    orbits = sorted(cert["stage2"]["orbits"], key=lambda o: o["id"])
    assert [o["id"] for o in orbits] == list(range(len(orbits)))
    n_orb = len(orbits)

    # Split Stage-1 tree into small subtrees (max 250 nodes each -> fast Lean checking!)
    trunk, subs = split_s1_tree(cert["stage1"]["tree"], [0] * 31, [19] * 31, target=250)
    n_sub = len(subs)
    print(f"Generating P7 Lean files: nr={nr}, n_sub={n_sub}, n_orb={n_orb}, max_sub={max(count_s1_nodes(s[2]) for s in subs)}")

    # Chunk rows by 32 (matching getChunk ... 32!)
    chunks = [rows[i:i+32] for i in range(0, nr, 32)]

    # --- 1. P7CertData1.lean ---
    lines1 = [
        "import P7Core",
        "",
        "/-! # Stage-1 Certificate Data for `P7 >= 20` (auto-generated from `p7_farkas_cert.json`) -/",
        "",
        "open P7Kernel",
        "",
        "namespace P7CertData1",
        "",
        f"def nr : Nat := {nr}",
        "",
    ]
    for ci, ch in enumerate(chunks):
        lines1.append(f"def rowChunk_{ci} : List S1Row := [")
        for ri, r in enumerate(ch):
            comma = "," if ri + 1 < len(ch) else ""
            lines1.append(f"  {fmt_s1_row(r)}{comma}")
        lines1.append("]")
        lines1.append("")
    lines1.append("def rowChunks : List (List S1Row) := [" + ", ".join(f"rowChunk_{ci}" for ci in range(len(chunks))) + "]")
    lines1.append("")
    lines1.append("def orbXs : List (List Nat) := [")
    for oi, o in enumerate(orbits):
        comma = "," if oi + 1 < n_orb else ""
        lines1.append(f"  {fmt_nat_list(o['x'])}{comma}")
    lines1.append("]")
    lines1.append("")
    lines1.append("def subBoxes : List (List Nat × List Nat) := [")
    for si, (lo, hi, _) in enumerate(subs):
        comma = "," if si + 1 < n_sub else ""
        lines1.append(f"  ({fmt_nat_list(lo)}, {fmt_nat_list(hi)}){comma}")
    lines1.append("]")
    lines1.append("")
    lines1.append(f"def trunk : S1Tree := {fmt_s1_tree(trunk)}")
    lines1.append("")
    for si, (_, _, snd) in enumerate(subs):
        lines1.append(f"def subTree_{si} : S1Tree := {fmt_s1_tree(snd)}")
    lines1.append("")
    lines1.append("def subTrees : List S1Tree := [" + ", ".join(f"subTree_{si}" for si in range(n_sub)) + "]")
    lines1.append("")
    lines1.append("end P7CertData1")
    with open(os.path.join(LEAN_DIR, "P7CertData1.lean"), "w") as f:
        f.write("\n".join(lines1) + "\n")

    # --- 2. P7CertData2.lean (split large subtrees bottom-up so every def stays shallow!) ---
    def s2_size(nd):
        return 1 + sum(s2_size(ch) for _, ch in nd["ch"])

    def emit_s2_split(nd, prefix, defs_out):
        assert "D" not in nd, "Expected 0 dead leaves in P7 Stage-2 cert!"
        ch_strs = []
        for idx, (val, ch) in enumerate(nd["ch"]):
            if s2_size(ch) >= 4:
                cname = f"{prefix}_{idx}"
                cexpr = emit_s2_split(ch, cname, defs_out)
                defs_out.append(f"private def {cname} : S2Tree := {cexpr}")
                ch_strs.append(f"({val}, {cname})")
            else:
                ch_strs.append(f"({val}, {fmt_s2_tree(ch)})")
        prunes = ", ".join(fmt_prune_wit(p) for p in nd["p"])
        return f"S2Tree.branch {nd['t']} {nd['u']} {nd['lo']} [{prunes}] [{', '.join(ch_strs)}]"

    lines2 = [
        "import P7Core",
        "",
        "set_option maxRecDepth 8000",
        "set_option maxHeartbeats 8000000",
        "",
        "/-! # Stage-2 Certificate Data for `P7 >= 20` (13 Canonical Orbits, 0 Dead Leaves) -/",
        "",
        "open P7Kernel",
        "",
        "namespace P7CertData2",
        "",
        "def orbUs : List (List Nat) := [",
    ]
    for oi, o in enumerate(orbits):
        comma = "," if oi + 1 < n_orb else ""
        lines2.append(f"  {fmt_nat_list(o['u'])}{comma}")
    lines2.append("]")
    lines2.append("")
    for oi, o in enumerate(orbits):
        sub_defs = []
        root_expr = emit_s2_split(o["tree"], f"s2Sub_{oi}", sub_defs)
        lines2.extend(sub_defs)
        lines2.append(f"def s2Tree_{oi} : S2Tree := {root_expr}")
        lines2.append("")
    lines2.append("def s2Trees : List S2Tree := [" + ", ".join(f"s2Tree_{oi}" for oi in range(n_orb)) + "]")
    lines2.append("")
    lines2.append("end P7CertData2")
    with open(os.path.join(LEAN_DIR, "P7CertData2.lean"), "w") as f:
        f.write("\n".join(lines2) + "\n")

    # --- 3. Parallel P7 check modules (`P7CheckS1`, `P7CheckS2A..D`) + thin `P7Kernel.lean` ---
    s1_lines = [
        "import P7Core",
        "import P7CertData1",
        "",
        "set_option maxRecDepth 8000",
        "set_option maxHeartbeats 16000000",
        "",
        "open Meaning P4Kernel P6Kernel P7Kernel P7CertData1",
        "",
        "namespace P7Kernel",
        "",
        "def rowColsP7 : List (List (Nat × List Nat)) := buildS1RowCols rowChunks",
        "",
        "theorem chk_rows_idx :",
        "    ∀ r : Fin nr, (r.val / 32 < rowChunks.length) ∧ (r.val % 32 < (rowChunks.getD (r.val / 32) []).length) := by",
        "  decide",
        "",
    ]
    for ci in range(len(chunks)):
        s1_lines.append(f"private theorem chk_rowChunk_{ci} : rowChunk_{ci}.all checkS1Row = true := by decide")
    s1_lines.append("")
    s1_lines.append("theorem chk_rows_ok : ∀ ch ∈ rowChunks, ∀ row ∈ ch, checkS1Row row = true := by")
    s1_lines.append("  intro ch hch row hrow")
    s1_lines.append("  simp only [rowChunks, List.mem_cons, List.not_mem_nil, or_false] at hch")
    if len(chunks) == 1:
        s1_lines.append("  subst hch; exact List.all_eq_true.mp chk_rowChunk_0 row hrow")
    else:
        cases_pat = " | ".join(["rfl"] * len(chunks))
        s1_lines.append(f"  rcases hch with {cases_pat}")
        for ci in range(len(chunks)):
            s1_lines.append(f"  · exact List.all_eq_true.mp chk_rowChunk_{ci} row hrow")
    s1_lines.append("")
    s1_lines.append("theorem chk_trunk :")
    s1_lines.append("    checkS1Tree 19 nr rowColsP7 orbXs subBoxes (List.replicate 31 0) (List.replicate 31 19) trunk = true := by")
    s1_lines.append("  decide")
    s1_lines.append("")
    for si in range(n_sub):
        s1_lines.append(f"private theorem chk_sub_{si} :")
        s1_lines.append(f"    let box := subBoxes.getD {si} ([], [])")
        s1_lines.append(f"    box.1.length = 31 ∧ box.2.length = 31 ∧")
        s1_lines.append(f"    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_{si} = true := by")
        s1_lines.append("  decide")
    s1_lines.append("")
    s1_lines.append("theorem chk_subs_ok : ∀ idx, idx < subBoxes.length →")
    s1_lines.append("    let box := subBoxes.getD idx ([], [])")
    s1_lines.append("    box.1.length = 31 ∧ box.2.length = 31 ∧")
    s1_lines.append("    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 (subTrees.getD idx (S1Tree.sub 0)) = true := by")
    s1_lines.append("  intro idx hidx")
    s1_lines.append("  match idx, hidx with")
    for si in range(n_sub):
        s1_lines.append(f"  | {si}, _ => exact chk_sub_{si}")
    s1_lines.append(f"  | _ + {n_sub}, h => exact False.elim (by simp [subBoxes] at h; omega)")
    s1_lines.append("")
    s1_lines.append("end P7Kernel")
    with open(os.path.join(LEAN_DIR, "P7CheckS1.lean"), "w") as f:
        f.write("\n".join(s1_lines) + "\n")

    s2_groups = [
        ("P7CheckS2A", [0, 1, 2, 3]),
        ("P7CheckS2B", [4, 5, 6, 7]),
        ("P7CheckS2C", [8, 9, 10]),
        ("P7CheckS2D", [11, 12]),
    ]
    for mname, oids in s2_groups:
        glines = [
            "import P7Core",
            "import P7CertData1",
            "import P7CertData2",
            "",
            "set_option maxRecDepth 8000",
            "set_option maxHeartbeats 16000000",
            "",
            "open Meaning P4Kernel P6Kernel P7Kernel P7CertData1 P7CertData2",
            "",
            "namespace P7Kernel",
            "",
        ]
        for oi in oids:
            glines.append(f"theorem chk_s2_{oi} :")
            glines.append(f"    orbUs.getD {oi} [] = expandHist (orbXs.getD {oi} []) ∧")
            glines.append(f"    (orbUs.getD {oi} []).length = 19 ∧")
            glines.append(f"    checkS2Tree (orbUs.getD {oi} []) (List.replicate 19 none) s2Tree_{oi} = true := by")
            glines.append("  decide")
            glines.append("")
        glines.append("end P7Kernel")
        with open(os.path.join(LEAN_DIR, f"{mname}.lean"), "w") as f:
            f.write("\n".join(glines) + "\n")

    lines3 = [
        "import Spec",
        "import P7Core",
        "import P7CertData1",
        "import P7CertData2",
        "import P7CheckS1",
        "import P7CheckS2A",
        "import P7CheckS2B",
        "import P7CheckS2C",
        "import P7CheckS2D",
        "",
        "set_option maxRecDepth 8000",
        "set_option maxHeartbeats 4000000",
        "",
        "/-!",
        "# Pure Lean-4 Kernel Proof of `F_2: rk(P_7) >= 20` (`P7Kernel`)",
        "",
        "ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms, ZERO Mathlib.",
        "-/",
        "",
        "open Meaning F2Schemata P4Kernel P6Kernel P7Kernel P7CertData1 P7CertData2",
        "",
        "namespace P7Kernel",
        "",
        "private theorem chk_s2_ok : ∀ oid, oid < orbXs.length →",
        "    orbUs.getD oid [] = expandHist (orbXs.getD oid []) ∧",
        "    (orbUs.getD oid []).length = 19 ∧",
        "    checkS2Tree (orbUs.getD oid []) (List.replicate 19 none) (s2Trees.getD oid (S2Tree.branch 0 0 0 [] [])) = true := by",
        "  intro oid hoid",
        "  match oid, hoid with",
    ]
    for oi in range(n_orb):
        lines3.append(f"  | {oi}, _ => exact chk_s2_{oi}")
    lines3.append(f"  | _ + {n_orb}, h => exact False.elim (by simp [orbXs] at h; omega)")
    lines3.append("")
    lines3.extend([
        "/-- MAIN THEOREM (fixed rank 19): No rank-19 bilinear scheme computes `P 7` over F_2. -/",
        "theorem P7_no_scheme_19_fixed",
        "    (u v : Fin 19 → Fin 7 → Bool) (w : Fin 19 → Fin 13 → Bool)",
        "    (h : IsScheme3 (P 7) 19 u v w) : False :=",
        "  P7_no_scheme_19_of_cert nr rowChunks orbXs orbUs subBoxes trunk subTrees s2Trees",
        "    (fun r hr => chk_rows_idx ⟨r, hr⟩)",
        "    chk_rows_ok chk_trunk (by decide) chk_subs_ok (by decide) chk_s2_ok h",
        "",
        "/-- MAIN THEOREM (frozen `Meaning.IsScheme` / `Spec.PolyFullF2` interface): `¬ IsScheme (PolyFullF2 7) 19 u v w`. -/",
        "theorem P7_no_scheme_19_isScheme",
        "    (u v : Fin 19 → Fin 7 → Bool) (w : Fin 19 → Fin 13 → Bool) :",
        "    ¬ IsScheme (PolyFullF2 7) 19 u v w := fun h =>",
        "  P7_no_scheme_19_fixed u v w ((isScheme_iff (P 7) 19 u v w).mp h)",
        "",
        "/-- MAIN THEOREM (all ranks r <= 19): `rk_{F_2}(P_7) >= 20`. -/",
        "theorem P7_no_scheme_19 (r : Nat) (hr : r ≤ 19)",
        "    (u v : Fin r → Fin 7 → Bool) (w : Fin r → Fin 13 → Bool)",
        "    (h : IsScheme3 (P 7) r u v w) : False := by",
        "  obtain ⟨u', v', w', h19⟩ := IsScheme3_pad h hr",
        "  exact P7_no_scheme_19_fixed u' v' w' h19",
        "",
        "end P7Kernel",
        "",
        "#print axioms P7Kernel.P7_no_scheme_19",
        "#print axioms P7Kernel.P7_no_scheme_19_fixed",
        "#print axioms P7Kernel.P7_no_scheme_19_isScheme",
    ])
    with open(os.path.join(LEAN_DIR, "P7Kernel.lean"), "w") as f:
        f.write("\n".join(lines3) + "\n")

    # --- 4. P7Controls.lean ---
    pos = json.load(open(POS_PATH))
    us = [sum((bit << i) for i, bit in enumerate(vec)) for vec in pos["u"]]
    vs = [sum((bit << i) for i, bit in enumerate(vec)) for vec in pos["v"]]
    ws = [sum((bit << i) for i, bit in enumerate(vec)) for vec in pos["w"]]
    assert len(us) == 22 and len(vs) == 22 and len(ws) == 22

    lines4 = [
        "import Spec",
        "import P7Kernel",
        "",
        "set_option maxRecDepth 8000",
        "set_option maxHeartbeats 8000000",
        "",
        "/-!",
        "# Positive & Negative Controls for `P7` (`P7Controls`)",
        "",
        "1. Positive control: explicit rank-22 scheme `F2_P7_r22` is a valid `IsScheme (PolyFullF2 7) 22`.",
        "2. Negative control 1: flipping 1 bit of `F2_P7_r22` fails `IsScheme3 (P 7) 22`.",
        "3. Negative control 2: corrupting Stage-1 row RHS fails `checkS1Row`.",
        "4. Negative control 3: sharpness check — Stage-1 subtree 0 FAILS at `S_lim = 20`.",
        "-/",
        "",
        "open Meaning F2Schemata P4Kernel P7Kernel P7CertData1",
        "",
        "namespace P7Controls",
        "",
        f"def p7_r22_u_list : List Nat := {fmt_nat_list(us)}",
        f"def p7_r22_v_list : List Nat := {fmt_nat_list(vs)}",
        f"def p7_r22_w_list : List Nat := {fmt_nat_list(ws)}",
        "",
        "def p7_r22_u : Fin 22 → Fin 7 → Bool := fun t => vec7 (p7_r22_u_list.getD t.val 0)",
        "def p7_r22_v : Fin 22 → Fin 7 → Bool := fun t => vec7 (p7_r22_v_list.getD t.val 0)",
        "def p7_r22_w : Fin 22 → Fin 13 → Bool := fun t => vec13 (p7_r22_w_list.getD t.val 0)",
        "",
        "theorem P7_r22_valid : IsScheme3 (P 7) 22 p7_r22_u p7_r22_v p7_r22_w := by",
        "  intro i j k; revert i j k; decide",
        "",
        "theorem P7_r22_isScheme : IsScheme (PolyFullF2 7) 22 p7_r22_u p7_r22_v p7_r22_w :=",
        "  (isScheme_iff (P 7) 22 p7_r22_u p7_r22_v p7_r22_w).mpr P7_r22_valid",
        "",
        "theorem P7_r22_exists : ∃ (u v : Fin 22 → Fin 7 → Bool) (w : Fin 22 → Fin 13 → Bool),",
        "    IsScheme (PolyFullF2 7) 22 u v w :=",
        "  ⟨p7_r22_u, p7_r22_v, p7_r22_w, P7_r22_isScheme⟩",
        "",
        "def p7_r22_u_bad : Fin 22 → Fin 7 → Bool := fun t i =>",
        "  if t.val == 0 && i.val == 0 then !p7_r22_u t i else p7_r22_u t i",
        "",
        "theorem P7_r22_corrupted_fails : ¬ IsScheme3 (P 7) 22 p7_r22_u_bad p7_r22_v p7_r22_w := by",
        "  intro h",
        "  have hbad : ∃ (i j : Fin 7) (k : Fin 13),",
        "      lx (List.finRange 22) (fun t => p7_r22_u_bad t i && p7_r22_v t j && p7_r22_w t k) ≠ P 7 i j k := by",
        "    decide",
        "  obtain ⟨i, j, k, hne⟩ := hbad",
        "  exact hne (h i j k)",
        "",
        "theorem neg_ctrl_s1_row_corrupted : checkS1Row (S1Row.k1 13 0) = false := by decide",
        "",
        "theorem neg_ctrl_s1_slim20_fails :",
        "    checkS1Tree 20 nr rowColsP7 orbXs [] (subBoxes.getD 0 ([], [])).1 (subBoxes.getD 0 ([], [])).2 subTree_0 = false := by",
        "  decide",
        "",
        "end P7Controls",
        "",
        "#print axioms P7Controls.P7_r22_valid",
        "#print axioms P7Controls.P7_r22_isScheme",
        "#print axioms P7Controls.P7_r22_corrupted_fails",
        "#print axioms P7Controls.neg_ctrl_s1_row_corrupted",
        "#print axioms P7Controls.neg_ctrl_s1_slim20_fails",
    ]
    with open(os.path.join(LEAN_DIR, "P7Controls.lean"), "w") as f:
        f.write("\n".join(lines4) + "\n")

    print("Wrote P7CertData1, P7CertData2, P7CheckS1, P7CheckS2A..D, P7Kernel, P7Controls successfully!")

if __name__ == "__main__":
    main()
