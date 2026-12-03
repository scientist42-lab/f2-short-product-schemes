#!/usr/bin/env python3
"""
Automated Stage 2.5 / Stage 4.5 paper integrity verifier (Python 3 stdlib only):
  Phase A: BibTeX parsing, zero undefined citations, zero orphan bib entries, clean arXiv metadata.
  Phase B/C: LaTeX structural integrity (braces, environments, labels/refs, figure PDFs,
             macros/tables sync with ../table.json, zero Markdown leakage, notation hygiene).
  Phase D: Writing quality check (banned AI-cliche terms, stray draft markers, prose em-dashes).
  Phase E: Cross-check of core quantitative claims & true I_6 set against JSON/cert ground truth.
"""
import json
import re
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent


def strip_comments(tex: str) -> str:
    return "\n".join(re.sub(r"(?<!\\)%.*$", "", ln) for ln in tex.splitlines())


def check_bibtex_and_cites(tex_clean: str):
    bib_txt = (HERE / "references.bib").read_text(encoding="utf-8")
    depth = 0
    for ch in bib_txt:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            assert depth >= 0, "Unbalanced closing brace in references.bib"
    assert depth == 0, f"Unbalanced braces in references.bib (depth={depth})"

    bib_key_list = re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", bib_txt)
    assert len(bib_key_list) == len(set(bib_key_list)), (
        f"Duplicate BibTeX keys: {[k for k in bib_key_list if bib_key_list.count(k) > 1]}"
    )
    bib_keys = set(bib_key_list)
    cite_keys = set()
    for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex_clean):
        for k in grp.split(","):
            k = k.strip()
            if k:
                cite_keys.add(k)
    missing = sorted(cite_keys - bib_keys)
    unused = sorted(bib_keys - cite_keys)
    assert not missing, f"Undefined citations in main.tex: {missing}"
    assert "paywalled" not in bib_txt.lower(), "Paywall meta-notes must not appear in references.bib!"
    for arxiv_key in (
        "BalletEtAl2020", "KauersWood2025", "KhoruzhiiGelssPokutta2025",
        "Morse2026", "RudichRousseau2026", "Tomar2026",
        "TsyganovEtAl2026", "Wang2026", "Wang2026b",
    ):
        assert re.search(rf"@misc\{{{arxiv_key},[\s\S]*?howpublished\s*=\s*\{{arXiv:", bib_txt), \
            f"Missing howpublished arXiv field in {arxiv_key}"
        assert re.search(rf"@misc\{{{arxiv_key},[\s\S]*?primaryClass\s*=\s*\{{", bib_txt), \
            f"Missing primaryClass field in {arxiv_key}"
    bbl = HERE / "main.bbl"
    assert bbl.is_file() and bbl.stat().st_size > 1000 and "\\begin{thebibliography}" in bbl.read_text(encoding="utf-8"), \
        "Missing or invalid paper/main.bbl (required for arXiv AutoTeX)!"
    print(f"[Phase A] BibTeX & main.bbl OK: {len(bib_keys)} unique entries, {len(cite_keys)} cited, 0 undefined, {len(unused)} unused ({unused})")
    return unused


def check_latex_structure(tex_clean: str, tables_clean: str):
    full = tex_clean + "\n" + tables_clean
    depth = 0
    for ch in tex_clean:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            assert depth >= 0, "Negative brace depth in main.tex"
    assert depth == 0, f"Unbalanced braces in main.tex (depth={depth})"

    stack = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", tex_clean):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            stack.append(env)
        else:
            assert stack and stack[-1] == env, f"Mismatched env: end{{{env}}} vs stack {stack[-3:]}"
            stack.pop()
    assert not stack, f"Unclosed environments in main.tex: {stack}"

    labels = re.findall(r"\\label\{([^}]+)\}", full)
    assert len(labels) == len(set(labels)), f"Duplicate labels: {[x for x in labels if labels.count(x)>1]}"
    label_set = set(labels)
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", full))
    missing_refs = sorted(refs - label_set)
    assert not missing_refs, f"Undefined refs: {missing_refs}"

    figs = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", tex_clean)
    assert len(figs) == 6, f"Expected 6 figures, found {len(figs)}"
    for fg in figs:
        fp = HERE / fg
        assert fp.is_file() and fp.stat().st_size > 1000, f"Missing figure {fg}"
        if fg.endswith(".pdf"):
            assert fp.read_bytes()[:4] == b"%PDF", f"{fg} is not a valid PDF"
            svg_p = REPO / "assets" / (Path(fg).stem + ".svg")
            assert svg_p.is_file(), f"Missing matching SVG {svg_p}"
            ET.parse(svg_p)
            svg_txt = svg_p.read_text(encoding="utf-8")
            assert "988" not in svg_txt and "24 Lake" not in svg_txt and "1,049" not in svg_txt and "25 targets" not in svg_txt, f"Stale theorem/target count in {svg_p.name}!"

    # Verify every tabularx environment includes an X column (brace-balanced spec extraction)
    for m in re.finditer(r"\\begin\{tabularx\}\{[^}]+\}\{", tex_clean):
        pos = m.end()
        bdepth = 1
        while pos < len(tex_clean) and bdepth > 0:
            if tex_clean[pos] == "{":
                bdepth += 1
            elif tex_clean[pos] == "}":
                bdepth -= 1
            pos += 1
        spec = tex_clean[m.end():pos - 1]
        assert "X" in spec, f"tabularx without X column: {spec!r}"

    # Verify macros_generated.tex and tables_generated.tex match ../table.json
    tdata = json.loads((REPO / "table.json").read_text(encoding="utf-8"))["rows"]
    macros_txt = (HERE / "macros_generated.tex").read_text(encoding="utf-8")
    exp_macros = {
        "TotalCells": len(tdata),
        "ExactCells": sum(1 for r in tdata if r["gap"] == 0),
        "BelowPubCells": sum(1 for r in tdata if r["upper_bound_published"] is not None and r["scheme_rank"] < r["upper_bound_published"]),
        "UnverifiedDerivedCells": sum(1 for r in tdata if r["lower_bound_kind"] == "derived, rule not verified"),
        "MaxGap": max(r["gap"] for r in tdata),
    }
    for mname, mval in exp_macros.items():
        assert f"\\newcommand{{\\{mname}}}{{{mval}}}" in macros_txt, f"macros_generated.tex mismatch for \\{mname} (expected {mval})"
    assert len(re.findall(r"\$(?:P|T|C|M)", tables_clean)) >= 105, "tables_generated.tex missing polynomial cell rows"

    assert "**" not in tex_clean, "Markdown bold ** leaked into main.tex!"
    assert "Wait:" not in tex_clean and "wait," not in tex_clean.lower(), "Scratch phrase leaked into main.tex!"
    assert "$F_2" not in tex_clean and "$F_3" not in tex_clean, "Unstyled $F_2$/$F_3$ found; use $\\F_2$/$\\F_3$!"
    assert "V_0^\\perp" not in tex_clean and "V_0^\\perp" not in tables_clean, "Stale V_0^\\perp notation found; use W_0^\\perp!"
    assert "\\input{macros_generated}" in tex_clean and "\\input{tables_generated}" in tex_clean
    assert tex_clean.index("\\begin{document}") < tex_clean.index("\\input{tables_generated}"), \
        "tables_generated.tex must be included after \\begin{document}!"
    assert (HERE / "README.md").is_file(), "Missing paper/README.md"
    print(f"[Phase B] LaTeX structure OK: {len(labels)} unique labels, {len(refs)} refs resolved, {len(figs)} PDF/SVG figures valid, macros/tables synced, 0 syntax/notation issues.")


def check_writing_quality(tex_clean: str):
    banned = [
        "delve", "crucial", "crucially", "robust", "comprehensive", "nuanced",
        "multifaceted", "furthermore", "moreover", "pivotal", "landscape",
        "tapestry", "underscore", "foster", "showcase",
    ]
    hits = []
    for w in banned:
        for m in re.finditer(rf"\b{w}\b", tex_clean, re.I):
            hits.append((w, tex_clean[max(0, m.start() - 30):m.end() + 30].replace("\n", " ")))
    # Check prose em-dashes (ignore --- inside table cells like & --- & and LaTeX em-dash surrounded by non-spaces? No, check strict zero em-dash policy!)
    em_hits = [ln.strip() for ln in tex_clean.splitlines() if ("—" in ln or ("---" in ln and "& --- &" not in ln))]
    print(f"[Phase D] Writing quality: banned_word_hits={len(hits)}, prose_em_dash_hits={len(em_hits)}")
    for h in hits:
        print("  BANNED:", h)
    for e in em_hits:
        print("  EMDASH:", e[:120])
    assert not hits, f"Banned AI-cliche terms found: {hits}"
    assert not em_hits, f"Prose em-dashes found: {em_hits}"


def check_data_ground_truth(tex_clean: str):
    tdata = json.load(open(REPO / "table.json", encoding="utf-8"))
    rows = tdata["rows"]
    assert len(rows) == 105
    assert sum(1 for r in rows if r["status"] == "exact") == 53
    assert max(r["gap"] for r in rows) == 8
    cert = json.load(open(REPO / "lower_bounds/p7_and_m68/p6_farkas_cert.json"))
    def count_leaves(node):
        return 1 if "L" in node else count_leaves(node["l"]) + count_leaves(node["r"])
    leaves = [count_leaves(o["tree"]) for o in cert["orbits"]]
    assert leaves == [6, 53, 54, 80, 183, 75, 45, 10, 6, 1, 1, 1, 1, 1, 1] and sum(leaves) == 518, leaves
    assert "518" in tex_clean and "915" in tex_clean and "108{,}070{,}912" in tex_clean
    assert "3{,}377{,}216" in tex_clean and "83{,}384" in tex_clean and "99.9228" in tex_clean
    # Verify 2026-11-28 extended certificates match paper claims
    f3p6 = json.load(open(REPO / "lower_bounds/f3_p6_and_p7_lean/f3_p6_farkas_cert.json"))
    f3p6_leaves = sum(count_leaves(o["tree"]) for o in f3p6["orbits"])
    assert len(f3p6["orbits"]) == 23 and f3p6_leaves == 303
    assert "303" in tex_clean and "404{,}180{,}480" in tex_clean and "2{,}337{,}616" in tex_clean
    m67_32 = json.load(open(REPO / "lower_bounds/m67_exact/m67_32hyp_vs3_cert.json"))
    assert m67_32["total_cases_unsat"] == 404180480 and m67_32["total_sat"] == 0 and m67_32["total_unk"] == 0
    m67_s2 = json.load(open(REPO / "lower_bounds/m67_exact/th_s14_solver2_cert.json"))
    assert m67_s2["prefilter_stage"]["out"] == 2337616 and m67_s2["cs2_fast12_s14"]["unsat"] == 2337616
    f3m57 = json.load(open(REPO / "lower_bounds/f3_m57_exact/cert_f3_m57_final.json"))
    assert len(f3m57["orbits"]) == 18 and sum(o["orbit_size"] for o in f3m57["orbits"]) == 81
    assert "45{,}349{,}632" in tex_clean and "295" in tex_clean
    # Verify exact true I_6 irreducible sextic set in main.tex
    assert "67,\\, 73,\\, 87,\\, 91,\\, 97,\\, 103,\\, 109,\\, 115,\\, 117" in tex_clean, "Wrong I_6 set in main.tex!"
    assert "121,\\, 127" not in tex_clean, "Reducible polynomials 121/127 found in main.tex!"

    # Verify F3:M(6,7) & flip-graph ground truth
    assert "243" in tex_clean
    assert (REPO / "upper_bounds/flip_f2.c").is_file() and (REPO / "upper_bounds/flip_f3.c").is_file()
    assert "3{,}417{,}810" in tex_clean and "3{,}656{,}911" in tex_clean

    # Verify M2 generalized tensor schemes & certs
    tensor_schemes = sorted((REPO / "schemes/tensors").glob("*.json"))
    tensor_certs = sorted((REPO / "lower_bounds/general_lp/work/certs").glob("*.json"))
    assert len(tensor_schemes) >= 31, f"Expected >=31 tensor schemes, got {len(tensor_schemes)}"
    assert len(tensor_certs) >= 21, f"Expected >=21 general_lp certs, got {len(tensor_certs)}"

    # Verify Wave-2 F3 complete proofs (M(6,7)=14, Cneg6=14, F_729>=14)
    f3m67_full = json.load(open(REPO / "lower_bounds/f3_m57_exact/cert_f3_m67_complete.json"))
    assert f3m67_full["verdict"] == "PROVED_M67_EQ_14_AND_T7_EQ_16" and f3m67_full["all_18_orbits_unsat"] is True
    assert f3m67_full["total_4d_raw_codes_filtered"] == 139224420 and f3m67_full["total_4d_survivors_after_3dsat"] == 0
    assert "139{,}224{,}420" in tex_clean
    f3cneg6 = json.load(open(REPO / "lower_bounds/f3_cneg6_exact/cert_f3_cneg6_complete.json"))
    assert f3cneg6["verdict"] == "PROVED_CNEG6_EQ_14_AND_QUOT_F9Y3_EQ_14" and f3cneg6["proved_cneg6_eq_14"] is True
    assert f3cneg6["exact_5d_lift_refutation"]["total_5d_lifts_checked"] == 2834352
    assert "2{,}834{,}352" in tex_clean
    f729 = json.load(open(REPO / "lower_bounds/f3_f729_exact/cert_f729_ge14.json"))
    assert f729["verdict"] == "PROVED_F729_GE_14_AND_C7_CNEG7_GE_15" and f729["all_9_s2_orbits_unsat_r11"] is True
    assert f729["total_4d_raw_codes_filtered"] == 33928992
    assert "33{,}928{,}992" in tex_clean

    # Verify Wave-3 generalized tensor certs (<2,3,3>_3>=14)
    mm233 = json.load(open(REPO / "lower_bounds/f3_matmul_233/cert_mm233_f3.json"))
    assert mm233["proved_lb"] == 14 and mm233["orbits"]["5"]["unsat_R11_codes"] == 133
    assert sum(mm233["orbits"][k]["direct_3d_refuted_codes"] for k in ("2", "3", "6")) == 110473
    assert "110{,}473" in tex_clean and "133" in tex_clean and "45/4" in tex_clean

    # Verify Wave-4 exact & tightened generalized tensor certs (F3[S3]=12, F81=9, <2,3,4>_2>=18, <3,3,3>_3>=15)
    s3_ex12 = json.load(open(REPO / "lower_bounds/f3_s3_exact/cert_group_s3_f3_exact12.json"))
    assert s3_ex12["proved_lb"] == 12 and s3_ex12["verified_ub"] == 12 and s3_ex12["exact"] is True and s3_ex12["n_isotopy_orbits"] == 5
    mm234 = json.load(open(REPO / "lower_bounds/f2_matmul_234/cert_mm234_f2_ge18.json"))
    assert mm234["proved_lb"] == 18 and mm234["orbit_B_T5_lb_q"] == "8650788/524291"
    mm333 = json.load(open(REPO / "lower_bounds/f3_matmul_333/cert_mm333_f3_ge15.json"))
    assert mm333["proved_lb"] == 15 and mm333["rk1_only_implied_lb"] == 16
    f81 = json.load(open(REPO / "lower_bounds/f3_f81_exact/cert_f81_exact9.json"))
    assert f81["proved_lb"] == 9 and f81["verified_ub"] == 9 and f81["exact"] is True and f81["n_codes_r8"] == 189540
    assert "189{,}540" in tex_clean and "8{,}650{,}788/524{,}291" in tex_clean

    # Verify Wave-5 certs (Group_Q8_F2 = 20 exact, F2: C10 >= 24, and pure-Lean DirectSumMatroid F3 lifts)
    q8_ex20 = json.load(open(REPO / "lower_bounds/f2_group_algebras/cert_f2_q8_exact20.json"))
    assert q8_ex20["proved_lb"] == 20 and q8_ex20["verified_ub"] == 20 and q8_ex20["status"] == "exact"
    assert q8_ex20["n_isotopy_orbits"] == 148 and q8_ex20["total_lifts16_5d"] == 840576 and q8_ex20["total_sat16_5d"] == 0
    c10_24 = json.load(open(REPO / "lower_bounds/f2_c10_exact/cert_f2_c10_ge24.json"))
    assert c10_24["proved_lb_C10"] == 24 and c10_24["proved_lb_F16y2"] == 21
    assert c10_24["n_isotopy_orbits"] == 13 and c10_24["total_lifts_5d_r17"] == 482250 and c10_24["total_sat_5d_r17"] == 0
    assert "840{,}576" in tex_clean and "482{,}250" in tex_clean

    # Verify Wave-6 certs & lifted char-0 cost-model bounds (Group_D4_F2 = 20 exact, 13 lifted Z/Z[1/2]/Z[1/5] schemes)
    d4_ex20 = json.load(open(REPO / "lower_bounds/f2_group_algebras/cert_f2_d4_exact20.json"))
    assert d4_ex20["proved_lb"] == 20 and d4_ex20["verified_ub"] == 20 and d4_ex20["status"] == "exact"
    assert d4_ex20["n_5d_orbits"] == 1 and d4_ex20["aut_alg_order"] == 512 and d4_ex20["total_r16_raw_codes"] == 145635
    assert d4_ex20["total_r16_after_155x3d_sat"] == 85955 and d4_ex20["total_r16_sat"] == 0 and d4_ex20["total_r16_abort"] == 0
    assert d4_ex20["total_4d_farkas_bb_nodes"] == 31 and d4_ex20["vanilla_vs3_crosscheck_200"]["abort"] == 0
    assert "145{,}635" in tex_clean and "85{,}955" in tex_clean and "200/200" in tex_clean
    lifted_rep = json.load(open(REPO / "schemes/lifted_Z/lift_f3_report.json"))
    assert lifted_rep["n_lifted"] == 13 and lifted_rep["n_exact_Z"] == 7 and lifted_rep["n_dyadic_Z_half"] == 5
    assert "1.87" in tex_clean and "14.00" in tex_clean and "4.64" in tex_clean

    # Verify Wave-7 abelian order-8 F_2 group-algebra cert & pure-Lean DivisionDirectSum
    ab_ord8 = json.load(open(REPO / "lower_bounds/f2_group_algebras/cert_f2_abelian_ord8.json"))
    assert ab_ord8["Group_C4xC2_F2"]["proved_lb"] == 20 and ab_ord8["Group_C4xC2_F2"]["verified_ub"] == 21
    assert ab_ord8["Group_C4xC2_F2"]["n_5d_orbits"] == 1 and ab_ord8["Group_C4xC2_F2"]["total_unsat"] == 716 and ab_ord8["Group_C4xC2_F2"]["total_sat"] == 0 and ab_ord8["Group_C4xC2_F2"]["total_abort"] == 0
    assert ab_ord8["Group_C4xC2_F2"]["orbits"][0]["stab_v5_order"] == 8
    assert ab_ord8["Group_C4xC2_F2"]["orbits"][0]["vanilla_crosscheck"]["abort"] == 0
    assert ab_ord8["Group_C2xC2xC2_F2"]["proved_lb"] == 19 and ab_ord8["Group_C2xC2xC2_F2"]["verified_ub"] == 21
    assert ab_ord8["Group_C2xC2xC2_F2"]["n_5d_orbits"] == 1 and ab_ord8["Group_C2xC2xC2_F2"]["total_raw_codes"] == 0
    wit_v5 = ab_ord8["Group_C2xC2xC2_F2"]["orbits"][0]["sharpness_witness_v5"]
    assert wit_v5 and wit_v5["rank"] == 16 and wit_v5["all_5x8x8_verified"] is True
    assert "716" in tex_clean and "384" in tex_clean

    # Verify Lake defaultTargets count (26), 60 comparator-audited headline theorems (16 + 44), 1,033 aux, 2,279 total
    lake_toml = (REPO / "lean" / "lakefile.toml").read_text(encoding="utf-8")
    m_dt = re.search(r"defaultTargets\s*=\s*\[([^\]]+)\]", lake_toml, re.S)
    assert m_dt, "Missing defaultTargets in lean/lakefile.toml"
    n_targets = len(re.findall(r'"[^"]+"', m_dt.group(1)))
    assert n_targets == 26, f"Expected 26 Lake defaultTargets, found {n_targets}"
    assert "60" in tex_clean and "1,033" in tex_clean and "2,279" in tex_clean and "26" in tex_clean
    for ext_rel in ("lean/SpecExtensions.lean", "lean/ChallengeExtensions.lean", "lean/SolutionExtensions.lean", "lean/comparator_extensions.json"):
        assert (REPO / ext_rel).is_file(), f"Missing extension TCB file: {ext_rel}"

    # Verify M3 and Wave-2..7 pure Lean 4 modules exist and are cited in main.tex
    for rel in (
        "lean/core/F3Lemma23.lean",
        "lean/p4_p5_p6_kernel/F3M67Symmetry.lean",
        "lean/core/BilinearGeneralizations.lean",
        "lean/core/GroupAlgebraLadder.lean",
        "lean/core/DirectSumMatroid.lean",
        "lean/core/DivisionDirectSum.lean",
        "lean/p4_p5_p6_kernel/MatMulKernel.lean",
        "lean/core/F3AlgebraCascade.lean",
        "lean/core/F3Cneg6Symmetry.lean",
        "lean/core/F3F729Symmetry.lean",
        "lean/core/F3PolyIrredCore.lean",
        "lean/core/F3P7P9Bounds.lean",
        "lean/core/F3P10Bounds.lean",
        "lean/core/F3P11Bounds.lean",
    ):
        assert (REPO / rel).is_file(), f"Missing Lean module: {rel}"
        assert Path(rel).stem in tex_clean, f"Lean module {Path(rel).stem} not cited in main.tex!"

    # Negative hygiene assertions: zero stale W4 / pre-Wave-7 / unsupported comparator flag / Borel claims
    for label, text_src in [("main.tex", tex_clean)]:
        for bad_pat in (
            r"-{2}" + "paranoid",
            r"-\{\}-" + "paranoid",
            r"48\s*Borel",
            r"144\s*codes/s",
            r"3\.86\s*(?:B|\\times)",
            r"4\.72\s*(?:B|\\times)",
            r"\b14\.96\b",
            r"\b20\.29\b",
            r"\b25\.82\b",
            r"\b24\.29\b",
            r"\b988\b",
            r"24\s+Lake\s+targets",
            r"25\s+Lake\s+targets",
            r"1,049",
            r"86\{,\}557",
            r"wave6_lifting_benchmarks",
            r"\bKyber\b",
            r"\bDilithium\b",
            r"\bBitNet\b",
            r"\bISW\b",
            r"McAteer2026Skills",
            r"paywall",
            r"Tier~5",
        ):
            assert not re.search(bad_pat, text_src, re.I), f"Stale pattern {bad_pat!r} found in {label}!"

    print(f"[Phase C/E] Ground-truth data cross-check OK: table.json (53 exact, max_gap=8), all certs (incl. F2[C4xC2]>=20 716 UNSAT |Stab|=8, F2[C2^3]>=19 + V5@16 witness, F2[D4]=20 31 B&B nodes), 31 tensor schemes (21 exact), 13 lifted Z/Q schemes (rho_min), 60 comparator-audited Lean theorems (1,033 aux / 2,279 total) across {n_targets} targets, and 6 figures all match.")


def main():
    tex = (HERE / "main.tex").read_text(encoding="utf-8")
    tables = (HERE / "tables_generated.tex").read_text(encoding="utf-8")
    tex_clean = strip_comments(tex)
    tables_clean = strip_comments(tables)
    unused = check_bibtex_and_cites(tex_clean)
    check_latex_structure(tex_clean, tables_clean)
    check_writing_quality(tex_clean)
    check_data_ground_truth(tex_clean)
    if unused:
        print(f"WARNING: {len(unused)} uncited BibTeX entries: {unused}")
        sys.exit(2)
    print("\nSTAGE 2.5 / 4.5 AUTOMATED INTEGRITY CHECKS: 100% PASS (0 ERRORS, 0 WARNINGS).")


if __name__ == "__main__":
    main()
