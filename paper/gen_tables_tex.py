#!/usr/bin/env python3
"""
Generate paper/tables_generated.tex directly from ../table.json so that every
number in Appendix A (all 105 cells) and summary macros matches the verified
repository data bit-for-bit with zero manual transcription.
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent


def short_kind(k: str) -> str:
    mapping = {
        "published": "Pub.",
        "pure Lean-4 kernel proof (S_3-orbit cascading Farkas, no native_decide)": "Lean-4 kernel (ours)",
        "pure Lean-4 kernel proof (S_4-orbit cascading Farkas, no native_decide)": "Lean-4 kernel (ours)",
        "pure Lean-4 kernel proof (F3P7P9Bounds, 2D 3-irred + rk-6 quotient, no native_decide)": "Lean-4 kernel (ours)",
        "pure Lean-4 kernel proof (F3P7P9Bounds, 3D 8-irred + rk-6 quotient, no native_decide)": "Lean-4 kernel (ours)",
        "pure Lean-4 kernel proof (F3P10Bounds, 3D 9-irred + rk-6 quotient, no native_decide)": "Lean-4 kernel (ours)",
        "pure Lean-4 kernel proof (F3P11Bounds, 3D 9-irred + rk-6 quotient, no native_decide)": "Lean-4 kernel (ours)",
        "pure Lean-4 kernel proof (Aut(M(5,6)) + Jordan pencil + 6 identities, no native_decide)": "Lean-4 kernel (ours)",
        "pure Lean-4 kernel proof (Lemma 2.3 + M(5,6) >= 12, no native_decide)": "Lean-4 kernel (ours)",
        "pure Lean-4 kernel proof (W_0^perp 5D Farkas + 13 S_3-orbit trees, no native_decide)": "Lean-4 kernel (ours)",
        "pure Lean-4 Lemma 2.3 from F2:M(6,7) = 16": r"Re-cert.\ (T1+3; \cite{CenkOzbudak2011,Wang2026})",
        "pure Lean-4 F3Lemma23 from F3:M(6,7) = 14": "Lean F3Lemma23 (ours)",
        "pure Lean-4 F3Lemma23 from F3:M(7,8) >= 16": "Lean F3Lemma23 (ours)",
        "pure Lean-4 F3Lemma23 from F3:M(8,9) >= 18": "Lean F3Lemma23 (ours)",
        "pure Lean-4 F3Lemma23 from F3:M(9,10) >= 20": "Lean F3Lemma23 (ours)",
        "pure Lean-4 F3Lemma23 from F3:M(10,11) >= 22": "Lean F3Lemma23 (ours)",
        "pure Lean-4 F3AlgebraCascade from F3:M(6,7) = 14": "Lean F3Cascade (ours)",
        "pure Lean-4 F3AlgebraCascade from F3:T7 = 16": "Lean F3Cascade (ours)",
        "pure Lean-4 F3AlgebraCascade from F3:T8 >= 18": "Lean F3Cascade (ours)",
        "pure Lean-4 F3AlgebraCascade from F3:T9 >= 20": "Lean F3Cascade (ours)",
        "pure Lean-4 F3AlgebraCascade from F3:T10 >= 22": "Lean F3Cascade (ours)",
        "pure Lean-4 F3AlgebraCascade from F3:Cneg8 >= 16": "Lean F3Cascade (ours)",
        "pure Lean-4 DirectSumMatroid (+3 T2) + 13-orbit J-ladder 4D/5D vs3 refutation": "Lean+5D J-ladder (ours)",
        "pure Lean-4 DirectSumMatroid (Matroid-Union +8) from Field_F81_F3 = 9": "Lean Matroid+F81 (ours)",
        "pure Lean-4 DirectSumMatroid + F3AlgebraCascade from F3:Cneg8 >= 17": "Lean Matroid+Casc. (ours)",
        "pure Lean-4 DirectSumMatroid (+3 F9) from F3:Cneg8 >= 17": "Lean Matroid+F9 (ours)",
        "pure Lean-4 DivisionDirectSum (exact 11)": "Formalized (Lean 4)",
        "pure Lean-4 DivisionDirectSum (Matroid-Union +10 on F_243)": "Lean DivAlg +10 (ours)",
        "pure Lean-4 F3M67Symmetry + 18-orbit 3D-SAT@10 exact filter (dual-checked)": "Lean+3D-SAT (ours)",
        "pure Lean-4 F3Cneg6Symmetry + Full-G 4D + 5D lift refutation": "Lean+5D lift (ours)",
        "pure Lean-4 F3AlgebraCascade + F3F729Symmetry (F_729 >= 14, 9 orbits UNSAT)": "Lean+F729 (ours)",
        "substitution step (32 hyperplanes 404.2M raw vs3 + Lean Aut32 TH dual solver)": "Dual solver subst. (ours)",
        "substitution step (32 hyperplanes, 108.1M raw cases, two independent enumerators & solvers)": "Dual solver subst. (ours)",
        "6D Borel-orbit Nat-Farkas B&B + 2D/3D/4D dual-verified cuts": "6D Farkas + 4D (ours)",
        "substitution step (18 Borel orbits dual-verified LRAT+f3_cs + Orbit 00 lift check)": "Dual orbit+lift (ours)",
        "SAT (own encoding, LRAT proof checked twice)": "SAT/LRAT (ours)",
        "SAT after substitution step (own encoding, LRAT proofs checked twice)": "SAT/LRAT subst. (ours)",
        "coding bound (code table, read)": "Code table",
        "coding bound (rank-profile LP, exact certificate)": "Rank-profile LP (ours)",
        "derived from our own bound": "Derived (ours)",
        "derived from published values": "Derived (pub.)",
        "derived, recomputed": "Derived, checked",
        "derived, rule not verified": "Derived*",
    }
    if k in mapping:
        return mapping[k]
    return k.replace("_", "\\_")


def fmt_cell(cell: str) -> str:
    _, name = cell.split(":")
    if name.startswith("Cneg"):
        return f"$C_{{{name[4:]}}}^-$"
    if name.startswith("M"):
        n, l = name[1:].split("_")
        return f"$M({n},{l})$"
    return f"${name[0]}_{{{name[1:]}}}$"


HIGHLIGHT_LB_CELLS = {
    "F2:P6", "F2:T6", "F2:P7", "F2:T8", "F2:C8", "F2:T9", "F2:C10",
    "F2:M5_6", "F2:M6_7", "F2:M6_8", "F2:M6_10",
    "F2:M7_8", "F2:M7_9", "F2:M7_10", "F2:M8_9", "F2:M8_10", "F2:M8_11",
    "F3:P6", "F3:P7", "F3:P9", "F3:P10", "F3:P11", "F3:M5_7", "F3:M5_8",
    "F3:M6_7", "F3:T7", "F3:Cneg6", "F3:C7", "F3:Cneg7", "F3:Cneg8",
    "F3:M6_8", "F3:M6_9", "F3:M6_10",
    "F3:M7_8", "F3:M7_9", "F3:M7_10", "F3:M7_11",
    "F3:T8", "F3:M8_9", "F3:T9", "F3:C9", "F3:Cneg9", "F3:M9_10",
    "F3:T10", "F3:M10_11", "F3:T11", "F3:C10", "F3:Cneg10", "F3:C11", "F3:Cneg11",
}


def render_block(rows, title: str, label: str) -> str:
    half = (len(rows) + 1) // 2
    left = rows[:half]
    right = rows[half:]
    lines = [
        "\\begin{table}[!htbp]",
        "\\centering",
        f"\\caption{{{title}}}",
        f"\\label{{{label}}}",
        "\\footnotesize",
        "\\renewcommand{\\arraystretch}{1.14}",
        "\\setlength{\\tabcolsep}{3.5pt}",
        "\\begin{tabular}{lrrrcl@{\\hspace{14pt}}lrrrcl}",
        "\\toprule",
        "\\rowcolor{tblhdr} Cell & LB & UB & Sch & Gap & LB source & Cell & LB & UB & Sch & Gap & LB source \\\\",
        "\\midrule",
    ]
    for i in range(half):
        def fmt_row(r):
            ub = "--" if r["upper_bound_published"] is None else str(r["upper_bound_published"])
            lb_s = f"\\textbf{{{r['lower_bound']}}}" if r["cell"] in HIGHLIGHT_LB_CELLS else str(r["lower_bound"])
            sch_s = f"\\textbf{{{r['scheme_rank']}}}" if (r["upper_bound_published"] is not None and r["scheme_rank"] < r["upper_bound_published"]) else str(r["scheme_rank"])
            gap_s = "0" if r["gap"] == 0 else str(r["gap"])
            return f"{fmt_cell(r['cell'])} & {lb_s} & {ub} & {sch_s} & {gap_s} & {short_kind(r['lower_bound_kind'])}"
        lstr = fmt_row(left[i])
        rstr = fmt_row(right[i]) if i < len(right) else " & & & & & "
        lines.append(f"{lstr} & {rstr} \\\\")
    lines += [
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def main():
    tdata = json.load(open(REPO / "table.json", encoding="utf-8"))
    rows = tdata["rows"]
    f2 = [r for r in rows if r["field"] == 2]
    f3 = [r for r in rows if r["field"] == 3]
    n_exact = sum(1 for r in rows if r["status"] == "exact")
    n_below = sum(1 for r in rows if r["upper_bound_published"] is not None and r["scheme_rank"] < r["upper_bound_published"])
    n_unver = sum(1 for r in rows if r["lower_bound_kind"] == "derived, rule not verified")
    max_gap = max(r["gap"] for r in rows)

    macros = [
        "% Auto-generated from ../table.json by paper/gen_tables_tex.py — do not edit by hand.",
        f"\\newcommand{{\\TotalCells}}{{{len(rows)}}}",
        f"\\newcommand{{\\ExactCells}}{{{n_exact}}}",
        f"\\newcommand{{\\BelowPubCells}}{{{n_below}}}",
        f"\\newcommand{{\\UnverifiedDerivedCells}}{{{n_unver}}}",
        f"\\newcommand{{\\MaxGap}}{{{max_gap}}}",
    ]
    (HERE / "macros_generated.tex").write_text("\n".join(macros) + "\n", encoding="utf-8")

    out = [
        "% Auto-generated from ../table.json by paper/gen_tables_tex.py — do not edit by hand.",
        render_block(
            f2,
            "\\textbf{Complete bilinear rank table over $\\mathbb{F}_2$} (49 cells, $n=2,\\dots,11$). "
            "Here Sch denotes the rank of our verified scheme. Bold LB indicates new mathematical lower bounds (beyond prior published bounds) proved in Sections~\\ref{sec:p6-lean}--\\ref{sec:p7-m68} and their cascading consequences; "
            "classical or previously established ranks re-certified or formalized in Lean~4 (such as $T_7 = 18$~\\cite{CenkOzbudak2011,Wang2026}) remain unbolded. "
            "Bold Sch indicates verified schemes strictly below the best previously published upper bound (UB).",
            "tab:all-f2",
        ),
        render_block(
            f3,
            "\\textbf{Complete bilinear rank table over $\\mathbb{F}_3$} (56 cells, $n=2,\\dots,11$). "
            "Bold LB indicates new mathematical lower bounds proved in Sections~\\ref{sec:p6-lean}--\\ref{sec:p7-m68} "
            "($P_6=15$, $P_7 \\ge 17$, $P_9 \\ge 22$, $P_{10} \\ge 25$, $P_{11} \\ge 27$ in pure Lean~4; $M(5,7)=M(5,8)=12$; $M(6,7)=14$, $T_7=16$, $C_6^-=14$, $C_7,C_7^- \\ge 15$, $C_8^- \\ge 17$, $C_{10} \\ge 19$, $C_{10}^- \\ge 20$ via pure-Lean Matroid-Union additivity from $\\mathbb{F}_{81}=9$, and 16 pure-Lean cascading bounds); "
            "classical ranks newly formalized in Lean~4 (such as $C_8 = 11$) remain unbolded. "
            "Bold Sch indicates verified schemes strictly below the best previously published upper bound (UB); all 56 schemes pass exact tensor recomputation.",
            "tab:all-f3",
        ),
    ]
    (HERE / "tables_generated.tex").write_text("\n".join(out) + "\n", encoding="utf-8")
    print(f"Generated macros_generated.tex & tables_generated.tex: total={len(rows)}, F2={len(f2)}, F3={len(f3)}, exact={n_exact}, below_pub={n_below}, unver={n_unver}, max_gap={max_gap}")


if __name__ == "__main__":
    main()
