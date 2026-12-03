#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT
Copyright (c) 2026 Scientist42

Generate Figure 5 (Generalized Tensors & Order-<=8 Group-Algebra Atlas):
  - assets/generalized_groups_tensors.svg
  - paper/figures/generalized_groups_tensors.pdf (via rsvg-convert)

Publication-grade journal layout (W=940 canvas matching AMS amsart text width;
Panel (a) full-width group-algebra table above side-by-side Panels (b) and (c)).
"""
import argparse
import html
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent

FONT = "'Liberation Serif', 'DejaVu Serif', Georgia, serif"
SANS = "'Liberation Sans', 'DejaVu Sans', Helvetica, sans-serif"
MONO = "'DejaVu Sans Mono', ui-monospace, monospace"

C_NAVY = "#1a4d8f"
C_NAVY_BG = "#eef2f7"
C_TEAL = "#0f766e"
C_TEAL_BG = "#e6f4f1"
C_BLUE = "#2b6cb0"
C_OCHRE = "#b45309"
C_OCHRE_BG = "#fef6dc"
C_MUTED = "#64748b"


def esc(s: str) -> str:
    return html.escape(str(s))


GROUPS_ORD8 = [
    ("1", "C₁",      "1",       True,  "trivial",       "1",       True,  "trivial"),
    ("2", "C₂",      "3",       True,  "mod · Pub",     "2",       True,  "ss · Pub"),
    ("3", "C₃",      "4",       True,  "ss · Pub",      "5",       True,  "mod · Pub"),
    ("4", "C₄",      "8",       True,  "mod · Pub",     "5",       True,  "ss · Pub"),
    ("4", "V₄",      "8",       True,  "mod · T1 Lean", "4",       True,  "ss · T1 Lean"),
    ("5", "C₅",      "10",      True,  "ss · Pub",      "10",      True,  "ss · Pub"),
    ("6", "C₆",      "12",      True,  "mod · T2 SAT",  "10",      True,  "mod · Pub"),
    ("6", "S₃",      "10",      True,  "mod · T1 Lean", "12",      True,  "mod · T3 J²"),
    ("7", "C₇",      "13",      True,  "ss · Pub",      "[15, 16]",False, "ss · T3 F₇₂₉"),
    ("8", "C₈",      "[20, 22]",False, "mod · T3+L2.3", "11",      True,  "ss · T1 Lean"),
    ("8", "C₄×C₂",   "[20, 21]",False, "mod · T3 K₃",   "10",      True,  "ss · T1 Lean"),
    ("8", "C₂³",     "[19, 21]",False, "mod · T3 K₃",   "8",       True,  "ss · T1 Lean"),
    ("8", "D₄",      "20",      True,  "mod · T3 I³",   "11",      True,  "ss · T1 Lean"),
    ("8", "Q₈",      "20",      True,  "mod · T3 I³",   "11",      True,  "ss · T1 Lean"),
]

MATMUL_ROWS = [
    ("⟨2,2,2⟩₂",  7,  7, "T1 Lean"),
    ("⟨2,2,2⟩₃",  7,  7, "T1 Lean"),
    ("⟨2,2,3⟩₂", 11, 11, "T1 Lean"),
    ("⟨2,2,3⟩₃", 11, 11, "T2/T3 LP+3D"),
    ("⟨2,2,4⟩₂", 14, 14, "T1 Lean"),
    ("⟨2,3,3⟩₂", 15, 15, "T3 completion"),
    ("⟨2,3,3⟩₃", 14, 15, "subsumed [Wang26b]"),
    ("⟨2,3,4⟩₂", 18, 20, "subsumed [Tsy26]"),
    ("⟨3,3,3⟩₂", 16, 23, "subsumed [Tom26]"),
    ("⟨3,3,3⟩₃", 15, 23, "subsumed [Bla03]"),
    ("⟨4,4,4⟩₂", 28, 47, "subsumed [Bla03]"),
]

FIELD_ROWS = [
    ("F₄ / F₂ (d=2)",  3,  3, "T1 / Pub"),
    ("F₈ / F₂ (d=3)",  6,  6, "Pub"),
    ("F₁₆ / F₂ (d=4)", 9,  9, "T2/T3 3D"),
    ("F₃₂ / F₂ (d=5)",13, 13, "T2/T3 3D"),
    ("F₉ / F₃ (d=2)",  3,  3, "T1 +3"),
    ("F₂₇ / F₃ (d=3)", 6,  6, "T1 +6"),
    ("F₈₁ / F₃ (d=4)", 9,  9, "T3 (LS22) + T1 +8"),
    ("F₂₄₃ / F₃ (d=5)",10, 11, "T1 +10"),
    ("F₇₂₉ / F₃ (d=6)",14, 15, "T3 F₇₂₉"),
]


def draw_rank_text(p, x_center, y_base, text, exact):
    col = C_TEAL if exact else C_OCHRE
    p.append(
        f'  <text x="{x_center:.1f}" y="{y_base:.1f}" text-anchor="middle" '
        f'style="font:700 12.2px {MONO}; fill:{col}">{esc(text)}</text>\n'
    )


def build_svg() -> str:
    W, H = 940, 796
    p = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
        f'role="img" aria-label="Generalized Tensors: Complete Order-8 Group-Algebra Atlas, Matrix Multiplications, and Finite Field Extensions">\n'
        f'  <defs>\n'
        f'    <style>\n'
        f'      .t-ptag  {{ font: 700 16.5px {SANS}; fill: #0f172a; }}\n'
        f'      .t-pan   {{ font: 700 14.0px {SANS}; fill: {C_NAVY}; }}\n'
        f'      .t-hdr   {{ font: 700 12.2px {SANS}; fill: #1e293b; }}\n'
        f'      .t-grp   {{ font: 700 13.2px {FONT}; fill: #0f172a; }}\n'
        f'      .t-ord   {{ font: 600 12.4px {FONT}; fill: {C_MUTED}; }}\n'
        f'      .t-tag   {{ font: 400 12.0px {FONT}; fill: #334155; }}\n'
        f'      .t-lbl   {{ font: 600 12.8px {FONT}; fill: #0f172a; }}\n'
        f'      .t-ax    {{ font: 400 11.5px {SANS}; fill: #475569; }}\n'
        f'      .t-foot  {{ font: 400 11.8px {SANS}; fill: #475569; }}\n'
        f'    </style>\n'
        f'  </defs>\n'
        f'  <rect x="0" y="0" width="{W}" height="{H}" fill="#ffffff"/>\n'
    ]

    # ================= PANEL A: FULL-WIDTH GROUP ALGEBRA ATLAS =================
    ax, ay, aw, ah = 10, 12, 920, 444
    p.append(f'  <text x="{ax+4}" y="{ay+22}" class="t-ptag">A</text>\n')
    p.append(f'  <text x="{ax+24}" y="{ay+22}" class="t-pan">Finite Group Algebra Rank Atlas (|<tspan font-style="italic">G</tspan>| ≤ 8, All 14 Groups over F₂ and F₃; 24/28 Exact)</text>\n')

    hy = ay + 48
    p.append(f'  <rect x="{ax+4}" y="{hy-17}" width="{aw-8}" height="24" fill="#e6eaf0"/>\n')
    p.append(f'  <line x1="{ax+4}" y1="{hy-17}" x2="{ax+aw-4}" y2="{hy-17}" stroke="#334155" stroke-width="1.0"/>\n')
    p.append(f'  <line x1="{ax+4}" y1="{hy+7}" x2="{ax+aw-4}" y2="{hy+7}" stroke="#64748b" stroke-width="0.8"/>\n')
    p.append(f'  <text x="{ax+30}" y="{hy}" text-anchor="middle" class="t-hdr">|<tspan font-style="italic">G</tspan>|</text>\n')
    p.append(f'  <text x="{ax+72}" y="{hy}" class="t-hdr">Group <tspan font-style="italic">G</tspan></text>\n')
    p.append(f'  <text x="{ax+218}" y="{hy}" text-anchor="middle" class="t-hdr">F₂[<tspan font-style="italic">G</tspan>] Rank</text>\n')
    p.append(f'  <text x="{ax+298}" y="{hy}" class="t-hdr">Structure &amp; Proof</text>\n')
    p.append(f'  <text x="{ax+594}" y="{hy}" text-anchor="middle" class="t-hdr">F₃[<tspan font-style="italic">G</tspan>] Rank</text>\n')
    p.append(f'  <text x="{ax+674}" y="{hy}" class="t-hdr">Structure &amp; Proof</text>\n')

    row_h = 25.0
    y0 = hy + 11
    prev_ord = None
    for idx, (ord_s, gname, r2, ex2, t2, r3, ex3, t3) in enumerate(GROUPS_ORD8):
        ry = y0 + idx * row_h
        if idx % 2 == 1:
            p.append(f'  <rect x="{ax+4}" y="{ry:.1f}" width="{aw-8}" height="{row_h:.1f}" fill="#f5f7fa"/>\n')
        if ord_s == "8" and prev_ord != "8":
            p.append(f'  <line x1="{ax+4}" y1="{ry-0.8:.1f}" x2="{ax+aw-4}" y2="{ry-0.8:.1f}" stroke="{C_NAVY}" stroke-width="0.9" stroke-dasharray="4,2"/>\n')
        prev_ord = ord_s

        p.append(f'  <text x="{ax+30}" y="{ry+17:.1f}" text-anchor="middle" class="t-ord">{esc(ord_s)}</text>\n')
        p.append(f'  <text x="{ax+72}" y="{ry+17:.1f}" class="t-grp">{esc(gname)}</text>\n')

        draw_rank_text(p, ax + 218, ry + 17.0, r2, ex2)
        p.append(f'  <text x="{ax+298}" y="{ry+17:.1f}" class="t-tag">{esc(t2)}</text>\n')

        p.append(f'  <line x1="{ax+526}" y1="{ry+2:.1f}" x2="{ax+526}" y2="{ry+row_h-2:.1f}" stroke="#cbd5e1" stroke-width="0.8"/>\n')

        draw_rank_text(p, ax + 594, ry + 17.0, r3, ex3)
        p.append(f'  <text x="{ax+674}" y="{ry+17:.1f}" class="t-tag">{esc(t3)}</text>\n')

    cy = ay + ah - 32
    p.append(f'  <line x1="{ax+4}" y1="{cy-2}" x2="{ax+aw-4}" y2="{cy-2}" stroke="#334155" stroke-width="0.9"/>\n')
    p.append(
        f'  <text x="{ax+8}" y="{cy+16}" style="font:400 12.2px {FONT}; fill:#0f172a">'
        f'<tspan style="font-weight:700; fill:{C_NAVY}">Order-8 Contrast:</tspan> '
        f'F₃[<tspan font-style="italic">G</tspan>] are semisimple &amp; exact in Lean 4 (8, 10, 11, 11, 11); '
        f'F₂[<tspan font-style="italic">G</tspan>] are modular with non-abelian Q₈ = D₄ = 20 ≤ abelian [19, 22].</text>\n'
    )

    # ================= PANEL B: MATRIX MULTIPLICATION =================
    bx, by, bw, bh = 10, 474, 452, 286
    p.append(f'  <text x="{bx+4}" y="{by+22}" class="t-ptag">B</text>\n')
    p.append(
        f'  <text x="{bx+24}" y="{by+22}" class="t-pan">Matrix Multiplication Tensors '
        f'⟨<tspan font-style="italic">m</tspan>, <tspan font-style="italic">n</tspan>, <tspan font-style="italic">p</tspan>⟩'
        f'<tspan dy="3" font-size="10" font-style="italic">q</tspan><tspan dy="-3" dx="4">(<tspan font-style="italic">q</tspan> ∈ {{2, 3}})</tspan></text>\n'
    )

    mx0, mx1 = bx + 90, bx + bw - 134
    mmax = 62.0

    def mx(val):
        return mx0 + (val / mmax) * (mx1 - mx0)

    gy_top, gy_bot = by + 36, by + bh - 28
    for tick in (0, 10, 20, 30, 40, 50):
        tx = mx(tick)
        p.append(f'  <line x1="{tx:.1f}" y1="{gy_top}" x2="{tx:.1f}" y2="{gy_bot}" stroke="#e2e8f0" stroke-width="0.8"/>\n')
        p.append(f'  <text x="{tx:.1f}" y="{gy_bot+15}" text-anchor="middle" class="t-ax">{tick}</text>\n')

    mrow_h = 20.0
    for idx, (lbl, lb, ub, tag) in enumerate(MATMUL_ROWS):
        ry = gy_top + 10 + idx * mrow_h
        p.append(f'  <text x="{bx+12}" y="{ry+4:.1f}" class="t-lbl">{esc(lbl)}</text>\n')
        x_lb, x_ub = mx(lb), mx(ub)
        p.append(f'  <line x1="{mx0:.1f}" y1="{ry:.1f}" x2="{x_lb:.1f}" y2="{ry:.1f}" stroke="#cbd5e1" stroke-width="1.1" stroke-dasharray="2,2"/>\n')
        if lb == ub:
            p.append(f'  <circle cx="{x_lb:.1f}" cy="{ry:.1f}" r="4.2" fill="{C_TEAL}" stroke="#ffffff" stroke-width="1"/>\n')
            p.append(f'  <text x="{x_lb+7:.1f}" y="{ry+4:.1f}" style="font:700 12.0px {MONO}; fill:{C_TEAL}">{lb}</text>\n')
        else:
            p.append(f'  <rect x="{x_lb:.1f}" y="{ry-3.5:.1f}" width="{max(4.0, x_ub-x_lb):.1f}" height="7" rx="3" fill="{C_OCHRE_BG}" stroke="{C_OCHRE}" stroke-width="1.1"/>\n')
            p.append(f'  <circle cx="{x_lb:.1f}" cy="{ry:.1f}" r="3.2" fill="{C_OCHRE}"/>\n')
            p.append(f'  <circle cx="{x_ub:.1f}" cy="{ry:.1f}" r="3.2" fill="#ffffff" stroke="{C_OCHRE}" stroke-width="1.3"/>\n')
            p.append(f'  <text x="{x_ub+6:.1f}" y="{ry+4:.1f}" style="font:700 11.4px {MONO}; fill:{C_OCHRE}">[{lb},{ub}]</text>\n')
        p.append(f'  <text x="{bx+bw-10}" y="{ry+4:.1f}" text-anchor="end" class="t-tag">{esc(tag)}</text>\n')

    # ================= PANEL C: FINITE FIELD EXTENSIONS =================
    fx, fy, fw, fh = 478, 474, 452, 286
    p.append(f'  <text x="{fx+4}" y="{fy+22}" class="t-ptag">C</text>\n')
    p.append(f'  <text x="{fx+24}" y="{fy+22}" class="t-pan">Finite Field Extensions F<tspan dy="3" font-size="10" font-style="italic">q</tspan><tspan dy="-5" font-size="9.5" font-style="italic">d</tspan><tspan dx="4" dy="2">/ F</tspan><tspan dy="3" font-size="10" font-style="italic">q</tspan><tspan dy="-3"/></text>\n')

    fx0, fx1 = fx + 124, fx + fw - 122
    fmax = 17.0

    def fxm(val):
        return fx0 + (val / fmax) * (fx1 - fx0)

    fy_top, fy_bot = fy + 36, fy + fh - 28
    for tick in (0, 3, 6, 9, 12, 15):
        tx = fxm(tick)
        p.append(f'  <line x1="{tx:.1f}" y1="{fy_top}" x2="{tx:.1f}" y2="{fy_bot}" stroke="#e2e8f0" stroke-width="0.8"/>\n')
        p.append(f'  <text x="{tx:.1f}" y="{fy_bot+15}" text-anchor="middle" class="t-ax">{tick}</text>\n')

    frow_h = 24.0
    for idx, (lbl, lb, ub, tag) in enumerate(FIELD_ROWS):
        ry = fy_top + 12 + idx * frow_h
        if idx == 4:
            p.append(f'  <line x1="{fx+10}" y1="{ry-11.5:.1f}" x2="{fx+fw-10}" y2="{ry-11.5:.1f}" stroke="{C_NAVY}" stroke-width="0.85" stroke-dasharray="3,2"/>\n')
        p.append(f'  <text x="{fx+12}" y="{ry+4:.1f}" class="t-lbl">{esc(lbl)}</text>\n')
        x_lb, x_ub = fxm(lb), fxm(ub)
        p.append(f'  <line x1="{fx0:.1f}" y1="{ry:.1f}" x2="{x_lb:.1f}" y2="{ry:.1f}" stroke="#cbd5e1" stroke-width="1.1" stroke-dasharray="2,2"/>\n')
        if lb == ub:
            p.append(f'  <circle cx="{x_lb:.1f}" cy="{ry:.1f}" r="4.2" fill="{C_TEAL}" stroke="#ffffff" stroke-width="1"/>\n')
            p.append(f'  <text x="{x_lb+7:.1f}" y="{ry+4:.1f}" style="font:700 12.0px {MONO}; fill:{C_TEAL}">{lb}</text>\n')
        else:
            p.append(f'  <rect x="{x_lb:.1f}" y="{ry-3.5:.1f}" width="{max(4.0, x_ub-x_lb):.1f}" height="7" rx="3" fill="{C_OCHRE_BG}" stroke="{C_OCHRE}" stroke-width="1.1"/>\n')
            p.append(f'  <circle cx="{x_lb:.1f}" cy="{ry:.1f}" r="3.2" fill="{C_OCHRE}"/>\n')
            p.append(f'  <circle cx="{x_ub:.1f}" cy="{ry:.1f}" r="3.2" fill="#ffffff" stroke="{C_OCHRE}" stroke-width="1.3"/>\n')
            p.append(f'  <text x="{x_ub+6:.1f}" y="{ry+4:.1f}" style="font:700 11.4px {MONO}; fill:{C_OCHRE}">[{lb},{ub}]</text>\n')
        p.append(f'  <text x="{fx+fw-10}" y="{ry+4:.1f}" text-anchor="end" class="t-tag">{esc(tag)}</text>\n')

    # Footer Legend
    ly = 782
    p.append(f'  <line x1="10" y1="766" x2="{W-10}" y2="766" stroke="#cbd5e1" stroke-width="0.8"/>\n')
    p.append(f'  <circle cx="20" cy="{ly-4}" r="4.5" fill="{C_TEAL}"/>\n')
    p.append(f'  <text x="30" y="{ly}" class="t-foot">Exact rank (LB = UB)</text>\n')
    p.append(f'  <rect x="172" y="{ly-8}" width="18" height="7" rx="3" fill="{C_OCHRE_BG}" stroke="{C_OCHRE}" stroke-width="1.1"/>\n')
    p.append(f'  <text x="196" y="{ly}" class="t-foot">Open interval [LB, UB]</text>\n')
    p.append(
        f'  <text x="342" y="{ly}" class="t-foot">'
        f'ss = semisimple, mod = modular  |  T1 = Pure Lean 4 kernel, T2 = Exact LP / LRAT, T3 = Lean + solver'
        f'</text>\n'
    )
    p.append('</svg>\n')
    return "".join(p)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--svg", default=str(REPO / "assets" / "generalized_groups_tensors.svg"))
    ap.add_argument("--pdf", default=str(HERE / "figures" / "generalized_groups_tensors.pdf"))
    args = ap.parse_args()
    svg = build_svg()
    Path(args.svg).write_text(svg, encoding="utf-8")
    print(f"Wrote {args.svg} ({len(svg):,} bytes)")
    rsvg = shutil.which("rsvg-convert")
    if rsvg:
        subprocess.run([rsvg, "-f", "pdf", "-o", args.pdf, args.svg], check=True)
        print(f"Exported {args.pdf} ({Path(args.pdf).stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
