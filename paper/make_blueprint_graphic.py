#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT
Copyright (c) 2026 Scientist42

Generate the L0 Proof-Dependency Blueprint figure:
  - assets/proof_blueprint.svg
  - paper/figures/proof_blueprint.pdf (via rsvg-convert)

Publication-grade journal layout (Liberation Serif / DejaVu Serif, W=920 canvas
matching AMS amsart text width for crisp >= 6.5–7.5 pt printed typography).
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
C_BLUE_BG = "#e8f1fa"
C_OCHRE = "#b45309"
C_OCHRE_BG = "#fef6dc"
C_CRIMSON = "#991b1b"
C_CRIMSON_BG = "#fef2f2"
C_SLATE = "#334155"


def esc(s: str) -> str:
    return html.escape(str(s))


def draw_node(p, x, y, w, h, title, lines, accent, _bg="#ffffff", tag=None):
    p.append(
        f'  <rect x="{x}" y="{y}" width="{w}" height="{h}" '
        f'fill="#ffffff" stroke="#64748b" stroke-width="0.9"/>\n'
    )
    p.append(f'  <rect x="{x}" y="{y}" width="3.5" height="{h}" fill="{accent}"/>\n')
    p.append(f'  <text x="{x+10}" y="{y+19}" class="t-node" style="fill:{accent}">{title}</text>\n')
    if tag:
        p.append(
            f'  <text x="{x + w - 9}" y="{y+18}" text-anchor="end" '
            f'style="font:400 11.0px {FONT}; fill:#475569">{esc(tag)}</text>\n'
        )
    ly = y + 38
    for ln in lines:
        p.append(f'  <text x="{x+10}" y="{ly}" class="t-body">{ln}</text>\n')
        ly += 17.5


def arrow_v(p, x1, y1, x2, y2, col="#64748b", ym_offset=0.0):
    if abs(x1 - x2) < 1:
        p.append(
            f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2-5:.1f}" '
            f'stroke="{col}" stroke-width="1.25" marker-end="url(#arr)"/>\n'
        )
    else:
        ym = (y1 + y2) / 2.0 + ym_offset
        d = f"M {x1:.1f},{y1:.1f} L {x1:.1f},{ym:.1f} L {x2:.1f},{ym:.1f} L {x2:.1f},{y2-5:.1f}"
        p.append(f'  <path d="{d}" fill="none" stroke="{col}" stroke-width="1.25" marker-end="url(#arr)"/>\n')


def build_svg() -> str:
    W, H = 920, 588
    p = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
        f'role="img" aria-label="Level L0 Proof-Dependency Blueprint of Certified Bilinear Rank Bounds">\n'
        f'  <defs>\n'
        f'    <style>\n'
        f'      .t-band  {{ font: 700 13.0px {SANS}; fill: #1e293b; }}\n'
        f'      .t-bsub  {{ font: 400 11.8px {FONT}; fill: #475569; }}\n'
        f'      .t-node  {{ font: 700 13.2px {SANS}; fill: #0f172a; }}\n'
        f'      .t-body  {{ font: 400 12.2px {FONT}; fill: #1e293b; }}\n'
        f'      .t-foot  {{ font: 400 11.5px {SANS}; fill: #475569; }}\n'
        f'    </style>\n'
        f'    <marker id="arr" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">\n'
        f'      <path d="M 0 1.5 L 8.5 5 L 0 8.5 z" fill="#64748b"/>\n'
        f'    </marker>\n'
        f'  </defs>\n'
        f'  <rect x="0" y="0" width="{W}" height="{H}" fill="#ffffff"/>\n'
    ]

    bands = [
        (16, 114, "LAYER 1", "Foundations", "Sec. 2: Defs &amp; cuts"),
        (148, 118, "LAYER 2", "Pure Lean 4", "Sec. 3: 60 thms, 26 mod."),
        (284, 132, "LAYER 3", "Closures", "Sec. 4–5: Lean + SAT"),
        (434, 114, "LAYER 4", "Lifting", "Sec. 6: Flips, Mod-2"),
    ]
    for idx, (by, bh, bnum, btitle, bsub) in enumerate(bands):
        if idx > 0:
            p.append(f'  <line x1="10" y1="{by-9}" x2="{W-10}" y2="{by-9}" stroke="#cbd5e1" stroke-width="0.85"/>\n')
        p.append(f'  <rect x="10" y="{by}" width="132" height="{bh}" fill="#eef1f5"/>\n')
        p.append(f'  <text x="18" y="{by+28}" class="t-band" style="fill:{C_NAVY}">{esc(bnum)}</text>\n')
        p.append(f'  <text x="18" y="{by+48}" class="t-band">{esc(btitle)}</text>\n')
        p.append(f'  <text x="18" y="{by+67}" class="t-bsub">{bsub}</text>\n')

    # Layer 1 (3 cards across x=156..900 -> w=240, gap=12)
    y1, h1 = 26, 94
    draw_node(p, 156, y1, 240, h1, "Tensor Rank &amp; Sym.", [
        'Def. 2.1: Scheme &amp; rk<tspan dy="3" font-size="9">F</tspan><tspan dy="-3">(<tspan font-style="italic">T</tspan>)</tspan>',
        'Lem. 2.2: PGL₂(F<tspan font-style="italic">q</tspan>) on <tspan font-style="italic">P</tspan>ₙ (<tspan font-style="italic">S</tspan>₃, <tspan font-style="italic">S</tspan>₄)',
        'Lem. 2.3: <tspan font-style="italic">T</tspan>ₙ = <tspan font-style="italic">M</tspan>(<tspan font-style="italic">n</tspan>−1, <tspan font-style="italic">n</tspan>) + 2',
    ], C_NAVY, "#ffffff", "Sec 2.1–2.3")
    draw_node(p, 408, y1, 240, h1, "4-Level Cut Hierarchy", [
        'L1: Slice + code; L2: 2D Kron.',
        'L3: 3D/4D subtensors, <tspan font-style="italic">k</tspan>=3 cuts',
        'L4: Exact LP + ℕ-Farkas B&amp;B',
    ], C_NAVY, "#ffffff", "Sec 2.2")
    draw_node(p, 660, y1, 240, h1, "Peeling &amp; Additivity", [
        'Prop. 2.4: Radical ladder <tspan font-style="italic">K</tspan> ⊆ <tspan font-style="italic">J</tspan>',
        'Thm. 2.5: Matroid union (F₃)',
        '+2<tspan font-style="italic">d</tspan> uncond. (<tspan font-style="italic">d</tspan>≥3): +6, +8, +10',
    ], C_TEAL, "#ffffff", "Sec 2.3")

    # Layer 2 (4 cards across x=156..900)
    y2, h2 = 158, 98
    draw_node(p, 156, y2, 179, h2, "ℕ-Farkas", [
        'F₂: <tspan font-style="italic">P</tspan>₄≥9, <tspan font-style="italic">P</tspan>₅≥13, <tspan font-style="italic">P</tspan>₆=17',
        'F₃: <tspan font-style="italic">P</tspan>₆=15 (303 leaves)',
        '518 leaves, no (<tspan font-style="italic">v</tspan>,<tspan font-style="italic">w</tspan>) search',
    ], C_TEAL, "#ffffff", "[T1]")
    draw_node(p, 345, y2, 179, h2, "F₃ Quotients", [
        'F₃: <tspan font-style="italic">P</tspan>₇≥17, <tspan font-style="italic">P</tspan>₉≥22',
        'F₃: <tspan font-style="italic">P</tspan>₁₀≥25, <tspan font-style="italic">P</tspan>₁₁≥27',
        '572 thms; max gap 9 → 8',
    ], C_TEAL, "#ffffff", "[T1]")
    draw_node(p, 534, y2, 179, h2, "Jordan &amp; Groups", [
        'F₂: <tspan font-style="italic">M</tspan>(5,6)=12, <tspan font-style="italic">V</tspan>₄=8, <tspan font-style="italic">S</tspan>₃=10',
        'F₃: <tspan font-style="italic">C</tspan>₈=11, <tspan font-style="italic">C</tspan>₁₁≥21, ord. 8',
        '⟨2,2,<tspan font-style="italic">p</tspan>⟩₂, <tspan font-style="italic">Q</tspan>₈≥18, <tspan font-style="italic">D</tspan>₄≥17',
    ], C_TEAL, "#ffffff", "[T1]")
    draw_node(p, 723, y2, 177, h2, '<tspan font-style="italic">P</tspan>₇ ≥ 20 &amp; Wall', [
        '5D <tspan font-style="italic">W</tspan>₀⊥: 2,342+410 leaves',
        'Prop. 3.7: rk(<tspan font-style="italic">P</tspan>₇|<tspan font-style="italic">W</tspan>₀⊥)≤20',
        '651 2D <tspan font-style="italic">I</tspan>₆-pencils rank 9',
    ], C_CRIMSON, "#ffffff", "[T1]")

    # Layer 3 (4 cards)
    y3, h3 = 294, 112
    draw_node(p, 156, y3, 179, h3, "F₂ Closures", [
        '<tspan font-style="italic">M</tspan>(6,7)=16 ⇒ <tspan font-style="italic">T</tspan>₇=18 (+9)',
        '<tspan font-style="italic">M</tspan>(6,10)=17 (44 6D leaves)',
        '<tspan font-style="italic">M</tspan>(6,8)≥16, <tspan font-style="italic">C</tspan>₁₀≥24 (+3)',
        '25 / 49 F₂ cells exact',
    ], C_NAVY, "#ffffff", "[T1+T3]")
    draw_node(p, 345, y3, 179, h3, "F₃ Closures", [
        '<tspan font-style="italic">M</tspan>(5,7..8)=12, <tspan font-style="italic">M</tspan>(6,7)=14',
        '<tspan font-style="italic">C</tspan>₆⁻=14, F₇₂₉≥14 → <tspan font-style="italic">C</tspan>₇,<tspan font-style="italic">C</tspan>₇⁻',
        'Matroid: <tspan font-style="italic">C</tspan>₈⁻, <tspan font-style="italic">C</tspan>₁₀, <tspan font-style="italic">C</tspan>₁₀⁻',
        '28 / 56 F₃ cells exact',
    ], C_NAVY, "#ffffff", "[T1+T3]")
    draw_node(p, 534, y3, 179, h3, "Groups/Fields", [
        'F₈₁=9, F₃[<tspan font-style="italic">S</tspan>₃]=12; 24/28',
        'F₂[<tspan font-style="italic">Q</tspan>₈]=F₂[<tspan font-style="italic">D</tspan>₄]=20',
        '<tspan font-style="italic">C</tspan>₄×<tspan font-style="italic">C</tspan>₂∈[20,21], <tspan font-style="italic">C</tspan>₂³∈[19,21]',
        '21 / 31 generalized exact',
    ], C_NAVY, "#ffffff", "[T1+T3]")
    draw_node(p, 723, y3, 177, h3, "Matrix Tensors", [
        '⟨2,3,3⟩₂ = 15 (2 orbits)',
        '⟨2,3,4⟩₂ rk₁ ≥ 18 (Lean)',
        '31 generalized instances',
        '+5 subsumed ref. bounds',
    ], C_NAVY, "#ffffff", "[T1–T3]")

    # Layer 4 (3 cards)
    y4, h4 = 444, 94
    draw_node(p, 156, y4, 240, h4, "Atomic 2→3 Flips", [
        'Escapes 0-pair rigidity (1 vs 3.66M)',
        '91.3B CUDA steps (0 drops)',
        '29/23 &lt; pub. UB; F₂: <tspan font-style="italic">T</tspan>₁₂–<tspan font-style="italic">T</tspan>₁₄',
    ], C_SLATE, "#ffffff", "[T4]")
    draw_node(p, 408, y4, 240, h4, "Mod-2 Obstruction", [
        'Prop. 6.1: rk<tspan dy="3" font-size="9">Z</tspan><tspan dy="-3">(<tspan font-style="italic">T</tspan>) ≥ rk<tspan dy="3" font-size="9">F₂</tspan><tspan dy="-3">(<tspan font-style="italic">T</tspan> mod 2)</tspan></tspan>',
        'Blocks 26/56 F₃ (13+4+9 walls)',
        '<tspan font-style="italic">C</tspan>₄⁻ search vs rk<tspan dy="3" font-size="9">Q</tspan><tspan dy="-3"> = 7 proof</tspan>',
    ], C_OCHRE, "#ffffff", "[Exact]")
    draw_node(p, 660, y4, 240, h4, "Char-0 Lift &amp; Cost", [
        '13 lifted: 7 Z, 5 Z[1/2], 1 Z[1/5]',
        'ρ<tspan dy="3" font-size="9">min</tspan><tspan dy="-3"> ∈ [1.87, 14.00] exact</tspan>',
        'Scalar int64_t CPU: 0.18–0.63×',
    ], C_TEAL, "#ffffff", "[T4]")

    # Dependency arrows
    arrow_v(p, 250, y1 + h1, 245, y2)
    arrow_v(p, 490, y1 + h1, 434, y2, ym_offset=-4)
    arrow_v(p, 550, y1 + h1, 615, y2, ym_offset=-4)
    arrow_v(p, 580, y1 + h1, 811, y2, ym_offset=3)
    arrow_v(p, 745, y1 + h1, 645, y2, col=C_TEAL, ym_offset=-8)

    arrow_v(p, 245, y2 + h2, 245, y3)
    arrow_v(p, 434, y2 + h2, 434, y3)
    arrow_v(p, 623, y2 + h2, 623, y3)
    arrow_v(p, 650, y2 + h2, 811, y3, ym_offset=2)

    arrow_v(p, 245, y3 + h3, 276, y4, ym_offset=3)
    arrow_v(p, 272, y3 + h3, 505, y4, col=C_OCHRE, ym_offset=-4)
    arrow_v(p, 434, y3 + h3, 540, y4, col=C_OCHRE, ym_offset=-4)
    arrow_v(p, 464, y3 + h3, 755, y4, col=C_TEAL, ym_offset=5)
    arrow_v(p, 811, y3 + h3, 795, y4, col=C_TEAL, ym_offset=-2)

    p.append(f'  <line x1="10" y1="556" x2="{W-10}" y2="556" stroke="#cbd5e1" stroke-width="0.8"/>\n')
    p.append(
        '  <text x="12" y="575" class="t-foot">'
        'Tiers: T1 = Lean 4.36.0 kernel (60 audited theorems, 26 modules); '
        'T2 = dual LRAT / rational LP; T3 = Lean reductions + solvers; T4 = exact recomputation.'
        '</text>\n'
    )
    p.append('</svg>\n')
    return "".join(p)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tex", type=str, default=str(HERE / "figures/proof_blueprint.tex"))
    ap.add_argument("--out-svg", type=str, default=str(REPO / "assets/proof_blueprint.svg"))
    ap.add_argument("--out-pdf", type=str, default=str(HERE / "figures/proof_blueprint.pdf"))
    args = ap.parse_args()

    tex_p = Path(args.tex)
    out_pdf = Path(args.out_pdf)
    out_svg = Path(args.out_svg)
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    out_svg.parent.mkdir(parents=True, exist_ok=True)

    svg = build_svg()
    out_svg.write_text(svg, encoding="utf-8")
    print(f"Wrote {out_svg} ({len(svg)} bytes)")

    if tex_p.exists() and shutil.which("tectonic"):
        subprocess.run(
            ["tectonic", "-C", "--outdir", str(out_pdf.parent), str(tex_p)],
            check=True,
        )
        print(f"Compiled {out_pdf} from {tex_p}")
    elif args.out_pdf and shutil.which("rsvg-convert"):
        subprocess.run(["rsvg-convert", "-f", "pdf", str(out_svg), "-o", args.out_pdf], check=True)
        print(f"Wrote {args.out_pdf}")


if __name__ == "__main__":
    main()
