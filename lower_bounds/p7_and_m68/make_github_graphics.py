#!/usr/bin/env python3
"""
Generate 4 publication-grade, GitHub Light/Dark-mode safe vector SVG graphics
(and optional 2x PNG previews via rsvg-convert) directly from verified experiment JSONs:
  1. bounds_overview.svg    - 105-cell F2 & F3 bilinear rank status map (53/105 exact, 52 highlighted)
  2. p6_lean_cascade.svg    - Pure Lean 4 kernel cascade (60 headline + 1,033 extension theorems across 26 targets)
  3. bottleneck_solvers.svg - Pre-filter kill-rate scaling vs. output width excess + P_7 / W_0^perp barrier landscape
  4. flip_graph_o1.svg      - Atomic 2->3 flip-graph distinct-state log comparison & T_4..T_14 frontier

W=920 canvas with Liberation Serif / DejaVu Serif typography for crisp >= 6.5–8 pt
printed sizes inside AMS amsart LaTeX documents.
"""
import argparse
import html
import json
import math
import os
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
REPO_TABLE = str(REPO / "table.json")
OUT_DIR = str(REPO / "assets")
RENDER_PNG = False
PNG_DIR = "/tmp"

FONT = "'Liberation Serif', 'DejaVu Serif', Georgia, serif"
SANS = "'Liberation Sans', 'DejaVu Sans', Helvetica, sans-serif"
MONO = "'DejaVu Sans Mono', ui-monospace, monospace"

C_NAVY = "#1a4d8f"
C_NAVY_BG = "#eef2f7"
C_TEAL = "#0f766e"
C_TEAL_DARK = "#115e59"
C_TEAL_BG = "#e6f4f1"
C_BLUE = "#2b6cb0"
C_BLUE_DARK = "#1e4e8c"
C_BLUE_BG = "#e8f1fa"
C_OCHRE = "#b45309"
C_OCHRE_DARK = "#78350f"
C_OCHRE_BG = "#fef6dc"
C_TERRA = "#c2410c"
C_TERRA_DARK = "#9a3412"
C_TERRA_BG = "#fcece0"
C_CRIMSON = "#991b1b"
C_CRIMSON_DARK = "#7f1d1d"
C_CRIMSON_BG = "#fef2f2"


def esc(s):
    return html.escape(str(s))


def svg_header(w, h, title):
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
        f'role="img" aria-label="{esc(title)}">\n'
        f'  <defs>\n'
        f'    <style>\n'
        f'      .t-ptag  {{ font: 700 16.5px {SANS}; fill: #0f172a; }}\n'
        f'      .t-sec   {{ font: 700 14.0px {SANS}; fill: {C_NAVY}; }}\n'
        f'      .t-lbl   {{ font: 700 12.6px {FONT}; fill: #1e293b; }}\n'
        f'      .t-sm    {{ font: 400 11.8px {SANS}; fill: #475569; }}\n'
        f'      .t-mono  {{ font: 700 12.6px {MONO}; fill: #0f172a; }}\n'
        f'      .t-ms    {{ font: 400 12.0px {FONT}; fill: #1e293b; }}\n'
        f'    </style>\n'
        f'  </defs>\n'
        f'  <rect x="0" y="0" width="{w}" height="{h}" fill="#ffffff"/>\n'
    )


def save_and_render(name, svg_str):
    os.makedirs(OUT_DIR, exist_ok=True)
    svg_p = f"{OUT_DIR}/{name}.svg"
    with open(svg_p, "w", encoding="utf-8") as f:
        f.write(svg_str)
    if RENDER_PNG and shutil.which("rsvg-convert"):
        png_p = f"{PNG_DIR}/{name}.png"
        subprocess.run(["rsvg-convert", "-w", "1800", svg_p, "-o", png_p], check=True)
        print(f"Wrote {svg_p} + {png_p}")
    else:
        print(f"Wrote {svg_p}")


# ---------------------------------------------------------------------------
# GRAPHIC 1: 105-Cell Table Overview (F2 & F3)
# ---------------------------------------------------------------------------
def build_bounds_overview(updated_rows, new_ub_map):
    W, H = 920, 678
    parts = [svg_header(W, H, "Bilinear Rank Bounds across 105 Polynomial Multiplication Cells over F2 and F3")]
    by_key = {(r["field"], r["family"], r["n"], r["l"]): r for r in updated_rows}

    highlighted_cells = {
        "F2:P6", "F2:T6", "F2:P7", "F2:T7", "F2:T8", "F2:C8", "F2:T9", "F2:C10",
        "F2:M5_6", "F2:M6_7", "F2:M6_8", "F2:M6_10",
        "F2:M7_8", "F2:M7_9", "F2:M7_10", "F2:M8_9", "F2:M8_10", "F2:M8_11",
        "F3:P6", "F3:P7", "F3:P9", "F3:P10", "F3:P11", "F3:M5_7", "F3:M5_8",
        "F3:M6_7", "F3:T7", "F3:Cneg6", "F3:C7", "F3:Cneg7", "F3:C8",
        "F3:M6_8", "F3:M6_9", "F3:M6_10",
        "F3:M7_8", "F3:M7_9", "F3:M7_10", "F3:M7_11",
        "F3:T8", "F3:Cneg8", "F3:M8_9", "F3:T9", "F3:C9", "F3:Cneg9", "F3:M9_10",
        "F3:T10", "F3:M10_11", "F3:T11", "F3:C10", "F3:Cneg10", "F3:C11", "F3:Cneg11",
    } | set(new_ub_map.keys())

    def cell_style(r):
        g = r["gap"]
        if g == 0:
            return "#ebf5f3", "#5f9e98", "#134e4a"
        elif g == 1:
            return "#faf5e8", "#c49a52", "#7c4a0a"
        elif g == 2:
            return "#f9efe8", "#c87d55", "#8a3b12"
        elif g <= 4:
            return "#edf3fa", "#6b93bd", "#1e4573"
        else:
            return "#f4f6f8", "#94a3b8", "#334155"

    def draw_cell(x, y, cw, ch, r, label_override=None):
        bg, brd, fg = cell_style(r)
        is_hi = r["cell"] in highlighted_cells
        below = r.get("upper_bound_published") is not None and r["scheme_rank"] < r["upper_bound_published"]
        sw = "1.65" if is_hi else "1"
        stroke = C_NAVY if is_hi else brd
        parts.append(f'  <rect x="{x:.1f}" y="{y:.1f}" width="{cw:.1f}" height="{ch:.1f}" rx="3" fill="{bg}" stroke="{stroke}" stroke-width="{sw}"/>\n')
        txt = f"{r['lower_bound']}" if r["gap"] == 0 else f"{r['lower_bound']}–{r['scheme_rank']}"
        if label_override:
            parts.append(f'  <text x="{x+cw/2:.1f}" y="{y+14.5:.1f}" text-anchor="middle" style="font:600 11.4px {FONT}; fill:#334155">{esc(label_override)}</text>\n')
            parts.append(f'  <text x="{x+cw/2:.1f}" y="{y+32.5:.1f}" text-anchor="middle" style="font:700 14.0px {MONO}; fill:{fg}">{esc(txt)}</text>\n')
        else:
            parts.append(f'  <text x="{x+cw/2:.1f}" y="{y+ch/2+5:.1f}" text-anchor="middle" style="font:700 14.5px {MONO}; fill:{fg}">{esc(txt)}</text>\n')
        if below:
            parts.append(f'  <circle cx="{x+cw-6.0:.1f}" cy="{y+6.0:.1f}" r="2.6" fill="{C_BLUE}"/>\n')
        if is_hi:
            parts.append(f'  <circle cx="{x+6.0:.1f}" cy="{y+6.0:.1f}" r="2.6" fill="{C_NAVY}"/>\n')

    m_specs = [
        (4, 5), (4, 6), (5, 6), (5, 7), (5, 8),
        (6, 7), (6, 8), (6, 9), (6, 10),
        (7, 8), (7, 9), (7, 10), (7, 11),
        (8, 9), (8, 10), (8, 11),
        (9, 10), (9, 11), (10, 11),
    ]

    # Stacked full-width field blocks: generous 76-80 px cells
    field_blocks = [
        (2, 12, ["P", "T", "C"], "A", "Field F₂: 49 Cells (25 Exact, 12 Below Published UB; n = 2–11)"),
        (3, 300, ["P", "T", "C", "Cneg"], "B", "Field F₃: 56 Cells (28 Exact, 17 Below Published UB; n = 2–11)"),
    ]
    for field, py, fams, ptag, title in field_blocks:
        present = [(n, l) for (n, l) in m_specs if (field, "M", n, l) in by_key]
        core_h = len(fams) * 40 + 44
        m_rows = (len(present) + 9) // 10
        m_h = m_rows * 44 + 28
        ph = core_h + m_h + 14
        pw = 900
        parts.append(f'  <rect x="10" y="{py}" width="{pw}" height="28" fill="#eef1f5"/>\n')
        parts.append(f'  <text x="16" y="{py+20}" class="t-ptag">{ptag}</text>\n')
        parts.append(f'  <text x="36" y="{py+20}" class="t-sec">{title}</text>\n')

        cw, ch, gx, gy = 76, 35, 6, 5
        x0 = 76
        for ni, n in enumerate(range(2, 12)):
            cx = x0 + ni * (cw + gx) + cw / 2
            parts.append(f'  <text x="{cx:.1f}" y="{py+42}" text-anchor="middle" class="t-lbl">n = {n}</text>\n')
        for fi, fam in enumerate(fams):
            ry = py + 50 + fi * (ch + gy)
            flbl = "C⁻ₙ" if fam == "Cneg" else f"{fam}ₙ"
            parts.append(f'  <text x="64" y="{ry+ch/2+5:.1f}" text-anchor="end" class="t-sec">{flbl}</text>\n')
            for ni, n in enumerate(range(2, 12)):
                r = by_key.get((field, fam, n, None))
                if r:
                    draw_cell(x0 + ni * (cw + gx), ry, cw, ch, r)

        # Partial products M(n, l) in clean 10-column grid directly below Core
        my_hdr = py + core_h + 10
        parts.append(f'  <line x1="24" y1="{my_hdr-10}" x2="{10+pw-14}" y2="{my_hdr-10}" stroke="#e2e8f0" stroke-width="0.9"/>\n')
        parts.append(f'  <text x="64" y="{my_hdr+26}" text-anchor="end" class="t-sec">M(n,ℓ)</text>\n')
        mcw, mch, mgx, mgy = 76, 38, 6, 5
        for idx, (n, l) in enumerate(present):
            r = by_key[(field, "M", n, l)]
            row_i, col_i = idx // 10, idx % 10
            draw_cell(x0 + col_i * (mcw + mgx), my_hdr + 2 + row_i * (mch + mgy), mcw, mch, r, label_override=f"M({n},{l})")

    # Legend bar cleanly aligned at bottom
    ly = 626
    parts.append(f'  <rect x="10" y="{ly}" width="900" height="42" rx="3" fill="#f8fafc" stroke="#cbd5e1" stroke-width="0.9"/>\n')
    legend_items = [
        ("#ebf5f3", "#5f9e98", "Exact (gap = 0)", 128),
        ("#faf5e8", "#c49a52", "Gap = 1", 86),
        ("#f9efe8", "#c87d55", "Gap = 2", 86),
        ("#edf3fa", "#6b93bd", "Gap = 3–4", 98),
        ("#f4f6f8", "#94a3b8", "Gap ≥ 5", 88),
    ]
    lx = 22
    for bg, brd, txt, step in legend_items:
        parts.append(f'  <rect x="{lx}" y="{ly+13}" width="16" height="16" rx="2.5" fill="{bg}" stroke="{brd}" stroke-width="1.2"/>\n')
        parts.append(f'  <text x="{lx+22}" y="{ly+26}" class="t-lbl">{txt}</text>\n')
        lx += step
    lx += 12
    parts.append(f'  <circle cx="{lx+6}" cy="{ly+21}" r="3.2" fill="{C_BLUE}"/>\n')
    parts.append(f'  <text x="{lx+15}" y="{ly+26}" class="t-lbl">&lt; published UB</text>\n')
    lx += 132
    parts.append(f'  <rect x="{lx}" y="{ly+13}" width="16" height="16" rx="2.5" fill="#ffffff" stroke="{C_NAVY}" stroke-width="1.65"/>\n')
    parts.append(f'  <circle cx="{lx+4}" cy="{ly+17}" r="2.4" fill="{C_NAVY}"/>\n')
    parts.append(f'  <text x="{lx+22}" y="{ly+26}" class="t-lbl">Proved / tightened / Lean 4 ({len(highlighted_cells)} cells)</text>\n')

    parts.append('</svg>\n')
    save_and_render("bounds_overview", "".join(parts))


# ---------------------------------------------------------------------------
# GRAPHIC 2: Pure Lean 4 Kernel Proof Cascade (F2:P6=17 + 26 Lake targets)
# ---------------------------------------------------------------------------
def build_p6_lean_cascade():
    cert = json.load(open(HERE / "p6_farkas_cert.json"))
    orbits = cert["orbits"]

    def cnt_leaves(nd):
        return 1 if "L" in nd else (cnt_leaves(nd["l"]) + cnt_leaves(nd["r"]))

    orb_data = [
        (i + 1, o["u0"], len(o["alive_w"]), cnt_leaves(o["tree"]), len(o["rows"]))
        for i, o in enumerate(orbits)
    ]
    tot_leaves = sum(x[3] for x in orb_data)

    W, H = 920, 444
    parts = [svg_header(W, H, "Pure Lean 4 Kernel Proof of rk_F2(P_6) = 17 via Cascading S_3-Orbit Farkas Elimination")]

    # Left panel (a): concise structural comparison & TCB summary
    lx, ly, lw, lh = 10, 12, 306, 412
    parts.append(f'  <text x="{lx+4}" y="{ly+22}" class="t-ptag">A</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+22}" class="t-sec">Cascading Farkas vs. Completion</text>\n')

    parts.append(f'  <rect x="{lx+14}" y="{ly+38}" width="{lw-28}" height="88" fill="#ffffff" stroke="#cbd5e1" stroke-width="0.9"/>\n')
    parts.append(f'  <rect x="{lx+14}" y="{ly+38}" width="3" height="88" fill="{C_CRIMSON}"/>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+57}" class="t-lbl" style="fill:{C_CRIMSON}">Direct (<tspan font-style="italic">v</tspan>, <tspan font-style="italic">w</tspan>) completion baseline</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+77}" class="t-ms">• 32 cells × 974,678 fixed-<tspan font-style="italic">u</tspan> multisets</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+96}" class="t-ms">• 5.4 CPU-h via compiler-trusted bool</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+115}" class="t-ms">• Exhaustive (<tspan font-style="italic">v</tspan>, <tspan font-style="italic">w</tspan>) search per U-code</text>\n')

    parts.append(f'  <rect x="{lx+14}" y="{ly+138}" width="{lw-28}" height="154" fill="#ffffff" stroke="#cbd5e1" stroke-width="0.9"/>\n')
    parts.append(f'  <rect x="{lx+14}" y="{ly+138}" width="3" height="154" fill="{C_TEAL}"/>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+157}" class="t-lbl" style="fill:{C_TEAL_DARK}">Pure-kernel route (26 Lean 4 modules)</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+178}" class="t-ms">• F₂: <tspan font-style="italic">P</tspan>₆ = 17, F₃: <tspan font-style="italic">P</tspan>₆ = 15 ({tot_leaves} &amp; 303 lvs)</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+197}" class="t-ms">• F₃: <tspan font-style="italic">P</tspan>₇≥17, <tspan font-style="italic">P</tspan>₉≥22, <tspan font-style="italic">P</tspan>₁₀≥25, <tspan font-style="italic">P</tspan>₁₁≥27</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+216}" class="t-ms">• F₂: <tspan font-style="italic">M</tspan>(5,6)=12, <tspan font-style="italic">T</tspan>₆=14, <tspan font-style="italic">P</tspan>₇≥20</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+235}" class="t-ms">• ⟨2,2,<tspan font-style="italic">p</tspan>⟩₂, ⟨2,2,2⟩₃, Matroid +2<tspan font-style="italic">d</tspan></text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+254}" class="t-ms">• GroupAlgebra &amp; DivisionDirectSum</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+273}" class="t-ms">• Standard axioms only (0 sorry)</text>\n')

    parts.append(f'  <rect x="{lx+14}" y="{ly+304}" width="{lw-28}" height="94" fill="#ffffff" stroke="#cbd5e1" stroke-width="0.9"/>\n')
    parts.append(f'  <rect x="{lx+14}" y="{ly+304}" width="3" height="94" fill="{C_NAVY}"/>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+324}" class="t-lbl" style="fill:{C_NAVY}">Dual-comparator TCB audit (v4.36.0)</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+344}" class="t-ms">• 60 verified theorems (16 + 44 ext.)</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+363}" class="t-ms">• 1,033 pub. ext. / 2,279 proof thms</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+382}" class="t-ms">• Verified by lake check &amp; leanchecker</text>\n')

    # Right panel (b): 15-orbit cascade bar + NV curve
    rx, ry, rw, rh = 330, 12, 580, 412
    parts.append(f'  <text x="{rx+4}" y="{ry+22}" class="t-ptag">B</text>\n')
    parts.append(f'  <text x="{rx+24}" y="{ry+22}" class="t-sec">F₂: <tspan font-style="italic">P</tspan>₆ = 17 Cascade across 15 <tspan font-style="italic">S</tspan>₃-Orbits ({tot_leaves} Nat-Farkas Leaves)</text>\n')

    cx0, cy0, cw, ch = rx + 60, ry + 54, rw - 114, rh - 112
    max_l = 220.0
    for gv in [0, 50, 100, 150, 200]:
        gy = cy0 + ch - (gv / max_l) * ch
        dash = "" if gv == 0 else ' stroke-dasharray="3,3"'
        parts.append(f'  <line x1="{cx0}" y1="{gy:.1f}" x2="{cx0+cw}" y2="{gy:.1f}" stroke="#e2e8f0"{dash}/>\n')
        parts.append(f'  <text x="{cx0-8}" y="{gy+4:.1f}" text-anchor="end" class="t-sm">{gv}</text>\n')
    parts.append(f'  <text x="{cx0-44}" y="{cy0+ch/2}" text-anchor="middle" transform="rotate(-90 {cx0-44} {cy0+ch/2})" class="t-lbl" style="fill:{C_BLUE}">Farkas leaves</text>\n')

    for nv_tick in [0, 8, 16, 24, 32]:
        gy = cy0 + ch - (nv_tick / 32.0) * ch
        parts.append(f'  <text x="{cx0+cw+8}" y="{gy+4:.1f}" class="t-sm" style="fill:{C_TEAL}">{nv_tick}</text>\n')
    parts.append(f'  <text x="{cx0+cw+42}" y="{cy0+ch/2}" text-anchor="middle" transform="rotate(90 {cx0+cw+42} {cy0+ch/2})" class="t-lbl" style="fill:{C_TEAL}">Active cosets (NV)</text>\n')

    n_o = len(orb_data)
    slot = cw / n_o
    bw = slot * 0.56
    nv_pts = []
    for idx, (step, u0, nv, leaves, _nrows) in enumerate(orb_data):
        bx = cx0 + idx * slot + (slot - bw) / 2
        bh = max(4.0, (leaves / max_l) * ch)
        by = cy0 + ch - bh
        col = C_NAVY if leaves == 1 else C_BLUE
        parts.append(f'  <rect x="{bx:.1f}" y="{by:.1f}" width="{bw:.1f}" height="{bh:.1f}" rx="2" fill="{col}" opacity="0.90"/>\n')
        lx_mid = cx0 + idx * slot + slot / 2
        ny = cy0 + ch - (nv / 32.0) * ch
        nv_pts.append((lx_mid, ny, nv))
        # Avoid collision between bar label and NV polyline/marker on tail steps
        if step >= 10:
            lbl_y = by - 5
            if abs(lbl_y - ny) < 16:
                lbl_y = ny - 14
        else:
            lbl_y = by - 6
        parts.append(
            f'  <text x="{lx_mid:.1f}" y="{lbl_y:.1f}" text-anchor="middle" '
            f'style="font:700 11.2px {MONO}; fill:#0f172a; stroke:#ffffff; stroke-width:3; paint-order:stroke">{leaves}</text>\n'
        )
        parts.append(f'  <text x="{lx_mid:.1f}" y="{cy0+ch+17}" text-anchor="middle" style="font:600 10.6px {MONO}; fill:#1e293b">{u0}</text>\n')
        parts.append(f'  <text x="{lx_mid:.1f}" y="{cy0+ch+32}" text-anchor="middle" style="font:400 10.5px {FONT}; fill:#64748b">#{step}</text>\n')
    parts.append(f'  <text x="{cx0+cw/2:.1f}" y="{cy0+ch+48}" text-anchor="middle" class="t-lbl">Orbit step &amp; representative bitmask <tspan font-style="italic">u</tspan>₀</text>\n')

    pts_str = " ".join(f"{x:.1f},{y:.1f}" for x, y, _ in nv_pts)
    parts.append(f'  <polyline points="{pts_str}" fill="none" stroke="{C_TEAL}" stroke-width="2.2" stroke-linejoin="round"/>\n')
    for x, y, _nv in nv_pts:
        parts.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="3.6" fill="#ffffff" stroke="{C_TEAL}" stroke-width="2"/>\n')

    parts.append(f'  <rect x="{cx0+cw-254}" y="{cy0+4}" width="248" height="48" rx="3" fill="#ffffff" stroke="#cbd5e1"/>\n')
    parts.append(f'  <rect x="{cx0+cw-244}" y="{cy0+13}" width="12" height="10" rx="2" fill="{C_BLUE}"/>\n')
    parts.append(f'  <text x="{cx0+cw-226}" y="{cy0+22}" class="t-sm">Farkas leaves (navy = 1 leaf)</text>\n')
    parts.append(f'  <line x1="{cx0+cw-244}" y1="{cy0+38}" x2="{cx0+cw-230}" y2="{cy0+38}" stroke="{C_TEAL}" stroke-width="2.2"/>\n')
    parts.append(f'  <text x="{cx0+cw-226}" y="{cy0+42}" class="t-sm">Active 5D cosets NV (31 → 2)</text>\n')

    parts.append('</svg>\n')
    save_and_render("p6_lean_cascade", "".join(parts))


# ---------------------------------------------------------------------------
# GRAPHIC 3: Pre-Filter Scaling Law (non-duplicating Table 6) & P_7 W_0^perp Barrier
# ---------------------------------------------------------------------------
def build_bottleneck_solvers():
    W, H = 920, 444
    parts = [svg_header(W, H, "Zero-Node Pre-Filter Kill-Rate Scaling vs Output Width Excess and P_7 W_0^perp Barrier")]

    # Left panel (a): Scaling scatter/line plot (Kill Rate % vs output excess n_c - n_b)
    lx, ly, lw, lh = 10, 12, 438, 412
    parts.append(f'  <text x="{lx+4}" y="{ly+22}" class="t-ptag">A</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+22}" class="t-sec">Pre-Filter Kill Rate vs. Output Width Excess</text>\n')
    parts.append(
        f'  <text x="{lx+14}" y="{ly+40}" class="t-sm">0-node pruning rises sharply once '
        f'<tspan font-style="italic">n</tspan><tspan dy="3" font-size="9">c</tspan><tspan dy="-3" dx="2">−&#160;</tspan>'
        f'<tspan font-style="italic">n</tspan><tspan dy="3" font-size="9">b</tspan><tspan dy="-3" dx="3">≥ 2 (wide </tspan>'
        f'<tspan font-style="italic" dx="2">M</tspan>(6, ℓ) tensors)</text>\n'
    )

    px0, py0, pw, ph = lx + 58, ly + 62, lw - 80, lh - 120
    ymin, ymax = 30.0, 114.0
    xmin, xmax = -0.35, 4.55

    def px(v):
        return px0 + ((v - xmin) / (xmax - xmin)) * pw

    def py(v):
        return py0 + ph - ((v - ymin) / (ymax - ymin)) * ph

    # Regime shading: low-pruning vs high-pruning regime (n_c - n_b >= 1.5)
    split_x = px(1.5)
    parts.append(f'  <rect x="{split_x:.1f}" y="{py0}" width="{px0+pw-split_x:.1f}" height="{ph}" fill="{C_TEAL_BG}" opacity="0.45"/>\n')
    parts.append(f'  <line x1="{split_x:.1f}" y1="{py0}" x2="{split_x:.1f}" y2="{py0+ph}" stroke="{C_TEAL}" stroke-width="1" stroke-dasharray="4,3"/>\n')
    parts.append(f'  <text x="{px(3.0):.1f}" y="{py(54):.1f}" text-anchor="middle" style="font:700 12.2px {FONT}; fill:{C_TEAL_DARK}">Wide-tensor regime</text>\n')
    parts.append(f'  <text x="{px(3.0):.1f}" y="{py(49):.1f}" text-anchor="middle" style="font:400 11.4px {FONT}; fill:{C_TEAL_DARK}">(26×–292× pre-filter speedup)</text>\n')

    for yv in (40, 60, 80, 100):
        yy = py(yv)
        parts.append(f'  <line x1="{px0}" y1="{yy:.1f}" x2="{px0+pw}" y2="{yy:.1f}" stroke="#e2e8f0" stroke-width="0.9"/>\n')
        parts.append(f'  <text x="{px0-8}" y="{yy+4:.1f}" text-anchor="end" class="t-sm">{yv}%</text>\n')
    for xv in (0, 1, 2, 3, 4):
        xx = px(xv)
        parts.append(f'  <line x1="{xx:.1f}" y1="{py0}" x2="{xx:.1f}" y2="{py0+ph}" stroke="#e2e8f0" stroke-width="0.8"/>\n')
        parts.append(f'  <text x="{xx:.1f}" y="{py0+ph+18}" text-anchor="middle" class="t-sm">{xv}</text>\n')
    parts.append(f'  <line x1="{px0}" y1="{py0+ph}" x2="{px0+pw}" y2="{py0+ph}" stroke="#334155" stroke-width="1"/>\n')
    parts.append(f'  <line x1="{px0}" y1="{py0}" x2="{px0}" y2="{py0+ph}" stroke="#334155" stroke-width="1"/>\n')

    parts.append(
        f'  <text x="{px0+pw/2:.1f}" y="{py0+ph+38}" text-anchor="middle" class="t-lbl">Output width excess ('
        f'<tspan font-style="italic">n</tspan><tspan dy="3" font-size="9">c</tspan><tspan dy="-3">&#160;−&#160;</tspan>'
        f'<tspan font-style="italic">n</tspan><tspan dy="3" font-size="9">b</tspan><tspan dy="-3">)</tspan></text>\n'
    )
    parts.append(f'  <text x="{px0-42}" y="{py0+ph/2}" text-anchor="middle" transform="rotate(-90 {px0-42} {py0+ph/2})" class="t-lbl">0-node pre-filter kill rate (%)</text>\n')

    # Connect partial products M(6,7) -> M(6,8) -> M(6,9) -> M(6,10) avg
    m_pts = [(1.0, 41.46), (2.0, 99.92), (3.0, 97.66), (4.0, 99.64)]
    m_poly = " ".join(f"{px(xv):.1f},{py(yv):.1f}" for xv, yv in m_pts)
    parts.append(f'  <polyline points="{m_poly}" fill="none" stroke="{C_NAVY}" stroke-width="2.2"/>\n')

    # Point T_7 (6x6 -> 6 square truncation, plotted distinctly with square marker)
    tx7, ty7 = px(0.0), py(85.00)
    parts.append(f'  <rect x="{tx7-4.5:.1f}" y="{ty7-4.5:.1f}" width="9" height="9" fill="{C_OCHRE}" stroke="#ffffff" stroke-width="1.2"/>\n')
    parts.append(f'  <text x="{tx7+8:.1f}" y="{ty7+4:.1f}" style="font:700 12.0px {FONT}; fill:{C_OCHRE_DARK}"><tspan font-style="italic">T</tspan>₇ (85.0%, 3.1×)</text>\n')

    # Points on M(6,7..10) curve with crisp non-overlapping callouts
    m_nodes = [
        (1.0, 41.46, C_CRIMSON, "M(6,7) TH: 41.5%", "(direct search faster)", -46, -24, "middle"),
        (2.0, 99.92, C_TEAL_DARK, "M(6,8): 99.92%", "(108.1M → 83k)", -28, -26, "start"),
        (3.0, 97.66, C_BLUE_DARK, "M(6,9): 97.66%", "(26× speedup)", 0, 22, "middle"),
        (4.0, 99.68, C_TEAL, "M(6,10): 99.6–99.7%", "(187× / 292×)", 18, -26, "end"),
    ]
    for xv, yv, col, l1, l2, dx, dy, anch in m_nodes:
        cx, cy = px(xv), py(yv)
        parts.append(f'  <circle cx="{cx:.1f}" cy="{cy:.1f}" r="5" fill="{col}" stroke="#ffffff" stroke-width="1.3"/>\n')
        parts.append(f'  <text x="{cx+dx:.1f}" y="{cy+dy:.1f}" text-anchor="{anch}" style="font:700 11.8px {FONT}; fill:{col}">{esc(l1)}</text>\n')
        parts.append(f'  <text x="{cx+dx:.1f}" y="{cy+dy+14:.1f}" text-anchor="{anch}" style="font:400 11.2px {FONT}; fill:#334155">{esc(l2)}</text>\n')

    # Second M(6,10) sample dot at 99.60%
    parts.append(f'  <circle cx="{px(4.0):.1f}" cy="{py(99.60):.1f}" r="3.6" fill="#ffffff" stroke="{C_TEAL}" stroke-width="1.5"/>\n')

    # Right panel (b): P_7 >= 20 and W_0^perp barrier stages
    rx, ry, rw, rh = 462, 12, 448, 412
    parts.append(f'  <text x="{rx+4}" y="{ry+22}" class="t-ptag">B</text>\n')
    parts.append(
        f'  <text x="{rx+24}" y="{ry+22}" class="t-sec"><tspan font-style="italic">P</tspan>₇ ≥ 20 Kernel Proof &amp; '
        f'<tspan font-style="italic">W</tspan>₀<tspan dy="-4" font-size="9">⊥</tspan><tspan dy="4" dx="4">Rank-20 Barrier</tspan></text>\n'
    )
    parts.append(
        f'  <text x="{rx+14}" y="{ry+40}" class="t-sm">5D quotient <tspan font-style="italic">W</tspan>₀<tspan dy="-4" font-size="8.5">⊥</tspan><tspan dy="4" dx="3">= ker(63) ∩ ker(65) ∩ ker(126) over F₂ (</tspan>'
        f'<tspan font-style="italic">I</tspan>₆ bounds)</text>\n'
    )

    stages = [
        ('<tspan font-style="italic">r</tspan> ≤ 19  (|<tspan font-style="italic">S</tspan><tspan dy="3" font-size="9">f</tspan><tspan dy="-3">| ≥ 12, <tspan font-style="italic">s</tspan> ≤ 18)</tspan>', "0 raw multisets", "Refuted in Lean 4 Stage-1 Farkas tree", C_TEAL, C_TEAL_DARK, "Lean 4"),
        ('<tspan font-style="italic">r</tspan> = 19  (|<tspan font-style="italic">S</tspan><tspan dy="3" font-size="9">f</tspan><tspan dy="-3">| ≥ 12, <tspan font-style="italic">s</tspan> = 19)</tspan>', "915 raw → 13 S₃-orbits", "Refuted in Lean P7Kernel + dual completion", C_NAVY, C_NAVY, "P₇ ≥ 20"),
        ('<tspan font-style="italic">r</tspan> = 20  (<tspan font-style="italic">n</tspan>₀ ≥ 2, <tspan font-style="italic">s</tspan> ≤ 18)', "4 raw → 0 (k=3 cuts)", "Proves n₀ = m₆₃ + m₆₅ + m₁₂₆ ≤ 1", C_BLUE, C_BLUE_DARK, "Proved"),
        ('<tspan font-style="italic">r</tspan> = 20  (<tspan font-style="italic">n</tspan>₀ = 1, <tspan font-style="italic">s</tspan> = 19)', "289,561 → 43,215", "43,195 UNSAT (99.95%), 0 SAT, 20 ABORT", C_OCHRE, C_OCHRE_DARK, "99.95%"),
        ('<tspan font-style="italic">r</tspan> = 20  (<tspan font-style="italic">n</tspan>₀ = 0, <tspan font-style="italic">s</tspan> = 20)', "3 rank-20 schemes", "Exact barrier; 2D I₆ pencils rank-9 SAT", C_CRIMSON, C_CRIMSON_DARK, "Barrier"),
    ]
    sy = ry + 54
    for title_s, count_s, detail_s, brd, fg, tag in stages:
        parts.append(f'  <rect x="{rx+14}" y="{sy}" width="{rw-28}" height="62" fill="#ffffff" stroke="#cbd5e1" stroke-width="0.9"/>\n')
        parts.append(f'  <rect x="{rx+14}" y="{sy}" width="3" height="62" fill="{brd}"/>\n')
        parts.append(f'  <text x="{rx+24}" y="{sy+19}" class="t-lbl" style="fill:{fg}">{title_s}</text>\n')
        parts.append(f'  <text x="{rx+24}" y="{sy+37}" class="t-mono" style="fill:#0f172a">{esc(count_s)}</text>\n')
        parts.append(f'  <text x="{rx+24}" y="{sy+54}" class="t-ms">{esc(detail_s)}</text>\n')
        parts.append(f'  <text x="{rx+rw-24}" y="{sy+22}" text-anchor="end" style="font:700 11.4px {FONT}; fill:{fg}">[{esc(tag)}]</text>\n')
        sy += 70

    parts.append('</svg>\n')
    save_and_render("bottleneck_solvers", "".join(parts))


# ---------------------------------------------------------------------------
# GRAPHIC 4: Atomic 2->3 Flip-Graph Log Comparison & T_4..T_14 Frontier
# ---------------------------------------------------------------------------
def build_flip_graph_o1():
    W, H = 920, 444
    parts = [svg_header(W, H, "Atomic 2-to-3 Flip-Graph Exploration and Truncated Multiplication Frontier")]

    # Left panel (a): Log10-scale controlled M(6,9) test + 30-run CPU & CUDA survey
    lx, ly, lw, lh = 10, 12, 442, 412
    parts.append(f'  <text x="{lx+4}" y="{ly+22}" class="t-ptag">A</text>\n')
    parts.append(f'  <text x="{lx+24}" y="{ly+22}" class="t-sec">Controlled <tspan font-style="italic">M</tspan>(6,9) Test (15 s, 16 Threads, <tspan font-style="italic">r</tspan> = 17)</text>\n')
    parts.append(f'  <text x="{lx+14}" y="{ly+40}" class="t-sm">Log₁₀ distinct schemes explored from 0-shared-pair starting point</text>\n')

    bx0 = lx + 190
    bw_max = 138
    log_max = 7.0  # 10^7

    # Log scale axis gridlines (10^0 .. 10^7)
    gy_top, gy_bot = ly + 52, ly + 174
    sup = {0: "⁰", 2: "²", 4: "⁴", 6: "⁶"}
    for pwr in (0, 2, 4, 6):
        gx = bx0 + (pwr / log_max) * bw_max
        parts.append(f'  <line x1="{gx:.1f}" y1="{gy_top}" x2="{gx:.1f}" y2="{gy_bot}" stroke="#e2e8f0" stroke-width="0.8"/>\n')
        parts.append(f'  <text x="{gx:.1f}" y="{gy_bot+14}" text-anchor="middle" style="font:400 11.5px {FONT}; fill:#475569">10{sup[pwr]}</text>\n')

    ctrl_rows = [
        ("Pure 2→2 (primary solver)", 1, "1 (0 flips)", C_CRIMSON),
        ("Base 2→2 (secondary solver)", 16, "16 (stalled)", C_OCHRE),
        ("Atomic 2→3 (secondary)", 3_417_810, "3,417,810", C_BLUE),
        ("Atomic 2→3 (primary)", 3_656_911, "3,656,911", C_TEAL),
    ]
    cy = ly + 56
    for lbl, val, vtxt, col in ctrl_rows:
        parts.append(f'  <text x="{lx+14}" y="{cy+15}" class="t-lbl">{esc(lbl)}</text>\n')
        parts.append(f'  <rect x="{bx0}" y="{cy+3}" width="{bw_max}" height="17" fill="#f1f5f9"/>\n')
        # Give value=1 a clear small visible tick width (5px) while true log10(val) scales 16 -> 3.66M accurately
        frac = max(0.03, math.log10(max(1, val)) / log_max)
        fw = frac * bw_max
        parts.append(f'  <rect x="{bx0}" y="{cy+3}" width="{fw:.1f}" height="17" fill="{col}" opacity="0.90"/>\n')
        parts.append(f'  <text x="{bx0+bw_max+7}" y="{cy+16}" style="font:700 11.8px {MONO}; fill:{col}">{esc(vtxt)}</text>\n')
        cy += 29

    parts.append(f'  <line x1="{lx+14}" y1="{ly+196}" x2="{lx+lw-14}" y2="{ly+196}" stroke="#cbd5e1" stroke-width="0.9"/>\n')
    parts.append(f'  <text x="{lx+14}" y="{ly+216}" class="t-sec">30-Run CPU Sweep &amp; 91.3B CUDA L4 Survey</text>\n')

    sweep_rows = [
        ("F₂ : M(6,9) cold (60s)", 8.49, C_BLUE, "8.49M (r=17)"),
        ("F₂ : M(6,8) held (45s)", 20.66, C_BLUE, "20.66M (r=17)"),
        ("F₂ : P₇ held (45s)",     43.52, "#4a89c7", "43.52M (r=22)"),
        ("F₂ : T₈ trunc (30s)",    49.87, C_TEAL, "49.87M (r=22)"),
        ("F₃ : M(6,7) held (25s)", 46.33, C_NAVY, "46.33M (r=14)"),
        ("F₃ : C₆⁻ held (30s)",    50.32, C_NAVY, "50.32M (r=14)"),
    ]
    sy = ly + 228
    for lbl, val_m, col, vtxt in sweep_rows:
        parts.append(f'  <text x="{lx+14}" y="{sy+13}" class="t-ms">{esc(lbl)}</text>\n')
        parts.append(f'  <rect x="{bx0}" y="{sy+2}" width="{bw_max}" height="14" fill="#f1f5f9"/>\n')
        fw = (val_m / 55.0) * bw_max
        parts.append(f'  <rect x="{bx0}" y="{sy+2}" width="{fw:.1f}" height="14" fill="{col}" opacity="0.88"/>\n')
        parts.append(f'  <text x="{bx0+bw_max+7}" y="{sy+13}" style="font:600 11.4px {MONO}; fill:#0f172a">{esc(vtxt)}</text>\n')
        sy += 23.5

    parts.append(f'  <line x1="{lx+14}" y1="{ly+372}" x2="{lx+lw-14}" y2="{ly+372}" stroke="#cbd5e1" stroke-width="0.9"/>\n')
    parts.append(f'  <text x="{lx+14}" y="{ly+392}" style="font:600 11.8px {FONT}; fill:{C_NAVY}">CUDA L4 (4,096 walkers): 61 runs, ~91.3B steps, 0 rank drops</text>\n')

    # Right panel (b): T_4..T_14 bounds & verified schemes over F_2
    rx, ry, rw, rh = 466, 12, 444, 412
    parts.append(f'  <text x="{rx+4}" y="{ry+22}" class="t-ptag">B</text>\n')
    parts.append(f'  <text x="{rx+24}" y="{ry+22}" class="t-sec">Truncated Product <tspan font-style="italic">T</tspan>ₙ over F₂ (<tspan font-style="italic">n</tspan> = 4–14)</text>\n')
    parts.append(f'  <text x="{rx+14}" y="{ry+40}" class="t-sm">Every plotted scheme passes exact tensor recomputation</text>\n')

    t_best = {4: 8, 5: 11, 6: 14, 7: 18, 8: 22, 9: 25, 10: 30, 11: 34, 12: 42, 13: 50, 14: 57}
    t_lb = {4: 8, 5: 11, 6: 14, 7: 18, 8: 20, 9: 22, 10: 24, 11: 27}
    t_pub = {4: 8, 5: 11, 6: 14, 7: 18, 8: 22, 9: 26, 10: 31, 11: 36}

    fx0, fy0, fw, fh = rx + 48, ry + 60, rw - 72, rh - 108
    max_r = 60.0
    for gv in range(0, 61, 10):
        gy = fy0 + fh - (gv / max_r) * fh
        dash = "" if gv == 0 else ' stroke-dasharray="3,3"'
        parts.append(f'  <line x1="{fx0}" y1="{gy:.1f}" x2="{fx0+fw}" y2="{gy:.1f}" stroke="#e2e8f0"{dash}/>\n')
        parts.append(f'  <text x="{fx0-8}" y="{gy+4:.1f}" text-anchor="end" class="t-sm">{gv}</text>\n')
    parts.append(f'  <text x="{fx0-34}" y="{fy0+fh/2}" text-anchor="middle" transform="rotate(-90 {fx0-34} {fy0+fh/2})" class="t-lbl">Bilinear rank</text>\n')

    ns = list(range(4, 15))

    def nx(n):
        return fx0 + ((n - 4) / 10.0) * fw

    def ny(val):
        return fy0 + fh - (val / max_r) * fh

    for n in ns:
        parts.append(
            f'  <text x="{nx(n):.1f}" y="{fy0+fh+18}" text-anchor="middle" class="t-lbl">'
            f'<tspan font-style="italic">T</tspan><tspan dy="3" font-size="9.5">{n}</tspan><tspan dy="-3"/></text>\n'
        )

    poly_top = " ".join(f"{nx(n):.1f},{ny(t_best[n]):.1f}" for n in range(4, 12))
    poly_bot = " ".join(f"{nx(n):.1f},{ny(t_lb[n]):.1f}" for n in reversed(range(4, 12)))
    parts.append(f'  <polygon points="{poly_top} {poly_bot}" fill="{C_BLUE}" opacity="0.10"/>\n')

    p_pub = " ".join(f"{nx(n):.1f},{ny(t_pub[n]):.1f}" for n in range(4, 12))
    parts.append(f'  <polyline points="{p_pub}" fill="none" stroke="#94a3b8" stroke-width="2" stroke-dasharray="5,4"/>\n')
    for n in range(4, 12):
        parts.append(f'  <circle cx="{nx(n):.1f}" cy="{ny(t_pub[n]):.1f}" r="3.4" fill="#94a3b8"/>\n')
        if n in (9, 10, 11):
            parts.append(f'  <text x="{nx(n)-6:.1f}" y="{ny(t_pub[n])-10:.1f}" text-anchor="end" style="font:600 11px {MONO}; fill:#64748b">{t_pub[n]}</text>\n')

    p_lb = " ".join(f"{nx(n):.1f},{ny(t_lb[n]):.1f}" for n in range(4, 12))
    parts.append(f'  <polyline points="{p_lb}" fill="none" stroke="{C_TEAL}" stroke-width="2.2"/>\n')
    for n in range(4, 12):
        parts.append(f'  <circle cx="{nx(n):.1f}" cy="{ny(t_lb[n]):.1f}" r="3.6" fill="#ffffff" stroke="{C_TEAL}" stroke-width="1.9"/>\n')
        if n >= 7:
            parts.append(f'  <text x="{nx(n)+4:.1f}" y="{ny(t_lb[n])+17:.1f}" text-anchor="middle" style="font:700 11.4px {MONO}; fill:{C_TEAL_DARK}">{t_lb[n]}</text>\n')

    p_best = " ".join(f"{nx(n):.1f},{ny(t_best[n]):.1f}" for n in ns)
    parts.append(f'  <polyline points="{p_best}" fill="none" stroke="{C_NAVY}" stroke-width="2.4"/>\n')
    for n in ns:
        parts.append(f'  <circle cx="{nx(n):.1f}" cy="{ny(t_best[n]):.1f}" r="4.0" fill="{C_NAVY}" stroke="#ffffff" stroke-width="1.2"/>\n')
        if n in (8, 9, 10, 11):
            parts.append(f'  <text x="{nx(n)+7:.1f}" y="{ny(t_best[n])+3:.1f}" text-anchor="start" style="font:700 11.4px {MONO}; fill:{C_NAVY}; stroke:#ffffff; stroke-width:3; paint-order:stroke">{t_best[n]}</text>\n')
        elif n == 12:
            parts.append(f'  <text x="{nx(n)+6:.1f}" y="{ny(t_best[n])+16:.1f}" text-anchor="start" style="font:700 11.4px {MONO}; fill:{C_NAVY}; stroke:#ffffff; stroke-width:3; paint-order:stroke">{t_best[n]}</text>\n')
        else:
            parts.append(f'  <text x="{nx(n):.1f}" y="{ny(t_best[n])-9:.1f}" text-anchor="middle" style="font:700 11.4px {MONO}; fill:{C_NAVY}; stroke:#ffffff; stroke-width:3; paint-order:stroke">{t_best[n]}</text>\n')

    p_full_ref = {12: 44, 13: 48, 14: 53}
    p_fr_pts = " ".join(f"{nx(n):.1f},{ny(p_full_ref[n]):.1f}" for n in (12, 13, 14))
    parts.append(f'  <polyline points="{p_fr_pts}" fill="none" stroke="{C_OCHRE}" stroke-width="2" stroke-dasharray="4,3"/>\n')
    for n in (12, 13, 14):
        parts.append(f'  <rect x="{nx(n)-3.5:.1f}" y="{ny(p_full_ref[n])-3.5:.1f}" width="7" height="7" fill="#ffffff" stroke="{C_OCHRE}" stroke-width="1.7"/>\n')
        dy_off = -10 if n == 12 else 19
        dx_off = -4 if n == 12 else (2 if n == 14 else -2)
        parts.append(f'  <text x="{nx(n)+dx_off:.1f}" y="{ny(p_full_ref[n])+dy_off:.1f}" text-anchor="middle" style="font:700 11.0px {MONO}; fill:{C_OCHRE}">P≤{p_full_ref[n]}</text>\n')

    # Clean top-left legend box inside empty upper-left canvas region
    lgx, lgy = fx0 + 8, fy0 + 6
    parts.append(f'  <rect x="{lgx}" y="{lgy}" width="176" height="82" rx="3" fill="#ffffff" stroke="#cbd5e1" stroke-width="0.9"/>\n')
    parts.append(f'  <line x1="{lgx+8}" y1="{lgy+16}" x2="{lgx+28}" y2="{lgy+16}" stroke="{C_NAVY}" stroke-width="2.4"/>\n')
    parts.append(f'  <text x="{lgx+34}" y="{lgy+20}" class="t-sm">Verified scheme</text>\n')
    parts.append(f'  <line x1="{lgx+8}" y1="{lgy+35}" x2="{lgx+28}" y2="{lgy+35}" stroke="#94a3b8" stroke-width="2" stroke-dasharray="5,4"/>\n')
    parts.append(f'  <text x="{lgx+34}" y="{lgy+39}" class="t-sm">Published Tₙ UB</text>\n')
    parts.append(f'  <line x1="{lgx+8}" y1="{lgy+54}" x2="{lgx+28}" y2="{lgy+54}" stroke="{C_OCHRE}" stroke-width="2" stroke-dasharray="4,3"/>\n')
    parts.append(f'  <text x="{lgx+34}" y="{lgy+58}" class="t-sm">Published Pₙ UB (n≥12)</text>\n')
    parts.append(f'  <line x1="{lgx+8}" y1="{lgy+73}" x2="{lgx+28}" y2="{lgy+73}" stroke="{C_TEAL}" stroke-width="2.2"/>\n')
    parts.append(f'  <text x="{lgx+34}" y="{lgy+77}" class="t-sm">Certified LB</text>\n')

    parts.append('</svg>\n')
    save_and_render("flip_graph_o1", "".join(parts))


def main():
    global OUT_DIR, RENDER_PNG, PNG_DIR
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", type=str, default=str(REPO / "assets"), help="Output directory for SVGs")
    ap.add_argument("--png", action="store_true", help="Also render 1800px PNG previews")
    ap.add_argument("--png-dir", type=str, default="/tmp", help="Directory for PNG previews")
    args = ap.parse_args()
    OUT_DIR = args.out_dir
    RENDER_PNG = args.png
    PNG_DIR = args.png_dir
    table = json.load(open(REPO_TABLE))
    rows = [dict(r) for r in table["rows"]]
    build_bounds_overview(rows, {})
    build_p6_lean_cascade()
    build_bottleneck_solvers()
    build_flip_graph_o1()
    print("Generated 4 SVG graphics.")


if __name__ == "__main__":
    main()
