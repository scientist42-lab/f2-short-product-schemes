# Manuscript: Certified Bilinear Rank Bounds and Multiplication Schemes for Small Polynomial Products, Matrices, and Tensors over F2 and F3

This directory contains the complete arXiv-ready LaTeX manuscript (`cs.SC` / *Journal of Symbolic Computation* / *ISSAC* format) together with programmatic table/figure generators and automated integrity verification.

## Files

| File | Description |
| :--- | :--- |
| [`main.tex`](main.tex) | Complete LaTeX source (standard `amsart` + `amssymb`/`booktabs`/`tabularx`/`hyperref`, arXiv/Overleaf/`tectonic` compatible) |
| [`main.bbl`](main.bbl) | Pre-generated BibTeX bibliography (`plain.bst`) required for arXiv AutoTeX submissions |
| [`main.pdf`](main.pdf) | Compiled A4 PDF (built via `tectonic`, 0 Overfull `\hbox` warnings) |
| [`references.bib`](references.bib) | 56 verified BibTeX references (100% cited, zero undefined/unused keys) |
| [`macros_generated.tex`](macros_generated.tex) | Auto-generated summary macros (`\TotalCells`, `\ExactCells`, `\BelowPubCells`, `\MaxGap`) from `../table.json` |
| [`tables_generated.tex`](tables_generated.tex) | Auto-generated Appendix A tables (all 105 cells over $\mathbb{F}_2$ and $\mathbb{F}_3$) from `../table.json` |
| [`figures/*.pdf`](figures/) | 6 lossless PDF-1.5 vector figures exported directly from `../assets/*.svg` |
| [`gen_tables_tex.py`](gen_tables_tex.py) | Regenerates `macros_generated.tex` and `tables_generated.tex` from `../table.json` |
| [`make_blueprint_graphic.py`](make_blueprint_graphic.py) | Regenerates Figure 1 (`../assets/proof_blueprint.svg` & `figures/proof_blueprint.pdf`) |
| [`make_tensors_graphic.py`](make_tensors_graphic.py) | Regenerates Figure 5 (`../assets/generalized_groups_tensors.svg` & `figures/generalized_groups_tensors.pdf`) |
| [`build_explorer_html.py`](build_explorer_html.py) | Regenerates the static GitHub Pages explorer (`../docs/index.html`) |
| [`check_paper_integrity.py`](check_paper_integrity.py) | Automated integrity checker (BibTeX, `main.bbl`, LaTeX structure, `tabularx`, SVG XML, macros/tables sync, ground-truth numbers, writing hygiene) |

## Compiling to PDF (Local Tectonic, TeX Live, Overleaf, or arXiv)

```bash
cd paper
python3 -I gen_tables_tex.py
python3 -I check_paper_integrity.py
# Option A: Tectonic (single command, automatically runs BibTeX; add -k to keep main.bbl)
tectonic -X compile -k main.tex
# Option B: TeX Live / Overleaf / arXiv
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

For **arXiv AutoTeX**, upload `main.tex`, `main.bbl`, `macros_generated.tex`, `tables_generated.tex`, and `figures/*.pdf` directly (arXiv does not run `bibtex`, so `main.bbl` is required; for **Overleaf**, also include `references.bib`). No custom style files or non-standard TeX packages are required.
