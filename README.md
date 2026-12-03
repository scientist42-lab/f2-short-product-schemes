# Bilinear Multiplication Schemes and Certified Lower Bounds over $\mathbb{F}_2$ and $\mathbb{F}_3$

[![Verify](https://github.com/scientist42-lab/f2-short-product-schemes/actions/workflows/verify.yml/badge.svg)](https://github.com/scientist42-lab/f2-short-product-schemes/actions/workflows/verify.yml)
[![Lean 4 Kernel](https://github.com/scientist42-lab/f2-short-product-schemes/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/scientist42-lab/f2-short-product-schemes/actions/workflows/lean-verify.yml)
[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/scientist42-lab/f2-short-product-schemes/blob/main/reproduce.ipynb)
[![Interactive Explorer](https://img.shields.io/badge/Interactive-L0%20Blueprint%20%26%20Explorer-2b6cb0?style=flat-square)](https://scientist42-lab.github.io/f2-short-product-schemes/)
[![Lean 4 v4.36.0](https://img.shields.io/badge/Lean%204-v4.36.0-1e3a5f?style=flat-square)](lean/lean-toolchain)
[![Manuscript PDF](https://img.shields.io/badge/Manuscript-PDF-0f766e?style=flat-square)](paper/main.pdf)
[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774918.svg)](https://doi.org/10.5281/zenodo.24774918)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774765.svg)](https://doi.org/10.5281/zenodo.24774765)
[![License: MIT](https://img.shields.io/badge/License-MIT-475569?style=flat-square)](LICENSE)

This repository accompanies [*Certified Bilinear Rank Bounds and Multiplication Schemes for Small Polynomial Products, Matrices, and Tensors over $\mathbb{F}_2$ and $\mathbb{F}_3$*](paper/main.pdf) (interactive L0 Blueprint & Explorer: [GitHub Pages](https://scientist42-lab.github.io/f2-short-product-schemes/) / [`docs/index.html`](docs/index.html); one-click Colab verification: [`reproduce.ipynb`](reproduce.ipynb)). It provides explicit bilinear multiplication schemes, zero-Mathlib Lean 4 kernel proofs, exact rational LP and SAT certificates, characteristic-0 lifted schemes over $\mathbb{Z}$, $\mathbb{Z}[1/2]$, and $\mathbb{Z}[1/5]$, and end-to-end verification scripts across 105 polynomial products ($n = 2 \dots 11$), small matrix multiplications, finite field extensions, quotient rings, and all 14 finite group algebras of order $\le 8$.

> **Scope:** All upper-bound comparisons are relative to the previously published baseline tables cited in [`paper/main.pdf`](paper/main.pdf) (Section 2.4).

---

## Summary of Verified Artifacts

| Component | Scope and Principal Results | Verification Standard | Primary Files |
| :--- | :--- | :--- | :--- |
| **Polynomial Compendium** | 105 cells (49 over $\mathbb{F}_2$, 56 over $\mathbb{F}_3$; $n = 2 \dots 11$), **53 exact** (25/49 $\mathbb{F}_2$, 28/56 $\mathbb{F}_3$), max gap 8, 29 schemes below pre-Nov-2026 published UB (23 inclusive of Nov 2026 preprints), plus 3 extra $\mathbb{F}_2$ schemes ($T_{12}=42, T_{13}=50, T_{14}=57$) | Exact tensor recomputation + 1,944/1,944 mutant rejections (`verify.py --selftest`) | [`TABLE.md`](TABLE.md), [`table.json`](table.json), [`schemes/`](schemes/) |
| **Lean 4 Kernel Suite** | **60 comparator-audited headline theorems** (16 frozen + 44 extension) across **26 Lake `defaultTargets`**, backed by **1,033 public auxiliary extension theorems** (1,764 public / 2,279 total proof-module theorems/lemmas; `v4.36.0`, zero Mathlib, zero `sorry` outside Challenge files, zero `native_decide`/`bv_decide`) | Dual `lake comparator` + `lake check` + `lake env leanchecker` (`[propext, Classical.choice, Quot.sound]` only) | [`lean/Challenge.lean`](lean/Challenge.lean), [`lean/ChallengeExtensions.lean`](lean/ChallengeExtensions.lean), [`formalization.yaml`](formalization.yaml), [`lean/lakefile.toml`](lean/lakefile.toml) |
| **Generalized Tensors** | **31 verified schemes** (558/558 mutants rejected): **21 exact ranks** (order-$\le 8$ finite group-algebra atlas over $\mathbb{F}_2$ & $\mathbb{F}_3$: 24/28 exact, incl. $\mathbb{F}_2[Q_8]=20$, $\mathbb{F}_2[D_4]=20$, $\mathbb{F}_3[S_3]=12$, $\mathbb{F}_{81}/\mathbb{F}_3=9$), 7 open intervals, 3 structural compositions | Pure-Lean reductions, radical-ideal elimination ladders, exact `Fraction` LP duals, and independent solver chains | [`schemes/tensors/`](schemes/tensors/), [`lower_bounds/general_lp/`](lower_bounds/general_lp/) |
| **Char-0 Lifting & Cost Analysis** | **13 lifted schemes** (7 in $\mathbb{Z}$, 5 in $\mathbb{Z}[1/2]$, 1 in $\mathbb{Z}[1/5]$; `MatMul_3x3x3` pure $\{-1,0,+1\}$ `nnz 302 -> 142`), mod-2 obstruction on 26/56 $\mathbb{F}_3$ cells (`13` newly proved $\mathbb{F}_2$ walls + `4` Tier-2 SAT/LRAT + `9` prior/coding/re-certified), exact break-even cost ratios $\rho_{\min} \in [1.87, 14.00]$ vs. scalar `int64_t` CPU (`0.18x–0.63x`) | `verify_lifted_Z.py --selftest` (234/234 mutants), `paper/check_paper_integrity.py`, `check_repo_consistency.py`, SHA-256 digests | [`schemes/lifted_Z/`](schemes/lifted_Z/), [`upper_bounds/`](upper_bounds/), [`paper/main.pdf`](paper/main.pdf) |

---

## Proof-Dependency Blueprint (L0)

![Level L0 Proof-Dependency Blueprint](assets/proof_blueprint.svg)

*Figure 0: Level-L0 proof-dependency architecture linking universal reductions (Section 2), pure Lean 4 kernel proofs (Section 3, 60 comparator-audited headline theorems / 26 Lake targets), hybrid exact closures (Sections 4–5), and upper-bound flip graphs / characteristic-0 lifting (Section 6).*

---

## Intuition Behind the Methods

Multiplying two $n$-term polynomials or two small matrices naively requires $n^2$ pairwise multiplications. A **bilinear scheme of rank $r$** computes the same bilinear map using only $r$ products of linear combinations of the inputs (just as Karatsuba multiplies two 2-term polynomials in 3 products instead of 4). Checking an upper bound takes milliseconds by expanding the $r$ products and matching the target tensor; proving a matching lower bound (ruling out every rank-$(r-1)$ scheme) is the difficult direction. Five mechanisms drive the proofs and search tools here:

1. **Substitution and orbit collapse:** Every valid scheme has at least one multiplication active on a required input direction. Setting that linear form to zero eliminates one multiplication and lowers the input dimension by 1. Algebra automorphisms (polynomial shifts and reversals, matrix basis changes $\mathrm{GL}_m \times \mathrm{GL}_n$, or ring units) collapse thousands of equivalent subproblems into a small set of canonical orbits.
2. **Subspace shadows and exact Farkas certificates:** Every 1D line, 2D plane, and 3D subspace of inputs must be hit by enough active multiplications to span its image. When a linear program shows that $r-1$ multiplications cannot cover all subspace requirements, Farkas' lemma produces a short list of positive integer weights certifying an arithmetic contradiction directly inside the Lean 4 kernel, with zero trust in any LP solver.
3. **Exact completion search and right-associativity symmetry breaking:** When subspace bounds leave candidate left-factor multisets, exact backtracking (`vs3`, `vs3_sym`, `f3_cs`) checks whether matching right and output factors exist. For $\mathbb{F}_2[D_4]$, right-multiplying the second input by any unit $r$ and the output by $r^{-1}$ obeys $a(br)r^{-1} = ab$: all left factors stay fixed while $(v, w)$ ranges over 128 equivalent solutions, letting `vs3_sym` prune 128-fold duplicate branches without losing completeness.
4. **Radical-ideal peeling and Matroid Union:** In non-commutative group algebras ($\mathbb{F}_2[Q_8]$, $\mathbb{F}_2[D_4]$, $\mathbb{F}_3[S_3]$), powers of the Jacobson radical ($I^2, I^3, J^2$) act as a low-rank outer shell peeled off by our *Radical-Ideal Elimination Ladder* to expose a rigid core (for $\mathbb{F}_2[D_4]$, all 4,096 normalized 5D complements collapse to one orbit $W_5^*$). For rings that split via CRT into blocks $A \oplus B$, our zero-Mathlib Lean 4 proof of *Edmonds' Matroid-Union Theorem* adds exact rank lower bounds without cross-talk.
5. **Flip graphs, Mod-2 obstructions, and Hensel lifting:** To search for lower-rank or sparser schemes, flip graphs rewrite pairs of products into equivalent ones using atomic `2 -> 3` transitions to escape zero-pair deadlocks. When lifting $\mathbb{F}_3$ schemes to characteristic 0, certified $\mathbb{F}_2$ lower bounds act as a *Mod-2 obstruction* (blocking 26/56 $\mathbb{F}_3$ polynomial schemes over $\mathbb{Z}$, since any integer scheme reduces modulo 2). Unblocked schemes lift via sparsity-guided flips and 3-adic Hensel lifting into $\mathbb{Z}$, $\mathbb{Z}[1/2]$, and $\mathbb{Z}[1/5]$, where exact break-even cost ratios $\rho_{\min} = (A_{\mathrm{CSE}} - A_{\mathrm{SB}})/(M_{\mathrm{SB}} - r) \in [1.87, 14.00]$ quantify why scalar FMA/register-limited `int64_t` CPUs run slower ($0.18\times$–$0.63\times$) while multiplication-dominated regimes ($\rho \gg \rho_{\min}$) gain.

---

## Quick Verification

All 139 finite-field schemes (2,502 mutant rejections), all 13 characteristic-0 lifted schemes (234 mutant rejections), repository/table/manuscript/GFM-table consistency, all 187 SHA-256 manifest digests, and the generalized LP self-tests run in ~8 seconds (or in one click via [`reproduce.ipynb`](reproduce.ipynb) on Google Colab; `verify.py`, `verify_lifted_Z.py`, and `check_repo_consistency.py` use Python 3 stdlib only; `general_lp/` requires `numpy` and `scipy`):

```bash
python3 -I verify.py --selftest schemes/F2/*.json schemes/F3/*.json
python3 -I verify.py --selftest schemes/F2_extra/*.json
python3 -I verify.py --selftest schemes/tensors/*.json
python3 -I upper_bounds/verify_lifted_Z.py --selftest schemes/lifted_Z/*.json
python3 -I check_repo_consistency.py
python3 -I lower_bounds/general_lp/tensor_lp.py --selftest
python3 -I lower_bounds/general_lp/aut_tensor.py --selftest
python3 -I lower_bounds/general_lp/general_3d_unsat.py --selftest
```

To verify all **60 comparator-audited headline theorems** and **26 Lake targets** (`1,033` public extension / `2,279` total proof-module theorems/lemmas, `leanprover/lean4:v4.36.0`):

```bash
bash lean/p4_p5_p6_kernel/build.sh
```

Full replay commands for every solver chain, certificate, `leanchecker` module check, and benchmark are collected in [`REPRODUCE.md`](REPRODUCE.md); verification tiers are specified in [`MATH_PROTOCOL.md`](MATH_PROTOCOL.md).

---

## Polynomial Compendium (105 Cells over $\mathbb{F}_2$ and $\mathbb{F}_3$)

![Bilinear Rank Bounds Overview across all 105 cells over F2 and F3](assets/bounds_overview.svg)

*Figure 1: Certified lower bounds and verified scheme ranks across all 105 polynomial multiplication cells over $\mathbb{F}_2$ and $\mathbb{F}_3$ ($n = 2 \dots 11$). Navy borders indicate the 52 cells proved, tightened, or upgraded to pure Lean 4 kernels.*

**53 of 105 cells are exact** (lower bound equals the rank of the verified scheme in this repository: 25/49 over $\mathbb{F}_2$ and 28/56 over $\mathbb{F}_3$). The largest gap is 8. Complete cell-by-cell data live in [`TABLE.md`](TABLE.md) and [`table.json`](table.json).

### Family × Degree Summary

Families for $a, b \in \mathbb{F}_q^n$: full product $P_n$ ($2n-1$ outputs), truncated product $T_n = a \cdot b \bmod x^n$, intermediate truncation $M(n,\ell)$ (lowest $\ell$ terms, $n < \ell < 2n-1$), cyclic product $C_n \bmod (x^n-1)$, and negacyclic product $C_n^- \bmod (x^n+1)$ over $\mathbb{F}_3$.

| Field & Family | Exact Closed Cells (Gap = 0) | Open Frontier `[LB, UB]` | Exact / Total | Max Gap | Below UB Read |
| :--- | :--- | :--- | :---: | :---: | :---: |
| $\mathbb{F}_2: P_n$ | $n=2\dots 6$ (`3, 6, 9, 13, 17`) | `P7 [20,22]`, `P8 [21,26]`, `P9 [26,30]`, `P10 [29,35]`, `P11 [31,39]` | 5 / 10 | 8 | 0 |
| $\mathbb{F}_2: T_n$ | $n=2\dots 7$ (`3, 5, 8, 11, 14, 18`) | `T8 [20,22]`, `T9 [22,25]`, `T10 [24,30]`, `T11 [27,34]` | 6 / 10 | 7 | 3 |
| $\mathbb{F}_2: C_n$ | $n=2\dots 7, 9$ (`3, 4, 8, 10, 12, 13, 19`) | `C8 [20,22]`, `C10 [24,27]`, `C11 [28,36]` | 7 / 10 | 8 | 0 |
| $\mathbb{F}_2: M(n,\ell)$ | `(4,5)=9, (4,6)=9, (5,6)=12, (5,7)=13, (5,8)=13, (6,7)=16, (6,10)=17` | `M(6,8..9) [16,17]`, `M(7,8..11) [18,20..22]`, $n=8\dots 10$ | 7 / 19 | 7 | 9 |
| $\mathbb{F}_3: P_n$ | $n=2\dots 6$ (`3, 6, 9, 12, 15`) | `P7 [17,19]`, `P8 [19,23]`, `P9 [22,27]`, `P10 [25,31]`, `P11 [27,35]` | 5 / 10 | 8 | 0 |
| $\mathbb{F}_3: T_n$ | $n=2\dots 7$ (`3, 5, 8, 10, 13, 16`) | `T8 [18,19]`, `T9 [20,23]`, `T10 [22,26]`, `T11 [24,30]` | 6 / 10 | 6 | 6 |
| $\mathbb{F}_3: C_n$ | $n=2\dots 6, 8$ (`2, 5, 5, 10, 10, 11`) | `C7 [15,16]`, `C9 [20,23]`, `C10 [19,20]`, `C11 [21,23]` | 6 / 10 | 3 | 1 |
| $\mathbb{F}_3: C_n^-$ | $n=2\dots 6$ (`3, 5, 6, 10, 14`) | `Cneg7 [15,16]`, `Cneg8 [17,18]`, `Cneg9 [20,23]`, `Cneg10 [20,21]`, `Cneg11 [21,23]` | 5 / 10 | 3 | 2 |
| $\mathbb{F}_3: M(n,\ell)$ | `(4,5)=8, (4,6)=9, (5,6)=11, (5,7)=12, (5,8)=12, (6,7)=14` | `M(6,8..10) [14,15]`, `M(7,8..11) [16,17..19]`, $n=8\dots 10$ | 6 / 16 | 6 | 8 |
| **Total** | **53 exact** (25/49 $\mathbb{F}_2$, 28/56 $\mathbb{F}_3$) | **52 open** | **53 / 105** | **8** | **29** |

<details>
<summary><strong>All 29 verified schemes strictly below published upper bounds we read</strong></summary>

Per-cell literature citations are stored in [`table.json`](table.json) and [`paper/references.bib`](paper/references.bib) (primarily Wang 2026, arXiv:2603.07280v11, and references therein).

| Cell | UB Read | Scheme | LB | Status | File |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `F2 T9` | 26 | 25 | 22 | open | [`schemes/F2/T9_r25.json`](schemes/F2/T9_r25.json) |
| `F2 T10` | 31 | 30 | 24 | open | [`schemes/F2/T10_r30.json`](schemes/F2/T10_r30.json) |
| `F2 T11` | 36 | 34 | 27 | open | [`schemes/F2/T11_r34.json`](schemes/F2/T11_r34.json) |
| `F2 M7_8` | 21 | 20 | 18 | open | [`schemes/F2/M7_8_r20.json`](schemes/F2/M7_8_r20.json) |
| `F2 M7_9` | 22 | 21 | 18 | open | [`schemes/F2/M7_9_r21.json`](schemes/F2/M7_9_r21.json) |
| `F2 M7_10` | 22 | 21 | 18 | open | [`schemes/F2/M7_10_r21.json`](schemes/F2/M7_10_r21.json) |
| `F2 M8_9` | 25 | 23 | 20 | open | [`schemes/F2/M8_9_r23.json`](schemes/F2/M8_9_r23.json) |
| `F2 M8_10` | 26 | 25 | 20 | open | [`schemes/F2/M8_10_r25.json`](schemes/F2/M8_10_r25.json) |
| `F2 M8_11` | 26 | 25 | 20 | open | [`schemes/F2/M8_11_r25.json`](schemes/F2/M8_11_r25.json) |
| `F2 M9_10` | 29 | 28 | 22 | open | [`schemes/F2/M9_10_r28.json`](schemes/F2/M9_10_r28.json) |
| `F2 M9_11` | 30 | 29 | 22 | open | [`schemes/F2/M9_11_r29.json`](schemes/F2/M9_11_r29.json) |
| `F2 M10_11` | 34 | 32 | 25 | open | [`schemes/F2/M10_11_r32.json`](schemes/F2/M10_11_r32.json) |
| `F3 T6` | 14 | 13 | 13 | exact | [`schemes/F3/T6_r13.json`](schemes/F3/T6_r13.json) |
| `F3 Cneg6` | 15 | 14 | 14 | exact | [`schemes/F3/Cneg6_r14.json`](schemes/F3/Cneg6_r14.json) |
| `F3 T7` | 18 | 16 | 16 | exact | [`schemes/F3/T7_r16.json`](schemes/F3/T7_r16.json) |
| `F3 T8` | 22 | 19 | 18 | open | [`schemes/F3/T8_r19.json`](schemes/F3/T8_r19.json) |
| `F3 T9` | 26 | 23 | 20 | open | [`schemes/F3/T9_r23.json`](schemes/F3/T9_r23.json) |
| `F3 C9` | 26 | 23 | 20 | open | [`schemes/F3/C9_r23.json`](schemes/F3/C9_r23.json) |
| `F3 Cneg9` | 26 | 23 | 20 | open | [`schemes/F3/Cneg9_r23.json`](schemes/F3/Cneg9_r23.json) |
| `F3 T10` | 31 | 26 | 22 | open | [`schemes/F3/T10_r26.json`](schemes/F3/T10_r26.json) |
| `F3 T11` | 35 | 30 | 24 | open | [`schemes/F3/T11_r30.json`](schemes/F3/T11_r30.json) |
| `F3 M4_5` | 9 | 8 | 8 | exact | [`schemes/F3/M4_5_r8.json`](schemes/F3/M4_5_r8.json) |
| `F3 M5_6` | 12 | 11 | 11 | exact | [`schemes/F3/M5_6_r11.json`](schemes/F3/M5_6_r11.json) |
| `F3 M6_7` | 15 | 14 | 14 | exact | [`schemes/F3/M6_7_r14.json`](schemes/F3/M6_7_r14.json) |
| `F3 M7_8` | 19 | 17 | 16 | open | [`schemes/F3/M7_8_r17.json`](schemes/F3/M7_8_r17.json) |
| `F3 M7_9` | 19 | 18 | 16 | open | [`schemes/F3/M7_9_r18.json`](schemes/F3/M7_9_r18.json) |
| `F3 M8_9` | 23 | 21 | 18 | open | [`schemes/F3/M8_9_r21.json`](schemes/F3/M8_9_r21.json) |
| `F3 M9_10` | 27 | 24 | 20 | open | [`schemes/F3/M9_10_r24.json`](schemes/F3/M9_10_r24.json) |
| `F3 M10_11` | 31 | 28 | 22 | open | [`schemes/F3/M10_11_r28.json`](schemes/F3/M10_11_r28.json) |

</details>

---

## Pure Lean 4 Kernel Suite (`lean/`: 60 Headline Comparator Theorems, 26 Targets)

![Pure Lean 4 Kernel Proofs and Cascading Farkas Elimination](assets/p6_lean_cascade.svg)

*Figure 2: Zero-Mathlib Lean 4 kernel formalization (`v4.36.0`): dual comparator challenges (16 frozen + 44 extension), cascading `Nat` Farkas trees, automorphism reductions, radical-ideal ladders, and universal division-algebra Matroid Union.*

Every proof in [`lean/`](lean/) compiles under `leanprover/lean4:v4.36.0` with zero Mathlib, zero `native_decide`, zero `bv_decide`, zero `sorry` outside [`lean/Challenge.lean`](lean/Challenge.lean) and [`lean/ChallengeExtensions.lean`](lean/ChallengeExtensions.lean), and axioms strictly within `[propext, Classical.choice, Quot.sound]`. The 16 frozen statements in `Challenge.lean` are audited against [`lean/Solution.lean`](lean/Solution.lean) by `lake comparator --config=comparator.json`, and 44 extension headline theorems in `ChallengeExtensions.lean` are audited against [`lean/SolutionExtensions.lean`](lean/SolutionExtensions.lean) by `lake comparator --config=comparator_extensions.json`, backed by 1,033 public auxiliary theorems (1,764 public / 2,279 total proof-module theorems/lemmas) checked by `lake check` and `lake env leanchecker`.

| Module(s) | Pub. Thms | Audit Mechanism | Main Formalized Results |
| :--- | ---: | :--- | :--- |
| [`Challenge.lean`](lean/Challenge.lean) / [`Solution.lean`](lean/Solution.lean) (`P4..P7`, `F3P6`, `M56`, `Lemma23`, `M67Symmetry`) | 16 | `lake comparator` | `F2: P4>=9, P5>=13, P6=17` (518 Farkas leaves), `P7>=20` (5D `W_0^perp` + 13 `S_3`-orbits), `M(5,6)=12`, `T6=14`, `M67->TH` (`Aut_32`), universal `Lemma 2.3`, `F3: P6=15` (303 leaves), sharpness witnesses |
| [`ChallengeExtensions.lean`](lean/ChallengeExtensions.lean) / [`SolutionExtensions.lean`](lean/SolutionExtensions.lean) | 44 | `lake comparator` + `leanchecker` | 44 headline theorems spanning `F3:P7..P11`, `DivisionDirectSum` (`+2d` uncond., ord-8 `F_3[G]`, `C8=11`), `DirectSumMatroid` (`F_9/T_2 +3`, `F_81 +8`), `GroupAlgebraLadder` (`Q_8>=18, D_4>=17`), `MatMulKernel`, and CRT reductions (`F3_Cneg6`, `F_729`) |
| `14 extension modules` (incl. `DivisionDirectSum`, `DirectSumMatroid`, `GroupAlgebraLadder`, `BilinearGeneralizations`, `MatMulKernel`, `F3PolyIrredCore`..`F3P11Bounds`) | 1,033 (1,764 / 2,279 all) | `lake check` + `leanchecker` | Full auxiliary proof libraries behind all 44 comparator-audited extension statements |
| **Total (26 Lake default targets)** | **60 headline (16+44) / 1,033 ext.** | `build.sh` | **Zero Mathlib, zero `sorry` in proofs, dual `lake comparator` + `leanchecker`** |

---

## Certified Lower Bounds, Generalized Tensors, and Flip-Graph Search

![Pre-Filter Scaling and P7 Barrier Landscape](assets/bottleneck_solvers.svg)

*Figure 3: Zero-node pre-filter scaling on wider tensors (closing `F2: M(6,7)=16`, `T7=18`, `M(6,10)=17`) alongside the Lean 4 verified `F2: P7 >= 20` proof and `W_0^perp` rank-20 barrier.*

Every lower bound sits in one of four verification tiers (details in [`MATH_PROTOCOL.md`](MATH_PROTOCOL.md)):
- **Tier 1 (Pure Lean 4 kernel):** 60 comparator-audited headline theorems across 26 Lake targets (backed by 1,033 public auxiliary extension theorems / 2,279 total proof-module theorems/lemmas).
- **Tier 2 (Dual-checked LRAT & exact `Fraction` LP):** CaDiCaL LRAT proofs checked by two independent verifiers plus CryptoMiniSat5 (`F2: C6=12, M(5,7)=M(5,8)=13, M(6,9)>=16`; `F3: T6=13, M(4,6)=9, M(5,6)=11`), exact rank-profile LP duals, and 21 generalized exact `Fraction` LP certificates in [`lower_bounds/general_lp/work/certs/`](lower_bounds/general_lp/work/certs/).
- **Tier 3 (Pure-Lean reductions + independent C/C++/SAT solver chains & controls):** Exact polynomial closures (`F2: M(6,7)=16 -> T7=18` formalized + 9 cascades, `M(6,10)=17`, `M(6,8)>=16`, `C10>=24`; `F3: M(5,7)=M(5,8)=12`, `M(6,7)=14 -> T7=16` + 16 cascades, `Cneg6=14`, `F_729>=14 => C7, Cneg7>=15`) and generalized tensor closures (`F_81/F_3=9`, `F_3[S_3]=12`, `F_2[Q_8]=20`, `F_2[D_4]=20`, `F_2[C_4 x C_2]>=20`, `F_2[C_2^3]>=19`), plus 5 strictly subsumed generic MatMul sanity checks in Table 8 of the manuscript.
- **Tier 4 (Exact tensor recomputation):** `verify.py --selftest` across all 139 finite-field schemes (2,502/2,502 mutants rejected).

### Generalized Matrix, Field, Quotient, and Group-Algebra Tensors (`schemes/tensors/`)

![Generalized Bilinear Tensors: Order-8 Group-Algebra Atlas, Matrix Products, and Field Extensions](assets/generalized_groups_tensors.svg)

*Figure 4: Order-$\le 8$ finite group-algebra atlas across all 14 groups over $\mathbb{F}_2$ and $\mathbb{F}_3$ (24/28 exact) alongside matrix multiplication tensors $\langle m, n, p\rangle_q$ (bottom 5 strictly subsumed by prior literature) and finite field extensions $\mathbb{F}_{q^d}/\mathbb{F}_q$ (31 verified schemes in `schemes/tensors/`).*

- **21 exact ranks closed:** `<2,2,2>_2=7`, `<2,2,2>_3=7`, `<2,2,3>_2=11`, `<2,2,3>_3=11`, `<2,2,4>_2=14`, `<2,3,3>_2=15`, $\mathbb{F}_{16}/\mathbb{F}_2=9$, $\mathbb{F}_{27}/\mathbb{F}_3=6$, $\mathbb{F}_{81}/\mathbb{F}_3=9$, $\mathbb{F}_{32}/\mathbb{F}_2=13$, $\mathbb{F}_3[V_4]=4$, $\mathbb{F}_2[V_4]=8$, $\mathbb{F}_2[S_3]=10$, $\mathbb{F}_3[S_3]=12$, $\mathbb{F}_9[y]/(y^3)=14$, $\mathbb{F}_3[C_2^3]=8$, $\mathbb{F}_3[C_4\times C_2]=10$, $\mathbb{F}_3[D_4]=11$, $\mathbb{F}_3[Q_8]=11$, $\mathbb{F}_2[Q_8]=20$, and $\mathbb{F}_2[D_4]=20$.
- **7 open intervals:** $\mathbb{F}_2[C_4\times C_2]\in[20,21]$, $\mathbb{F}_2[C_2^3]\in[19,21]$, `<2,3,3>_3 in [14,15]`, `<2,3,4>_2 in [18,20]`, `<3,3,3>_2 in [16,23]`, `<3,3,3>_3 in [15,23]`, `<4,4,4>_2 in [28,47]` (Apache-2.0 AlphaTensor provenance).
- **3 structural compositions:** `<2,2,2>_2 ⊕ <2,2,2>_2` (14), $\mathbb{F}_9 \otimes T_3$ (15), `<2,2,2>_2 ⊗ <2,2,2>_2` (49).

<details>
<summary><strong>Full 31-tensor table (21 exact, 7 open intervals, 3 structural compositions)</strong></summary>

| Tensor | Field | Rank / Interval | Lower-Bound Proof / Certificate | Verified Scheme |
| :--- | :---: | :---: | :--- | :--- |
| `<2,2,2>_2` | $\mathbb{F}_2$ | **7** | Pure Lean 4 [`MatMulKernel.lean`](lean/p4_p5_p6_kernel/MatMulKernel.lean) | [`MatMul_2x2x2_F2_r7.json`](schemes/tensors/MatMul_2x2x2_F2_r7.json) |
| `<2,2,2>_3` | $\mathbb{F}_3$ | **7** | Pure Lean 4 [`MatMulKernel.lean`](lean/p4_p5_p6_kernel/MatMulKernel.lean) | [`MatMul_2x2x2_F3_r7.json`](schemes/tensors/MatMul_2x2x2_F3_r7.json) |
| `<2,2,3>_2` | $\mathbb{F}_2$ | **11** | Pure Lean 4 [`MatMulKernel.lean`](lean/p4_p5_p6_kernel/MatMulKernel.lean) | [`MatMul_2x2x3_F2_r11.json`](schemes/tensors/MatMul_2x2x3_F2_r11.json) |
| `<2,2,3>_3` | $\mathbb{F}_3$ | **11** | Exact `Fraction` LP + 3D UNSAT ([`MatMul_2x2x3_F3_cert.json`](lower_bounds/general_lp/work/certs/MatMul_2x2x3_F3_cert.json)) | [`MatMul_2x2x3_F3_r11.json`](schemes/tensors/MatMul_2x2x3_F3_r11.json) |
| `<2,2,4>_2` | $\mathbb{F}_2$ | **14** | Pure Lean 4 [`MatMulKernel.lean`](lean/p4_p5_p6_kernel/MatMulKernel.lean) | [`MatMul_2x2x4_F2_r14.json`](schemes/tensors/MatMul_2x2x4_F2_r14.json) |
| `<2,3,3>_2` | $\mathbb{F}_2$ | **15** | 2 `GL_2 x GL_3` orbits + `vs3.cc` UNSAT ([`MatMul_2x3x3_F2_cert.json`](lower_bounds/general_lp/work/certs/MatMul_2x3x3_F2_cert.json)) | [`MatMul_2x3x3_F2_r15.json`](schemes/tensors/MatMul_2x3x3_F2_r15.json) |
| $\mathbb{F}_{16}/\mathbb{F}_2$ | $\mathbb{F}_2$ | **9** | Exact 3D-slice UNSAT ([`Field_F16_F2_cert.json`](lower_bounds/general_lp/work/certs/Field_F16_F2_cert.json)) | [`Field_F16_F2_r9.json`](schemes/tensors/Field_F16_F2_r9.json) |
| $\mathbb{F}_{27}/\mathbb{F}_3$ | $\mathbb{F}_3$ | **6** | Pure Lean 4 [`DivisionDirectSum.lean`](lean/core/DivisionDirectSum.lean) (`F3_F27_exact_6`) | [`Field_F27_F3_r6.json`](schemes/tensors/Field_F27_F3_r6.json) |
| $\mathbb{F}_{81}/\mathbb{F}_3$ | $\mathbb{F}_3$ | **9** | Order-320 isotopy group $\mathbb{F}_{81}^\times \rtimes \mathrm{Gal}(\mathbb{F}_{81}/\mathbb{F}_3)$, 189,540 codes UNSAT@8 ([`cert_f81_exact9.json`](lower_bounds/f3_f81_exact/cert_f81_exact9.json); Lean `>= 8`) | [`Field_F81_F3_r9.json`](schemes/tensors/Field_F81_F3_r9.json) |
| $\mathbb{F}_{32}/\mathbb{F}_2$ | $\mathbb{F}_2$ | **13** | Exact 3D-slice UNSAT ([`Field_F32_F2_cert.json`](lower_bounds/general_lp/work/certs/Field_F32_F2_cert.json)) | [`Field_F32_F2_r13.json`](schemes/tensors/Field_F32_F2_r13.json) |
| $\mathbb{F}_3[V_4]$ | $\mathbb{F}_3$ | **4** | Pure Lean 4 [`DivisionDirectSum.lean`](lean/core/DivisionDirectSum.lean) (`F3_Group_V4_exact_4`) | [`Group_V4_F3_r4.json`](schemes/tensors/Group_V4_F3_r4.json) |
| $\mathbb{F}_2[V_4]$ | $\mathbb{F}_2$ | **8** | Pure Lean 4 [`DivisionDirectSum.lean`](lean/core/DivisionDirectSum.lean) (`F2_Group_V4_exact_8`, zero-search $12(r-1)\ge 78$) | [`Group_V4_F2_r8.json`](schemes/tensors/Group_V4_F2_r8.json) |
| $\mathbb{F}_2[S_3]$ | $\mathbb{F}_2$ | **10** | Pure Lean 4 [`DivisionDirectSum.lean`](lean/core/DivisionDirectSum.lean) (`F2_Group_S3_exact_10`) | [`Group_S3_F2_r10.json`](schemes/tensors/Group_S3_F2_r10.json) |
| $\mathbb{F}_3[S_3]$ | $\mathbb{F}_3$ | **12** | $J^2$ radical-ideal ladder: 5 orbits UNSAT@9 in 4.14 s ([`cert_group_s3_f3_exact12.json`](lower_bounds/f3_s3_exact/cert_group_s3_f3_exact12.json)) | [`Group_S3_F3_r12.json`](schemes/tensors/Group_S3_F3_r12.json) |
| $\mathbb{F}_9[y]/(y^3)$ | $\mathbb{F}_3$ | **14** | Isomorphic to `F3: Cneg6 = 14`; pure Lean `F3Cneg6Symmetry` + 4D/5D refutation ([`cert_f3_cneg6_complete.json`](lower_bounds/f3_cneg6_exact/cert_f3_cneg6_complete.json)) | [`Quot_F9y3_F3_r14.json`](schemes/tensors/Quot_F9y3_F3_r14.json) |
| $\mathbb{F}_3[C_2^3]$ | $\mathbb{F}_3$ | **8** | Pure Lean 4 [`DivisionDirectSum.lean`](lean/core/DivisionDirectSum.lean) (`F3_Group_C2_3_exact_8`) | [`Group_C2xC2xC2_F3_r8.json`](schemes/tensors/Group_C2xC2xC2_F3_r8.json) |
| $\mathbb{F}_3[C_4\times C_2]$ | $\mathbb{F}_3$ | **10** | Pure Lean 4 [`DivisionDirectSum.lean`](lean/core/DivisionDirectSum.lean) (`F3_Group_C4xC2_exact_10`) | [`Group_C4xC2_F3_r10.json`](schemes/tensors/Group_C4xC2_F3_r10.json) |
| $\mathbb{F}_3[D_4]$ | $\mathbb{F}_3$ | **11** | Pure Lean 4 [`DivisionDirectSum.lean`](lean/core/DivisionDirectSum.lean) (`F3_Group_D4_exact_11`) | [`Group_D4_F3_r11.json`](schemes/tensors/Group_D4_F3_r11.json) |
| $\mathbb{F}_3[Q_8]$ | $\mathbb{F}_3$ | **11** | Pure Lean 4 [`DivisionDirectSum.lean`](lean/core/DivisionDirectSum.lean) (`F3_Group_Q8_exact_11`) | [`Group_Q8_F3_r11.json`](schemes/tensors/Group_Q8_F3_r11.json) |
| $\mathbb{F}_2[Q_8]$ | $\mathbb{F}_2$ | **20** | 3-step $I^3$ ladder: 148 orbits, 421,652 4D@15 and 840,576 5D@16 lifts UNSAT in 449.94 s ([`cert_f2_q8_exact20.json`](lower_bounds/f2_group_algebras/cert_f2_q8_exact20.json); Lean `>=18`) | [`Group_Q8_F2_r20.json`](schemes/tensors/Group_Q8_F2_r20.json) |
| $\mathbb{F}_2[D_4]$ | $\mathbb{F}_2$ | **20** | 3-step $I^3$ ladder + order-512 $\mathrm{Aut}_{\mathrm{alg}}$: 1 canonical 5D orbit $W_5^*$ (stabilizer order 2), 155 3D-SAT tables, 31 exact `Fraction` 4D B&B nodes, 85,955 survivors UNSAT in 7.37 s / 77.0 s total via standalone 128-unit `vs3_sym` (`200/200` vanilla `vs3` UNSAT; [`cert_f2_d4_exact20.json`](lower_bounds/f2_group_algebras/cert_f2_d4_exact20.json); Lean `>=17`) | [`Group_D4_F2_r20.json`](schemes/tensors/Group_D4_F2_r20.json) |
| $\mathbb{F}_2[C_4\times C_2]$ | $\mathbb{F}_2$ | `[20, 21]` | 3-step $I^3$ ladder: 1 canonical 5D orbit (`\|Stab\|=8`), 716 canonical codes UNSAT@16 in 3.30 s / 25.42 s total via 128-unit `vs3_sym` (`60/60` vanilla UNSAT; [`cert_f2_abelian_ord8.json`](lower_bounds/f2_group_algebras/cert_f2_abelian_ord8.json)) | [`Group_C4xC2_F2_r21.json`](schemes/tensors/Group_C4xC2_F2_r21.json) |
| $\mathbb{F}_2[C_2^3]$ | $\mathbb{F}_2$ | `[19, 21]` | 3-step $zI$ ladder: 1 canonical 5D orbit (`\|Stab\|=384`), 0 feasible codes@15 + verified rank-16 witness on $V_5$ ([`cert_f2_abelian_ord8.json`](lower_bounds/f2_group_algebras/cert_f2_abelian_ord8.json)) | [`Group_C2xC2xC2_F2_r21.json`](schemes/tensors/Group_C2xC2xC2_F2_r21.json) |
| `<2,3,3>_3` (subsumed sanity) | $\mathbb{F}_3$ | `[14, 15]` | 7 `GL_2 x GL_3` 2D-plane orbits (`440/39`, `45/4`, `100/9` Farkas, `110,473` 3D codes, `133` `R=11` `f3_cs10` UNSAT) ([`cert_mm233_f3.json`](lower_bounds/f3_matmul_233/cert_mm233_f3.json); subsumed by Wang `arXiv:2609.06725` `= 15` & Bläser 2003) | [`MatMul_2x3x3_F3_r15.json`](schemes/tensors/MatMul_2x3x3_F3_r15.json) |
| `<2,3,4>_2` | $\mathbb{F}_2$ | `[18, 20]` | 2 orbits: exact `Fraction` Farkas + Lean `MatMul234_F2_rk1_only_ge_18` ([`cert_mm234_f2_ge18.json`](lower_bounds/f2_matmul_234/cert_mm234_f2_ge18.json)) | [`MatMul_2x3x4_F2_r20.json`](schemes/tensors/MatMul_2x3x4_F2_r20.json) |
| `<3,3,3>_2` | $\mathbb{F}_2$ | `[16, 23]` | Exact 3D-slice / MacWilliams cert ([`MatMul_3x3x3_F2_cert.json`](lower_bounds/general_lp/work/certs/MatMul_3x3x3_F2_cert.json)) | [`MatMul_3x3x3_F2_r23.json`](schemes/tensors/MatMul_3x3x3_F2_r23.json) |
| `<3,3,3>_3` | $\mathbb{F}_3$ | `[15, 23]` | 3 orbits: exact MacWilliams `>=14` + 13 row-cuts from `<2,3,3>_3>=14` ([`cert_mm333_f3_ge15.json`](lower_bounds/f3_matmul_333/cert_mm333_f3_ge15.json)) | [`MatMul_3x3x3_F3_r23.json`](schemes/tensors/MatMul_3x3x3_F3_r23.json) |
| `<4,4,4>_2` | $\mathbb{F}_2$ | `[28, 47]` | Exact 3D-slice cert ([`MatMul_4x4x4_F2_cert.json`](lower_bounds/general_lp/work/certs/MatMul_4x4x4_F2_cert.json)); Apache-2.0 AlphaTensor provenance | [`MatMul_4x4x4_F2_r47.json`](schemes/tensors/MatMul_4x4x4_F2_r47.json) |
| `<2,2,2>_2 ⊕ <2,2,2>_2` | $\mathbb{F}_2$ | 14 | Direct-sum structural composition | [`DirectSum_MatMul222_F2_r14.json`](schemes/tensors/DirectSum_MatMul222_F2_r14.json) |
| $\mathbb{F}_9 \otimes T_3$ | $\mathbb{F}_3$ | 15 | Kronecker structural composition | [`Kron_F9_T3_F3_r15.json`](schemes/tensors/Kron_F9_T3_F3_r15.json) |
| `<2,2,2>_2 ⊗ <2,2,2>_2` | $\mathbb{F}_2$ | 49 | Kronecker structural composition | [`Kron_MatMul222_F2_r49.json`](schemes/tensors/Kron_MatMul222_F2_r49.json) |

</details>

### Atomic 2-to-3 Flip-Graph Search (`upper_bounds/`, `T12`–`T14`)

![Atomic 2-to-3 Flip-Graph Exploration and Tn Frontier](assets/flip_graph_o1.svg)

*Figure 5: Escape from zero-pair rigidity (`eq_pairs = 0`) via atomic `2 -> 3` transitions and the extended $\mathbb{F}_2$ short-product frontier through `T14`.*

[`upper_bounds/flip_f2.c`](upper_bounds/flip_f2.c), [`upper_bounds/flip_f3.c`](upper_bounds/flip_f3.c), and [`lower_bounds/p7_and_m68/flip_comm.c`](lower_bounds/p7_and_m68/flip_comm.c) combine atomic `2 -> 3` plus-transitions, Gaussian reduction, and order-independent `splitmix64`/Bloom hashing (with a shared $2^{26}$-bit atomic Bloom filter in `flip_f2.c`). On a 15 s / 16-thread benchmark on `F2: M(6,9)` (`init_r = 17, eq_pairs = 0`), `flip_f2 --maxplus 0` visited **1** distinct scheme (`93.6M` steps, `0` flips) vs. **3,656,911** under `flip_f2 --maxplus 2` (`459.4M` steps); similarly, baseline `flip_comm` visited 16 distinct states (`293.8M` steps) vs. **3,417,810** under atomic `2 -> 3` `flip_comm` (`423.4M` steps). Across 30 CPU sweeps (`7.57M`–`50.32M` distinct states/run) and 61 CUDA L4 GPU sweeps (`4,096` walkers, ~`91.3B` steps), zero rank drops occurred on open targets. Extra verified $\mathbb{F}_2$ schemes in [`schemes/F2_extra/`](schemes/F2_extra/): `T12_r42` ($< P_{12} \le 44$), `T13_r50`, and `T14_r57` (`54/54` mutants rejected).

---

## Characteristic-0 Lifting and Cost Analysis (`schemes/lifted_Z/`)

- **Mod-2 lifting obstruction:** **26 of 56** $\mathbb{F}_3$ polynomial schemes satisfy $\mathrm{Sch}_{\mathbb{F}_3} < \mathrm{LB}_{\mathbb{F}_2}$ (`13` newly proved $\mathbb{F}_2$ walls + `4` Tier-2 SAT/LRAT + `9` prior/coding-table/re-certified walls) and admit no division-free lift over $\mathbb{Z}$ (any lift over a subring of $\mathbb{Q}$ must invert 2); on `F3: Cneg4` ($r=6$), heuristic lifting failed on all 48 sparse pool candidates within $|\mathrm{num}|, |\mathrm{den}| < \sqrt{3^{16}/2} \approx 4.64\times 10^3$, matching Winograd's algebraic non-liftability proof ($\operatorname{rk}_{\mathbb{Q}}(C_4^-)=7$ via $\sqrt{-2} \in \mathbb{Q}_3 \setminus \mathbb{Q}$).
- **13 verified characteristic-0 schemes ([`schemes/lifted_Z/`](schemes/lifted_Z/), `verify_lifted_Z.py --selftest`, 234/234 mutants rejected):** 7 exact $\mathbb{Z}$ schemes including `MatMul_3x3x3_Z_r23` (pure $\{-1,0,+1\}$, `nnz 302 -> 142`, `66` CSE adds), 5 dyadic $\mathbb{Z}[1/2]$ schemes (`MatMul_2x3x3`, `P4`, `M4_5`, `T5`, `T6`, the last three beating proved $\mathbb{F}_2$ ranks), and 1 $\mathbb{Z}[1/5]$ scheme (`Cneg5_Q_d5_r10`, `-60.0%` non-scalar multiplications).
- **Arithmetic break-even cost ratios $\rho_{\min}$ vs. scalar CPUs:** Exact break-even cost ratios $\rho_{\min} = (A_{\mathrm{CSE}} - A_{\mathrm{SB}})/(M_{\mathrm{SB}} - r)$ span $[1.87, 14.00]$ (`1.87` for `Cneg5`, `2.14` for `P4`, `12.00–14.00` for matrix tiles). Pure `int64_t` scalar C99 kernels (`benchmarks/scalar_int64_bench.py`) run at $0.18\times$–$0.63\times$ of schoolbook speed because pipelined FMA/ALU scheduling keeps $\rho \approx 1 \ll \rho_{\min}$, register pressure and extra additions dominate, and small tiles hit Roofline memory/cache bandwidth limits; gains require multiplication-dominated regimes with $\rho \gg \rho_{\min}$.

---

## Manuscript, Repository Map, and Limits

- **Manuscript:** Compiled A4 PDF [`paper/main.pdf`](paper/main.pdf) and LaTeX sources [`paper/main.tex`](paper/main.tex) + [`paper/references.bib`](paper/references.bib).

<details>
<summary><strong>Repository directory map</strong></summary>

| Path | Contents |
| :--- | :--- |
| [`TABLE.md`](TABLE.md), [`table.json`](table.json) | Canonical 105-cell polynomial rank table (synchronized by `check_repo_consistency.py`) |
| [`verify.py`](verify.py), [`check_repo_consistency.py`](check_repo_consistency.py), [`reproduce.ipynb`](reproduce.ipynb) | Zero-dependency scheme verifier (`--selftest`), repository/manifest/table/paper consistency checker, and one-click Colab verification notebook |
| [`REPRODUCE.md`](REPRODUCE.md), [`MATH_PROTOCOL.md`](MATH_PROTOCOL.md) | End-to-end replay commands and verification-tier protocol |
| [`schemes/`](schemes/) | `F2/` (49), `F3/` (56), `F2_extra/` (3), `tensors/` (31), and `lifted_Z/` (13) verified JSON schemes |
| [`lean/`](lean/) | Lean `v4.36.0` project (60 comparator-audited headline theorems across 26 targets, `Challenge.lean`, `ChallengeExtensions.lean`, `Solution.lean`, `SolutionExtensions.lean`, `comparator*.json`) |
| [`lower_bounds/`](lower_bounds/) | Exact solver chains, LP/SAT certificates, generalized `general_lp/` engine, and SHA-256 manifests |
| [`upper_bounds/`](upper_bounds/) | Atomic `2 -> 3` flip-graph solvers (`flip_f2.c`, `flip_f3.c`) and $\mathbb{F}_3$ sparsity-flip + Hensel lifter |
| [`paper/`](paper/), [`assets/`](assets/), [`docs/`](docs/) | Manuscript sources and PDF, 6 repository SVGs, and static GitHub Pages explorer (`docs/index.html`) |

</details>

### Limits and Open Frontier

- **Literature baselines:** Upper-bound comparisons are relative to the published baseline tables in Fan–Hasan (2007), Cenk (2009–2018), Covanov (2018/2019), Rambaud (2017 + WAIFI 2014 errata), Ballet et al. (2020), Fawzi et al. (2022), Kauers–Wood (2025, `arXiv:2510.19787`), Khoruzhii–Gelß–Pokutta (2025, `arXiv:2511.10786`), Wang (2026, `arXiv:2603.07280` & `arXiv:2609.06725`), Morse (2026, `arXiv:2608.30238`), Tsyganov et al. (2026, `arXiv:2609.22054`), Rudich–Rousseau (2026, `arXiv:2610.01639`), Tomar (2026, `arXiv:2610.11823`), and concurrent Nov. 2026 `decomposition.ai` Zenodo preprints (`10.5281/zenodo.24561897` / `24578155`; matching our $\mathbb{F}_3$ upper bounds on `T6..T9, C9, Cneg9` while our `T10=26` and `T11=30` stay strictly below their `27` and `31`).
- 0 lower bounds are marked `"derived, rule not verified"` in `TABLE.md`.
- Coding bounds read from code tables rest on one verification pass per entry; schemes hold over their stated field or ring only.
- **Open frontier (`considered-not-done`):** `F2: M(6,8..9) in [16,17]`, `F2: P7 in [20,22]` (0.3 ms 2D quotient-field pencil SAT refutation shows 2D $\mathbb{F}_{64}$ cuts cannot isolate $|S_f|=11$), `F2: C10 in [24,27]`, `F2[C4xC2] in [20,21]`, `F2[C2^3] in [19,21]`, the $\mathbb{F}_3$ Gap-1 frontier (`C7, Cneg7, Cneg8, C10, Cneg10, M(6,8..10), M(7,8), T8, <2,3,3>_3`), and rectangular/cubic matrix tensors `<2,3,4>_2 [18,20]`, `<3,3,3>_2 [16,23]`, `<3,3,3>_3 [15,23]`, `<4,4,4>_2 [28,47]`.

---

## Tooling Disclosure, Citation, and License

- **Tooling disclosure:** Code, encodings, Lean 4 proofs, and manuscript text were developed with AI coding assistance (Claude Code and Gemini) under human direction, with verification workflows adapted from [`DannyMac180/skills`](https://github.com/DannyMac180/skills) (MIT License); every mathematical claim rests strictly on the machine-checked artifacts in this repository.
- **Licenses:** Code and manuscript under MIT ([`LICENSE`](LICENSE); zero GPL-3.0 code). Data and schemes under CC0 1.0 ([`LICENSE-DATA`](LICENSE-DATA)), except [`schemes/tensors/MatMul_4x4x4_F2_r47.json`](schemes/tensors/MatMul_4x4x4_F2_r47.json) (Apache-2.0 provenance from `google-deepmind/alphatensor`; license text in [`LICENSE-APACHE-2.0`](LICENSE-APACHE-2.0)).

### Citation

```bibtex
@misc{scientist42_2026_f2f3_bilinear_rank,
  author       = {Scientist42},
  title        = {Certified Bilinear Rank Bounds and Multiplication Schemes for Small Polynomial Products, Matrices, and Tensors over $\mathbb{F}_2$ and $\mathbb{F}_3$},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.24774918},
  howpublished = {\url{https://github.com/scientist42-lab/f2-short-product-schemes}},
  note         = {Preprint DOI 10.5281/zenodo.24774918; Software archive v2026.12.02 DOI 10.5281/zenodo.24774765; see CITATION.cff}
}
```
