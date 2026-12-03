# Reproducing All Schemes, Lower Bounds, and Pure Lean-4-Kernel Proofs

This guide lists self-contained commands to verify every claim in the repository (`table.json`, `TABLE.md`, `schemes/`, `lean/`, `lower_bounds/`, `upper_bounds/`) and manuscript (`paper/`) from scratch without external dependencies beyond Python 3 (plus `numpy`/`scipy` for `lower_bounds/general_lp/`), `gcc`/`g++`, and Lean 4 (see [`lean-toolchain`](lean-toolchain)).

## Quick-Command Index

| Workflow | Command (from repo root) | Typical Time | Verified Scope / Key Claims |
|-|-|-|-|
| **1. Scheme & Repo Audit** | `python3 -I verify.py --selftest schemes/F2/*.json schemes/F3/*.json` <br> `python3 -I verify.py --selftest schemes/F2_extra/*.json` <br> `python3 -I verify.py --selftest schemes/tensors/*.json` <br> `python3 -I upper_bounds/verify_lifted_Z.py --selftest schemes/lifted_Z/*.json` <br> `python3 -I check_repo_consistency.py` | ~8 s | 105 polynomial schemes (53 exact: 25/49 `F_2`, 28/56 `F_3`; max gap 8; 29 below UB read; 0 unverified derived), 3 extra `F_2` (`T12..T14`), 31 tensor schemes (21 exact), 13 lifted `Z`/`Z[1/2]`/`Z[1/5]` schemes (`234/234` mutants); `2,502 + 234` mutants rejected; 187 SHA-256 digests & paper checks (also runnable in Google Colab via `reproduce.ipynb`) |
| **2. Pure Lean 4.36.0 Kernel Proofs** | `bash lean/p4_p5_p6_kernel/build.sh` | ~4–6 min (cold build); ~30–60 min (full check + dual comparator) | **60 comparator-audited headline theorems** (16 frozen in `Challenge.lean` via `comparator.json` + 44 in `ChallengeExtensions.lean` via `comparator_extensions.json`) across **26 Lake default targets**, backed by **1,033 public auxiliary extension theorems** (1,764 public / 2,279 total proof-module theorems/lemmas) checked by `lake check` & `leanchecker` |
| **3. Exact `F_2[D_4] = 20` & Abelian Order-8** | `python3 -I lower_bounds/f2_group_algebras/prove_d4_exact20.py` <br> `python3 -I lower_bounds/f2_group_algebras/prove_abelian_ord8_f2.py` | ~77 s + ~60 s | **`Group_D4_F2 = 20` EXACT** (`1` 5D orbit, `31` exact `Fraction` B&B nodes, `85,955` survivors UNSAT via standalone `vs3_sym.cc`, `200/200` vanilla `vs3` UNSAT); **`F_2[C_4 x C_2] >= 20`** (`716` UNSAT in `3.30 s`, `60/60` vanilla UNSAT) & **`F_2[C_2^3] >= 19`** (`0` codes@15 + `V_5@16` witness) |
| **3. Exact `F_2[Q_8] = 20`** | `python3 -I lower_bounds/f2_group_algebras/prove_q8_exact20.py` | ~450 s | **`Group_Q8_F2 = 20` EXACT** (14th exact tensor; 3-step `I^3` ladder, 148 pair orbits, 421,652 `4D@15` lifts -> 132 `SAT@15` -> 840,576 `5D@16` lifts -> 0 SAT) |
| **3. `F2: C10 >= 24`** | `python3 -I lower_bounds/f2_c10_exact/prove_f2_c10_ge24.py` | ~197 s | **`F2: C10 >= 24`** (`[22,27] -> [24,27]`, Gap `5 -> 3`; Lean `DirectSumMatroid` `+3` `T_2` additivity + 13-orbit `J`-ladder, 1,530 `5D@16` + 482,250 `5D@17` `vs3` lifts UNSAT) |
| **3. Exact `F_81/F_3 = 9` + Matroid-Union Lifts** | `python3 -I lower_bounds/f3_f81_exact/prove_f81_exact9.py` + `DirectSumMatroid` | ~192 s | **`Field_F81_F3 = 9` EXACT** (`189,540` codes UNSAT@8), lifting `F3: Cneg8 >= 17`, `C10 >= 19`, `Cneg10 >= 20` via pure-Lean Edmonds Matroid-Union (`+8`) & `F_9` additivity (`+3`) |
| **4. Group-Algebra & MatMul Proofs** | `prove_group_s3_f3_exact12.py`, `prove_mm234_f2_ge18.py`, `prove_mm333_f3_ge15.py`, `prove_mm233_f3.py` | ~23 s total | `Group_S3_F3 = 12` EXACT (~4 s), `<2,3,4>_2 >= 18` (~0.6 s), `<3,3,3>_3 >= 15` (~2 s), `<2,3,3>_3 >= 14` (~17 s) |
| **5. Exact `F2: M(6,10) = 17`** | `python3 -I lower_bounds/m610_exact/verify_m610_cert.py` | ~87 s | 63-var 6D Borel-orbit `Nat`-Farkas certificate + dual-verified 2D/3D/4D cuts + 6 negative controls |
| **6. Exact `F3` Polynomial Closures** | `python3 -I lower_bounds/f3_m57_exact/verify_all_3d_and_kron.py` | ~1 min | `F3: M(5,7) = M(5,8) = 12` (`720/720` 3D UNSAT@8 + `162/162` 2D_kron=8 cuts), plus archived certs for `M(6,7)=14`, `Cneg6=14`, `F_729>=14` |
| **7–8. `F2: M(6,7)`, `P7 >= 20`, `M(6,8) >= 16`** | `verify_p7_ge20_python.py`, `vs3`/`cs2m32`, `prove_M68_ge16.py` | ~1–2.5 min | Independent C/C++ dual check of `F2: P7 >= 20` & rank-20 barrier; doubly independent `F2: M(6,8) >= 16` (32 cores) |
| **9. Generalized LP, Lifting & Flips** | `tensor_lp.py`, `lift_f3_pool.py`, `verify_lifted_Z.py`, `flip_f2.c`, `flip_f3.c` | ~10–75 s | 3 `general_lp` self-tests + 21/21 exact `Fraction` certs; 13 lifted `Z`/`Z[1/2]`/`Z[1/5]` schemes (`234/234` mutants); atomic `2 -> 3` flip-graph replay |
| **10. Figures, Tables & Paper Audit** | `make_blueprint_graphic.py`, `make_tensors_graphic.py`, `make_github_graphics.py`, `rsvg-convert`, `paper/gen_tables_tex.py`, `paper/check_paper_integrity.py` | ~4 s | Regenerates all 6 SVGs/PDFs, `paper/tables_generated.tex`, `paper/macros_generated.tex`, `docs/index.html`, and runs full manuscript integrity check |

---

## 1. Quick Verification (~8 seconds, Python 3 stdlib only)

Checks all 105 main polynomial schemes (`F2` and `F3`: **53 of 105 exact** — 25/49 over `F_2`, 28/56 over `F_3`, `max_gap = 8`, 29 strictly below the best published UB read, 0 lower bounds marked `"derived, rule not verified"`), the 3 extra `F_2` schemes (`T12 = 42`, `T13 = 50`, `T14 = 57` in `schemes/F2_extra/`), all **31 generalized tensor schemes** (`schemes/tensors/`: 21 exact including all five order-8 `F_3[G]`, `F_2[V_4]=8`, `F_2[S_3]=10`, `F_2[D_4]=20`, `F_2[Q_8]=20`; 7 tight open intervals; 3 structural compositions), all **13 characteristic-0 lifted schemes** (`schemes/lifted_Z/`: 7 exact `Z`, 5 dyadic `Z[1/2]`, 1 `Z[1/5]`), **2,736 single-entry mutant rejections** (`1890 + 54 + 558 + 234`), table/README consistency, zero hardcoded local paths, all 4 SHA-256 manifests (`MANIFEST.md`, `MANIFEST_2026_11_28.md`, `MANIFEST_2026_11_29.md`, and `MANIFEST_2026_11_30.md` = 187 artifacts), GFM table syntax, algebraic + rank-20 barrier verification for `P7`, and full manuscript integrity (`paper/check_paper_integrity.py`):

```bash
python3 -I verify.py --selftest schemes/F2/*.json schemes/F3/*.json
python3 -I verify.py --selftest schemes/F2_extra/*.json
python3 -I verify.py --selftest schemes/tensors/*.json
python3 -I upper_bounds/verify_lifted_Z.py --selftest schemes/lifted_Z/*.json
python3 -I check_repo_consistency.py
```

Expected: `105 files, 0 invalid` (`1890 of 1890`), `3 files, 0 invalid` (`54 of 54`), `31 files, 0 invalid` (`558 of 558`), `13 files, 0 invalid` (`234 of 234`), and `ALL CONSISTENCY CHECKS PASSED`.

## 2. Pure Lean-4-Kernel Proofs & Dual Comparator Audit (60 Headline Theorems Across 26 Targets)

Requires Lean 4 matching [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`; zero Mathlib, zero `native_decide`, zero `bv_decide`, zero `sorry` outside [`lean/Challenge.lean`](lean/Challenge.lean) and [`lean/ChallengeExtensions.lean`](lean/ChallengeExtensions.lean); axioms strictly within `[propext, Classical.choice, Quot.sound]`). Builds all **26 `defaultTargets`** in [`lean/lakefile.toml`](lean/lakefile.toml) — comprising the **16 frozen headline theorems** in [`lean/Challenge.lean`](lean/Challenge.lean) audited via `lake comparator --config=comparator.json`, **44 extension headline theorems** in [`lean/ChallengeExtensions.lean`](lean/ChallengeExtensions.lean) audited via `lake comparator --config=comparator_extensions.json`, and **1,033 public auxiliary extension theorems** (`1,764` public / `2,279` total proof-module theorems/lemmas) across **14 extension modules** audited via `lake check` and `lake env leanchecker`:

- `F3Lemma23` (19 theorems) & `F3M67Symmetry` (15 theorems)
- `BilinearGeneralizations` (195 theorems) & `MatMulKernel` (87 theorems: exact `<2,2,2>_2 = 7`, `<2,2,2>_3 = 7`, `<2,2,3>_2 = 11`, `<2,2,4>_2 = 14`)
- `GroupAlgebraLadder` (42 theorems: 5-step `F_2` Radical-Ideal Elimination Ladder `ideal_ladder_f2_bound`, `GroupQ8_F2_ge_18`, `GroupD4_F2_ge_17`, rank-20 witnesses & negative controls, and `MatMul234_F2_rk1_only_ge_18`)
- `DirectSumMatroid` (14 theorems: zero-Mathlib Edmonds Matroid-Union Theorem over `F_3` `matroid_union_F3`, `F3_direct_sum_F81_add8` lifting `Field_F81_F3 = 9` to `F3: Cneg8 >= 17`, `F3: C10 >= 19`, and `F3: Cneg10 >= 20`, exact `+3` additivity `F3_direct_sum_F9_add3` / `F3_Cneg10_drop3_Cneg8` / `F2_direct_sum_T2_add3`, and CRT reductions `tensor_iso_Cneg8_F81` / `tensor_iso_F2_C10` / `F2_C10_drop3_F16y2`)
- `DivisionDirectSum` (61 theorems: universal division-algebra Matroid-Union additivity over `F_3` `F3_direct_sum_divAlg_add`, unconditional `rk(D) >= 2d` & `+2d` additivity for all `d >= 3`, `F3_F27_exact_6`, unconditional `F3_direct_sum_F81_add8_uncond` & `F3_direct_sum_F243_add10_uncond`, `F3_C8_exact_11`, `F3_C11_ge_21`, `F3_Cneg11_ge_21`, all five order-8 `F_3[G]` exact ranks, `F3_Group_V4_exact_4`, `F2_Group_S3_exact_10`, and zero-search `F2_Group_V4_exact_8`)
- `F3AlgebraCascade` (17 theorems, axioms `[propext, Quot.sound]`), `F3Cneg6Symmetry` (6 theorems, `[propext, Quot.sound]`), `F3F729Symmetry` (5 theorems, `[propext, Quot.sound]`)
- `F3PolyIrredCore` (165 theorems), `F3P7P9Bounds` (197 theorems: `F3: P7 >= 17`, `P9 >= 22`), `F3P10Bounds` (101 theorems: `F3: P10 >= 25`), and `F3P11Bounds` (109 theorems: `F3: P11 >= 27`)

Run the end-to-end build, `lake check`, and frozen comparator audit:

```bash
bash lean/p4_p5_p6_kernel/build.sh
```

Or run the Lake steps directly from `lean/`, including per-module `leanchecker` verification across all 14 extension modules:

```bash
cd lean
lake build
lake check
lake comparator --config=comparator.json
lake comparator --config=comparator_extensions.json
# Per-module kernel checks on all 14 extension modules + SolutionExtensions:
lake env leanchecker F3Lemma23 F3M67Symmetry BilinearGeneralizations GroupAlgebraLadder DirectSumMatroid DivisionDirectSum MatMulKernel
lake env leanchecker F3AlgebraCascade F3Cneg6Symmetry F3F729Symmetry
lake env leanchecker F3PolyIrredCore F3P7P9Bounds F3P10Bounds F3P11Bounds SolutionExtensions
```

To regenerate the Lean certificate data for `F2: P6 = 17` or `F2: P7 >= 20` from their JSON certificates:

```bash
python3 -I lower_bounds/p7_and_m68/build_p6_lean.py
python3 -I lower_bounds/f3_p6_and_p7_lean/generate_p7_lean.py
```

## 3. Exact Group-Algebra & CRT Closures (`Group_D4_F2 = 20`, `Group_Q8_F2 = 20`, `F2: C10 >= 24`, `F3: Cneg8 >= 17` / `C10 >= 19` / `Cneg10 >= 20`)

The four `f2_*` computational proofs auto-compile their C/C++ kernels (`vs3.cc`, `vs3_sym`, or `enum_d4_v5`) into `/tmp`, verify every isotopy generator directly against the multiplication tensor, run sharpness positive controls against the repository schemes, and support `--workers N` / `--out PATH` (`prove_f81_exact9.py` delegates to `lower_bounds/general_lp/general_3d_unsat.py`, auto-compiling `f3_cs.c` into `lower_bounds/general_lp/work/bin/` with `min(16, ncpu)` threads and `--cert-out PATH`):

- **`Group_D4_F2 = 20` EXACT (`77.0 s`, `[19, 20] -> [20, 20]`, Gap `1 -> 0`):** Runs the 3-step `I^3`-Ideal Elimination Ladder + full 512-element `Aut_alg(F_2[D_4])` (`7` verified generators) + `128` left-units, collapses all `4,096` normalized 5D complements into **1 single canonical orbit** `W_5^*` (stabilizer order `2`), solves all `155` 3D subspaces (`35` orbits, `0` aborts at UNSAT ranks), applies `31` exact `Fraction` 4D Farkas B&B nodes (zero integrality gap), enumerates all `145,635` integer `R = 16` solutions in C, filters conservatively to `85,955` via all `155` 3D-SAT tables, and refutes all `85,955` survivors in `7.37 s` (`0` SAT, `0` ABORT, `26,367,038` nodes) using standalone `vs3_sym.cc`, with `W_5^*@17` positive controls and a 200-code vanilla-`vs3` spot-check (`200/200` UNSAT, `0` ABORT; `cert_f2_d4_exact20.json`).
- **`F_2[C_4 x C_2] >= 20` & `F_2[C_2^3] >= 19` (`25.42 s` + `35.08 s`; `[20, 21]` Gap 1 & `[19, 21]` Gap 2):** Runs the 3-step `K_3`-Ideal Elimination Ladder with exact `Fraction` Farkas LP hyperplane bounds: `F_2[C_4 x C_2]` collapses to `1` orbit (`|Stab(V_5)| = 8`), refuting all `716/716` canonical codes@16 in `3.30 s` (`801,908` nodes, `0` SAT, `0` ABORT; `60/60` vanilla UNSAT, `0` ABORT); `F_2[C_2^3]` collapses to `1` orbit (`|Stab(V_5)| = 384`) with `0` feasible codes@15 and constructs a verified (`5x8x8`) rank-16 scheme witness on `V_5` (`cert_f2_abelian_ord8.json`).
- **`Group_Q8_F2 = 20` EXACT (~450 s; 449.94 s recorded on 28 workers; `[19, 20] -> [20, 20]`, Gap `1 -> 0`):** Runs the 3-step `I^3`-Ideal Elimination Ladder over `F_2[Q_8]`, collapses all 24,576 normalized `(W_3, z)` pairs into 148 exact isotopy orbits across 10 distinct `W_3` representatives, refutes all `421,652` `4D@15` lifts (`132` `SAT@15` survivors) and all `840,576` `5D@16` lifts (`0` `SAT@16`, `0` aborts), and checks sharpness against `schemes/tensors/Group_Q8_F2_r20.json` (certificate: `lower_bounds/f2_group_algebras/cert_f2_q8_exact20.json`).
- **`F2: C10 >= 24` (~197 s; 197.1 s recorded on 24 workers; `[22, 27] -> [24, 27]`, +2 LB jump, Gap `5 -> 3`):** Pairs the pure-Lean CRT + exact `+3` `T_2` direct-sum additivity theorem `F2_C10_drop3_F16y2` (`lean/core/DirectSumMatroid.lean`) with the 13-orbit `J`-ladder over all 4,096 normalized maps of `F_{16}[y]/(y^2)`, refutes all `1,530` `5D@16` lifts and all `482,250` `5D@17` `vs3` lifts (`0` SAT, `0` aborts) to prove `rk(F_{16}[y]/(y^2)) >= 21 => rk(F2: C10) >= 24`, and checks sharpness against `schemes/F2/C10_r27.json` (certificate: `lower_bounds/f2_c10_exact/cert_f2_c10_ge24.json`).
- **`Field_F81_F3 = 9` EXACT (~192 s) + Pure-Lean Matroid-Union Polynomial Lifts (`+4` `F_3` LB points):** Proves `Field_F81_F3 = 9` (`320`-element isotopy group `F_81^* rtimes Gal(F_81/F_3)`, `189,540` orbit `u`-codes UNSAT@8, sharpness witness `schemes/tensors/Field_F81_F3_r9.json`; certificate `lower_bounds/f3_f81_exact/cert_f81_exact9.json`). Combined with `lean/core/DirectSumMatroid.lean` + `lean/core/F3AlgebraCascade.lean` (verified in Section 2), this proves:
  - `F3: Cneg8`: `[16, 18] -> [17, 18]` (Gap `2 -> 1`, Edmonds Matroid-Union `+8` via `F3_Cneg8_ge_17_of_F81_ge_9`)
  - `F3: C10`: `[18, 20] -> [19, 20]` (Gap `2 -> 1`, `DirectSumMatroid` + `F3AlgebraCascade` via `F3_C10_ge_19_of_F81_ge_9`)
  - `F3: Cneg10`: `[18, 21] -> [20, 21]` (Gap `3 -> 1`, exact `+3` `F_9` additivity via `F3_Cneg10_ge_20_of_F81_ge_9`)

```bash
python3 -I lower_bounds/f2_group_algebras/prove_d4_exact20.py
python3 -I lower_bounds/f2_group_algebras/prove_abelian_ord8_f2.py
python3 -I lower_bounds/f2_group_algebras/prove_q8_exact20.py
python3 -I lower_bounds/f2_c10_exact/prove_f2_c10_ge24.py
python3 -I lower_bounds/f3_f81_exact/prove_f81_exact9.py
```

## 4. Group-Algebra & Matrix-Multiplication Lower Bounds (~23 seconds total)

Standalone self-contained verifiers for `Group_S3_F3 = 12` EXACT (~4 s, 2-step `J^2` Radical-Ideal Elimination Ladder, 5 isotopy orbits all UNSAT@9), `MatMul_2x3x4_F2 >= 18` (~0.6 s, Gap 2), `MatMul_3x3x3_F3 >= 15` (~2 s), and `MatMul_2x3x3_F3 >= 14` (~17 s, Gap 1):

```bash
python3 -I lower_bounds/f3_s3_exact/prove_group_s3_f3_exact12.py
python3 -I lower_bounds/f2_matmul_234/prove_mm234_f2_ge18.py
python3 -I lower_bounds/f3_matmul_333/prove_mm333_f3_ge15.py
python3 -I lower_bounds/f3_matmul_233/prove_mm233_f3.py
```

## 5. Exact Lower Bound `F2: M(6,10) = 17` (~87 seconds, auto-compiles into `/tmp`)

Independently verifies the 63-variable 6D Borel-orbit `Nat`-Farkas certificate (`lower_bounds/m610_exact/m610_farkas63_cert.json`), dual-verifies all 651 2D, 1,395 3D, and 295 used 4D cuts via `enum4d.c` + `cs2_m16.c` & `vs3.cc`, runs 6 bug-injection negative controls, and checks the sharpness witness `schemes/F2/M6_10_r17.json`:

```bash
python3 -I lower_bounds/m610_exact/verify_m610_cert.py
```

## 6. Exact `F3` Polynomial Lower Bounds (`M(5,7) = M(5,8) = 12`, `M(6,7) = 14 -> T7 = 16`, `Cneg6 = 14`, `F_729 >= 14`)

Auto-compiles `f3_cs.c` into `/tmp` and verifies all `720/720` 3D UNSAT@8 cuts and `162/162` `2D_kron=8` cuts across all 18 Borel orbits (summing to all `81 = 3^4` normalized `u_4 = 1` hyperplanes):

```bash
python3 -I lower_bounds/f3_m57_exact/verify_all_3d_and_kron.py
```

Full orbit certificates (`17` orbits dual-verified via LRAT + `solve_f3_orbit.c`/`f3_cs.c`, plus Orbit `00` rank-10 witness `orb00_r10_witness.json` and exhaustive `0/45,349,632` rank-11 lift check via `check_orb00_lift.c`) are stored in `lower_bounds/f3_m57_exact/cert_f3_m57_final.json`.

- **`F3: M(6,7) = 14 -> T7 = 16` (+ 16 pure-Lean cascades):** Complete 18-orbit proof certificate in `lower_bounds/f3_m57_exact/cert_f3_m67_complete.json` (`204/204` 3D orbits UNSAT@9 via `audit_m67_r9_all204.py`, `180/180` small 3D orbits / `522,495` codes @ `R=10`, exact 52-bit C filter refuting `139,224,420` raw 4D codes -> `0` survivors via `run_f3_m67_3dsat_proof.py`, audited by clean-room `clean_f3_check.c`).
- **`F3: Cneg6 = 14` & `Quot_F9y3_F3 = 14`:** Complete proof in `lower_bounds/f3_cneg6_exact/cert_f3_cneg6_complete.json` backed by pure Lean 4 `F3Cneg6Symmetry.lean` (`prove_cneg6_fullG_exact14.py` -> `close_cneg6_exact14_final.py` -> `close_cneg6_5d_lift.py`, `2,834,352` 5D lifts checked, `72/72` live `H`-isotopy positive controls).
- **`F_729 >= 14 => F3: C7, Cneg7 >= 15`:** Complete 9-orbit proof in `lower_bounds/f3_f729_exact/cert_f729_ge14.json` backed by pure Lean 4 `F3AlgebraCascade.lean` + `F3F729Symmetry.lean` (`prove_f729_ge14.py`, `33,928,992` raw 4D codes -> `0` survivors).

## 7. Exact Lower Bounds `F2: M(6,7) = 16 -> T7 = 18` & Cascading Bounds

- **Pure Lean-4 reductions:** `M67_reduce_to_TH_isScheme` (`lean/p4_p5_p6_kernel/M67Symmetry.lean`) and universal `T_rank_ge_M_add_two_isScheme` (`lean/core/Lemma23.lean`) are verified in Section 2 above.
- **Solver 1 (group-free across all 32 hyperplanes `u_0 = 32..63`):** `lower_bounds/m67_exact/m67_32hyp_vs3_cert.json` records all 32 per-hyperplane runs (`1,277,952` `s=13` + `402,902,528` `s=14` = `404,180,480` UNSAT, `0 SAT, 0 UNK` via `vs3.cc`).
- **Solver 2 (canonical `TH = M(6,7)|_{a_5=0}`):** `lower_bounds/m67_exact/th_s14_solver2_cert.json` and `lower_bounds/m67_exact/s13_refutation_report.json` record the bottom-up dual verification of all `372` recursive bounds (`th_subrec_bounds.txt`), `enum_th.c` (`3,179,328` codes), `prefilter_m67.c --mode fast` (`2,337,616` survivors), `cs2_fast12.c` (`2,337,616/2,337,616 UNSAT`, `13,088,147,201` nodes), bare `cs2` (shipped as `cs2_fast.c`) on all `39,936` `s=13` codes, and `3/3` rank-15 positive controls (`pos_TH_r15.json`).

## 8. Independent C/C++ Cross-Check of `F2: P7 >= 20` & Doubly Independent `F2: M(6,8) >= 16`

Note that `F2: P7 >= 20` is proved inside the pure Lean-4 kernel (Section 2). To also run the independent C/C++ dual-enumerator + dual-solver verification (~1 min) and inspect the 3 rank-20 barrier schemes on `W_0^perp`:

```bash
python3 -I lower_bounds/p7_and_m68/verify_p7_ge20_python.py

mkdir -p /tmp/f2_p7_repro
gcc -O3 -march=native lower_bounds/p7_and_m68/enum_p7_v0perp_asc.c -o /tmp/f2_p7_repro/enum_asc
gcc -O3 -march=native -pthread lower_bounds/p7_and_m68/enum_p7_v0perp_desc.c -o /tmp/f2_p7_repro/enum_desc
g++ -O3 -march=native lower_bounds/p7_and_m68/vs3.cc -o /tmp/f2_p7_repro/vs3
gcc -O3 -march=native lower_bounds/p7_and_m68/cs2m32.c -o /tmp/f2_p7_repro/cs2m32

/tmp/f2_p7_repro/enum_asc 19 12 --out /tmp/f2_p7_repro/asc_915.txt
/tmp/f2_p7_repro/enum_desc 19 12 --raw-only --p47 0 --threads 8 --out /tmp/f2_p7_repro/desc_915.txt
diff -u <(sort /tmp/f2_p7_repro/asc_915.txt) <(sort lower_bounds/p7_and_m68/v0perp_s19_all915_raw.txt)
diff -u <(sort /tmp/f2_p7_repro/desc_915.txt) <(sort lower_bounds/p7_and_m68/v0perp_s19_all915_raw.txt)

/tmp/f2_p7_repro/vs3 --quiet --maxnodes 2000000 \
  lower_bounds/p7_and_m68/V0perp_5x7x13.tens lower_bounds/p7_and_m68/v0perp_s19_all915_raw.txt
/tmp/f2_p7_repro/cs2m32 \
  lower_bounds/p7_and_m68/V0perp_5x7x13.tens lower_bounds/p7_and_m68/v0perp_s19_all915_raw.txt 19 60 0 1
```

Doubly independent proof of `F2: M(6,8) >= 16` (~2.5 minutes on 32 cores; smoke check takes a few seconds):

```bash
python3 -I lower_bounds/p7_and_m68/prove_M68_ge16.py --smoke
python3 -I lower_bounds/p7_and_m68/prove_M68_ge16.py
```

## 9. Generalized Matrix/Tensor Lower Bounds & Flip-Graph Search (`general_lp/` & `upper_bounds/`)

Verify the generalized rational `Fraction` LP engine, automorphism/orbit engine, 3D-slice UNSAT solver, and all 21 stored certificates in `lower_bounds/general_lp/work/certs/`:

```bash
python3 -I lower_bounds/general_lp/tensor_lp.py --selftest
python3 -I lower_bounds/general_lp/aut_tensor.py --selftest
python3 -I lower_bounds/general_lp/general_3d_unsat.py --selftest
for cert in lower_bounds/general_lp/work/certs/*.json; do
  python3 -I lower_bounds/general_lp/tensor_lp.py --verify-cert "$cert"
done
```

Compile and run the atomic `2 -> 3` flip-graph solvers over `F_2` and `F_3` (`upper_bounds/flip_f2.c`, `upper_bounds/flip_f3.c`; on `M(6,9)` in 15 s / 16 threads, `flip_f2 --maxplus 0` visits `1` distinct scheme vs. `3,656,911` under `--maxplus 2`, while `flip_comm` visits `16` vs. `3,417,810`; an additional `91.3`-billion-step CUDA L4 survey across `61` open targets observed `0` rank drops, and no GPU is required to verify any stored scheme or lower bound):

```bash
mkdir -p /tmp/f2_ub_repro
gcc -O3 -march=native -Wall -Wextra -Werror -pthread upper_bounds/flip_f2.c -o /tmp/f2_ub_repro/flip_f2
gcc -O3 -march=native -Wall -Wextra -Werror -pthread upper_bounds/flip_f3.c -o /tmp/f2_ub_repro/flip_f3
/tmp/f2_ub_repro/flip_f2 --init schemes/F2/M6_9_r17.json --out /tmp/f2_ub_repro/m69.json --threads 16 --sec 15 --maxplus 2 --seed 101
/tmp/f2_ub_repro/flip_f3 --init schemes/F3/M6_7_r14.json --out /tmp/f2_ub_repro/m67.json --threads 16 --sec 15 --maxplus 2 --seed 101
```

Replay the $\mathbb{F}_3 \to \mathbb{Z}/\mathbb{Z}[1/2]/\mathbb{Z}[1/5]$ sparsity-flip + Hensel lifting pipeline (`upper_bounds/flip_sparse_f3.c` & `lift_f3_pool.py`), pure `int64_t` scalar C99 benchmark (`benchmarks/scalar_int64_bench.py`), and exact $\mathbb{Q}$ verification (`verify_lifted_Z.py --selftest`), plus replay commands for `F3: M(6,7)=14` (auto-compiling `/tmp/f3_cs_fast` from `lower_bounds/f3_m57_exact/f3_cs.c`, required by the subsequent standalone `cneg6`/`f729` runs), `Cneg6=14`, and `F_729 >= 14`:

```bash
python3 -I upper_bounds/verify_lifted_Z.py --selftest schemes/lifted_Z/*.json
python3 -I benchmarks/scalar_int64_bench.py
python3 -I upper_bounds/lift_f3_pool.py --sec 3.0 --threads 16 --out-dir /tmp/lifted_repro --report /tmp/lift_repro.json
python3 -I lower_bounds/f3_m57_exact/run_f3_m67_3dsat_proof.py
python3 -I lower_bounds/f3_cneg6_exact/prove_cneg6_fullG_exact14.py
python3 -I lower_bounds/f3_cneg6_exact/close_cneg6_exact14_final.py
python3 -I lower_bounds/f3_cneg6_exact/close_cneg6_5d_lift.py
python3 -I lower_bounds/f3_f729_exact/prove_f729_ge14.py
```

## 10. Regenerating Figures and Paper Tables (~3 seconds)

```bash
python3 -I paper/make_blueprint_graphic.py
python3 -I paper/make_tensors_graphic.py
python3 -I lower_bounds/p7_and_m68/make_github_graphics.py
for s in bounds_overview p6_lean_cascade bottleneck_solvers flip_graph_o1; do
  rsvg-convert -f pdf "assets/${s}.svg" -o "paper/figures/${s}.pdf"
done
python3 -I paper/gen_tables_tex.py
python3 -I paper/build_explorer_html.py
python3 -I paper/check_paper_integrity.py
```

For compiling `paper/main.tex` to PDF (`tectonic`, TeX Live, Overleaf, or arXiv), see [`paper/README.md`](paper/README.md). Formalization metadata is recorded in [`formalization.yaml`](formalization.yaml), and SHA-256 digests through the `v2026.12.02` release are recorded in [`lower_bounds/p7_and_m68/MANIFEST.md`](lower_bounds/p7_and_m68/MANIFEST.md), [`lower_bounds/MANIFEST_2026_11_28.md`](lower_bounds/MANIFEST_2026_11_28.md), [`lower_bounds/MANIFEST_2026_11_29.md`](lower_bounds/MANIFEST_2026_11_29.md), and [`lower_bounds/MANIFEST_2026_11_30.md`](lower_bounds/MANIFEST_2026_11_30.md).
