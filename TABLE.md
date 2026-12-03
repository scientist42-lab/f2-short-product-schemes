# Table of all 105 cells

Updated 2026-11-30: **53 of 105 cells exact** (25/49 over $\mathbb{F}_2$, 28/56 over $\mathbb{F}_3$), `max_gap = 8`, backed by 1,049 pure Lean 4 kernel theorems across 25 Lake default targets. Companion tables for 31 generalized tensor schemes (`schemes/tensors/`, 21 exact) and 13 characteristic-0 lifted schemes (`schemes/lifted_Z/`) are documented in [`README.md`](README.md) and [`paper/main.pdf`](paper/main.pdf).

Columns: `LB` = lower bound in use, `UB read` = lowest previously published upper bound from the baseline tables cited in [`paper/main.pdf`](paper/main.pdf), `scheme` = rank of the verified scheme in `schemes/` (`verify.py --selftest`), `gap = scheme - LB`. A cell is `exact` when `gap = 0`.

| cell | LB | kind of LB | UB read | scheme | gap | status |
| :--- | ---: | :--- | ---: | ---: | ---: | :---: |
| F2 P2 | 3 | published | 3 | 3 | 0 | exact |
| F2 T2 | 3 | published | 3 | 3 | 0 | exact |
| F2 C2 | 3 | published | 3 | 3 | 0 | exact |
| F2 P3 | 6 | published | 6 | 6 | 0 | exact |
| F2 T3 | 5 | published | 5 | 5 | 0 | exact |
| F2 C3 | 4 | published | 4 | 4 | 0 | exact |
| F2 P4 | 9 | published | 9 | 9 | 0 | exact |
| F2 T4 | 8 | published | 8 | 8 | 0 | exact |
| F2 C4 | 8 | published | 8 | 8 | 0 | exact |
| F2 P5 | 13 | published | 13 | 13 | 0 | exact |
| F2 T5 | 11 | published | 11 | 11 | 0 | exact |
| F2 C5 | 10 | published | 10 | 10 | 0 | exact |
| F2 P6 | 17 | pure Lean-4 kernel proof (S_3-orbit cascading Farkas, no native_decide) | 17 | 17 | 0 | exact |
| F2 T6 | 14 | pure Lean-4 kernel proof (Lemma 2.3 + M(5,6) >= 12, no native_decide) | 14 | 14 | 0 | exact |
| F2 C6 | 12 | SAT (own encoding, LRAT proof checked twice) | 12 | 12 | 0 | exact |
| F2 P7 | 20 | pure Lean-4 kernel proof (W_0^perp 5D Farkas + 13 S_3-orbit trees, no native_decide) | 22 | 22 | 2 | open |
| F2 T7 | 18 | pure Lean-4 Lemma 2.3 from F2:M(6,7) = 16 | 18 | 18 | 0 | exact |
| F2 C7 | 13 | published | 13 | 13 | 0 | exact |
| F2 P8 | 21 | published | 26 | 26 | 5 | open |
| F2 T8 | 20 | derived from our own bound | 22 | 22 | 2 | open |
| F2 C8 | 20 | derived from our own bound | 22 | 22 | 2 | open |
| F2 P9 | 26 | coding bound (code table, read) | 30 | 30 | 4 | open |
| F2 T9 | 22 | derived from our own bound | 26 | 25 | 3 | open |
| F2 C9 | 19 | published | 19 | 19 | 0 | exact |
| F2 P10 | 29 | coding bound (code table, read) | 35 | 35 | 6 | open |
| F2 T10 | 24 | published | 31 | 30 | 6 | open |
| F2 C10 | 24 | pure Lean-4 DirectSumMatroid (+3 T2) + 13-orbit J-ladder 4D/5D vs3 refutation | 27 | 27 | 3 | open |
| F2 P11 | 31 | coding bound (code table, read) | 39 | 39 | 8 | open |
| F2 T11 | 27 | published | 36 | 34 | 7 | open |
| F2 C11 | 28 | coding bound (code table, read) |  | 36 | 8 | open |
| F2 M4_5 | 9 | derived, recomputed | 9 | 9 | 0 | exact |
| F2 M4_6 | 9 | derived, recomputed | 9 | 9 | 0 | exact |
| F2 M5_6 | 12 | pure Lean-4 kernel proof (Aut(M(5,6)) + Jordan pencil + 6 identities, no native_decide) | 12 | 12 | 0 | exact |
| F2 M5_7 | 13 | SAT (own encoding, LRAT proof checked twice) | 13 | 13 | 0 | exact |
| F2 M5_8 | 13 | SAT (own encoding, LRAT proof checked twice) | 13 | 13 | 0 | exact |
| F2 M6_7 | 16 | substitution step (32 hyperplanes 404.2M raw vs3 + Lean Aut32 TH dual solver) | 16 | 16 | 0 | exact |
| F2 M6_8 | 16 | substitution step (32 hyperplanes, 108.1M raw cases, two independent enumerators & solvers) | 17 | 17 | 1 | open |
| F2 M6_9 | 16 | SAT after substitution step (own encoding, LRAT proofs checked twice) | 17 | 17 | 1 | open |
| F2 M6_10 | 17 | 6D Borel-orbit Nat-Farkas B&B + 2D/3D/4D dual-verified cuts | 17 | 17 | 0 | exact |
| F2 M7_8 | 18 | derived from our own bound | 21 | 20 | 2 | open |
| F2 M7_9 | 18 | derived from our own bound | 22 | 21 | 3 | open |
| F2 M7_10 | 18 | derived from our own bound | 22 | 21 | 3 | open |
| F2 M7_11 | 18 | coding bound (rank-profile LP, exact certificate) | 22 | 22 | 4 | open |
| F2 M8_9 | 20 | derived from our own bound | 25 | 23 | 3 | open |
| F2 M8_10 | 20 | derived from our own bound | 26 | 25 | 5 | open |
| F2 M8_11 | 20 | derived from our own bound | 26 | 25 | 5 | open |
| F2 M9_10 | 22 | derived from published values | 29 | 28 | 6 | open |
| F2 M9_11 | 22 | derived from published values | 30 | 29 | 7 | open |
| F2 M10_11 | 25 | derived from published values | 34 | 32 | 7 | open |
| F3 P2 | 3 | published | 3 | 3 | 0 | exact |
| F3 T2 | 3 | published | 3 | 3 | 0 | exact |
| F3 C2 | 2 | published | 2 | 2 | 0 | exact |
| F3 Cneg2 | 3 | published | 3 | 3 | 0 | exact |
| F3 P3 | 6 | published | 6 | 6 | 0 | exact |
| F3 T3 | 5 | published | 5 | 5 | 0 | exact |
| F3 C3 | 5 | published | 5 | 5 | 0 | exact |
| F3 Cneg3 | 5 | published | 5 | 5 | 0 | exact |
| F3 P4 | 9 | published | 9 | 9 | 0 | exact |
| F3 T4 | 8 | published | 8 | 8 | 0 | exact |
| F3 C4 | 5 | published | 5 | 5 | 0 | exact |
| F3 Cneg4 | 6 | published | 6 | 6 | 0 | exact |
| F3 P5 | 12 | published | 12 | 12 | 0 | exact |
| F3 T5 | 10 | published | 10 | 10 | 0 | exact |
| F3 C5 | 10 | published | 10 | 10 | 0 | exact |
| F3 Cneg5 | 10 | published | 10 | 10 | 0 | exact |
| F3 P6 | 15 | pure Lean-4 kernel proof (S_4-orbit cascading Farkas, no native_decide) | 15 | 15 | 0 | exact |
| F3 T6 | 13 | SAT after substitution step (own encoding, LRAT proofs checked twice) | 14 | 13 | 0 | exact |
| F3 C6 | 10 | published | 10 | 10 | 0 | exact |
| F3 Cneg6 | 14 | pure Lean-4 F3Cneg6Symmetry + Full-G 4D + 5D lift refutation | 15 | 14 | 0 | exact |
| F3 P7 | 17 | pure Lean-4 kernel proof (F3P7P9Bounds, 2D 3-irred + rk-6 quotient, no native_decide) | 19 | 19 | 2 | open |
| F3 T7 | 16 | pure Lean-4 F3Lemma23 from F3:M(6,7) = 14 | 18 | 16 | 0 | exact |
| F3 C7 | 15 | pure Lean-4 F3AlgebraCascade + F3F729Symmetry (F_729 >= 14, 9 orbits UNSAT) | 16 | 16 | 1 | open |
| F3 Cneg7 | 15 | pure Lean-4 F3AlgebraCascade + F3F729Symmetry (F_729 >= 14, 9 orbits UNSAT) | 16 | 16 | 1 | open |
| F3 P8 | 19 | coding bound (code table, read) | 23 | 23 | 4 | open |
| F3 T8 | 18 | pure Lean-4 F3Lemma23 from F3:M(7,8) >= 16 | 22 | 19 | 1 | open |
| F3 C8 | 11 | pure Lean-4 DivisionDirectSum (exact 11) | 11 | 11 | 0 | exact |
| F3 Cneg8 | 17 | pure Lean-4 DirectSumMatroid (Matroid-Union +8) from Field_F81_F3 = 9 | 18 | 18 | 1 | open |
| F3 P9 | 22 | pure Lean-4 kernel proof (F3P7P9Bounds, 3D 8-irred + rk-6 quotient, no native_decide) | 27 | 27 | 5 | open |
| F3 T9 | 20 | pure Lean-4 F3Lemma23 from F3:M(8,9) >= 18 | 26 | 23 | 3 | open |
| F3 C9 | 20 | pure Lean-4 F3AlgebraCascade from F3:T9 >= 20 | 26 | 23 | 3 | open |
| F3 Cneg9 | 20 | pure Lean-4 F3AlgebraCascade from F3:T9 >= 20 | 26 | 23 | 3 | open |
| F3 P10 | 25 | pure Lean-4 kernel proof (F3P10Bounds, 3D 9-irred + rk-6 quotient, no native_decide) | 31 | 31 | 6 | open |
| F3 T10 | 22 | pure Lean-4 F3Lemma23 from F3:M(9,10) >= 20 | 31 | 26 | 4 | open |
| F3 C10 | 19 | pure Lean-4 DirectSumMatroid + F3AlgebraCascade from F3:Cneg8 >= 17 |  | 20 | 1 | open |
| F3 Cneg10 | 20 | pure Lean-4 DirectSumMatroid (+3 F9) from F3:Cneg8 >= 17 |  | 21 | 1 | open |
| F3 P11 | 27 | pure Lean-4 kernel proof (F3P11Bounds, 3D 9-irred + rk-6 quotient, no native_decide) | 35 | 35 | 8 | open |
| F3 T11 | 24 | pure Lean-4 F3Lemma23 from F3:M(10,11) >= 22 | 35 | 30 | 6 | open |
| F3 C11 | 21 | pure Lean-4 DivisionDirectSum (Matroid-Union +10 on F_243) |  | 23 | 2 | open |
| F3 Cneg11 | 21 | pure Lean-4 DivisionDirectSum (Matroid-Union +10 on F_243) |  | 23 | 2 | open |
| F3 M4_5 | 8 | derived from published values | 9 | 8 | 0 | exact |
| F3 M4_6 | 9 | SAT (own encoding, LRAT proof checked twice) | 9 | 9 | 0 | exact |
| F3 M5_6 | 11 | SAT after substitution step (own encoding, LRAT proofs checked twice) | 12 | 11 | 0 | exact |
| F3 M5_7 | 12 | substitution step (18 Borel orbits dual-verified LRAT+f3_cs + Orbit 00 lift check) | 12 | 12 | 0 | exact |
| F3 M5_8 | 12 | derived from our own bound | 12 | 12 | 0 | exact |
| F3 M6_7 | 14 | pure Lean-4 F3M67Symmetry + 18-orbit 3D-SAT@10 exact filter (dual-checked) | 15 | 14 | 0 | exact |
| F3 M6_8 | 14 | pure Lean-4 F3AlgebraCascade from F3:M(6,7) = 14 | 15 | 15 | 1 | open |
| F3 M6_9 | 14 | pure Lean-4 F3AlgebraCascade from F3:M(6,7) = 14 | 15 | 15 | 1 | open |
| F3 M6_10 | 14 | pure Lean-4 F3AlgebraCascade from F3:M(6,7) = 14 | 15 | 15 | 1 | open |
| F3 M7_8 | 16 | pure Lean-4 F3AlgebraCascade from F3:T7 = 16 | 19 | 17 | 1 | open |
| F3 M7_9 | 16 | pure Lean-4 F3AlgebraCascade from F3:T7 = 16 | 19 | 18 | 2 | open |
| F3 M7_10 | 16 | pure Lean-4 F3AlgebraCascade from F3:T7 = 16 | 19 | 19 | 3 | open |
| F3 M7_11 | 16 | pure Lean-4 F3AlgebraCascade from F3:T7 = 16 | 19 | 19 | 3 | open |
| F3 M8_9 | 18 | pure Lean-4 F3AlgebraCascade from F3:T8 >= 18 | 23 | 21 | 3 | open |
| F3 M9_10 | 20 | pure Lean-4 F3AlgebraCascade from F3:T9 >= 20 | 27 | 24 | 4 | open |
| F3 M10_11 | 22 | pure Lean-4 F3AlgebraCascade from F3:T10 >= 22 | 31 | 28 | 6 | open |
