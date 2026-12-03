import Meaning
import Spec
import SpecExtensions

/-!
# Extension Challenge Specification (`ChallengeExtensions.lean`)

Frozen-style pure specification of the **44 headline extension theorems** proved across
the extension Lean 4 modules. This file imports ONLY `Meaning`, `Spec`, and
`SpecExtensions` (zero proof code, zero certificates, zero Mathlib).

`lake comparator --config=comparator_extensions.json` independently verifies that
`SolutionExtensions.lean` proves every theorem below using only
`["propext", "Quot.sound", "Classical.choice"]`.
-/

open Meaning SpecExt
open F2Schemata (F3 IsScheme3F3 PolyFullF3 PolyTruncF3 PolyPartF3 PolyFullF2 PolyTruncF2 PolyPartF2)

namespace F2SchemataExt

/-! ### Universal F_3 Truncation & Direct-Sum Theorems -/

theorem F3_T_rank_ge_M_add_two (n r : Nat) (hn : 2 ≤ n)
    (u v w : Fin r → Fin n → F3)
    (h : IsScheme3F3 (PolyTruncF3 n) r u v w) :
    2 ≤ r ∧ ∃ (u' v' : Fin (r - 2) → Fin (n - 1) → F3) (w' : Fin (r - 2) → Fin n → F3),
      IsScheme3F3 (PolyPartF3 (n - 1) n) (r - 2) u' v' w' := by
  sorry

theorem F3_P7_no_scheme_16 (u v : Fin 16 → Fin 7 → F3) (w : Fin 16 → Fin 13 → F3)
    (h : IsScheme3F3 (PolyFullF3 7) 16 u v w) : False := by
  sorry

theorem F3_P9_no_scheme_21 (u v : Fin 21 → Fin 9 → F3) (w : Fin 21 → Fin 17 → F3)
    (h : IsScheme3F3 (PolyFullF3 9) 21 u v w) : False := by
  sorry

theorem F3_P10_no_scheme_24 (u v : Fin 24 → Fin 10 → F3) (w : Fin 24 → Fin 19 → F3)
    (h : IsScheme3F3 (PolyFullF3 10) 24 u v w) : False := by
  sorry

theorem F3_P11_no_scheme_26 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) : False := by
  sorry

/-! ### Universal Division-Algebra Matroid-Union & Unconditional `>= 2d` Theorems -/

theorem F3_direct_sum_divAlg_add {na nb nc d m r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {D : Fin d → Fin d → Fin d → F3}
    (hd : 1 ≤ d) (hD : IsDivAlgF3 d D) (hm_le : m ≤ 2 * d)
    (hD_lb : ∀ r' < m, ¬ ∃ (u' v' w' : Fin r' → Fin d → F3), IsScheme3F3 D r' u' v' w')
    {u : Fin r → Fin (na + d) → F3}
    {v : Fin r → Fin (nb + d) → F3}
    {w : Fin r → Fin (nc + d) → F3}
    (h : IsScheme3F3 (DirectSumF3 T D) r u v w) :
    m ≤ r ∧ ∃ r' : Nat, r' ≤ r - m ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' := by
  sorry

theorem F3_divAlg_rank_ge_2d {d r : Nat} {D : Fin d → Fin d → Fin d → F3}
    (hd : 3 ≤ d) (hD : IsDivAlgF3 d D)
    {u v w : Fin r → Fin d → F3}
    (h : IsScheme3F3 D r u v w) : 2 * d ≤ r := by
  sorry

theorem F3_direct_sum_divAlg_add2d_uncond {na nb nc d r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {D : Fin d → Fin d → Fin d → F3}
    (hd : 3 ≤ d) (hD : IsDivAlgF3 d D)
    {u : Fin r → Fin (na + d) → F3}
    {v : Fin r → Fin (nb + d) → F3}
    {w : Fin r → Fin (nc + d) → F3}
    (h : IsScheme3F3 (DirectSumF3 T D) r u v w) :
    2 * d ≤ r ∧ ∃ r' : Nat, r' ≤ r - 2 * d ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' := by
  sorry

/-! ### Finite Fields & Quotient Algebras over F_3 and F_2 -/

theorem F3_F27_exact_6 :
    (∀ r < 6, ¬ ∃ u v w, IsScheme3F3 F27Tensor r u v w) ∧
    (∃ u v w, IsScheme3F3 F27Tensor 6 u v w) := by
  sorry

theorem F3_F81_ge_8 {r : Nat} {u v w : Fin r → Fin 4 → F3}
    (h : IsScheme3F3 F81Tensor r u v w) : 8 ≤ r := by
  sorry

theorem F3_F243_ge_10 {r : Nat} {u v w : Fin r → Fin 5 → F3}
    (h : IsScheme3F3 F243Tensor r u v w) : 10 ≤ r := by
  sorry

theorem F3_C8_exact_11 :
    (∀ r < 11, ¬ ∃ u v w, IsScheme3F3 (PolyCycF3 8) r u v w) ∧
    (∃ u v w, IsScheme3F3 (PolyCycF3 8) 11 u v w) := by
  sorry

theorem F3_C11_ge_21 {r : Nat} {u v w : Fin r → Fin 11 → F3}
    (h : IsScheme3F3 (PolyCycF3 11) r u v w) : 21 ≤ r := by
  sorry

theorem F3_Cneg11_ge_21 {r : Nat} {u v w : Fin r → Fin 11 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 11) r u v w) : 21 ≤ r := by
  sorry

theorem F2_direct_sum_T2_add3 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin (na + 2) → Bool}
    {v : Fin r → Fin (nb + 2) → Bool}
    {w : Fin r → Fin (nc + 2) → Bool}
    (h : IsScheme3 (DirectSumF2 T (PolyTruncF2 2)) r u v w) :
    3 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 3 ∧
      ∃ (u' : Fin r' → Fin na → Bool) (v' : Fin r' → Fin nb → Bool) (w' : Fin r' → Fin nc → Bool),
        IsScheme3 T r' u' v' w' := by
  sorry

theorem F3_direct_sum_F9_add3 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin (na + 2) → F3}
    {v : Fin r → Fin (nb + 2) → F3}
    {w : Fin r → Fin (nc + 2) → F3}
    (h : IsScheme3F3 (DirectSumF3 T F9Tensor) r u v w) :
    3 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 3 ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' := by
  sorry

theorem F2_C10_drop3_F16y2 {r : Nat} {u v w : Fin r → Fin 10 → Bool}
    (h : IsScheme3 (PolyCycF2 10) r u v w) :
    3 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 3 ∧
      ∃ (u' v' w' : Fin r' → Fin 8 → Bool), IsScheme3 F16y2Tensor r' u' v' w' := by
  sorry

/-! ### Small Group Algebras over F_3 and F_2 (`V_4, S_3, C_2^3, C_4×C_2, D_4, Q_8`) -/

theorem F3_Group_V4_exact_4 :
    (∀ r < 4, ¬ ∃ u v w, IsScheme3F3 GroupV4F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 GroupV4F3 4 u v w) := by
  sorry

theorem F3_Group_C2_3_exact_8 :
    (∀ r < 8, ¬ ∃ u v w, IsScheme3F3 GroupC2_3F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 GroupC2_3F3 8 u v w) := by
  sorry

theorem F3_Group_C4xC2_exact_10 :
    (∀ r < 10, ¬ ∃ u v w, IsScheme3F3 GroupC4xC2F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 GroupC4xC2F3 10 u v w) := by
  sorry

theorem F3_Group_D4_exact_11 :
    (∀ r < 11, ¬ ∃ u v w, IsScheme3F3 GroupD4F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 GroupD4F3 11 u v w) := by
  sorry

theorem F3_Group_Q8_exact_11 :
    (∀ r < 11, ¬ ∃ u v w, IsScheme3F3 GroupQ8F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 GroupQ8F3 11 u v w) := by
  sorry

theorem F2_Group_V4_exact_8 :
    (∀ r < 8, ¬ ∃ u v w, IsScheme3 GroupV4F2 r u v w) ∧
    (∃ u v w, IsScheme3 GroupV4F2 8 u v w) := by
  sorry

theorem F2_Group_S3_exact_10 :
    (∀ r < 10, ¬ ∃ u v w, IsScheme3 GroupS3F2 r u v w) ∧
    (∃ u v w, IsScheme3 GroupS3F2 10 u v w) := by
  sorry

/-! ### 5-Step Radical-Ideal Elimination Ladder over F_2 -/

theorem ideal_ladder_f2_bound {mul : Fin 8 → Fin 8 → Fin 8}
    (hid : ∀ i : Fin 8, mul i 0 = i) (m0 m1 m2 : Nat)
    (hsurj0 : ∀ y < 8, ∃ a < 256, pi3 m0 m1 m2 a = y)
    (hker0 : 32 ≤ cardN 8 (fun x => decide (pi3 m0 m1 m2 x = 0)))
    (req : Nat → Nat)
    (hrk : ∀ a < 256, pi3 m0 m1 m2 a ≠ 0 → 2 ^ req (pi3 m0 m1 m2 a) ≤ cardN 8 (imMulPred mul a))
    {r : Nat} {u v w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 (groupTensorF2 mul) r u v w) :
    5 ≤ r ∧ (([1, 2, 3, 4, 5, 6, 7] : List Nat).map req).sum ≤ 4 * (r - 5) := by
  sorry

theorem GroupQ8_F2_ge_18 {r : Nat} {u v w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 GroupQ8F2 r u v w) : 18 ≤ r := by
  sorry

theorem GroupD4_F2_ge_17 {r : Nat} {u v w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 GroupD4F2 r u v w) : 17 ≤ r := by
  sorry

theorem GroupQ8_r20_exists :
    ∃ (u v w : Fin 20 → Fin 8 → Bool), IsScheme3 GroupQ8F2 20 u v w := by
  sorry

theorem GroupD4_r20_exists :
    ∃ (u v w : Fin 20 → Fin 8 → Bool), IsScheme3 GroupD4F2 20 u v w := by
  sorry

/-! ### Matrix Multiplication Exact Ranks & Witnesses -/

theorem MatMul22_f2_lower_bound (p r : Nat)
    (u : Fin r → Fin 4 → Bool) (v w : Fin r → Fin (2 * p) → Bool)
    (h : IsScheme3 (MatMulF2 2 2 p) r u v w) : 27 * p ≤ 8 * r := by
  sorry

theorem MatMul222_exact_rank_7 :
    (∀ (u v w : Fin 6 → Fin 4 → Bool), ¬ IsScheme3 (MatMulF2 2 2 2) 6 u v w) ∧
    (∃ (u v w : Fin 7 → Fin 4 → Bool), IsScheme3 (MatMulF2 2 2 2) 7 u v w) := by
  sorry

theorem F3_MatMul222_exact_rank_7 :
    (∀ (u v w : Fin 6 → Fin 4 → F3), ¬ IsScheme3F3 (MatMulF3 2 2 2) 6 u v w) ∧
    (∃ (u v w : Fin 7 → Fin 4 → F3), IsScheme3F3 (MatMulF3 2 2 2) 7 u v w) := by
  sorry

theorem MatMul223_exact_rank_11 :
    (∀ (u : Fin 10 → Fin 4 → Bool) (v w : Fin 10 → Fin 6 → Bool), ¬ IsScheme3 (MatMulF2 2 2 3) 10 u v w) ∧
    (∃ (u : Fin 11 → Fin 4 → Bool) (v w : Fin 11 → Fin 6 → Bool), IsScheme3 (MatMulF2 2 2 3) 11 u v w) := by
  sorry

theorem MatMul224_exact_rank_14 :
    (∀ (u : Fin 13 → Fin 4 → Bool) (v w : Fin 13 → Fin 8 → Bool), ¬ IsScheme3 (MatMulF2 2 2 4) 13 u v w) ∧
    (∃ (u : Fin 14 → Fin 4 → Bool) (v w : Fin 14 → Fin 8 → Bool), IsScheme3 (MatMulF2 2 2 4) 14 u v w) := by
  sorry

theorem MatMul233_r15_exists :
    ∃ (u : Fin 15 → Fin 6 → Bool) (v : Fin 15 → Fin 9 → Bool) (w : Fin 15 → Fin 6 → Bool),
      IsScheme3 (MatMulF2 2 3 3) 15 u v w := by
  sorry

theorem MatMul333_r23_exists :
    ∃ (u v w : Fin 23 → Fin 9 → Bool), IsScheme3 (MatMulF2 3 3 3) 23 u v w := by
  sorry

theorem F3_MatMul333_r23_exists :
    ∃ (u v w : Fin 23 → Fin 9 → F3), IsScheme3F3 (MatMulF3 3 3 3) 23 u v w := by
  sorry

/-! ### Pure-Kernel Search-Bridge Orbit Reductions over F_3 (`M(6,7)`, `Cneg_6`, `F_{729}`, `C_7`, `Cneg_7`) -/

theorem F3_M67_reduce_to_TH {r : Nat}
    (u v : Fin r → Fin 6 → F3) (w : Fin r → Fin 7 → F3)
    (h : IsScheme3F3 (PolyPartF3 6 7) r u v w) :
    1 ≤ r ∧ ∃ (u' : Fin (r - 1) → Fin 5 → F3) (v' : Fin (r - 1) → Fin 6 → F3)
      (w' : Fin (r - 1) → Fin 7 → F3),
      IsScheme3F3 F3_M67_TH (r - 1) u' v' w' := by
  sorry

theorem F3_M67_r14_exists :
    ∃ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 7 → F3),
      IsScheme3F3 (PolyPartF3 6 7) 14 u v w := by
  sorry

theorem F3_T7_r16_exists :
    ∃ (u v w : Fin 16 → Fin 7 → F3),
      IsScheme3F3 (PolyTruncF3 7) 16 u v w := by
  sorry

theorem F3_Cneg6_two_stage_reduction {r : Nat}
    {u v w : Fin r → Fin 6 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 6) r u v w) :
    2 ≤ r ∧ (
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb0 (r - 2) u' v' w') ∨
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb1 (r - 2) u' v' w') ∨
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb2 (r - 2) u' v' w') ∨
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb3 (r - 2) u' v' w')) := by
  sorry

theorem F3_F729_two_stage_reduction {r : Nat}
    {u v w : Fin r → Fin 6 → F3}
    (h : IsScheme3F3 F729Tensor r u v w) :
    2 ≤ r ∧
      ((∃ u' v' w', IsScheme3F3 F729_Orb0 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb1 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb2 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb3 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb4 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb5 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb6 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb7 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb8 (r - 2) u' v' w')) := by
  sorry

theorem F3_C7_to_F729_9orbits {r : Nat}
    {u v w : Fin r → Fin 7 → F3}
    (h : IsScheme3F3 (PolyCycF3 7) r u v w) :
    3 ≤ r ∧
      ((∃ u' v' w', IsScheme3F3 F729_Orb0 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb1 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb2 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb3 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb4 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb5 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb6 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb7 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb8 (r - 3) u' v' w')) := by
  sorry

theorem F3_Cneg7_to_F729_9orbits {r : Nat}
    {u v w : Fin r → Fin 7 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 7) r u v w) :
    3 ≤ r ∧
      ((∃ u' v' w', IsScheme3F3 F729_Orb0 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb1 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb2 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb3 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb4 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb5 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb6 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb7 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb8 (r - 3) u' v' w')) := by
  sorry

end F2SchemataExt
