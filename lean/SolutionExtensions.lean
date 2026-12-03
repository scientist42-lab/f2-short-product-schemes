import Meaning
import Spec
import SpecExtensions
import F3Meaning
import F3Lemma23
import F3P7P9Bounds
import F3P10Bounds
import F3P11Bounds
import BilinearGeneralizations
import F3AlgebraCascade
import DirectSumMatroid
import GroupAlgebraLadder
import DivisionDirectSum
import MatMulKernel
import F3M67Symmetry
import F3Cneg6Symmetry
import F3F729Symmetry

/-!
# Extension Solution Module (`SolutionExtensions.lean`)

Discharges all **44 headline extension theorems** declared in `ChallengeExtensions.lean`
against the pure Lean 4 kernel proofs across the 14 extension modules, using only
`["propext", "Quot.sound", "Classical.choice"]`.
-/

open Meaning SpecExt
open F2Schemata (F3 IsScheme3F3 PolyFullF3 PolyTruncF3 PolyPartF3 PolyFullF2 PolyTruncF2 PolyPartF2)

namespace F2SchemataExt

private theorem scheme2_of_eq {na nb nc r : Nat}
    {T1 T2 : Fin na → Fin nb → Fin nc → Bool}
    (heq : T1 = T2) {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T1 r u v w) : IsScheme3 T2 r u v w :=
  heq ▸ h

private theorem scheme3_of_eq {na nb nc r : Nat}
    {T1 T2 : Fin na → Fin nb → Fin nc → F3}
    (heq : T1 = T2) {u : Fin r → Fin na → F3} {v : Fin r → Fin nb → F3} {w : Fin r → Fin nc → F3}
    (h : IsScheme3F3 T1 r u v w) : IsScheme3F3 T2 r u v w :=
  heq ▸ h

private theorem polyCycF2_eq (n : Nat) : SpecExt.PolyCycF2 n = F2Schemata.PolyCycF2 n := rfl

private theorem polyCycF3_eq (n : Nat) : SpecExt.PolyCycF3 n = F2Schemata.PolyCycF3 n := by
  funext i j k
  dsimp only [SpecExt.PolyCycF3, F2Schemata.PolyCycF3, F2Schemata.PolyCycGen, F2Schemata.fieldOpsF3]
  split
  · rfl
  · split <;> rfl

private theorem polyNegCycF3_eq (n : Nat) : SpecExt.PolyNegCycF3 n = F2Schemata.PolyNegCycF3 n := by
  funext i j k
  rfl

private theorem f9Tensor_eq : SpecExt.F9Tensor = F2Schemata.F9Tensor := rfl

private theorem f729Tensor_eq : SpecExt.F729Tensor = F2Schemata.F729Tensor := rfl

private theorem f16y2Tensor_eq : SpecExt.F16y2Tensor = F2Schemata.F16y2Tensor := by
  funext i j k
  dsimp only [SpecExt.F16y2Tensor, F2Schemata.F16y2Tensor, SpecExt.mulF16Nat, F2Schemata.mulF16Nat]

private theorem directSumF2_eq {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool) (T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool) :
    SpecExt.DirectSumF2 T1 T2 = F2Schemata.DirectSumF2 T1 T2 := rfl

private theorem directSumF3_eq {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → F3) (T2 : Fin na2 → Fin nb2 → Fin nc2 → F3) :
    SpecExt.DirectSumF3 T1 T2 = F2Schemata.DirectSumF3 T1 T2 := rfl

private theorem isDivAlgF3_iff {d : Nat} {D : Fin d → Fin d → Fin d → F3} :
    SpecExt.IsDivAlgF3 d D ↔ F2Schemata.IsDivAlgF3 d D := Iff.rfl

private theorem matMulF2_eq (m n p : Nat) : SpecExt.MatMulF2 m n p = F2Schemata.MatMulF2 m n p := by
  funext ia jb kc
  dsimp only [SpecExt.MatMulF2, F2Schemata.MatMulF2, F2Schemata.finToPair]

private theorem matMulF3_eq (m n p : Nat) : SpecExt.MatMulF3 m n p = F2Schemata.MatMulF3 m n p := by
  funext ia jb kc
  dsimp only [SpecExt.MatMulF3, F2Schemata.MatMulF3, F2Schemata.MatMulGen,
    F2Schemata.fieldOpsF3, SpecExt.MatMulF2, F2Schemata.finToPair]
  by_cases h : ((ia.val / n == kc.val / p) && (ia.val % n == jb.val / p) && (jb.val % p == kc.val % p)) = true
  · simp [h]; rfl
  · simp [h]; rfl

private theorem groupTensorF2_eq (mul : Fin 8 → Fin 8 → Fin 8) :
    SpecExt.groupTensorF2 mul = GroupAlgebraLadder.groupTensor8 mul := rfl

private theorem bitsToNat_eq : {n : Nat} → (f : Fin n → Bool) →
    SpecExt.bitsToNat f = MatMulKernel.bitsToNat f
  | 0, _ => rfl
  | _ + 1, f => by simp only [SpecExt.bitsToNat, MatMulKernel.bitsToNat, bitsToNat_eq]

private theorem pi3_eq (m0 m1 m2 x : Nat) :
    SpecExt.pi3 m0 m1 m2 x = GroupAlgebraLadder.pi3 m0 m1 m2 x := rfl

private theorem cardN_eq (n : Nat) (P : Nat → Bool) :
    SpecExt.cardN n P = MatMulKernel.cardN n P := rfl

private theorem mulMask8_eq (mul : Fin 8 → Fin 8 → Fin 8) (a b : Nat) :
    SpecExt.mulMask8 mul a b = GroupAlgebraLadder.mulMask8 mul a b := by
  unfold SpecExt.mulMask8 GroupAlgebraLadder.mulMask8
  exact bitsToNat_eq _

private theorem imMulPred_eq (mul : Fin 8 → Fin 8 → Fin 8) (a y : Nat) :
    SpecExt.imMulPred mul a y = GroupAlgebraLadder.imMulPred mul a y := by
  dsimp only [SpecExt.imMulPred, GroupAlgebraLadder.imMulPred]
  simp [mulMask8_eq]

/-! ### Universal F_3 Truncation & Direct-Sum Theorems -/

theorem F3_T_rank_ge_M_add_two (n r : Nat) (hn : 2 ≤ n)
    (u v w : Fin r → Fin n → F3)
    (h : IsScheme3F3 (PolyTruncF3 n) r u v w) :
    2 ≤ r ∧ ∃ (u' v' : Fin (r - 2) → Fin (n - 1) → F3) (w' : Fin (r - 2) → Fin n → F3),
      IsScheme3F3 (PolyPartF3 (n - 1) n) (r - 2) u' v' w' :=
  F2Schemata.F3_T_rank_ge_M_add_two n r hn u v w h

theorem F3_P7_no_scheme_16 (u v : Fin 16 → Fin 7 → F3) (w : Fin 16 → Fin 13 → F3)
    (h : IsScheme3F3 (PolyFullF3 7) 16 u v w) : False :=
  F3P7Bound.F3_P7_no_scheme_16 u v w h

theorem F3_P9_no_scheme_21 (u v : Fin 21 → Fin 9 → F3) (w : Fin 21 → Fin 17 → F3)
    (h : IsScheme3F3 (PolyFullF3 9) 21 u v w) : False :=
  F3P9Bound.F3_P9_no_scheme_21 u v w h

theorem F3_P10_no_scheme_24 (u v : Fin 24 → Fin 10 → F3) (w : Fin 24 → Fin 19 → F3)
    (h : IsScheme3F3 (PolyFullF3 10) 24 u v w) : False :=
  F3P10Bound.F3_P10_no_scheme_24 u v w h

theorem F3_P11_no_scheme_26 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) : False :=
  F3P11Bound.F3_P11_no_scheme_26 u v w h

/-! ### Universal Division-Algebra Matroid-Union & Unconditional `>= 2d` Theorems -/

theorem F3_direct_sum_divAlg_add {na nb nc d m r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {D : Fin d → Fin d → Fin d → F3}
    (hd : 1 ≤ d) (hD : SpecExt.IsDivAlgF3 d D) (hm_le : m ≤ 2 * d)
    (hD_lb : ∀ r' < m, ¬ ∃ (u' v' w' : Fin r' → Fin d → F3), IsScheme3F3 D r' u' v' w')
    {u : Fin r → Fin (na + d) → F3}
    {v : Fin r → Fin (nb + d) → F3}
    {w : Fin r → Fin (nc + d) → F3}
    (h : IsScheme3F3 (SpecExt.DirectSumF3 T D) r u v w) :
    m ≤ r ∧ ∃ r' : Nat, r' ≤ r - m ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' :=
  F2Schemata.F3_direct_sum_divAlg_add hd (isDivAlgF3_iff.mp hD) hm_le hD_lb
    (scheme3_of_eq (directSumF3_eq T D) h)

theorem F3_divAlg_rank_ge_2d {d r : Nat} {D : Fin d → Fin d → Fin d → F3}
    (hd : 3 ≤ d) (hD : SpecExt.IsDivAlgF3 d D)
    {u v w : Fin r → Fin d → F3}
    (h : IsScheme3F3 D r u v w) : 2 * d ≤ r :=
  F2Schemata.F3_divAlg_rank_ge_2d hd (isDivAlgF3_iff.mp hD) h

theorem F3_direct_sum_divAlg_add2d_uncond {na nb nc d r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {D : Fin d → Fin d → Fin d → F3}
    (hd : 3 ≤ d) (hD : SpecExt.IsDivAlgF3 d D)
    {u : Fin r → Fin (na + d) → F3}
    {v : Fin r → Fin (nb + d) → F3}
    {w : Fin r → Fin (nc + d) → F3}
    (h : IsScheme3F3 (SpecExt.DirectSumF3 T D) r u v w) :
    2 * d ≤ r ∧ ∃ r' : Nat, r' ≤ r - 2 * d ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' :=
  F2Schemata.F3_direct_sum_divAlg_add2d_uncond hd (isDivAlgF3_iff.mp hD)
    (scheme3_of_eq (directSumF3_eq T D) h)

/-! ### Finite Fields & Quotient Algebras over F_3 and F_2 -/

theorem F3_F27_exact_6 :
    (∀ r < 6, ¬ ∃ u v w, IsScheme3F3 SpecExt.F27Tensor r u v w) ∧
    (∃ u v w, IsScheme3F3 SpecExt.F27Tensor 6 u v w) := by
  have heq : SpecExt.F27Tensor = F2Schemata.F27Tensor := rfl
  rw [heq]; exact F2Schemata.F3_F27_exact_6

theorem F3_F81_ge_8 {r : Nat} {u v w : Fin r → Fin 4 → F3}
    (h : IsScheme3F3 SpecExt.F81Tensor r u v w) : 8 ≤ r := by
  have heq : SpecExt.F81Tensor = F2Schemata.F81Tensor := rfl
  exact F2Schemata.F3_F81_ge_8 (scheme3_of_eq heq h)

theorem F3_F243_ge_10 {r : Nat} {u v w : Fin r → Fin 5 → F3}
    (h : IsScheme3F3 SpecExt.F243Tensor r u v w) : 10 ≤ r := by
  have heq : SpecExt.F243Tensor = F2Schemata.F243Tensor := rfl
  exact F2Schemata.F3_F243_ge_10 (scheme3_of_eq heq h)

theorem F3_C8_exact_11 :
    (∀ r < 11, ¬ ∃ u v w, IsScheme3F3 (SpecExt.PolyCycF3 8) r u v w) ∧
    (∃ u v w, IsScheme3F3 (SpecExt.PolyCycF3 8) 11 u v w) := by
  rw [polyCycF3_eq 8]; exact F2Schemata.F3_C8_exact_11

theorem F3_C11_ge_21 {r : Nat} {u v w : Fin r → Fin 11 → F3}
    (h : IsScheme3F3 (SpecExt.PolyCycF3 11) r u v w) : 21 ≤ r :=
  F2Schemata.F3_C11_ge_21 (scheme3_of_eq (polyCycF3_eq 11) h)

theorem F3_Cneg11_ge_21 {r : Nat} {u v w : Fin r → Fin 11 → F3}
    (h : IsScheme3F3 (SpecExt.PolyNegCycF3 11) r u v w) : 21 ≤ r :=
  F2Schemata.F3_Cneg11_ge_21 (scheme3_of_eq (polyNegCycF3_eq 11) h)

theorem F2_direct_sum_T2_add3 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin (na + 2) → Bool}
    {v : Fin r → Fin (nb + 2) → Bool}
    {w : Fin r → Fin (nc + 2) → Bool}
    (h : IsScheme3 (SpecExt.DirectSumF2 T (PolyTruncF2 2)) r u v w) :
    3 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 3 ∧
      ∃ (u' : Fin r' → Fin na → Bool) (v' : Fin r' → Fin nb → Bool) (w' : Fin r' → Fin nc → Bool),
        IsScheme3 T r' u' v' w' :=
  F2Schemata.F2_direct_sum_T2_add3 (scheme2_of_eq (directSumF2_eq T (PolyTruncF2 2)) h)

theorem F3_direct_sum_F9_add3 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin (na + 2) → F3}
    {v : Fin r → Fin (nb + 2) → F3}
    {w : Fin r → Fin (nc + 2) → F3}
    (h : IsScheme3F3 (SpecExt.DirectSumF3 T SpecExt.F9Tensor) r u v w) :
    3 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 3 ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' := by
  have heq : SpecExt.DirectSumF3 T SpecExt.F9Tensor = F2Schemata.DirectSumF3 T F2Schemata.F9Tensor := by
    rw [directSumF3_eq, f9Tensor_eq]
  exact F2Schemata.F3_direct_sum_F9_add3 (scheme3_of_eq heq h)

theorem F2_C10_drop3_F16y2 {r : Nat} {u v w : Fin r → Fin 10 → Bool}
    (h : IsScheme3 (SpecExt.PolyCycF2 10) r u v w) :
    3 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 3 ∧
      ∃ (u' v' w' : Fin r' → Fin 8 → Bool), IsScheme3 SpecExt.F16y2Tensor r' u' v' w' := by
  have hres := F2Schemata.F2_C10_drop3_F16y2 (scheme2_of_eq (polyCycF2_eq 10) h)
  rw [← f16y2Tensor_eq] at hres
  exact hres

/-! ### Small Group Algebras over F_3 and F_2 (`V_4, S_3, C_2^3, C_4×C_2, D_4, Q_8`) -/

private theorem groupV4F3_eq : SpecExt.GroupV4F3 = F2Schemata.GroupV4F3 := by
  funext i j k
  dsimp only [SpecExt.GroupV4F3, F2Schemata.GroupV4F3, SpecExt.groupTensorF3, F2Schemata.groupTensorF3,
    SpecExt.v4Mul, F2Schemata.v4Mul]
  rfl

private theorem groupC2_3F3_eq : SpecExt.GroupC2_3F3 = F2Schemata.GroupC2_3F3 := by
  funext i j k
  dsimp only [SpecExt.GroupC2_3F3, F2Schemata.GroupC2_3F3, SpecExt.groupTensorF3, F2Schemata.groupTensorF3,
    SpecExt.c23Mul, F2Schemata.c23Mul]
  rfl

private theorem groupC4xC2F3_eq : SpecExt.GroupC4xC2F3 = F2Schemata.GroupC4xC2F3 := by
  funext i j k
  dsimp only [SpecExt.GroupC4xC2F3, F2Schemata.GroupC4xC2F3, SpecExt.groupTensorF3, F2Schemata.groupTensorF3,
    SpecExt.c4c2Mul, F2Schemata.c4c2Mul]
  rfl

private theorem groupD4F3_eq : SpecExt.GroupD4F3 = F2Schemata.GroupD4F3 := by
  have h : ∀ i j k : Fin 8, SpecExt.GroupD4F3 i j k = F2Schemata.GroupD4F3 i j k := by decide
  funext i j k; exact h i j k

private theorem groupQ8F3_eq : SpecExt.GroupQ8F3 = F2Schemata.GroupQ8F3 := by
  have h : ∀ i j k : Fin 8, SpecExt.GroupQ8F3 i j k = F2Schemata.GroupQ8F3 i j k := by decide
  funext i j k; exact h i j k

private theorem groupV4F2_eq : SpecExt.GroupV4F2 = F2Schemata.GroupV4F2 := by
  have h : ∀ i j k : Fin 4, SpecExt.GroupV4F2 i j k = F2Schemata.GroupV4F2 i j k := by decide
  funext i j k; exact h i j k

private theorem groupS3F2_eq : SpecExt.GroupS3F2 = F2Schemata.GroupS3F2 := by
  have h : ∀ i j k : Fin 6, SpecExt.GroupS3F2 i j k = F2Schemata.GroupS3F2 i j k := by decide
  funext i j k; exact h i j k

private theorem groupQ8F2_eq : SpecExt.GroupQ8F2 = GroupAlgebraLadder.GroupQ8F2 := by
  have h : ∀ i j k : Fin 8, SpecExt.GroupQ8F2 i j k = GroupAlgebraLadder.GroupQ8F2 i j k := by decide
  funext i j k; exact h i j k

private theorem groupD4F2_eq : SpecExt.GroupD4F2 = GroupAlgebraLadder.GroupD4F2 := by
  have h : ∀ i j k : Fin 8, SpecExt.GroupD4F2 i j k = GroupAlgebraLadder.GroupD4F2 i j k := by decide
  funext i j k; exact h i j k

theorem F3_Group_V4_exact_4 :
    (∀ r < 4, ¬ ∃ u v w, IsScheme3F3 SpecExt.GroupV4F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 SpecExt.GroupV4F3 4 u v w) := by
  rw [groupV4F3_eq]; exact F2Schemata.F3_Group_V4_exact_4

theorem F3_Group_C2_3_exact_8 :
    (∀ r < 8, ¬ ∃ u v w, IsScheme3F3 SpecExt.GroupC2_3F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 SpecExt.GroupC2_3F3 8 u v w) := by
  rw [groupC2_3F3_eq]; exact F2Schemata.F3_Group_C2_3_exact_8

theorem F3_Group_C4xC2_exact_10 :
    (∀ r < 10, ¬ ∃ u v w, IsScheme3F3 SpecExt.GroupC4xC2F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 SpecExt.GroupC4xC2F3 10 u v w) := by
  rw [groupC4xC2F3_eq]; exact F2Schemata.F3_Group_C4xC2_exact_10

theorem F3_Group_D4_exact_11 :
    (∀ r < 11, ¬ ∃ u v w, IsScheme3F3 SpecExt.GroupD4F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 SpecExt.GroupD4F3 11 u v w) := by
  rw [groupD4F3_eq]; exact F2Schemata.F3_Group_D4_exact_11

theorem F3_Group_Q8_exact_11 :
    (∀ r < 11, ¬ ∃ u v w, IsScheme3F3 SpecExt.GroupQ8F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 SpecExt.GroupQ8F3 11 u v w) := by
  rw [groupQ8F3_eq]; exact F2Schemata.F3_Group_Q8_exact_11

theorem F2_Group_V4_exact_8 :
    (∀ r < 8, ¬ ∃ u v w, IsScheme3 SpecExt.GroupV4F2 r u v w) ∧
    (∃ u v w, IsScheme3 SpecExt.GroupV4F2 8 u v w) := by
  rw [groupV4F2_eq]; exact F2Schemata.F2_Group_V4_exact_8

theorem F2_Group_S3_exact_10 :
    (∀ r < 10, ¬ ∃ u v w, IsScheme3 SpecExt.GroupS3F2 r u v w) ∧
    (∃ u v w, IsScheme3 SpecExt.GroupS3F2 10 u v w) := by
  rw [groupS3F2_eq]; exact F2Schemata.F2_Group_S3_exact_10

/-! ### 5-Step Radical-Ideal Elimination Ladder over F_2 -/

theorem ideal_ladder_f2_bound {mul : Fin 8 → Fin 8 → Fin 8}
    (hid : ∀ i : Fin 8, mul i 0 = i) (m0 m1 m2 : Nat)
    (hsurj0 : ∀ y < 8, ∃ a < 256, SpecExt.pi3 m0 m1 m2 a = y)
    (hker0 : 32 ≤ SpecExt.cardN 8 (fun x => decide (SpecExt.pi3 m0 m1 m2 x = 0)))
    (req : Nat → Nat)
    (hrk : ∀ a < 256, SpecExt.pi3 m0 m1 m2 a ≠ 0 →
      2 ^ req (SpecExt.pi3 m0 m1 m2 a) ≤ SpecExt.cardN 8 (SpecExt.imMulPred mul a))
    {r : Nat} {u v w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 (SpecExt.groupTensorF2 mul) r u v w) :
    5 ≤ r ∧ (([1, 2, 3, 4, 5, 6, 7] : List Nat).map req).sum ≤ 4 * (r - 5) := by
  have hsurj0' : ∀ y < 8, ∃ a < 256, GroupAlgebraLadder.pi3 m0 m1 m2 a = y := by
    intro y hy; obtain ⟨a, ha, hp⟩ := hsurj0 y hy; exact ⟨a, ha, by rw [← pi3_eq]; exact hp⟩
  have hpi_fun : (fun x => decide (SpecExt.pi3 m0 m1 m2 x = 0)) =
      (fun x => decide (GroupAlgebraLadder.pi3 m0 m1 m2 x = 0)) := by
    funext x; rw [pi3_eq]
  have hker0' : 32 ≤ MatMulKernel.cardN 8 (fun x => decide (GroupAlgebraLadder.pi3 m0 m1 m2 x = 0)) := by
    rwa [← hpi_fun, ← cardN_eq]
  have hrk' : ∀ a < 256, GroupAlgebraLadder.pi3 m0 m1 m2 a ≠ 0 →
      2 ^ req (GroupAlgebraLadder.pi3 m0 m1 m2 a) ≤ MatMulKernel.cardN 8 (GroupAlgebraLadder.imMulPred mul a) := by
    intro a ha hp
    rw [← pi3_eq] at hp ⊢
    rw [← cardN_eq]
    have him : SpecExt.imMulPred mul a = GroupAlgebraLadder.imMulPred mul a := funext (imMulPred_eq mul a)
    rw [← him]
    exact hrk a ha hp
  exact GroupAlgebraLadder.ideal_ladder_f2_bound hid m0 m1 m2 hsurj0' hker0' req hrk'
    (scheme2_of_eq (groupTensorF2_eq mul) hsch)

theorem GroupQ8_F2_ge_18 {r : Nat} {u v w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 SpecExt.GroupQ8F2 r u v w) : 18 ≤ r :=
  GroupAlgebraLadder.GroupQ8_F2_ge_18 (scheme2_of_eq groupQ8F2_eq hsch)

theorem GroupD4_F2_ge_17 {r : Nat} {u v w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 SpecExt.GroupD4F2 r u v w) : 17 ≤ r :=
  GroupAlgebraLadder.GroupD4_F2_ge_17 (scheme2_of_eq groupD4F2_eq hsch)

theorem GroupQ8_r20_exists :
    ∃ (u v w : Fin 20 → Fin 8 → Bool), IsScheme3 SpecExt.GroupQ8F2 20 u v w := by
  rw [groupQ8F2_eq]; exact GroupAlgebraLadder.GroupQ8_r20_exists

theorem GroupD4_r20_exists :
    ∃ (u v w : Fin 20 → Fin 8 → Bool), IsScheme3 SpecExt.GroupD4F2 20 u v w := by
  rw [groupD4F2_eq]; exact GroupAlgebraLadder.GroupD4_r20_exists

/-! ### Matrix Multiplication Exact Ranks & Witnesses -/

theorem MatMul22_f2_lower_bound (p r : Nat)
    (u : Fin r → Fin 4 → Bool) (v w : Fin r → Fin (2 * p) → Bool)
    (h : IsScheme3 (SpecExt.MatMulF2 2 2 p) r u v w) : 27 * p ≤ 8 * r :=
  MatMulKernel.MatMul22_f2_lower_bound p r u v w (scheme2_of_eq (matMulF2_eq 2 2 p) h)

theorem MatMul222_exact_rank_7 :
    (∀ (u v w : Fin 6 → Fin 4 → Bool), ¬ IsScheme3 (SpecExt.MatMulF2 2 2 2) 6 u v w) ∧
    (∃ (u v w : Fin 7 → Fin 4 → Bool), IsScheme3 (SpecExt.MatMulF2 2 2 2) 7 u v w) := by
  rw [matMulF2_eq 2 2 2]; exact MatMulKernel.MatMul222_exact_rank_7

theorem F3_MatMul222_exact_rank_7 :
    (∀ (u v w : Fin 6 → Fin 4 → F3), ¬ IsScheme3F3 (SpecExt.MatMulF3 2 2 2) 6 u v w) ∧
    (∃ (u v w : Fin 7 → Fin 4 → F3), IsScheme3F3 (SpecExt.MatMulF3 2 2 2) 7 u v w) := by
  rw [matMulF3_eq 2 2 2]; exact MatMulKernel.F3_MatMul222_exact_rank_7

theorem MatMul223_exact_rank_11 :
    (∀ (u : Fin 10 → Fin 4 → Bool) (v w : Fin 10 → Fin 6 → Bool), ¬ IsScheme3 (SpecExt.MatMulF2 2 2 3) 10 u v w) ∧
    (∃ (u : Fin 11 → Fin 4 → Bool) (v w : Fin 11 → Fin 6 → Bool), IsScheme3 (SpecExt.MatMulF2 2 2 3) 11 u v w) := by
  rw [matMulF2_eq 2 2 3]; exact MatMulKernel.MatMul223_exact_rank_11

theorem MatMul224_exact_rank_14 :
    (∀ (u : Fin 13 → Fin 4 → Bool) (v w : Fin 13 → Fin 8 → Bool), ¬ IsScheme3 (SpecExt.MatMulF2 2 2 4) 13 u v w) ∧
    (∃ (u : Fin 14 → Fin 4 → Bool) (v w : Fin 14 → Fin 8 → Bool), IsScheme3 (SpecExt.MatMulF2 2 2 4) 14 u v w) := by
  rw [matMulF2_eq 2 2 4]; exact MatMulKernel.MatMul224_exact_rank_14

theorem MatMul233_r15_exists :
    ∃ (u : Fin 15 → Fin 6 → Bool) (v : Fin 15 → Fin 9 → Bool) (w : Fin 15 → Fin 6 → Bool),
      IsScheme3 (SpecExt.MatMulF2 2 3 3) 15 u v w := by
  rw [matMulF2_eq 2 3 3]; exact MatMulKernel.MatMul233_r15_exists

theorem MatMul333_r23_exists :
    ∃ (u v w : Fin 23 → Fin 9 → Bool), IsScheme3 (SpecExt.MatMulF2 3 3 3) 23 u v w := by
  rw [matMulF2_eq 3 3 3]; exact MatMulKernel.MatMul333_r23_exists

theorem F3_MatMul333_r23_exists :
    ∃ (u v w : Fin 23 → Fin 9 → F3), IsScheme3F3 (SpecExt.MatMulF3 3 3 3) 23 u v w := by
  rw [matMulF3_eq 3 3 3]; exact MatMulKernel.F3_MatMul333_r23_exists

/-! ### Pure-Kernel Search-Bridge Orbit Reductions over F_3 (`M(6,7)`, `Cneg_6`, `F_{729}`, `C_7`, `Cneg_7`) -/

private theorem f3_m67_th_eq : SpecExt.F3_M67_TH = F3M67Symmetry.F3_M67_TH := by
  have h : ∀ i j k, SpecExt.F3_M67_TH i j k = F3M67Symmetry.F3_M67_TH i j k := by decide
  funext i j k; exact h i j k

theorem F3_M67_reduce_to_TH {r : Nat}
    (u v : Fin r → Fin 6 → F3) (w : Fin r → Fin 7 → F3)
    (h : IsScheme3F3 (PolyPartF3 6 7) r u v w) :
    1 ≤ r ∧ ∃ (u' : Fin (r - 1) → Fin 5 → F3) (v' : Fin (r - 1) → Fin 6 → F3)
      (w' : Fin (r - 1) → Fin 7 → F3),
      IsScheme3F3 SpecExt.F3_M67_TH (r - 1) u' v' w' := by
  rw [f3_m67_th_eq]; exact F3M67Symmetry.F3_M67_reduce_to_TH u v w h

theorem F3_M67_r14_exists :
    ∃ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 7 → F3),
      IsScheme3F3 (PolyPartF3 6 7) 14 u v w :=
  F3M67Symmetry.F3_M67_r14_exists

theorem F3_T7_r16_exists :
    ∃ (u v w : Fin 16 → Fin 7 → F3),
      IsScheme3F3 (PolyTruncF3 7) 16 u v w :=
  F3M67Symmetry.F3_T7_r16_exists

private theorem cneg6_orb0_eq : SpecExt.Cneg6_Orb0 = F2Schemata.Cneg6_Orb0 := by
  have h : ∀ i j k, SpecExt.Cneg6_Orb0 i j k = F2Schemata.Cneg6_Orb0 i j k := by decide
  funext i j k; exact h i j k
private theorem cneg6_orb1_eq : SpecExt.Cneg6_Orb1 = F2Schemata.Cneg6_Orb1 := by
  have h : ∀ i j k, SpecExt.Cneg6_Orb1 i j k = F2Schemata.Cneg6_Orb1 i j k := by decide
  funext i j k; exact h i j k
private theorem cneg6_orb2_eq : SpecExt.Cneg6_Orb2 = F2Schemata.Cneg6_Orb2 := by
  have h : ∀ i j k, SpecExt.Cneg6_Orb2 i j k = F2Schemata.Cneg6_Orb2 i j k := by decide
  funext i j k; exact h i j k
private theorem cneg6_orb3_eq : SpecExt.Cneg6_Orb3 = F2Schemata.Cneg6_Orb3 := by
  have h : ∀ i j k, SpecExt.Cneg6_Orb3 i j k = F2Schemata.Cneg6_Orb3 i j k := by decide
  funext i j k; exact h i j k

theorem F3_Cneg6_two_stage_reduction {r : Nat}
    {u v w : Fin r → Fin 6 → F3}
    (h : IsScheme3F3 (SpecExt.PolyNegCycF3 6) r u v w) :
    2 ≤ r ∧ (
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 SpecExt.Cneg6_Orb0 (r - 2) u' v' w') ∨
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 SpecExt.Cneg6_Orb1 (r - 2) u' v' w') ∨
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 SpecExt.Cneg6_Orb2 (r - 2) u' v' w') ∨
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 SpecExt.Cneg6_Orb3 (r - 2) u' v' w')) := by
  rw [cneg6_orb0_eq, cneg6_orb1_eq, cneg6_orb2_eq, cneg6_orb3_eq]
  exact F2Schemata.F3_Cneg6_two_stage_reduction (scheme3_of_eq (polyNegCycF3_eq 6) h)

private theorem f729_orb0_eq : SpecExt.F729_Orb0 = F2Schemata.F729_Orb0 := by
  have h : ∀ i j k, SpecExt.F729_Orb0 i j k = F2Schemata.F729_Orb0 i j k := by decide
  funext i j k; exact h i j k
private theorem f729_orb1_eq : SpecExt.F729_Orb1 = F2Schemata.F729_Orb1 := by
  have h : ∀ i j k, SpecExt.F729_Orb1 i j k = F2Schemata.F729_Orb1 i j k := by decide
  funext i j k; exact h i j k
private theorem f729_orb2_eq : SpecExt.F729_Orb2 = F2Schemata.F729_Orb2 := by
  have h : ∀ i j k, SpecExt.F729_Orb2 i j k = F2Schemata.F729_Orb2 i j k := by decide
  funext i j k; exact h i j k
private theorem f729_orb3_eq : SpecExt.F729_Orb3 = F2Schemata.F729_Orb3 := by
  have h : ∀ i j k, SpecExt.F729_Orb3 i j k = F2Schemata.F729_Orb3 i j k := by decide
  funext i j k; exact h i j k
private theorem f729_orb4_eq : SpecExt.F729_Orb4 = F2Schemata.F729_Orb4 := by
  have h : ∀ i j k, SpecExt.F729_Orb4 i j k = F2Schemata.F729_Orb4 i j k := by decide
  funext i j k; exact h i j k
private theorem f729_orb5_eq : SpecExt.F729_Orb5 = F2Schemata.F729_Orb5 := by
  have h : ∀ i j k, SpecExt.F729_Orb5 i j k = F2Schemata.F729_Orb5 i j k := by decide
  funext i j k; exact h i j k
private theorem f729_orb6_eq : SpecExt.F729_Orb6 = F2Schemata.F729_Orb6 := by
  have h : ∀ i j k, SpecExt.F729_Orb6 i j k = F2Schemata.F729_Orb6 i j k := by decide
  funext i j k; exact h i j k
private theorem f729_orb7_eq : SpecExt.F729_Orb7 = F2Schemata.F729_Orb7 := by
  have h : ∀ i j k, SpecExt.F729_Orb7 i j k = F2Schemata.F729_Orb7 i j k := by decide
  funext i j k; exact h i j k
private theorem f729_orb8_eq : SpecExt.F729_Orb8 = F2Schemata.F729_Orb8 := by
  have h : ∀ i j k, SpecExt.F729_Orb8 i j k = F2Schemata.F729_Orb8 i j k := by decide
  funext i j k; exact h i j k

theorem F3_F729_two_stage_reduction {r : Nat}
    {u v w : Fin r → Fin 6 → F3}
    (h : IsScheme3F3 SpecExt.F729Tensor r u v w) :
    2 ≤ r ∧
      ((∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb0 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb1 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb2 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb3 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb4 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb5 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb6 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb7 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb8 (r - 2) u' v' w')) := by
  rw [f729_orb0_eq, f729_orb1_eq, f729_orb2_eq, f729_orb3_eq, f729_orb4_eq,
      f729_orb5_eq, f729_orb6_eq, f729_orb7_eq, f729_orb8_eq]
  exact F2Schemata.F3_F729_two_stage_reduction (scheme3_of_eq f729Tensor_eq h)

theorem F3_C7_to_F729_9orbits {r : Nat}
    {u v w : Fin r → Fin 7 → F3}
    (h : IsScheme3F3 (SpecExt.PolyCycF3 7) r u v w) :
    3 ≤ r ∧
      ((∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb0 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb1 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb2 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb3 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb4 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb5 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb6 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb7 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb8 (r - 3) u' v' w')) := by
  rw [f729_orb0_eq, f729_orb1_eq, f729_orb2_eq, f729_orb3_eq, f729_orb4_eq,
      f729_orb5_eq, f729_orb6_eq, f729_orb7_eq, f729_orb8_eq]
  exact F2Schemata.F3_C7_to_F729_9orbits (scheme3_of_eq (polyCycF3_eq 7) h)

theorem F3_Cneg7_to_F729_9orbits {r : Nat}
    {u v w : Fin r → Fin 7 → F3}
    (h : IsScheme3F3 (SpecExt.PolyNegCycF3 7) r u v w) :
    3 ≤ r ∧
      ((∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb0 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb1 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb2 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb3 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb4 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb5 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb6 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb7 (r - 3) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 SpecExt.F729_Orb8 (r - 3) u' v' w')) := by
  rw [f729_orb0_eq, f729_orb1_eq, f729_orb2_eq, f729_orb3_eq, f729_orb4_eq,
      f729_orb5_eq, f729_orb6_eq, f729_orb7_eq, f729_orb8_eq]
  exact F2Schemata.F3_Cneg7_to_F729_9orbits (scheme3_of_eq (polyNegCycF3_eq 7) h)

end F2SchemataExt

#print axioms F2SchemataExt.F3_divAlg_rank_ge_2d
#print axioms F2SchemataExt.F3_direct_sum_divAlg_add2d_uncond
#print axioms F2SchemataExt.ideal_ladder_f2_bound
#print axioms F2SchemataExt.MatMul22_f2_lower_bound
#print axioms F2SchemataExt.F3_Cneg6_two_stage_reduction
#print axioms F2SchemataExt.F3_Cneg7_to_F729_9orbits
