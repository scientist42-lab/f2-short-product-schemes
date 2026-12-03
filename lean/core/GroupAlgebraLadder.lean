import Meaning
import Spec
import CoreLemmas
import F3Meaning
import BilinearGeneralizations
import MatMulKernel

/-!
# Pure Lean-4-Kernel Radical-Ideal Elimination Ladder & Wave-4 Bounds (`core/GroupAlgebraLadder.lean`)

Zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`.
Axioms strictly subset of `[propext, Classical.choice, Quot.sound]`.

Proves in Lean 4's default kernel:
1. **5-Step Radical-Ideal Elimination Ladder over `F_2` (`ideal_ladder_f2_bound`)**:
   For any `8 × 8 × 8` unital algebra tensor `T` over `F_2` and any linear quotient map
   `pi3 : (Fin 8 → Bool) → (Fin 3 → Bool)` whose kernel `K = ker(pi3)` has dimension `5`
   (card `32`), eliminating `K` in 5 substitution steps leaves a subset `A ⊆ Fin r` of at most
   `r - 5` terms and a subspace `W` surjecting onto `Fin 3 → Bool` under `pi3`.
   Double counting over a 3D section `span(a_0, a_1, a_2) ⊆ W` yields:
     `4 * (r - 5) ≥ ∑_{c=1..7} reqRank(c)`.
2. **Pure-Kernel Group Algebra Lower Bounds**:
   - `GroupQ8_F2_ge_18`: `IsScheme3 GroupQ8F2 r u v w → 18 ≤ r` (`50 ≤ 4*(r - 5)`).
   - `GroupD4_F2_ge_17`: `IsScheme3 GroupD4F2 r u v w → 17 ≤ r` (`46 ≤ 4*(r - 5)`).
   - `GroupQ8_r20_valid`, `GroupD4_r20_valid` + negative controls (`*_corrupted_fails`).
   (Combined with the 10-orbit / 20-orbit exact `vs3` refutations in
    `lower_bounds/f2_group_algebras/prove_q8_d4_ladder19.py`, both lift to `≥ 19`.)
3. **Pure-Kernel Rank-1 Pigeonhole Lemma for `⟨2, 3, 4⟩_2`**:
   - `MatMul234_F2_rk1_only_ge_18`: any `F_2` scheme for `⟨2, 3, 4⟩` whose `A`-functionals
     all have `2×3` matrix rank `≤ 1` satisfies `18 ≤ r` (via 3 row-cuts of exact B-flattening rank 12).
-/

open Meaning F2Schemata MatMulKernel

namespace GroupAlgebraLadder

/-! ## Section 1: Generic `F_2` 5-Step Radical-Ideal Elimination Ladder -/

/-- Exact 8-bit group multiplication tensor `T i j k ↔ mul i j = k`. -/
def groupTensor8 (mul : Fin 8 → Fin 8 → Fin 8) : Fin 8 → Fin 8 → Fin 8 → Bool :=
  fun i j k => decide (mul i j = k)

/-- Left multiplication map `L_a(b)` encoded as a 256-entry `Nat` mask for `a, b < 256`. -/
def mulMask8 (mul : Fin 8 → Fin 8 → Fin 8) (a b : Nat) : Nat :=
  bitsToNat (fun k : Fin 8 =>
    lx (List.finRange 8) (fun i =>
      lx (List.finRange 8) (fun j =>
        Nat.testBit a i.val && Nat.testBit b j.val && decide (mul i j = k))))

/-- Predicate testing whether `y < 256` lies in the image of `L_a` on `F_2^8`. -/
def imMulPred (mul : Fin 8 → Fin 8 → Fin 8) (a y : Nat) : Bool :=
  (List.range 256).any (fun b => decide (mulMask8 mul a b = y))

/-- Parity of `x &&& mask` for 8-bit natural numbers. -/
def par8 (x y : Nat) : Bool :=
  dot (natToBits 8 x) (natToBits 8 y)

theorem par8_xor_left (x1 x2 y : Nat) : par8 (x1 ^^^ x2) y = (par8 x1 y ^^ par8 x2 y) := by
  unfold par8 dot
  rw [natToBits_xor, ← MatMulKernel.lx_xor]
  apply MatMulKernel.lx_ext
  intro i _
  dsimp only
  cases natToBits 8 x1 i <;> cases natToBits 8 x2 i <;> cases natToBits 8 y i <;> rfl

theorem par8_zero_left (y : Nat) : par8 0 y = false := by
  unfold par8 dot
  rw [natToBits_zero]
  exact MatMulKernel.lx_eq_false _ _ (fun _ _ => rfl)

/-- 3-bit linear quotient map `pi3 m0 m1 m2 : Nat → Nat` (values in `0..7`). -/
def pi3 (m0 m1 m2 : Nat) (x : Nat) : Nat :=
  (if par8 x m0 then 1 else 0) +
  (if par8 x m1 then 2 else 0) +
  (if par8 x m2 then 4 else 0)

theorem pi3_lt_8 (m0 m1 m2 x : Nat) : pi3 m0 m1 m2 x < 8 := by
  unfold pi3
  cases par8 x m0 <;> cases par8 x m1 <;> cases par8 x m2 <;> simp

theorem pi3_xor (m0 m1 m2 x1 x2 : Nat) :
    pi3 m0 m1 m2 (x1 ^^^ x2) = pi3 m0 m1 m2 x1 ^^^ pi3 m0 m1 m2 x2 := by
  unfold pi3
  rw [par8_xor_left, par8_xor_left, par8_xor_left]
  cases par8 x1 m0 <;> cases par8 x2 m0 <;>
  cases par8 x1 m1 <;> cases par8 x2 m1 <;>
  cases par8 x1 m2 <;> cases par8 x2 m2 <;> decide

theorem pi3_zero (m0 m1 m2 : Nat) : pi3 m0 m1 m2 0 = 0 := by
  unfold pi3
  rw [par8_zero_left, par8_zero_left, par8_zero_left]
  rfl

/-- Evaluation of a scheme restricted to a sublist `A` of terms on input masks `a, b`. -/
def activeEval {r : Nat} (A : List (Fin r))
    (u v w : Fin r → Fin 8 → Bool) (a b : Nat) (k : Fin 8) : Bool :=
  lx A (fun t => dot (u t) (natToBits 8 a) && dot (v t) (natToBits 8 b) && w t k)

theorem isScheme3_activeEval {mul : Fin 8 → Fin 8 → Fin 8} {r : Nat}
    {u v w : Fin r → Fin 8 → Bool}
    (h : IsScheme3 (groupTensor8 mul) r u v w) (a b : Nat) (k : Fin 8) :
    activeEval (List.finRange r) u v w a b k =
    lx (List.finRange 8) (fun i =>
      lx (List.finRange 8) (fun j =>
        Nat.testBit a i.val && Nat.testBit b j.val && decide (mul i j = k))) := by
  unfold activeEval dot natToBits
  have h1 : ∀ i j : Fin 8,
      (Nat.testBit a i.val && Nat.testBit b j.val && decide (mul i j = k)) =
      lx (List.finRange r) (fun t =>
        (u t i && Nat.testBit a i.val) && (v t j && Nat.testBit b j.val) && w t k) := by
    intro i j
    have hij := h i j k
    unfold groupTensor8 at hij
    rw [← hij, lx_and_left]
    apply lx_congr; intro t _
    cases Nat.testBit a i.val <;> cases Nat.testBit b j.val <;>
    cases u t i <;> cases v t j <;> cases w t k <;> rfl
  simp only [h1]
  have sw1 : ∀ i : Fin 8,
      lx (List.finRange 8) (fun j => lx (List.finRange r) (fun t =>
        (u t i && Nat.testBit a i.val) && (v t j && Nat.testBit b j.val) && w t k)) =
      lx (List.finRange r) (fun t => lx (List.finRange 8) (fun j =>
        (u t i && Nat.testBit a i.val) && (v t j && Nat.testBit b j.val) && w t k)) :=
    fun i => lx_comm (List.finRange 8) (List.finRange r) _
  simp only [sw1]
  rw [lx_comm (List.finRange 8) (List.finRange r)]
  apply lx_congr; intro t _
  have h2 : lx (List.finRange 8) (fun i =>
      lx (List.finRange 8) (fun j =>
        (u t i && Nat.testBit a i.val) && (v t j && Nat.testBit b j.val) && w t k)) =
      (lx (List.finRange 8) (fun i => u t i && Nat.testBit a i.val) &&
       lx (List.finRange 8) (fun j => v t j && Nat.testBit b j.val) && w t k) := by
    have hinner : ∀ i : Fin 8,
        lx (List.finRange 8) (fun j =>
          (u t i && Nat.testBit a i.val) && (v t j && Nat.testBit b j.val) && w t k) =
        ((u t i && Nat.testBit a i.val) &&
         (lx (List.finRange 8) (fun j => v t j && Nat.testBit b j.val) && w t k)) := by
      intro i
      rw [← lx_and_right, ← lx_and_left]
      exact Bool.and_assoc _ _ _
    simp only [hinner]
    rw [← lx_and_right, Bool.and_assoc]
  exact h2.symm

/-- If `a` is computed by active sublist `A`, then `imMulPred mul a` is contained in
    `spanPred (A.filter (dot (u ·) a)) w`, so `cardN 8 (imMulPred mul a) ≤ 2^|active|`. -/
theorem imMul_card_le_two_pow_active {mul : Fin 8 → Fin 8 → Fin 8} {r : Nat}
    {A : List (Fin r)} {u v w : Fin r → Fin 8 → Bool} (a : Nat)
    (hcomp : ∀ b k, activeEval A u v w a b k =
      lx (List.finRange 8) (fun i =>
        lx (List.finRange 8) (fun j =>
          Nat.testBit a i.val && Nat.testBit b j.val && decide (mul i j = k)))) :
    cardN 8 (imMulPred mul a) ≤ 2 ^ (A.filter (fun t => dot (u t) (natToBits 8 a))).length := by
  let S := A.filter (fun t => dot (u t) (natToBits 8 a))
  have hsub : ∀ y < 2 ^ 8, imMulPred mul a y = true → spanPred S w y = true := by
    intro y hy him
    unfold imMulPred at him
    rcases List.any_eq_true.mp him with ⟨b, _, hb⟩
    rw [decide_eq_true_eq] at hb
    rw [← hb]
    unfold mulMask8
    have hfun : (fun k : Fin 8 =>
        lx (List.finRange 8) (fun i =>
          lx (List.finRange 8) (fun j =>
            Nat.testBit a i.val && Nat.testBit b j.val && decide (mul i j = k)))) =
        (fun k : Fin 8 =>
          lx (List.finRange S.length) (fun idx => dot (v (S.get idx)) (natToBits 8 b) && w (S.get idx) k)) := by
      funext k
      rw [← hcomp b k]
      unfold activeEval
      have hf : lx A (fun t => dot (u t) (natToBits 8 a) && dot (v t) (natToBits 8 b) && w t k) =
          lx S (fun t => dot (v t) (natToBits 8 b) && w t k) := by
        have hre : lx A (fun t => dot (u t) (natToBits 8 a) && dot (v t) (natToBits 8 b) && w t k) =
            lx A (fun t => dot (u t) (natToBits 8 a) && (dot (v t) (natToBits 8 b) && w t k)) := by
          apply lx_congr; intro t _
          cases dot (u t) (natToBits 8 a) <;> cases dot (v t) (natToBits 8 b) <;> cases w t k <;> rfl
        rw [hre, lx_filter]
      rw [hf]
      calc lx S (fun t => dot (v t) (natToBits 8 b) && w t k)
          = lx ((List.finRange S.length).map (fun idx => S.get idx))
              (fun t => dot (v t) (natToBits 8 b) && w t k) := by rw [← list_eq_map_finRange S]
        _ = lx (List.finRange S.length)
              (fun idx => dot (v (S.get idx)) (natToBits 8 b) && w (S.get idx) k) :=
            MatMulKernel.lx_map _ _ _
    rw [hfun]
    exact spanPred_mem_of_coeff S w (fun idx => dot (v (S.get idx)) (natToBits 8 b))
  exact Nat.le_trans (cardN_mono 8 _ _ hsub) (cardN_spanPred_le S w)

/-- If `z ≠ 0` (`z < 256`) and `0` is a right identity (`mul i 0 = i`), then `mulMask8 mul z 1 = z ≠ 0`,
    so any active list `A` computing `z` contains a term `t0 ∈ A` with `dot (u t0) z = true`. -/
theorem exists_active_of_nonzero_unital {mul : Fin 8 → Fin 8 → Fin 8}
    (hid : ∀ i : Fin 8, mul i 0 = i) {r : Nat}
    {A : List (Fin r)} {u v w : Fin r → Fin 8 → Bool} {z : Nat} (hz_lt : z < 256) (hz_ne : z ≠ 0)
    (hcomp : ∀ b k, activeEval A u v w z b k =
      lx (List.finRange 8) (fun i =>
        lx (List.finRange 8) (fun j =>
          Nat.testBit z i.val && Nat.testBit b j.val && decide (mul i j = k)))) :
    ∃ t0 ∈ A, dot (u t0) (natToBits 8 z) = true := by
  have hex_bit : ∃ k : Fin 8, Nat.testBit z k.val = true := by
    apply Classical.byContradiction
    intro hnone
    apply hz_ne
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · cases htv : Nat.testBit z i
      · simp
      · exfalso; exact hnone ⟨⟨i, hi⟩, htv⟩
    · have h256 : z < 2 ^ 8 := hz_lt
      have : z < 2 ^ i := Nat.lt_of_lt_of_le h256 (Nat.pow_le_pow_right (by omega) (by omega))
      simp [Nat.testBit_lt_two_pow this]
  obtain ⟨k0, hk0⟩ := hex_bit
  have heval : activeEval A u v w z 1 k0 = true := by
    rw [hcomp 1 k0]
    have hinner : ∀ i : Fin 8,
        lx (List.finRange 8) (fun j =>
          Nat.testBit z i.val && Nat.testBit 1 j.val && decide (mul i j = k0)) =
        (Nat.testBit z i.val && decide (i = k0)) := by
      intro i
      rw [lx_single (List.finRange 8) (List.nodup_finRange 8) 0 (List.mem_finRange 0)]
      · simp [hid i]
      · intro j _ hj
        have hjpos : j.val ≠ 0 := fun e => hj (Fin.ext e)
        have htb : Nat.testBit 1 j.val = false := by
          cases hjv : j.val with
          | zero => exact absurd hjv hjpos
          | succ m => simp [Nat.testBit_succ]
        simp [htb]
    rw [lx_congr (fun i _ => hinner i)]
    rw [lx_single (List.finRange 8) (List.nodup_finRange 8) k0 (List.mem_finRange k0)]
    · simp [hk0]
    · intro i _ hi; simp [hi]
  unfold activeEval at heval
  apply Classical.byContradiction
  intro hno
  have hall : ∀ t ∈ A, dot (u t) (natToBits 8 z) = false := by
    intro t ht
    cases hv : dot (u t) (natToBits 8 z)
    · rfl
    · exact absurd ⟨t, ht, hv⟩ hno
  have hzero : lx A (fun t => dot (u t) (natToBits 8 z) && dot (v t) (natToBits 8 1) && w t k0) = false := by
    apply MatMulKernel.lx_eq_false
    intro t ht
    rw [hall t ht]; rfl
  rw [hzero] at heval
  exact Bool.noConfusion heval

/-- Half-size lemma: if `P` is a subgroup of `F_2^8` and `z ∈ P` satisfies `dot u z = true`,
    then `cardN 8 P = 2 * cardN 8 (fun x => P x && !(dot u x))`. -/
theorem cardN_half_of_hit {P : Nat → Bool} (hP : SubgroupN 8 P)
    (u : Fin 8 → Bool) {z : Nat} (hz_lt : z < 256) (hPz : P z = true)
    (huz : dot u (natToBits 8 z) = true) :
    cardN 8 P = 2 * cardN 8 (fun x => P x && !(dot u (natToBits 8 x))) := by
  let P0 : Nat → Bool := fun x => P x && !(dot u (natToBits 8 x))
  let P1 : Nat → Bool := fun x => P x && dot u (natToBits 8 x)
  have hsplit : cardN 8 P = cardN 8 P0 + cardN 8 P1 := by
    unfold cardN
    rw [length_filter_eq_sum, length_filter_eq_sum, length_filter_eq_sum, ← sum_map_add]
    congr 1
    apply List.map_congr_left
    intro x _
    dsimp [P0, P1]
    by_cases h1 : P x = true <;> by_cases h2 : dot u (natToBits 8 x) = true <;> simp [h1, h2]
  have heq : cardN 8 P0 = cardN 8 P1 := by
    unfold cardN
    apply length_filter_bij 256 (fun x => x ^^^ z)
    · intro x hx; exact xor_lt_two_pow (n := 8) hx hz_lt
    · intro x _; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · intro x hx
      dsimp [P0, P1]
      have hP_iff : P x = P (x ^^^ z) := by
        cases hPx : P x
        · cases hPxz : P (x ^^^ z)
          · rfl
          · exfalso
            have h1 := hP.2 (x ^^^ z) z (xor_lt_two_pow (n := 8) hx hz_lt) hz_lt hPxz hPz
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
            rw [hPx] at h1; contradiction
        · exact (hP.2 x z hx hz_lt hPx hPz).symm
      have hd_iff : (!(dot u (natToBits 8 x))) = dot u (natToBits 8 (x ^^^ z)) := by
        rw [natToBits_xor, dot_xor, huz]
        cases dot u (natToBits 8 x) <;> rfl
      rw [hP_iff, hd_iff]
  have hP0 : cardN 8 P0 = cardN 8 (fun x => P x && !(dot u (natToBits 8 x))) := rfl
  omega

/-- If a subgroup `P` of `F_2^8` has `cardN 8 P ≥ 2`, it contains a nonzero element `< 256`. -/
theorem exists_nonzero_of_cardN_ge_two {P : Nat → Bool} (hcard : 2 ≤ cardN 8 P) :
    ∃ z < 256, z ≠ 0 ∧ P z = true := by
  apply Classical.byContradiction
  intro hnone
  have hsub : ∀ x < 256, P x = true → x = 0 := by
    intro x hx hPx
    apply Classical.byContradiction
    intro hne
    exact hnone ⟨x, hx, hne, hPx⟩
  have hle : cardN 8 P ≤ 1 := by
    apply cardN_surj_le 8 1 P (fun _ => 0)
    intro x hx hPx
    exact ⟨0, by omega, (hsub x hx hPx).symm⟩
  omega

/-- **5-Step Radical-Ideal Elimination Ladder over `F_2` (`ideal_ladder_f2_step`)**:
    Inductively eliminates `k` dimensions of `ker(pi3)` (for `k ≤ 5`), keeping `|A| = r - k`,
    a linear subgroup `W` surjecting onto `Fin 8` under `pi3`, and `2^(5 - k) ≤ cardN 8 (W ∩ ker(pi3))`. -/
theorem ideal_ladder_f2_ind {mul : Fin 8 → Fin 8 → Fin 8}
    (hid : ∀ i : Fin 8, mul i 0 = i) (m0 m1 m2 : Nat)
    (hsurj0 : ∀ y < 8, ∃ a < 256, pi3 m0 m1 m2 a = y)
    (hker0 : 32 ≤ cardN 8 (fun x => decide (pi3 m0 m1 m2 x = 0)))
    {r : Nat} {u v w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 (groupTensor8 mul) r u v w) :
    ∀ k ≤ 5, ∃ (A : List (Fin r)) (W : Nat → Bool),
      A.Nodup ∧ A.length + k = r ∧ SubgroupN 8 W ∧
      (∀ a < 256, W a = true → ∀ b k_out, activeEval A u v w a b k_out =
        lx (List.finRange 8) (fun i =>
          lx (List.finRange 8) (fun j =>
            Nat.testBit a i.val && Nat.testBit b j.val && decide (mul i j = k_out)))) ∧
      (∀ y < 8, ∃ a < 256, W a = true ∧ pi3 m0 m1 m2 a = y) ∧
      2 ^ (5 - k) ≤ cardN 8 (fun x => W x && decide (pi3 m0 m1 m2 x = 0)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨List.finRange r, fun _ => true, List.nodup_finRange r, by simp, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, fun _ _ _ _ _ _ => rfl⟩
    · intro a _ _ b k_out; exact isScheme3_activeEval hsch a b k_out
    · intro y hy; obtain ⟨a, ha, hpi⟩ := hsurj0 y hy; exact ⟨a, ha, rfl, hpi⟩
    · simpa using hker0
  | succ k ih =>
    obtain ⟨A, W, hnod, hlen, hW_sub, hcomp, hsurj, hcard⟩ := ih (by omega)
    have hcard2 : 2 ≤ cardN 8 (fun x => W x && decide (pi3 m0 m1 m2 x = 0)) := by
      have hpow : 2 ≤ 2 ^ (5 - k) := by
        have h1 : 1 ≤ 5 - k := by omega
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (5 - k) := Nat.pow_le_pow_right (by omega) h1
      omega
    obtain ⟨z, hz_lt, hz_ne, hz_in⟩ := exists_nonzero_of_cardN_ge_two hcard2
    have hWz : W z = true := (Bool.and_eq_true ..).mp hz_in |>.1
    have hpiz : pi3 m0 m1 m2 z = 0 := decide_eq_true_eq.mp ((Bool.and_eq_true ..).mp hz_in |>.2)
    obtain ⟨t0, ht0_mem, ht0_hit⟩ := exists_active_of_nonzero_unital hid hz_lt hz_ne (hcomp z hz_lt hWz)
    let A' := A.erase t0
    let W' : Nat → Bool := fun x => W x && !(dot (u t0) (natToBits 8 x))
    have hlen' : A'.length + (k + 1) = r := by
      have he : A'.length = A.length - 1 := List.length_erase_of_mem ht0_mem
      have hpos : 0 < A.length := List.length_pos_of_mem ht0_mem
      omega
    have hW'_sub : SubgroupN 8 W' := by
      constructor
      · simp [W', hW_sub.1, natToBits_zero, dot_zero]
      · intro a b ha hb hWa hWb
        have h1 := (Bool.and_eq_true ..).mp hWa
        have h2 := (Bool.and_eq_true ..).mp hWb
        dsimp [W']
        rw [hW_sub.2 a b ha hb h1.1 h2.1, natToBits_xor, dot_xor]
        have hd1 : dot (u t0) (natToBits 8 a) = false := by cases h : dot (u t0) (natToBits 8 a) <;> simp_all
        have hd2 : dot (u t0) (natToBits 8 b) = false := by cases h : dot (u t0) (natToBits 8 b) <;> simp_all
        rw [hd1, hd2]; rfl
    have hcomp' : ∀ a < 256, W' a = true → ∀ b k_out, activeEval A' u v w a b k_out =
        lx (List.finRange 8) (fun i =>
          lx (List.finRange 8) (fun j =>
            Nat.testBit a i.val && Nat.testBit b j.val && decide (mul i j = k_out))) := by
      intro a ha hW'a b k_out
      have h1 := (Bool.and_eq_true ..).mp hW'a
      have hd0 : dot (u t0) (natToBits 8 a) = false := by cases h : dot (u t0) (natToBits 8 a) <;> simp_all
      rw [← hcomp a ha h1.1 b k_out]
      unfold activeEval
      rw [lx_erase ht0_mem]
      simp [hd0, A']
    have hsurj' : ∀ y < 8, ∃ a < 256, W' a = true ∧ pi3 m0 m1 m2 a = y := by
      intro y hy
      obtain ⟨a, ha, hWa, hpia⟩ := hsurj y hy
      cases hd : dot (u t0) (natToBits 8 a)
      · exact ⟨a, ha, by simp [W', hWa, hd], hpia⟩
      · refine ⟨a ^^^ z, xor_lt_two_pow (n := 8) ha hz_lt, ?_, ?_⟩
        · dsimp [W']
          rw [hW_sub.2 a z ha hz_lt hWa hWz, natToBits_xor, dot_xor, hd, ht0_hit]; rfl
        · rw [pi3_xor, hpia, hpiz, Nat.xor_zero]
    have hK_sub : SubgroupN 8 (fun x => W x && decide (pi3 m0 m1 m2 x = 0)) := by
      constructor
      · simp [hW_sub.1, pi3_zero]
      · intro a b ha hb h1 h2
        have h1' := (Bool.and_eq_true ..).mp h1
        have h2' := (Bool.and_eq_true ..).mp h2
        rw [Bool.and_eq_true]
        refine ⟨hW_sub.2 a b ha hb h1'.1 h2'.1, ?_⟩
        rw [decide_eq_true_eq, pi3_xor, decide_eq_true_eq.mp h1'.2, decide_eq_true_eq.mp h2'.2]; rfl
    have hhalf := cardN_half_of_hit hK_sub (u t0) hz_lt hz_in ht0_hit
    have hcard_eq : cardN 8 (fun x => W' x && decide (pi3 m0 m1 m2 x = 0)) =
        cardN 8 (fun x => (W x && decide (pi3 m0 m1 m2 x = 0)) && !(dot (u t0) (natToBits 8 x))) := by
      unfold cardN
      congr 1
      apply List.filter_congr
      intro x _
      dsimp [W']
      cases W x <;> cases decide (pi3 m0 m1 m2 x = 0) <;> cases dot (u t0) (natToBits 8 x) <;> rfl
    have hcard' : 2 ^ (5 - (k + 1)) ≤ cardN 8 (fun x => W' x && decide (pi3 m0 m1 m2 x = 0)) := by
      have hpow : 2 ^ (5 - k) = 2 * 2 ^ (5 - (k + 1)) := by
        have hsub : 5 - k = (5 - (k + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      omega
    exact ⟨A', W', hnod.erase t0, hlen', hW'_sub, hcomp', hsurj', hcard'⟩

/-- Double-counting on any 3-vector linear combination `comb a0 a1 a2 c`:
    each `u` hits at most 4 of the 7 nonzero combinations `c ∈ {1..7}`. -/
def comb3 (a0 a1 a2 c : Nat) : Nat :=
  (if Nat.testBit c 0 then a0 else 0) ^^^
  (if Nat.testBit c 1 then a1 else 0) ^^^
  (if Nat.testBit c 2 then a2 else 0)

theorem comb3_lt_256 {a0 a1 a2 : Nat} (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (c : Nat) :
    comb3 a0 a1 a2 c < 256 := by
  unfold comb3
  have ha0 : (if Nat.testBit c 0 then a0 else 0) < 256 := by split <;> omega
  have ha1 : (if Nat.testBit c 1 then a1 else 0) < 256 := by split <;> omega
  have ha2 : (if Nat.testBit c 2 then a2 else 0) < 256 := by split <;> omega
  exact xor_lt_two_pow (n := 8) (xor_lt_two_pow (n := 8) ha0 ha1) ha2

theorem comb3_mem_subgroup {W : Nat → Bool} (hW : SubgroupN 8 W)
    {a0 a1 a2 : Nat} (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256)
    (hW0 : W a0 = true) (hW1 : W a1 = true) (hW2 : W a2 = true) (c : Nat) :
    W (comb3 a0 a1 a2 c) = true := by
  unfold comb3
  have h0' : (if Nat.testBit c 0 then a0 else 0) < 256 ∧ W (if Nat.testBit c 0 then a0 else 0) = true := by
    split; exact ⟨h0, hW0⟩; exact ⟨by omega, hW.1⟩
  have h1' : (if Nat.testBit c 1 then a1 else 0) < 256 ∧ W (if Nat.testBit c 1 then a1 else 0) = true := by
    split; exact ⟨h1, hW1⟩; exact ⟨by omega, hW.1⟩
  have h2' : (if Nat.testBit c 2 then a2 else 0) < 256 ∧ W (if Nat.testBit c 2 then a2 else 0) = true := by
    split; exact ⟨h2, hW2⟩; exact ⟨by omega, hW.1⟩
  have h01 := hW.2 _ _ h0'.1 h1'.1 h0'.2 h1'.2
  exact hW.2 _ _ (xor_lt_two_pow (n := 8) h0'.1 h1'.1) h2'.1 h01 h2'.2

theorem pi3_comb3 (m0 m1 m2 a0 a1 a2 : Nat)
    (hp0 : pi3 m0 m1 m2 a0 = 1) (hp1 : pi3 m0 m1 m2 a1 = 2) (hp2 : pi3 m0 m1 m2 a2 = 4)
    (c : Nat) (hc : c < 8) :
    pi3 m0 m1 m2 (comb3 a0 a1 a2 c) = c := by
  unfold comb3
  rw [pi3_xor, pi3_xor]
  have h0 : pi3 m0 m1 m2 (if Nat.testBit c 0 then a0 else 0) = if Nat.testBit c 0 then 1 else 0 := by
    split; exact hp0; exact pi3_zero m0 m1 m2
  have h1 : pi3 m0 m1 m2 (if Nat.testBit c 1 then a1 else 0) = if Nat.testBit c 1 then 2 else 0 := by
    split; exact hp1; exact pi3_zero m0 m1 m2
  have h2 : pi3 m0 m1 m2 (if Nat.testBit c 2 then a2 else 0) = if Nat.testBit c 2 then 4 else 0 := by
    split; exact hp2; exact pi3_zero m0 m1 m2
  rw [h0, h1, h2]
  have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem dot_comb3 (u : Fin 8 → Bool) (a0 a1 a2 c : Nat) :
    dot u (natToBits 8 (comb3 a0 a1 a2 c)) =
    ((Nat.testBit c 0 && dot u (natToBits 8 a0)) ^^
     (Nat.testBit c 1 && dot u (natToBits 8 a1)) ^^
     (Nat.testBit c 2 && dot u (natToBits 8 a2))) := by
  unfold comb3
  rw [natToBits_xor, dot_xor, natToBits_xor, dot_xor]
  have h0 : dot u (natToBits 8 (if Nat.testBit c 0 then a0 else 0)) = (Nat.testBit c 0 && dot u (natToBits 8 a0)) := by
    cases Nat.testBit c 0 <;> simp [natToBits_zero, dot_zero]
  have h1 : dot u (natToBits 8 (if Nat.testBit c 1 then a1 else 0)) = (Nat.testBit c 1 && dot u (natToBits 8 a1)) := by
    cases Nat.testBit c 1 <;> simp [natToBits_zero, dot_zero]
  have h2 : dot u (natToBits 8 (if Nat.testBit c 2 then a2 else 0)) = (Nat.testBit c 2 && dot u (natToBits 8 a2)) := by
    cases Nat.testBit c 2 <;> simp [natToBits_zero, dot_zero]
  rw [h0, h1, h2]

theorem hits_comb3_le_four (b0 b1 b2 : Bool) :
    (([1, 2, 3, 4, 5, 6, 7] : List Nat).map (fun c =>
      if ((Nat.testBit c 0 && b0) ^^ (Nat.testBit c 1 && b1) ^^ (Nat.testBit c 2 && b2)) then 1 else 0)).sum ≤ 4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- **Master Pure-Kernel 5-Step Radical-Ideal Ladder Bound**:
    If every element `a < 256` with `pi3 a = c` (`c ∈ {1..7}`) has `2^(req c) ≤ cardN 8 (imMulPred mul a)`,
    then `∑_{c=1..7} req c ≤ 4 * (r - 5)` and `5 ≤ r`. -/
theorem ideal_ladder_f2_bound {mul : Fin 8 → Fin 8 → Fin 8}
    (hid : ∀ i : Fin 8, mul i 0 = i) (m0 m1 m2 : Nat)
    (hsurj0 : ∀ y < 8, ∃ a < 256, pi3 m0 m1 m2 a = y)
    (hker0 : 32 ≤ cardN 8 (fun x => decide (pi3 m0 m1 m2 x = 0)))
    (req : Nat → Nat)
    (hrk : ∀ a < 256, pi3 m0 m1 m2 a ≠ 0 → 2 ^ req (pi3 m0 m1 m2 a) ≤ cardN 8 (imMulPred mul a))
    {r : Nat} {u v w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 (groupTensor8 mul) r u v w) :
    5 ≤ r ∧ (([1, 2, 3, 4, 5, 6, 7] : List Nat).map req).sum ≤ 4 * (r - 5) := by
  obtain ⟨A, W, _, hlen, hW_sub, hcomp, hsurj, _⟩ :=
    ideal_ladder_f2_ind hid m0 m1 m2 hsurj0 hker0 hsch 5 (Nat.le_refl 5)
  obtain ⟨a0, ha0, hWa0, hp0⟩ := hsurj 1 (by omega)
  obtain ⟨a1, ha1, hWa1, hp1⟩ := hsurj 2 (by omega)
  obtain ⟨a2, ha2, hWa2, hp2⟩ := hsurj 4 (by omega)
  let cs : List Nat := [1, 2, 3, 4, 5, 6, 7]
  have hlow : ∀ c ∈ cs, req c ≤ (A.filter (fun t => dot (u t) (natToBits 8 (comb3 a0 a1 a2 c)))).length := by
    intro c hc
    have hclt : c < 8 ∧ c ≠ 0 := by
      simp [cs] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hca_lt := comb3_lt_256 ha0 ha1 ha2 c
    have hWca := comb3_mem_subgroup hW_sub ha0 ha1 ha2 hWa0 hWa1 hWa2 c
    have hpca := pi3_comb3 m0 m1 m2 a0 a1 a2 hp0 hp1 hp2 c hclt.1
    have h1 := hrk (comb3 a0 a1 a2 c) hca_lt (by rw [hpca]; exact hclt.2)
    rw [hpca] at h1
    have h2 := imMul_card_le_two_pow_active (comb3 a0 a1 a2 c) (hcomp _ hca_lt hWca)
    exact two_pow_le_iff (Nat.le_trans h1 h2)
  have hsum_ge : (cs.map req).sum ≤
      (cs.map (fun c => (A.map (fun t => if dot (u t) (natToBits 8 (comb3 a0 a1 a2 c)) then 1 else 0)).sum)).sum := by
    have hmono : ∀ (l : List Nat) (f g : Nat → Nat), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g h
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have := h x (List.mem_cons_self ..)
        have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        omega
    apply hmono
    intro c hc
    rw [← length_filter_eq_sum]
    exact hlow c hc
  rw [sum_swap] at hsum_ge
  have hsum_le : (A.map (fun t => (cs.map (fun c => if dot (u t) (natToBits 8 (comb3 a0 a1 a2 c)) then 1 else 0)).sum)).sum ≤
      4 * A.length := by
    have hmono : ∀ (l : List (Fin r)) (f g : Fin r → Nat), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g h
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have := h x (List.mem_cons_self ..)
        have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        omega
    have hle := hmono A
      (fun t => (cs.map (fun c => if dot (u t) (natToBits 8 (comb3 a0 a1 a2 c)) then 1 else 0)).sum)
      (fun _ => 4)
      (fun t _ => by
        have heq : (cs.map (fun c => if dot (u t) (natToBits 8 (comb3 a0 a1 a2 c)) then 1 else 0)) =
            (cs.map (fun c => if ((Nat.testBit c 0 && dot (u t) (natToBits 8 a0)) ^^
                                  (Nat.testBit c 1 && dot (u t) (natToBits 8 a1)) ^^
                                  (Nat.testBit c 2 && dot (u t) (natToBits 8 a2))) then 1 else 0)) := by
          apply List.map_congr_left
          intro c _; rw [dot_comb3]
        rw [heq]
        exact hits_comb3_le_four (dot (u t) (natToBits 8 a0)) (dot (u t) (natToBits 8 a1)) (dot (u t) (natToBits 8 a2)))
    rw [sum_map_const] at hle
    exact hle
  refine ⟨by omega, ?_⟩
  have hAlen : A.length = r - 5 := by omega
  rw [hAlen] at hsum_le
  have hcs : (([1, 2, 3, 4, 5, 6, 7] : List Nat).map req).sum = (cs.map req).sum := rfl
  rw [hcs]
  omega

/-! ## Section 2: Pure-Kernel Proofs of `F_2[Q_8] ≥ 18` and `F_2[D_4] ≥ 17` -/

/-- Multiplication table of `Q_8` (matching `tensor_lp.group_algebra_tensor("Q8", 2)`). -/
def q8Mul : Fin 8 → Fin 8 → Fin 8
  | 0, j => j
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 5 | 2, 7 => 4
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 4 | 3, 7 => 5
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 7 | 4, 3 => 6 | 4, 4 => 1 | 4, 5 => 0 | 4, 6 => 2 | 4, 7 => 3
  | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 0 | 5, 5 => 1 | 5, 6 => 3 | 5, 7 => 2
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 3 | 6, 5 => 2 | 6, 6 => 1 | 6, 7 => 0
  | 7, 0 => 7 | 7, 1 => 6 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 2 | 7, 5 => 3 | 7, 6 => 0 | 7, 7 => 1

/-- Multiplication table of `D_4` (matching `tensor_lp.group_algebra_tensor("D4", 2)`). -/
def d4Mul : Fin 8 → Fin 8 → Fin 8
  | 0, j => j
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 0 | 1, 4 => 7 | 1, 5 => 4 | 1, 6 => 5 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 4 | 2, 7 => 5
  | 3, 0 => 3 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 2 | 3, 4 => 5 | 3, 5 => 6 | 3, 6 => 7 | 3, 7 => 4
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 7 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, 7 => 3
  | 5, 0 => 5 | 5, 1 => 6 | 5, 2 => 7 | 5, 3 => 4 | 5, 4 => 3 | 5, 5 => 0 | 5, 6 => 1 | 5, 7 => 2
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, 7 => 1
  | 7, 0 => 7 | 7, 1 => 4 | 7, 2 => 5 | 7, 3 => 6 | 7, 4 => 1 | 7, 5 => 2 | 7, 6 => 3 | 7, 7 => 0

/-- Group algebra tensor `F_2[Q_8]`. -/
def GroupQ8F2 : Fin 8 → Fin 8 → Fin 8 → Bool := groupTensor8 q8Mul

/-- Group algebra tensor `F_2[D_4]`. -/
def GroupD4F2 : Fin 8 → Fin 8 → Fin 8 → Bool := groupTensor8 d4Mul

/-- Fast GMP-primitive bit lookup (`Nat.div` / `Nat.mod` only, no `Nat.bitwise`). -/
def pow2Table : Fin 8 → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128

def bit8 (x : Nat) (i : Fin 8) : Bool := (x / pow2Table i) % 2 == 1

theorem bit8_eq_testBit (x : Nat) (i : Fin 8) : bit8 x i = Nat.testBit x i.val := by
  have h0 (n : Nat) : (n % 2 == 1) = Nat.testBit n 0 := by
    rw [Nat.testBit_zero]
    have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
    cases h : n % 2 with
    | zero => rfl
    | succ m =>
      have hm : m = 0 := by omega
      subst hm; rfl
  have hrec : ∀ k n : Nat, ((n / 2 ^ k) % 2 == 1) = Nat.testBit n k := by
    intro k
    induction k with
    | zero => intro n; simpa using h0 n
    | succ k ih =>
      intro n
      rw [Nat.testBit_succ, ← ih (n / 2), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
  unfold bit8
  have hp : pow2Table i = 2 ^ i.val := by revert i; decide
  rw [hp]
  exact hrec i.val x

def par8Fast (x y : Nat) : Bool :=
  (bit8 x 0 && bit8 y 0) ^^ (bit8 x 1 && bit8 y 1) ^^
  (bit8 x 2 && bit8 y 2) ^^ (bit8 x 3 && bit8 y 3) ^^
  (bit8 x 4 && bit8 y 4) ^^ (bit8 x 5 && bit8 y 5) ^^
  (bit8 x 6 && bit8 y 6) ^^ (bit8 x 7 && bit8 y 7)

theorem par8Fast_eq_par8 (x y : Nat) : par8Fast x y = par8 x y := by
  unfold par8Fast par8 dot natToBits
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hfr]
  simp only [bit8_eq_testBit, lx, Bool.xor_false, Bool.xor_assoc]

def pi3Fast (m0 m1 m2 x : Nat) : Nat :=
  (if par8Fast x m0 then 1 else 0) +
  (if par8Fast x m1 then 2 else 0) +
  (if par8Fast x m2 then 4 else 0)

theorem pi3Fast_eq_pi3 (m0 m1 m2 x : Nat) : pi3Fast m0 m1 m2 x = pi3 m0 m1 m2 x := by
  unfold pi3Fast pi3
  rw [par8Fast_eq_par8, par8Fast_eq_par8, par8Fast_eq_par8]

/-- Given `d` indices `sel : Fin d → Fin 8` whose columns have zero kernel on `2^d`,
    `2^d ≤ cardN 8 (imMulPred mul a)`. -/
theorem two_pow_le_imMul_of_cols {mul : Fin 8 → Fin 8 → Fin 8} (a d : Nat)
    (sel : Fin d → Fin 8)
    (hinj : ∀ c : Nat, c < 2 ^ d → c ≠ 0 →
      mulMask8 mul a ((List.finRange d).foldl (fun acc l => if Nat.testBit c l.val then acc ^^^ (1 <<< (sel l).val) else acc) 0) ≠ 0) :
    2 ^ d ≤ cardN 8 (imMulPred mul a) := by
  let encode : Nat → Nat := fun c =>
    (List.finRange d).foldl (fun acc l => if Nat.testBit c l.val then acc ^^^ (1 <<< (sel l).val) else acc) 0
  have henc_lt : ∀ c, encode c < 256 := by
    intro c
    have hfold : ∀ (l : List (Fin d)) (acc : Nat), acc < 256 →
        l.foldl (fun a0 x => if Nat.testBit c x.val then a0 ^^^ (1 <<< (sel x).val) else a0) acc < 256 := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons x xs ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        split
        · have hbit : (1 <<< (sel x).val) < 256 := by
            have hall : ∀ y : Fin 8, (1 <<< y.val) < 256 := by decide
            exact hall (sel x)
          exact xor_lt_two_pow (n := 8) hacc hbit
        · exact hacc
    exact hfold (List.finRange d) 0 (by omega)
  have henc_xor : ∀ c1 c2, encode (c1 ^^^ c2) = encode c1 ^^^ encode c2 := by
    intro c1 c2
    have hfold : ∀ (l : List (Fin d)) (a1 a2 : Nat),
        l.foldl (fun acc x => if Nat.testBit (c1 ^^^ c2) x.val then acc ^^^ (1 <<< (sel x).val) else acc) (a1 ^^^ a2) =
        l.foldl (fun acc x => if Nat.testBit c1 x.val then acc ^^^ (1 <<< (sel x).val) else acc) a1 ^^^
        l.foldl (fun acc x => if Nat.testBit c2 x.val then acc ^^^ (1 <<< (sel x).val) else acc) a2 := by
      intro l
      induction l with
      | nil => intro a1 a2; rfl
      | cons x xs ih =>
        intro a1 a2
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
        have hstep :
            (if Nat.testBit (c1 ^^^ c2) x.val then (a1 ^^^ a2) ^^^ (1 <<< (sel x).val) else (a1 ^^^ a2)) =
            (if Nat.testBit c1 x.val then a1 ^^^ (1 <<< (sel x).val) else a1) ^^^
            (if Nat.testBit c2 x.val then a2 ^^^ (1 <<< (sel x).val) else a2) := by
          rw [Nat.testBit_xor]
          cases Nat.testBit c1 x.val <;> cases Nat.testBit c2 x.val
          · rfl
          · simp [Nat.xor_assoc]
          · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_xor]
            cases a1.testBit k <;> cases a2.testBit k <;> cases (1 <<< (sel x).val).testBit k <;> rfl
          · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
            apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_xor]
            cases a1.testBit k <;> cases a2.testBit k <;> cases (1 <<< (sel x).val).testBit k <;> rfl
        rw [hstep, ih]
    simpa [encode] using hfold (List.finRange d) 0 0
  have hmul_xor : ∀ b1 b2, mulMask8 mul a (b1 ^^^ b2) = mulMask8 mul a b1 ^^^ mulMask8 mul a b2 := by
    intro b1 b2
    unfold mulMask8
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 8
    · rw [Nat.testBit_xor, testBit_bitsToNat_lt _ ⟨k, hk⟩, testBit_bitsToNat_lt _ ⟨k, hk⟩, testBit_bitsToNat_lt _ ⟨k, hk⟩]
      rw [← MatMulKernel.lx_xor]
      apply MatMulKernel.lx_ext; intro i _
      rw [← MatMulKernel.lx_xor]
      apply MatMulKernel.lx_ext; intro j _
      rw [Nat.testBit_xor]
      cases Nat.testBit a i.val <;> cases Nat.testBit b1 j.val <;> cases Nat.testBit b2 j.val <;> cases decide (mul i j = ⟨k, hk⟩) <;> rfl
    · have hlt (x : Nat) : bitsToNat (fun k0 : Fin 8 =>
          lx (List.finRange 8) (fun i => lx (List.finRange 8) (fun j =>
            Nat.testBit a i.val && Nat.testBit x j.val && decide (mul i j = k0)))) < 2 ^ k :=
        Nat.lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (hlt _), Nat.testBit_lt_two_pow (hlt _), Nat.testBit_lt_two_pow (hlt _)]; rfl
  apply cardN_inj_ge 8 (2 ^ d) (imMulPred mul a) (fun c => mulMask8 mul a (encode c))
  · intro c _; exact bitsToNat_lt _
  · intro c _
    unfold imMulPred
    exact List.any_eq_true.mpr ⟨encode c, List.mem_range.mpr (henc_lt c), decide_eq_true rfl⟩
  · intro c1 c2 hc1 hc2 heq
    apply Classical.byContradiction
    intro hne
    have hcx_ne : c1 ^^^ c2 ≠ 0 := by
      intro hz; apply hne
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => Nat.testBit n k) hz
      simp only [Nat.testBit_xor, Nat.zero_testBit] at hk
      cases h1 : c1.testBit k <;> cases h2 : c2.testBit k <;> rw [h1, h2] at hk <;> simp at hk ⊢
    have hcx_lt : c1 ^^^ c2 < 2 ^ d := xor_lt_two_pow (n := d) hc1 hc2
    have hnz := hinj (c1 ^^^ c2) hcx_lt hcx_ne
    apply hnz
    change mulMask8 mul a (encode (c1 ^^^ c2)) = 0
    rw [henc_xor, hmul_xor, heq, Nat.xor_self]

/-- Exact column bit of `L_a(e_j)` via the unique left-quotient `i = linv j k` (`mul i j = k`). -/
theorem mulMask8_col_testBit {mul linv : Fin 8 → Fin 8 → Fin 8}
    (hlinv : ∀ i j k : Fin 8, mul i j = k ↔ i = linv j k)
    (a : Nat) (j k : Fin 8) :
    Nat.testBit (mulMask8 mul a (1 <<< j.val)) k.val = bit8 a (linv j k) := by
  unfold mulMask8
  rw [testBit_bitsToNat_lt _ k]
  have hinner : ∀ i : Fin 8,
      lx (List.finRange 8) (fun j0 =>
        Nat.testBit a i.val && Nat.testBit (1 <<< j.val) j0.val && decide (mul i j0 = k)) =
      (Nat.testBit a i.val && decide (i = linv j k)) := by
    intro i
    rw [lx_single (List.finRange 8) (List.nodup_finRange 8) j (List.mem_finRange j)]
    · have h1 : Nat.testBit (1 <<< j.val) j.val = true := by revert j; decide
      rw [h1, Bool.and_true]
      congr 1
      by_cases he : mul i j = k
      · rw [decide_eq_true he, decide_eq_true ((hlinv i j k).mp he)]
      · rw [decide_eq_false he, decide_eq_false (fun h => he ((hlinv i j k).mpr h))]
    · intro j0 _ hj0
      have h0 : Nat.testBit (1 <<< j.val) j0.val = false := by
        have hall : ∀ a0 b0 : Fin 8, a0 ≠ b0 → Nat.testBit (1 <<< a0.val) b0.val = false := by decide
        exact hall j j0 (fun e => hj0 e.symm)
      simp [h0]
  rw [lx_congr (fun i _ => hinner i)]
  rw [lx_single (List.finRange 8) (List.nodup_finRange 8) (linv j k) (List.mem_finRange _)]
  · simp [bit8_eq_testBit]
  · intro i _ hi; simp [hi]

theorem par8_zero_right (x : Nat) : par8 x 0 = false := by
  unfold par8 dot
  rw [natToBits_zero]
  exact MatMulKernel.lx_eq_false _ _ (fun i _ => by simp)

theorem par8_xor_right (x y1 y2 : Nat) : par8 x (y1 ^^^ y2) = (par8 x y1 ^^ par8 x y2) := by
  unfold par8 dot
  rw [natToBits_xor, ← MatMulKernel.lx_xor]
  apply MatMulKernel.lx_ext
  intro i _
  dsimp only
  cases natToBits 8 x i <;> cases natToBits 8 y1 i <;> cases natToBits 8 y2 i <;> rfl

/-- Associativity of group-algebra multiplication `mulMask8 mul`. -/
theorem mulMask8_assoc {mul : Fin 8 → Fin 8 → Fin 8}
    (hassoc : ∀ i j k : Fin 8, mul (mul i j) k = mul i (mul j k))
    (a b c : Nat) :
    mulMask8 mul a (mulMask8 mul b c) = mulMask8 mul (mulMask8 mul a b) c := by
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < 8
  · let kt : Fin 8 := ⟨t, ht⟩
    have hL : Nat.testBit (mulMask8 mul a (mulMask8 mul b c)) t =
        lx (List.finRange 8) (fun i =>
          lx (List.finRange 8) (fun j =>
            lx (List.finRange 8) (fun k =>
              Nat.testBit a i.val && Nat.testBit b j.val && Nat.testBit c k.val && decide (mul i (mul j k) = kt)))) := by
      unfold mulMask8
      rw [testBit_bitsToNat_lt _ kt]
      apply lx_congr; intro i _
      have hmid : ∀ m : Fin 8,
          (Nat.testBit a i.val &&
           Nat.testBit (bitsToNat (fun k0 : Fin 8 =>
             lx (List.finRange 8) (fun j => lx (List.finRange 8) (fun k =>
               Nat.testBit b j.val && Nat.testBit c k.val && decide (mul j k = k0))))) m.val &&
           decide (mul i m = kt)) =
          lx (List.finRange 8) (fun j => lx (List.finRange 8) (fun k =>
            Nat.testBit a i.val && Nat.testBit b j.val && Nat.testBit c k.val &&
            decide (mul j k = m) && decide (mul i m = kt))) := by
        intro m
        rw [testBit_bitsToNat_lt _ m, lx_and_left, lx_and_right]
        apply lx_congr; intro j _
        rw [lx_and_left, lx_and_right]
        apply lx_congr; intro k _
        cases Nat.testBit a i.val <;> cases Nat.testBit b j.val <;> cases Nat.testBit c k.val <;>
        cases decide (mul j k = m) <;> cases decide (mul i m = kt) <;> rfl
      rw [lx_congr (fun m _ => hmid m)]
      rw [lx_comm (List.finRange 8) (List.finRange 8)]
      apply lx_congr; intro j _
      rw [lx_comm (List.finRange 8) (List.finRange 8)]
      apply lx_congr; intro k _
      rw [lx_single (List.finRange 8) (List.nodup_finRange 8) (mul j k) (List.mem_finRange _)]
      · simp
      · intro m _ hm
        have hne : mul j k ≠ m := fun e => hm e.symm
        simp [hne]
    have hR : Nat.testBit (mulMask8 mul (mulMask8 mul a b) c) t =
        lx (List.finRange 8) (fun i =>
          lx (List.finRange 8) (fun j =>
            lx (List.finRange 8) (fun k =>
              Nat.testBit a i.val && Nat.testBit b j.val && Nat.testBit c k.val && decide (mul (mul i j) k = kt)))) := by
      unfold mulMask8
      rw [testBit_bitsToNat_lt _ kt]
      have hmid : ∀ m : Fin 8,
          lx (List.finRange 8) (fun k =>
            Nat.testBit (bitsToNat (fun k0 : Fin 8 =>
              lx (List.finRange 8) (fun i => lx (List.finRange 8) (fun j =>
                Nat.testBit a i.val && Nat.testBit b j.val && decide (mul i j = k0))))) m.val &&
            Nat.testBit c k.val && decide (mul m k = kt)) =
          lx (List.finRange 8) (fun i => lx (List.finRange 8) (fun j => lx (List.finRange 8) (fun k =>
            Nat.testBit a i.val && Nat.testBit b j.val && Nat.testBit c k.val &&
            decide (mul i j = m) && decide (mul m k = kt)))) := by
        intro m
        have hk : ∀ k : Fin 8,
            (Nat.testBit (bitsToNat (fun k0 : Fin 8 =>
              lx (List.finRange 8) (fun i => lx (List.finRange 8) (fun j =>
                Nat.testBit a i.val && Nat.testBit b j.val && decide (mul i j = k0))))) m.val &&
             Nat.testBit c k.val && decide (mul m k = kt)) =
            lx (List.finRange 8) (fun i => lx (List.finRange 8) (fun j =>
              Nat.testBit a i.val && Nat.testBit b j.val && Nat.testBit c k.val &&
              decide (mul i j = m) && decide (mul m k = kt))) := by
          intro k
          rw [testBit_bitsToNat_lt _ m, lx_and_right, lx_and_right]
          apply lx_congr; intro i _
          rw [lx_and_right, lx_and_right]
          apply lx_congr; intro j _
          cases Nat.testBit a i.val <;> cases Nat.testBit b j.val <;> cases Nat.testBit c k.val <;>
          cases decide (mul i j = m) <;> cases decide (mul m k = kt) <;> rfl
        rw [lx_congr (fun k _ => hk k)]
        rw [lx_comm (List.finRange 8) (List.finRange 8)]
        apply lx_congr; intro i _
        rw [lx_comm (List.finRange 8) (List.finRange 8)]
      rw [lx_congr (fun m _ => hmid m)]
      rw [lx_comm (List.finRange 8) (List.finRange 8)]
      apply lx_congr; intro i _
      rw [lx_comm (List.finRange 8) (List.finRange 8)]
      apply lx_congr; intro j _
      rw [lx_comm (List.finRange 8) (List.finRange 8)]
      apply lx_congr; intro k _
      rw [lx_single (List.finRange 8) (List.nodup_finRange 8) (mul i j) (List.mem_finRange _)]
      · simp
      · intro m _ hm
        have hne : mul i j ≠ m := fun e => hm e.symm
        simp [hne]
    rw [hL, hR]
    apply lx_congr; intro i _
    apply lx_congr; intro j _
    apply lx_congr; intro k _
    rw [hassoc i j k]
  · have hlt1 : mulMask8 mul a (mulMask8 mul b c) < 2 ^ t :=
      Nat.lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : mulMask8 mul (mulMask8 mul a b) c < 2 ^ t :=
      Nat.lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem mulMask8_one_left {mul : Fin 8 → Fin 8 → Fin 8}
    (hlid : ∀ j : Fin 8, mul 0 j = j) (b : Nat) (hb : b < 256) :
    mulMask8 mul 1 b = b := by
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < 8
  · let kt : Fin 8 := ⟨t, ht⟩
    unfold mulMask8
    rw [testBit_bitsToNat_lt _ kt]
    rw [lx_single (List.finRange 8) (List.nodup_finRange 8) 0 (List.mem_finRange 0)]
    · rw [lx_single (List.finRange 8) (List.nodup_finRange 8) kt (List.mem_finRange kt)]
      · simp [hlid kt]; rfl
      · intro j _ hj; simp [hlid j, hj]
    · intro i _ hi
      have hipos : i.val ≠ 0 := fun e => hi (Fin.ext e)
      have htb : Nat.testBit 1 i.val = false := by
        cases hiv : i.val with
        | zero => exact absurd hiv hipos
        | succ m => simp [Nat.testBit_succ]
      apply MatMulKernel.lx_eq_false; intro j _; simp [htb]
  · have hlt1 : mulMask8 mul 1 b < 2 ^ t :=
      Nat.lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    have h256 : b < 2 ^ 8 := hb
    have hlt2 : b < 2 ^ t :=
      Nat.lt_of_lt_of_le h256 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- Fast GMP-only checker for `c * a = 1` in `F_2[G]`. -/
def checkUnitInv (linv : Fin 8 → Fin 8 → Fin 8) (c a : Nat) : Bool :=
  (List.finRange 8).all (fun k =>
    (lx (List.finRange 8) (fun j => bit8 c (linv j k) && bit8 a j)) == decide (k.val == 0))

theorem mulMask8_eq_one_of_checkUnitInv {mul linv : Fin 8 → Fin 8 → Fin 8}
    (hlinv : ∀ i j k : Fin 8, mul i j = k ↔ i = linv j k)
    (c a : Nat) (h : checkUnitInv linv c a = true) :
    mulMask8 mul c a = 1 := by
  have hall := List.all_eq_true.mp h
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < 8
  · let kt : Fin 8 := ⟨t, ht⟩
    unfold mulMask8
    rw [testBit_bitsToNat_lt _ kt, lx_comm (List.finRange 8) (List.finRange 8)]
    have hcol : ∀ j : Fin 8,
        lx (List.finRange 8) (fun i => Nat.testBit c i.val && Nat.testBit a j.val && decide (mul i j = kt)) =
        (bit8 c (linv j kt) && bit8 a j) := by
      intro j
      rw [lx_single (List.finRange 8) (List.nodup_finRange 8) (linv j kt) (List.mem_finRange _)]
      · rw [decide_eq_true ((hlinv (linv j kt) j kt).mpr rfl), Bool.and_true, bit8_eq_testBit, bit8_eq_testBit]
      · intro i _ hi
        have hne : mul i j ≠ kt := fun e => hi ((hlinv i j kt).mp e)
        simp [hne]
    rw [lx_congr (fun j _ => hcol j)]
    have hk := beq_iff_eq.mp (hall kt (List.mem_finRange kt))
    rw [hk]
    have h1 : ∀ k : Fin 8, decide (k.val == 0) = Nat.testBit 1 k.val := by decide
    exact h1 kt
  · have hlt1 : mulMask8 mul c a < 2 ^ t :=
      Nat.lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : 1 < 2 ^ t := by
      calc 1 < 2 ^ 8 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem two_pow_8_le_imMul_of_unit {mul linv : Fin 8 → Fin 8 → Fin 8}
    (hlid : ∀ j : Fin 8, mul 0 j = j)
    (hassoc : ∀ i j k : Fin 8, mul (mul i j) k = mul i (mul j k))
    (hlinv : ∀ i j k : Fin 8, mul i j = k ↔ i = linv j k)
    (c a : Nat) (h : checkUnitInv linv c a = true) :
    2 ^ 8 ≤ cardN 8 (imMulPred mul a) := by
  have hca : mulMask8 mul c a = 1 := mulMask8_eq_one_of_checkUnitInv hlinv c a h
  apply cardN_inj_ge 8 (2 ^ 8) (imMulPred mul a) (fun b => mulMask8 mul a b)
  · intro b _; exact bitsToNat_lt _
  · intro b hb
    unfold imMulPred
    exact List.any_eq_true.mpr ⟨b, List.mem_range.mpr hb, decide_eq_true rfl⟩
  · intro b1 b2 hb1 hb2 heq
    have h1 := congrArg (fun y => mulMask8 mul c y) heq
    rw [mulMask8_assoc hassoc, mulMask8_assoc hassoc, hca,
        mulMask8_one_left hlid b1 hb1, mulMask8_one_left hlid b2 hb2] at h1
    exact h1

/-- Fast GMP-only parity of dual mask `m` against column `col` of `L_a`. -/
def par8Col (linv : Fin 8 → Fin 8 → Fin 8) (a m : Nat) (col : Fin 8) : Bool :=
  lx (List.finRange 8) (fun k => bit8 m k && bit8 a (linv col k))

theorem par8Col_eq_par8 {mul linv : Fin 8 → Fin 8 → Fin 8}
    (hlinv : ∀ i j k : Fin 8, mul i j = k ↔ i = linv j k)
    (a m : Nat) (col : Fin 8) :
    par8Col linv a m col = par8 m (mulMask8 mul a (1 <<< col.val)) := by
  unfold par8Col par8 dot natToBits
  apply lx_congr; intro k _
  rw [bit8_eq_testBit, mulMask8_col_testBit hlinv a col k]

/-- Fast GMP-only checker for a `d`-element dual-basis rank witness `wit : List (Nat × Nat)`
    of `(col_q, dual_p)` pairs certifying `rank(L_a) ≥ d`. -/
def checkDualWit (linv : Fin 8 → Fin 8 → Fin 8) (a : Nat) (wit : List (Nat × Nat)) (d : Nat) : Bool :=
  (wit.length == d) &&
  wit.all (fun p => p.1 < 8) &&
  (List.finRange wit.length).all (fun p =>
    (List.finRange wit.length).all (fun q =>
      let colQ : Fin 8 := ⟨(wit.get q).1 % 8, Nat.mod_lt _ (by omega)⟩
      par8Col linv a (wit.get p).2 colQ == decide (p == q)))

theorem two_pow_le_imMul_of_dualWit {mul linv : Fin 8 → Fin 8 → Fin 8}
    (hlinv : ∀ i j k : Fin 8, mul i j = k ↔ i = linv j k)
    (a d : Nat) (wit : List (Nat × Nat))
    (hchk : checkDualWit linv a wit d = true) :
    2 ^ d ≤ cardN 8 (imMulPred mul a) := by
  unfold checkDualWit at hchk
  have h1 := (Bool.and_eq_true ..).mp hchk
  have h1a := (Bool.and_eq_true ..).mp h1.1
  have hlen : wit.length = d := beq_iff_eq.mp h1a.1
  have hmat := List.all_eq_true.mp h1.2
  let sel : Fin d → Fin 8 := fun q => ⟨(wit.get (q.cast hlen.symm)).1 % 8, Nat.mod_lt _ (by omega)⟩
  let duals : Fin d → Nat := fun p => (wit.get (p.cast hlen.symm)).2
  have hdual : ∀ p q : Fin d, par8 (duals p) (mulMask8 mul a (1 <<< (sel q).val)) = decide (p = q) := by
    intro p q
    rw [← par8Col_eq_par8 hlinv a (duals p) (sel q)]
    have hp := List.all_eq_true.mp (hmat (p.cast hlen.symm) (List.mem_finRange _)) (q.cast hlen.symm) (List.mem_finRange _)
    have heq := beq_iff_eq.mp hp
    dsimp only [duals, sel]
    rw [heq]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : p.cast hlen.symm ≠ q.cast hlen.symm := fun h => hpq (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hpq, hne]
  have hmul_xor : ∀ b1 b2, mulMask8 mul a (b1 ^^^ b2) = mulMask8 mul a b1 ^^^ mulMask8 mul a b2 := by
    intro b1 b2; unfold mulMask8; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 8
    · rw [Nat.testBit_xor, testBit_bitsToNat_lt _ ⟨k, hk⟩, testBit_bitsToNat_lt _ ⟨k, hk⟩, testBit_bitsToNat_lt _ ⟨k, hk⟩]
      rw [← MatMulKernel.lx_xor]; apply MatMulKernel.lx_ext; intro i _
      rw [← MatMulKernel.lx_xor]; apply MatMulKernel.lx_ext; intro j _
      rw [Nat.testBit_xor]
      cases Nat.testBit a i.val <;> cases Nat.testBit b1 j.val <;> cases Nat.testBit b2 j.val <;> cases decide (mul i j = ⟨k, hk⟩) <;> rfl
    · have hlt (x : Nat) : bitsToNat (fun k0 : Fin 8 =>
          lx (List.finRange 8) (fun i => lx (List.finRange 8) (fun j =>
            Nat.testBit a i.val && Nat.testBit x j.val && decide (mul i j = k0)))) < 2 ^ k :=
        Nat.lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (hlt _), Nat.testBit_lt_two_pow (hlt _), Nat.testBit_lt_two_pow (hlt _)]; rfl
  have hmul_zero : mulMask8 mul a 0 = 0 := by
    unfold mulMask8; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 8
    · rw [testBit_bitsToNat_lt _ ⟨k, hk⟩, Nat.zero_testBit]
      exact (lx_false _).symm ▸ lx_congr (fun i _ => by simp [Nat.zero_testBit, lx_false])
    · rw [Nat.zero_testBit]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))
  apply two_pow_le_imMul_of_cols a d sel
  intro c hc_lt hc_ne hz
  have hex_bit : ∃ p : Fin d, Nat.testBit c p.val = true := by
    apply Classical.byContradiction
    intro hnone; apply hc_ne
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < d
    · cases htv : Nat.testBit c k
      · simp
      · exfalso; exact hnone ⟨⟨k, hk⟩, htv⟩
    · have : c < 2 ^ k := Nat.lt_of_lt_of_le hc_lt (Nat.pow_le_pow_right (by omega) (by omega))
      simp [Nat.testBit_lt_two_pow this]
  obtain ⟨p, hp⟩ := hex_bit
  have hpar_fold : ∀ (l : List (Fin d)) (acc : Nat),
      par8 (duals p) (mulMask8 mul a (l.foldl (fun a0 q => if Nat.testBit c q.val then a0 ^^^ (1 <<< (sel q).val) else a0) acc)) =
      (par8 (duals p) (mulMask8 mul a acc) ^^
       lx l (fun q => Nat.testBit c q.val && par8 (duals p) (mulMask8 mul a (1 <<< (sel q).val)))) := by
    intro l
    induction l with
    | nil => intro acc; simp [lx]
    | cons q qs ih =>
      intro acc
      simp only [List.foldl_cons, lx]
      rw [ih]
      cases Nat.testBit c q.val
      · simp
      · simp only [↓reduceIte, Bool.true_and, hmul_xor, par8_xor_right, Bool.xor_assoc]
  have h0 : par8 (duals p) (mulMask8 mul a
      ((List.finRange d).foldl (fun acc q => if Nat.testBit c q.val then acc ^^^ (1 <<< (sel q).val) else acc) 0)) = false := by
    rw [hz, par8_zero_right]
  rw [hpar_fold, hmul_zero, par8_zero_right, Bool.false_xor] at h0
  rw [lx_congr (fun q _ => by rw [hdual p q])] at h0
  rw [lx_single (List.finRange d) (List.nodup_finRange d) p (List.mem_finRange p)] at h0
  · simp [hp] at h0
  · intro q _ hq
    have hne : p ≠ q := fun e => hq e.symm
    simp [hne]

/-- Low-depth chunked checker (`step` at a time, depth ≤ 32) so default `maxRecDepth` suffices! -/
def checkStep (linv : Fin 8 → Fin 8 → Fin 8) (m0 m1 m2 : Nat) (req : Nat → Nat) :
    Nat → Nat → List Nat → List (List (Nat × Nat)) → Bool × List Nat × List (List (Nat × Nat))
  | 0, _, invs, wits => (true, invs, wits)
  | _ + 1, _, [], _ => (false, [], [])
  | _ + 1, _, _, [] => (false, [], [])
  | n + 1, a, inv :: invs, wit :: wits =>
    let y := pi3Fast m0 m1 m2 a
    let ok :=
      if y == 0 then true
      else if y % 2 == 1 then (req y == 8) && checkUnitInv linv inv a
      else checkDualWit linv a wit (req y)
    if ok then checkStep linv m0 m1 m2 req n (a + 1) invs wits
    else (false, invs, wits)

theorem checkStep_sound {mul linv : Fin 8 → Fin 8 → Fin 8}
    (hlid : ∀ j : Fin 8, mul 0 j = j)
    (hassoc : ∀ i j k : Fin 8, mul (mul i j) k = mul i (mul j k))
    (hlinv : ∀ i j k : Fin 8, mul i j = k ↔ i = linv j k)
    (m0 m1 m2 : Nat) (req : Nat → Nat) :
    ∀ (n base : Nat) (invs : List Nat) (wits : List (List (Nat × Nat))),
      (checkStep linv m0 m1 m2 req n base invs wits).1 = true →
      ∀ a, base ≤ a → a < base + n →
        pi3 m0 m1 m2 a ≠ 0 →
        2 ^ req (pi3 m0 m1 m2 a) ≤ cardN 8 (imMulPred mul a) := by
  intro n
  induction n with
  | zero => intro base invs wits _ a ha1 ha2; omega
  | succ n ih =>
    intro base invs wits hchk a ha1 ha2 hpi
    cases invs with
    | nil => simp [checkStep] at hchk
    | cons inv invs =>
      cases wits with
      | nil => simp [checkStep] at hchk
      | cons wit wits =>
        unfold checkStep at hchk
        dsimp only at hchk
        cases hok :
            (if pi3Fast m0 m1 m2 base == 0 then true
             else if pi3Fast m0 m1 m2 base % 2 == 1 then (req (pi3Fast m0 m1 m2 base) == 8) && checkUnitInv linv inv base
             else checkDualWit linv base wit (req (pi3Fast m0 m1 m2 base)))
        · rw [hok] at hchk; simp at hchk
        · rw [hok] at hchk
          by_cases heq : a = base
          · subst heq
            rw [pi3Fast_eq_pi3] at hok
            have hnz : (pi3 m0 m1 m2 a == 0) = false := beq_false_of_ne hpi
            simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases hodd : pi3 m0 m1 m2 a % 2 == 1
            · simp only [hodd, ↓reduceIte] at hok
              have hu := (Bool.and_eq_true ..).mp hok
              have hreq8 : req (pi3 m0 m1 m2 a) = 8 := beq_iff_eq.mp hu.1
              rw [hreq8]
              exact two_pow_8_le_imMul_of_unit hlid hassoc hlinv inv a hu.2
            · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hok
              exact two_pow_le_imMul_of_dualWit hlinv a (req (pi3 m0 m1 m2 a)) wit hok
          · exact ih (base + 1) invs wits (by simpa using hchk) a (by omega) (by omega) hpi

def check8Blocks32 (linv : Fin 8 → Fin 8 → Fin 8) (m0 m1 m2 : Nat) (req : Nat → Nat)
    (invs : List Nat) (wits : List (List (Nat × Nat))) : Bool :=
  let (b0, i1, w1) := checkStep linv m0 m1 m2 req 32 0 invs wits
  let (b1, i2, w2) := checkStep linv m0 m1 m2 req 32 32 i1 w1
  let (b2, i3, w3) := checkStep linv m0 m1 m2 req 32 64 i2 w2
  let (b3, i4, w4) := checkStep linv m0 m1 m2 req 32 96 i3 w3
  let (b4, i5, w5) := checkStep linv m0 m1 m2 req 32 128 i4 w4
  let (b5, i6, w6) := checkStep linv m0 m1 m2 req 32 160 i5 w5
  let (b6, i7, w7) := checkStep linv m0 m1 m2 req 32 192 i6 w6
  let (b7, _, _) := checkStep linv m0 m1 m2 req 32 224 i7 w7
  b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7

theorem check8Blocks32_sound {mul linv : Fin 8 → Fin 8 → Fin 8}
    (hlid : ∀ j : Fin 8, mul 0 j = j)
    (hassoc : ∀ i j k : Fin 8, mul (mul i j) k = mul i (mul j k))
    (hlinv : ∀ i j k : Fin 8, mul i j = k ↔ i = linv j k)
    (m0 m1 m2 : Nat) (req : Nat → Nat)
    (invs : List Nat) (wits : List (List (Nat × Nat)))
    (hchk : check8Blocks32 linv m0 m1 m2 req invs wits = true) :
    ∀ a < 256, pi3 m0 m1 m2 a ≠ 0 →
      2 ^ req (pi3 m0 m1 m2 a) ≤ cardN 8 (imMulPred mul a) := by
  unfold check8Blocks32 at hchk
  rcases h0 : checkStep linv m0 m1 m2 req 32 0 invs wits with ⟨b0, i1, w1⟩
  rcases h1 : checkStep linv m0 m1 m2 req 32 32 i1 w1 with ⟨b1, i2, w2⟩
  rcases h2 : checkStep linv m0 m1 m2 req 32 64 i2 w2 with ⟨b2, i3, w3⟩
  rcases h3 : checkStep linv m0 m1 m2 req 32 96 i3 w3 with ⟨b3, i4, w4⟩
  rcases h4 : checkStep linv m0 m1 m2 req 32 128 i4 w4 with ⟨b4, i5, w5⟩
  rcases h5 : checkStep linv m0 m1 m2 req 32 160 i5 w5 with ⟨b5, i6, w6⟩
  rcases h6 : checkStep linv m0 m1 m2 req 32 192 i6 w6 with ⟨b6, i7, w7⟩
  rcases h7 : checkStep linv m0 m1 m2 req 32 224 i7 w7 with ⟨b7, i8, w8⟩
  rw [h0] at hchk; dsimp only at hchk
  rw [h1] at hchk; dsimp only at hchk
  rw [h2] at hchk; dsimp only at hchk
  rw [h3] at hchk; dsimp only at hchk
  rw [h4] at hchk; dsimp only at hchk
  rw [h5] at hchk; dsimp only at hchk
  rw [h6] at hchk; dsimp only at hchk
  rw [h7] at hchk; dsimp only at hchk
  have hb0 : b0 = true := by cases b0 <;> simp_all
  have hb1 : b1 = true := by cases b1 <;> simp_all
  have hb2 : b2 = true := by cases b2 <;> simp_all
  have hb3 : b3 = true := by cases b3 <;> simp_all
  have hb4 : b4 = true := by cases b4 <;> simp_all
  have hb5 : b5 = true := by cases b5 <;> simp_all
  have hb6 : b6 = true := by cases b6 <;> simp_all
  have hb7 : b7 = true := by cases b7 <;> simp_all
  intro a ha hpi
  by_cases c0 : a < 32
  · exact checkStep_sound hlid hassoc hlinv m0 m1 m2 req 32 0 invs wits (by rw [h0]; exact hb0) a (by omega) (by omega) hpi
  by_cases c1 : a < 64
  · exact checkStep_sound hlid hassoc hlinv m0 m1 m2 req 32 32 i1 w1 (by rw [h1]; exact hb1) a (by omega) (by omega) hpi
  by_cases c2 : a < 96
  · exact checkStep_sound hlid hassoc hlinv m0 m1 m2 req 32 64 i2 w2 (by rw [h2]; exact hb2) a (by omega) (by omega) hpi
  by_cases c3 : a < 128
  · exact checkStep_sound hlid hassoc hlinv m0 m1 m2 req 32 96 i3 w3 (by rw [h3]; exact hb3) a (by omega) (by omega) hpi
  by_cases c4 : a < 160
  · exact checkStep_sound hlid hassoc hlinv m0 m1 m2 req 32 128 i4 w4 (by rw [h4]; exact hb4) a (by omega) (by omega) hpi
  by_cases c5 : a < 192
  · exact checkStep_sound hlid hassoc hlinv m0 m1 m2 req 32 160 i5 w5 (by rw [h5]; exact hb5) a (by omega) (by omega) hpi
  by_cases c6 : a < 224
  · exact checkStep_sound hlid hassoc hlinv m0 m1 m2 req 32 192 i6 w6 (by rw [h6]; exact hb6) a (by omega) (by omega) hpi
  exact checkStep_sound hlid hassoc hlinv m0 m1 m2 req 32 224 i7 w7 (by rw [h7]; exact hb7) a (by omega) (by omega) hpi

/-! ### Left-Quotient Tables & Verified Rank Witnesses for `Q_8` and `D_4` -/

def q8Linv : Fin 8 → Fin 8 → Fin 8
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6 | 0, 7 => 7
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 5 | 2, 7 => 4
  | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 4 | 3, 7 => 5
  | 4, 0 => 5 | 4, 1 => 4 | 4, 2 => 7 | 4, 3 => 6 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, 7 => 3
  | 5, 0 => 4 | 5, 1 => 5 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 3 | 5, 7 => 2
  | 6, 0 => 7 | 6, 1 => 6 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 3 | 6, 5 => 2 | 6, 6 => 0 | 6, 7 => 1
  | 7, 0 => 6 | 7, 1 => 7 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 2 | 7, 5 => 3 | 7, 6 => 1 | 7, 7 => 0

def d4Linv : Fin 8 → Fin 8 → Fin 8
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6 | 0, 7 => 7
  | 1, 0 => 3 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 7 | 1, 5 => 4 | 1, 6 => 5 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 4 | 2, 7 => 5
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 0 | 3, 4 => 5 | 3, 5 => 6 | 3, 6 => 7 | 3, 7 => 4
  | 4, 0 => 4 | 4, 1 => 7 | 4, 2 => 6 | 4, 3 => 5 | 4, 4 => 0 | 4, 5 => 3 | 4, 6 => 2 | 4, 7 => 1
  | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 7 | 5, 3 => 6 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 3 | 5, 7 => 2
  | 6, 0 => 6 | 6, 1 => 5 | 6, 2 => 4 | 6, 3 => 7 | 6, 4 => 2 | 6, 5 => 1 | 6, 6 => 0 | 6, 7 => 3
  | 7, 0 => 7 | 7, 1 => 6 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 3 | 7, 5 => 2 | 7, 6 => 1 | 7, 7 => 0

def q8Req (y : Nat) : Nat := if y % 2 == 1 then 8 else 6
def d4Req (y : Nat) : Nat := if y % 2 == 1 then 8 else if y == 4 then 6 else 4

private def q8Invs : List Nat := [0,1,2,0,8,0,0,11,4,0,0,7,0,13,14,0,32,0,0,35,0,233,234,0,0,229,230,0,44,0,0,47,16,0,0,19,0,217,218,0,0,213,214,0,28,0,0,31,0,49,50,0,56,0,0,59,52,0,0,55,0,61,62,0,128,0,0,131,0,185,186,0,0,181,182,0,140,0,0,143,0,173,174,0,171,0,0,168,167,0,0,164,0,161,162,0,0,157,158,0,155,0,0,152,151,0,0,148,0,145,146,0,176,0,0,179,0,137,138,0,0,133,134,0,188,0,0,191,64,0,0,67,0,121,122,0,0,117,118,0,76,0,0,79,0,109,110,0,107,0,0,104,103,0,0,100,0,97,98,0,0,93,94,0,91,0,0,88,87,0,0,84,0,81,82,0,112,0,0,115,0,73,74,0,0,69,70,0,124,0,0,127,0,193,194,0,200,0,0,203,196,0,0,199,0,205,206,0,224,0,0,227,0,41,42,0,0,37,38,0,236,0,0,239,208,0,0,211,0,25,26,0,0,21,22,0,220,0,0,223,0,241,242,0,248,0,0,251,244,0,0,247,0,253,254,0]
private def d4Invs : List Nat := [0,1,8,0,4,0,0,13,2,0,0,11,0,7,14,0,16,0,0,182,0,21,179,0,0,188,26,0,185,0,0,31,32,0,0,118,0,37,115,0,0,124,42,0,121,0,0,47,0,203,205,0,206,0,0,200,199,0,0,193,0,194,196,0,64,0,0,230,0,69,227,0,0,236,74,0,233,0,0,79,0,81,88,0,84,0,0,93,82,0,0,91,0,87,94,0,0,155,157,0,158,0,0,152,151,0,0,145,0,146,148,0,112,0,0,38,0,117,35,0,0,44,122,0,41,0,0,127,128,0,0,214,0,133,211,0,0,220,138,0,217,0,0,143,0,107,109,0,110,0,0,104,103,0,0,97,0,98,100,0,0,161,168,0,164,0,0,173,162,0,0,171,0,167,174,0,176,0,0,22,0,181,19,0,0,28,186,0,25,0,0,191,0,59,61,0,62,0,0,56,55,0,0,49,0,50,52,0,208,0,0,134,0,213,131,0,0,140,218,0,137,0,0,223,224,0,0,70,0,229,67,0,0,76,234,0,73,0,0,239,0,241,248,0,244,0,0,253,242,0,0,251,0,247,254,0]

private def q8Wits : List (List (Nat × Nat)) := [
  [], [], [], [], [], [(0,1),(1,7),(2,5),(4,16),(5,112),(6,80)], [(0,4),(1,1),(2,6),(4,64),(5,16),(6,96)], [],
  [], [(0,7),(1,2),(2,6),(4,112),(5,32),(6,96)], [(0,2),(1,4),(2,5),(4,32),(5,64),(6,80)], [], [], [], [], [],
  [], [(0,1),(1,19),(2,76),(3,8),(4,17),(6,72)], [(0,16),(1,1),(2,8),(3,64),(4,18),(6,68)], [], [(0,44),(1,8),(2,67),(3,1),(4,65),(6,40)], [], [], [(0,97),(1,70),(2,104),(3,38),(4,77),(6,43)],
  [(0,8),(1,32),(2,1),(3,64),(4,66),(6,36)], [], [], [(0,69),(1,110),(2,42),(3,103),(4,78),(6,39)], [], [(0,70),(1,88),(2,81),(3,22),(4,29),(6,75)], [(0,87),(1,74),(2,21),(3,94),(4,30),(6,71)], [],
  [], [(0,19),(1,2),(2,4),(3,76),(4,18),(6,68)], [(0,2),(1,16),(2,64),(3,4),(4,17),(6,72)], [], [(0,4),(1,44),(2,2),(3,67),(4,66),(6,36)], [], [], [(0,73),(1,98),(2,41),(3,100),(4,78),(6,39)],
  [(0,32),(1,4),(2,64),(3,2),(4,65),(6,40)], [], [], [(0,109),(1,74),(2,107),(3,37),(4,77),(6,43)], [], [(0,84),(1,73),(2,25),(3,82),(4,30),(6,71)], [(0,69),(1,91),(2,93),(3,26),(4,29),(6,75)], [],
  [], [], [], [], [], [(0,98),(1,84),(2,53),(4,38),(5,69),(6,83)], [(0,103),(1,82),(2,54),(4,118),(5,37),(6,99)], [],
  [], [(0,100),(1,81),(2,54),(4,70),(5,21),(6,99)], [(0,97),(1,87),(2,53),(4,22),(5,117),(6,83)], [], [], [], [], [],
  [], [(0,1),(1,67),(2,4),(3,28),(4,20),(6,65)], [(0,64),(1,1),(2,16),(3,4),(4,24),(6,66)], [], [(0,4),(1,76),(2,35),(3,1),(4,68),(6,33)], [], [], [(0,42),(1,97),(2,100),(3,74),(4,71),(6,45)],
  [(0,64),(1,4),(2,1),(3,32),(4,72),(6,34)], [], [], [(0,110),(1,41),(2,70),(3,107),(4,75),(6,46)], [], [(0,26),(1,84),(2,74),(3,81),(4,23),(6,77)], [(0,91),(1,22),(2,94),(3,73),(4,27),(6,78)], [],
  [(0,64),(1,32),(2,80),(4,8),(5,1),(6,10)], [], [], [(0,117),(1,25),(2,92),(4,84),(5,109),(6,53)], [], [], [], [],
  [], [], [], [], [(0,121),(1,21),(2,92),(4,100),(5,93),(6,53)], [], [], [(0,67),(1,35),(2,80),(4,56),(5,49),(6,10)],
  [(0,32),(1,112),(2,96),(4,1),(5,11),(6,9)], [], [], [(0,21),(1,73),(2,108),(4,93),(5,104),(6,57)], [], [], [], [],
  [], [], [], [], [(0,25),(1,69),(2,108),(4,109),(5,88),(6,57)], [], [], [(0,35),(1,115),(2,96),(4,49),(5,59),(6,9)],
  [], [(0,22),(1,88),(2,73),(3,82),(4,23),(6,77)], [(0,87),(1,26),(2,93),(3,74),(4,27),(6,78)], [], [(0,41),(1,98),(2,104),(3,70),(4,71),(6,45)], [], [], [(0,7),(1,79),(2,47),(3,13),(4,68),(6,33)],
  [(0,109),(1,42),(2,74),(3,103),(4,75),(6,46)], [], [], [(0,67),(1,7),(2,13),(3,44),(4,72),(6,34)], [], [(0,13),(1,79),(2,7),(3,31),(4,20),(6,65)], [(0,76),(1,13),(2,19),(3,7),(4,24),(6,66)], [],
  [], [(0,67),(1,2),(2,28),(3,8),(4,24),(6,66)], [(0,2),(1,64),(2,8),(3,16),(4,20),(6,65)], [], [(0,76),(1,8),(2,2),(3,35),(4,72),(6,34)], [], [], [(0,98),(1,37),(2,69),(3,104),(4,75),(6,46)],
  [(0,8),(1,64),(2,32),(3,2),(4,68),(6,33)], [], [], [(0,38),(1,109),(2,103),(3,73),(4,71),(6,45)], [], [(0,88),(1,21),(2,82),(3,69),(4,27),(6,78)], [(0,25),(1,87),(2,70),(3,93),(4,23),(6,77)], [],
  [(0,16),(1,64),(2,96),(4,2),(5,8),(6,9)], [], [], [(0,37),(1,121),(2,108),(4,81),(5,100),(6,57)], [], [], [], [],
  [], [], [], [], [(0,41),(1,117),(2,108),(4,97),(5,84),(6,57)], [], [], [(0,19),(1,67),(2,96),(4,50),(5,56),(6,9)],
  [(0,112),(1,16),(2,80),(4,11),(5,2),(6,10)], [], [], [(0,69),(1,41),(2,92),(4,88),(5,97),(6,53)], [], [], [], [],
  [], [], [], [], [(0,73),(1,37),(2,92),(4,104),(5,81),(6,53)], [], [], [(0,115),(1,19),(2,80),(4,59),(5,50),(6,10)],
  [], [(0,84),(1,25),(2,81),(3,70),(4,27),(6,78)], [(0,21),(1,91),(2,69),(3,94),(4,23),(6,77)], [], [(0,97),(1,38),(2,73),(3,100),(4,75),(6,46)], [], [], [(0,79),(1,11),(2,14),(3,47),(4,72),(6,34)],
  [(0,37),(1,110),(2,107),(3,69),(4,71),(6,45)], [], [], [(0,11),(1,67),(2,44),(3,14),(4,68),(6,33)], [], [(0,79),(1,14),(2,31),(3,11),(4,24),(6,66)], [(0,14),(1,76),(2,11),(3,19),(4,20),(6,65)], [],
  [], [], [], [], [], [(0,82),(1,100),(2,53),(4,37),(5,70),(6,83)], [(0,87),(1,98),(2,54),(4,117),(5,38),(6,99)], [],
  [], [(0,84),(1,97),(2,54),(4,69),(5,22),(6,99)], [(0,81),(1,103),(2,53),(4,21),(5,118),(6,83)], [], [], [], [], [],
  [], [(0,74),(1,84),(2,82),(3,21),(4,29),(6,75)], [(0,91),(1,70),(2,22),(3,93),(4,30),(6,71)], [], [(0,98),(1,69),(2,100),(3,42),(4,77),(6,43)], [], [], [(0,47),(1,11),(2,79),(3,13),(4,65),(6,40)],
  [(0,70),(1,109),(2,38),(3,107),(4,78),(6,39)], [], [], [(0,11),(1,35),(2,13),(3,76),(4,66),(6,36)], [], [(0,13),(1,31),(2,79),(3,11),(4,17),(6,72)], [(0,28),(1,13),(2,11),(3,67),(4,18),(6,68)], [],
  [], [(0,88),(1,69),(2,26),(3,81),(4,30),(6,71)], [(0,73),(1,87),(2,94),(3,25),(4,29),(6,75)], [], [(0,74),(1,97),(2,37),(3,104),(4,78),(6,39)], [], [], [(0,7),(1,47),(2,14),(3,79),(4,66),(6,36)],
  [(0,110),(1,73),(2,103),(3,41),(4,77),(6,43)], [], [], [(0,35),(1,7),(2,76),(3,14),(4,65),(6,40)], [], [(0,31),(1,14),(2,7),(3,79),(4,18),(6,68)], [(0,14),(1,28),(2,67),(3,7),(4,17),(6,72)], [],
  [], [], [], [], [], [(0,49),(1,55),(2,5),(4,19),(5,115),(6,80)], [(0,52),(1,49),(2,6),(4,67),(5,19),(6,96)], [],
  [], [(0,55),(1,50),(2,6),(4,115),(5,35),(6,96)], [(0,50),(1,52),(2,5),(4,35),(5,67),(6,80)], [], [], [], [], []
]

private def d4Wits : List (List (Nat × Nat)) := [
  [], [], [], [(0,1),(1,3),(2,7),(4,112),(5,96),(6,64)], [], [], [(0,2),(1,6),(2,1),(4,64),(5,48),(6,32)], [],
  [], [(0,7),(1,6),(2,4),(4,16),(5,48),(6,112)], [], [], [(0,4),(1,3),(2,2),(4,32),(5,96),(6,16)], [], [], [],
  [], [(0,1),(1,2),(2,4),(3,8)], [(0,2),(1,4),(2,8),(3,1)], [], [(0,4),(1,8),(2,1),(3,2)], [], [], [(0,7),(1,14),(2,13),(3,11)],
  [(0,8),(1,1),(2,2),(3,4)], [], [], [(0,11),(1,7),(2,14),(3,13)], [], [(0,13),(1,11),(2,7),(3,14)], [(0,14),(1,13),(2,11),(3,7)], [],
  [], [(0,1),(1,2),(2,4),(3,8)], [(0,2),(1,4),(2,8),(3,1)], [], [(0,4),(1,8),(2,1),(3,2)], [], [], [(0,7),(1,14),(2,13),(3,11)],
  [(0,8),(1,1),(2,2),(3,4)], [], [], [(0,11),(1,7),(2,14),(3,13)], [], [(0,13),(1,11),(2,7),(3,14)], [(0,14),(1,13),(2,11),(3,7)], [],
  [(0,16),(1,48),(2,112),(4,8),(5,9),(6,11)], [], [], [], [], [(0,67),(1,58),(2,41),(4,50),(5,89),(6,97)], [], [],
  [], [], [(0,73),(1,58),(2,35),(4,98),(5,89),(6,49)], [], [], [], [], [(0,26),(1,48),(2,122),(4,88),(5,9),(6,91)],
  [], [(0,1),(1,2),(2,4),(3,8)], [(0,2),(1,4),(2,8),(3,1)], [], [(0,4),(1,8),(2,1),(3,2)], [], [], [(0,7),(1,14),(2,13),(3,11)],
  [(0,8),(1,1),(2,2),(3,4)], [], [], [(0,11),(1,7),(2,14),(3,13)], [], [(0,13),(1,11),(2,7),(3,14)], [(0,14),(1,13),(2,11),(3,7)], [],
  [], [], [], [(0,52),(1,83),(2,98),(4,35),(5,101),(6,22)], [], [], [(0,55),(1,86),(2,100),(4,19),(5,53),(6,118)], [],
  [], [(0,50),(1,86),(2,97),(4,67),(5,53),(6,38)], [], [], [(0,49),(1,83),(2,103),(4,115),(5,101),(6,70)], [], [], [],
  [(0,32),(1,96),(2,16),(4,4),(5,12),(6,13)], [], [], [], [], [(0,115),(1,106),(2,73),(4,49),(5,83),(6,104)], [], [],
  [], [], [(0,121),(1,106),(2,67),(4,97),(5,83),(6,56)], [], [], [], [], [(0,37),(1,96),(2,21),(4,84),(5,12),(6,93)],
  [], [(0,1),(1,2),(2,4),(3,8)], [(0,2),(1,4),(2,8),(3,1)], [], [(0,4),(1,8),(2,1),(3,2)], [], [], [(0,7),(1,14),(2,13),(3,11)],
  [(0,8),(1,1),(2,2),(3,4)], [], [], [(0,11),(1,7),(2,14),(3,13)], [], [(0,13),(1,11),(2,7),(3,14)], [(0,14),(1,13),(2,11),(3,7)], [],
  [], [(0,1),(1,2),(2,4),(3,8)], [(0,2),(1,4),(2,8),(3,1)], [], [(0,4),(1,8),(2,1),(3,2)], [], [], [(0,7),(1,14),(2,13),(3,11)],
  [(0,8),(1,1),(2,2),(3,4)], [], [], [(0,11),(1,7),(2,14),(3,13)], [], [(0,13),(1,11),(2,7),(3,14)], [(0,14),(1,13),(2,11),(3,7)], [],
  [(0,112),(1,96),(2,64),(4,1),(5,3),(6,8)], [], [], [], [], [(0,35),(1,106),(2,25),(4,59),(5,83),(6,98)], [], [],
  [], [], [(0,41),(1,106),(2,19),(4,107),(5,83),(6,50)], [], [], [], [], [(0,117),(1,96),(2,69),(4,81),(5,12),(6,88)],
  [], [], [], [(0,100),(1,83),(2,50),(4,38),(5,101),(6,19)], [], [], [(0,103),(1,86),(2,52),(4,22),(5,53),(6,115)], [],
  [], [(0,98),(1,86),(2,49),(4,70),(5,53),(6,35)], [], [], [(0,97),(1,83),(2,55),(4,118),(5,101),(6,67)], [], [], [],
  [], [(0,1),(1,2),(2,4),(3,8)], [(0,2),(1,4),(2,8),(3,1)], [], [(0,4),(1,8),(2,1),(3,2)], [], [], [(0,7),(1,14),(2,13),(3,11)],
  [(0,8),(1,1),(2,2),(3,4)], [], [], [(0,11),(1,7),(2,14),(3,13)], [], [(0,13),(1,11),(2,7),(3,14)], [(0,14),(1,13),(2,11),(3,7)], [],
  [(0,64),(1,48),(2,32),(4,2),(5,6),(6,14)], [], [], [], [], [(0,19),(1,58),(2,121),(4,56),(5,89),(6,107)], [], [],
  [], [], [(0,25),(1,58),(2,115),(4,104),(5,89),(6,59)], [], [], [], [], [(0,74),(1,48),(2,42),(4,82),(5,9),(6,81)],
  [], [(0,1),(1,2),(2,4),(3,8)], [(0,2),(1,4),(2,8),(3,1)], [], [(0,4),(1,8),(2,1),(3,2)], [], [], [(0,7),(1,14),(2,13),(3,11)],
  [(0,8),(1,1),(2,2),(3,4)], [], [], [(0,11),(1,7),(2,14),(3,13)], [], [(0,13),(1,11),(2,7),(3,14)], [(0,14),(1,13),(2,11),(3,7)], [],
  [], [(0,1),(1,2),(2,4),(3,8)], [(0,2),(1,4),(2,8),(3,1)], [], [(0,4),(1,8),(2,1),(3,2)], [], [], [(0,7),(1,14),(2,13),(3,11)],
  [(0,8),(1,1),(2,2),(3,4)], [], [], [(0,11),(1,7),(2,14),(3,13)], [], [(0,13),(1,11),(2,7),(3,14)], [(0,14),(1,13),(2,11),(3,7)], [],
  [], [], [], [(0,81),(1,3),(2,87),(4,117),(5,96),(6,69)], [], [], [(0,82),(1,6),(2,81),(4,69),(5,48),(6,37)], [],
  [], [(0,87),(1,6),(2,84),(4,21),(5,48),(6,117)], [], [], [(0,84),(1,3),(2,82),(4,37),(5,96),(6,21)], [], [], []
]

private theorem q8_rid : ∀ i : Fin 8, q8Mul i 0 = i := by decide
private theorem q8_lid : ∀ j : Fin 8, q8Mul 0 j = j := by decide
private theorem q8_assoc : ∀ i j k : Fin 8, q8Mul (q8Mul i j) k = q8Mul i (q8Mul j k) := by decide
private theorem q8_linv : ∀ i j k : Fin 8, q8Mul i j = k ↔ i = q8Linv j k := by decide

private theorem d4_rid : ∀ i : Fin 8, d4Mul i 0 = i := by decide
private theorem d4_lid : ∀ j : Fin 8, d4Mul 0 j = j := by decide
private theorem d4_assoc : ∀ i j k : Fin 8, d4Mul (d4Mul i j) k = d4Mul i (d4Mul j k) := by decide
private theorem d4_linv : ∀ i j k : Fin 8, d4Mul i j = k ↔ i = d4Linv j k := by decide

private def q8SurjWit : Nat → Nat
  | 0 => 0 | 1 => 128 | 2 => 132 | 3 => 4 | 4 => 144 | 5 => 16 | 6 => 129 | _ => 1

private theorem q8_surj0 : ∀ y < 8, ∃ a < 256, pi3 255 15 51 a = y := by
  intro y hy
  have h : ∀ k : Fin 8, q8SurjWit k.val < 256 ∧ pi3Fast 255 15 51 (q8SurjWit k.val) = k.val := by decide
  have hk := h ⟨y, hy⟩
  exact ⟨q8SurjWit y, hk.1, by rw [← pi3Fast_eq_pi3]; exact hk.2⟩

/-- 32 explicit elements of `ker(pi3 255 15 51)` (`I^2` of `F_2[Q_8]`). -/
private def q8Ker32 (c : Nat) : Nat :=
  (if Nat.testBit c 0 then 3 else 0) ^^^
  (if Nat.testBit c 1 then 12 else 0) ^^^
  (if Nat.testBit c 2 then 48 else 0) ^^^
  (if Nat.testBit c 3 then 85 else 0) ^^^
  (if Nat.testBit c 4 then 149 else 0)

private theorem q8_ker0 : 32 ≤ cardN 8 (fun x => decide (pi3 255 15 51 x = 0)) := by
  apply cardN_inj_ge 8 32 _ q8Ker32
  · intro c hc
    have hall : ∀ k : Fin 32, q8Ker32 k.val < 256 := by decide
    exact hall ⟨c, hc⟩
  · intro c hc
    have hall : ∀ k : Fin 32, pi3Fast 255 15 51 (q8Ker32 k.val) = 0 := by decide
    rw [decide_eq_true_eq, ← pi3Fast_eq_pi3]
    exact hall ⟨c, hc⟩
  · intro c1 c2 hc1 hc2 heq
    have hall : ∀ k1 k2 : Fin 32, q8Ker32 k1.val = q8Ker32 k2.val → k1 = k2 := by decide
    exact congrArg Fin.val (hall ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq)

private def d4SurjWit : Nat → Nat
  | 0 => 0 | 1 => 128 | 2 => 136 | 3 => 8 | 4 => 144 | 5 => 16 | 6 => 129 | _ => 1

private theorem d4_surj0 : ∀ y < 8, ∃ a < 256, pi3 255 15 85 a = y := by
  intro y hy
  have h : ∀ k : Fin 8, d4SurjWit k.val < 256 ∧ pi3Fast 255 15 85 (d4SurjWit k.val) = k.val := by decide
  have hk := h ⟨y, hy⟩
  exact ⟨d4SurjWit y, hk.1, by rw [← pi3Fast_eq_pi3]; exact hk.2⟩

/-- 32 explicit elements of `ker(pi3 255 15 85)` (`I^2` of `F_2[D_4]`). -/
private def d4Ker32 (c : Nat) : Nat :=
  (if Nat.testBit c 0 then 5 else 0) ^^^
  (if Nat.testBit c 1 then 10 else 0) ^^^
  (if Nat.testBit c 2 then 51 else 0) ^^^
  (if Nat.testBit c 3 then 80 else 0) ^^^
  (if Nat.testBit c 4 then 147 else 0)

private theorem d4_ker0 : 32 ≤ cardN 8 (fun x => decide (pi3 255 15 85 x = 0)) := by
  apply cardN_inj_ge 8 32 _ d4Ker32
  · intro c hc
    have hall : ∀ k : Fin 32, d4Ker32 k.val < 256 := by decide
    exact hall ⟨c, hc⟩
  · intro c hc
    have hall : ∀ k : Fin 32, pi3Fast 255 15 85 (d4Ker32 k.val) = 0 := by decide
    rw [decide_eq_true_eq, ← pi3Fast_eq_pi3]
    exact hall ⟨c, hc⟩
  · intro c1 c2 hc1 hc2 heq
    have hall : ∀ k1 k2 : Fin 32, d4Ker32 k1.val = d4Ker32 k2.val → k1 = k2 := by decide
    exact congrArg Fin.val (hall ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq)

private theorem q8_all_checked : check8Blocks32 q8Linv 255 15 51 q8Req q8Invs q8Wits = true := by decide
private theorem d4_all_checked : check8Blocks32 d4Linv 255 15 85 d4Req d4Invs d4Wits = true := by decide

/-- **Pure Lean-4-Kernel Theorem**: `rk_{F_2}(F_2[Q_8]) ≥ 18` (`50 ≤ 4 * (r - 5)`). -/
theorem GroupQ8_F2_ge_18 {r : Nat} {u v w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 GroupQ8F2 r u v w) : 18 ≤ r := by
  have hrk := check8Blocks32_sound q8_lid q8_assoc q8_linv 255 15 51 q8Req q8Invs q8Wits q8_all_checked
  have hb := ideal_ladder_f2_bound q8_rid 255 15 51 q8_surj0 q8_ker0 q8Req hrk hsch
  have hsum : (([1, 2, 3, 4, 5, 6, 7] : List Nat).map q8Req).sum = 50 := by decide
  rw [hsum] at hb
  omega

/-- **Pure Lean-4-Kernel Theorem**: `rk_{F_2}(F_2[D_4]) ≥ 17` (`46 ≤ 4 * (r - 5)`). -/
theorem GroupD4_F2_ge_17 {r : Nat} {u v w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 GroupD4F2 r u v w) : 17 ≤ r := by
  have hrk := check8Blocks32_sound d4_lid d4_assoc d4_linv 255 15 85 d4Req d4Invs d4Wits d4_all_checked
  have hb := ideal_ladder_f2_bound d4_rid 255 15 85 d4_surj0 d4_ker0 d4Req hrk hsch
  have hsum : (([1, 2, 3, 4, 5, 6, 7] : List Nat).map d4Req).sum = 46 := by decide
  rw [hsum] at hb
  omega

/-! ### Verified Rank-20 Upper-Bound Witnesses & Negative Controls for `Q_8` and `D_4` -/

private def uQ8_r20Mask : List Nat := [216,154,185,166,106,169,255,90,204,215,40,102,51,39,255,255,160,150,85,156]
private def vQ8_r20Mask : List Nat := [226,101,255,169,166,149,245,90,198,237,18,170,57,29,255,122,195,153,150,60]
private def wQ8_r20Mask : List Nat := [123,102,255,105,170,90,172,89,159,139,116,106,96,132,103,255,195,169,101,60]

def uQ8_r20 (t : Fin 20) (i : Fin 8) : Bool := vecMask uQ8_r20Mask t.val i
def vQ8_r20 (t : Fin 20) (j : Fin 8) : Bool := vecMask vQ8_r20Mask t.val j
def wQ8_r20 (t : Fin 20) (k : Fin 8) : Bool := vecMask wQ8_r20Mask t.val k

theorem GroupQ8_r20_valid : IsScheme3 GroupQ8F2 20 uQ8_r20 vQ8_r20 wQ8_r20 := by
  unfold IsScheme3 GroupQ8F2 groupTensor8 uQ8_r20 vQ8_r20 wQ8_r20 vecMask
  decide

theorem GroupQ8_r20_exists :
    ∃ (u v w : Fin 20 → Fin 8 → Bool), IsScheme3 GroupQ8F2 20 u v w :=
  ⟨uQ8_r20, vQ8_r20, wQ8_r20, GroupQ8_r20_valid⟩

def wQ8_r20Bad (t : Fin 20) (k : Fin 8) : Bool :=
  if t.val == 0 && k.val == 0 then !wQ8_r20 t k else wQ8_r20 t k

theorem GroupQ8_r20_corrupted_fails : ¬ IsScheme3 GroupQ8F2 20 uQ8_r20 vQ8_r20 wQ8_r20Bad := by
  intro h
  have hce := h ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
  revert hce
  unfold GroupQ8F2 groupTensor8 uQ8_r20 vQ8_r20 wQ8_r20Bad wQ8_r20 vecMask
  decide

private def uD4_r20Mask : List Nat := [51,206,159,255,198,239,57,63,150,156,105,46,202,255,106,204,255,170,99,209]
private def vD4_r20Mask : List Nat := [12,232,57,170,60,23,195,156,172,153,249,24,198,85,99,89,146,255,102,231]
private def wD4_r20Mask : List Nat := [195,255,99,8,114,255,216,57,102,119,153,240,156,211,198,60,255,139,221,15]

def uD4_r20 (t : Fin 20) (i : Fin 8) : Bool := vecMask uD4_r20Mask t.val i
def vD4_r20 (t : Fin 20) (j : Fin 8) : Bool := vecMask vD4_r20Mask t.val j
def wD4_r20 (t : Fin 20) (k : Fin 8) : Bool := vecMask wD4_r20Mask t.val k

theorem GroupD4_r20_valid : IsScheme3 GroupD4F2 20 uD4_r20 vD4_r20 wD4_r20 := by
  unfold IsScheme3 GroupD4F2 groupTensor8 uD4_r20 vD4_r20 wD4_r20 vecMask
  decide

theorem GroupD4_r20_exists :
    ∃ (u v w : Fin 20 → Fin 8 → Bool), IsScheme3 GroupD4F2 20 u v w :=
  ⟨uD4_r20, vD4_r20, wD4_r20, GroupD4_r20_valid⟩

def wD4_r20Bad (t : Fin 20) (k : Fin 8) : Bool :=
  if t.val == 0 && k.val == 0 then !wD4_r20 t k else wD4_r20 t k

theorem GroupD4_r20_corrupted_fails : ¬ IsScheme3 GroupD4F2 20 uD4_r20 vD4_r20 wD4_r20Bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
  revert hce
  unfold GroupD4F2 groupTensor8 uD4_r20 vD4_r20 wD4_r20Bad wD4_r20 vecMask
  decide

/-! ## Section 3: Pure-Kernel Rank-1 Pigeonhole Theorem for `⟨2, 3, 4⟩_2` -/

/-- A `2 × 3` binary matrix `M` (`Fin 6 → Bool`, row-major) has `F_2`-rank `≤ 1`
    iff row 0 is zero, row 1 is zero, or row 0 equals row 1. -/
def IsRankLe1Mat23 (u : Fin 6 → Bool) : Prop :=
  (∀ j : Fin 3, u ⟨j.val, by omega⟩ = false) ∨
  (∀ j : Fin 3, u ⟨3 + j.val, by omega⟩ = false) ∨
  (∀ j : Fin 3, u ⟨j.val, by omega⟩ = u ⟨3 + j.val, by omega⟩)

/-- If a sublist `S ⊆ Fin r` computes every entry of the `12 × 12` identity via coefficients `c : Fin 12 → Fin r → Bool`,
    then `v` restricted to `S` spans `F_2^12`, so `12 ≤ S.length`. -/
theorem span_full_12_le_length {r : Nat} (S : List (Fin r)) (v : Fin r → Fin 12 → Bool)
    (c : Fin 12 → Fin r → Bool)
    (hrep : ∀ p q : Fin 12, lx S (fun t => c p t && v t q) = decide (p = q)) :
    12 ≤ S.length := by
  have hall : ∀ y < 2 ^ 12, spanPred S v y = true := by
    intro y hy
    let coeff : Fin S.length → Bool := fun idx =>
      lx (List.finRange 12) (fun p => Nat.testBit y p.val && c p (S.get idx))
    have heq : y = bitsToNat (fun q : Fin 12 => lx (List.finRange S.length) (fun idx => coeff idx && v (S.get idx) q)) := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 12
      · let qk : Fin 12 := ⟨k, hk⟩
        rw [testBit_bitsToNat_lt _ qk]
        have hstep : lx (List.finRange S.length) (fun idx => coeff idx && v (S.get idx) qk) =
            lx S (fun t => lx (List.finRange 12) (fun p => Nat.testBit y p.val && c p t) && v t qk) := by
          symm
          calc lx S (fun t => lx (List.finRange 12) (fun p => Nat.testBit y p.val && c p t) && v t qk)
              = lx ((List.finRange S.length).map (fun idx => S.get idx))
                  (fun t => lx (List.finRange 12) (fun p => Nat.testBit y p.val && c p t) && v t qk) := by
                rw [← list_eq_map_finRange S]
            _ = lx (List.finRange S.length) (fun idx => coeff idx && v (S.get idx) qk) :=
                MatMulKernel.lx_map _ _ _
        rw [hstep]
        have hin : ∀ t : Fin r,
            (lx (List.finRange 12) (fun p => Nat.testBit y p.val && c p t) && v t qk) =
            lx (List.finRange 12) (fun p => Nat.testBit y p.val && (c p t && v t qk)) := by
          intro t
          rw [lx_and_right]
          apply lx_congr; intro p _
          cases Nat.testBit y p.val <;> cases c p t <;> cases v t qk <;> rfl
        rw [lx_congr (fun t _ => hin t), lx_comm S (List.finRange 12)]
        have hout : ∀ p : Fin 12,
            lx S (fun t => Nat.testBit y p.val && (c p t && v t qk)) =
            (Nat.testBit y p.val && decide (p = qk)) := by
          intro p
          rw [← lx_and_left, hrep p qk]
        rw [lx_congr (fun p _ => hout p)]
        rw [lx_single (List.finRange 12) (List.nodup_finRange 12) qk (List.mem_finRange qk)]
        · simp; rfl
        · intro p _ hp; simp [hp]
      · have hlt1 : y < 2 ^ k := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
        have hlt2 : bitsToNat (fun q : Fin 12 => lx (List.finRange S.length) (fun idx => coeff idx && v (S.get idx) q)) < 2 ^ k :=
          Nat.lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
    rw [heq]
    exact spanPred_mem_of_coeff S v coeff
  have hcard : 2 ^ 12 ≤ cardN 12 (spanPred S v) := by
    have hfull : cardN 12 (fun _ => true) = 2 ^ 12 := by
      unfold cardN
      rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_range]
    rw [← hfull]
    exact cardN_mono 12 _ _ (fun y hy _ => hall y hy)
  exact two_pow_le_iff (Nat.le_trans hcard (cardN_spanPred_le S v))

/-- **Pure Lean-4-Kernel Theorem**: Any `F_2` bilinear scheme for `⟨2, 3, 4⟩` whose `A`-functionals
    all have `2 × 3` matrix rank `≤ 1` satisfies `18 ≤ r`. -/
theorem MatMul234_F2_rk1_only_ge_18 {r : Nat}
    {u : Fin r → Fin 6 → Bool} {v : Fin r → Fin 12 → Bool} {w : Fin r → Fin 8 → Bool}
    (hsch : IsScheme3 (MatMulF2 2 3 4) r u v w)
    (hrk1 : ∀ t : Fin r, IsRankLe1Mat23 (u t)) : 18 ≤ r := by
  let a0 : Fin r → Bool := fun t => (List.finRange 3).any (fun j => u t ⟨j.val, by omega⟩)
  let a1 : Fin r → Bool := fun t => (List.finRange 3).any (fun j => u t ⟨3 + j.val, by omega⟩)
  let a2 : Fin r → Bool := fun t => (List.finRange 3).any (fun j => u t ⟨j.val, by omega⟩ ^^ u t ⟨3 + j.val, by omega⟩)
  let S0 := (List.finRange r).filter a0
  let S1 := (List.finRange r).filter a1
  let S2 := (List.finRange r).filter a2
  have hT0_all : ∀ p q : Fin 12, MatMulF2 2 3 4 ⟨p.val / 4, by omega⟩ q ⟨p.val % 4, by omega⟩ = decide (p = q) := by decide
  have hT1_all : ∀ p q : Fin 12, MatMulF2 2 3 4 ⟨3 + p.val / 4, by omega⟩ q ⟨4 + p.val % 4, by omega⟩ = decide (p = q) := by decide
  have hT1z_all : ∀ p q : Fin 12, MatMulF2 2 3 4 ⟨3 + p.val / 4, by omega⟩ q ⟨p.val % 4, by omega⟩ = false := by decide
  have hS0 : 12 ≤ S0.length := by
    apply span_full_12_le_length S0 v
      (fun p t => u t ⟨p.val / 4, by omega⟩ && w t ⟨p.val % 4, by omega⟩)
    intro p q
    have hmat := hsch ⟨p.val / 4, by omega⟩ q ⟨p.val % 4, by omega⟩
    rw [hT0_all p q] at hmat
    rw [← hmat]
    have hfilt : lx S0 (fun t => (u t ⟨p.val / 4, by omega⟩ && w t ⟨p.val % 4, by omega⟩) && v t q) =
        lx (List.finRange r) (fun t => a0 t && ((u t ⟨p.val / 4, by omega⟩ && w t ⟨p.val % 4, by omega⟩) && v t q)) :=
      (lx_filter (List.finRange r) a0 _).symm
    rw [hfilt]
    apply lx_congr; intro t _
    cases hu : u t ⟨p.val / 4, by omega⟩
    · simp
    · have ha : a0 t = true := List.any_eq_true.mpr ⟨⟨p.val / 4, by omega⟩, List.mem_finRange _, hu⟩
      rw [ha]; cases v t q <;> cases w t ⟨p.val % 4, by omega⟩ <;> rfl
  have hS1 : 12 ≤ S1.length := by
    apply span_full_12_le_length S1 v
      (fun p t => u t ⟨3 + p.val / 4, by omega⟩ && w t ⟨4 + p.val % 4, by omega⟩)
    intro p q
    have hmat := hsch ⟨3 + p.val / 4, by omega⟩ q ⟨4 + p.val % 4, by omega⟩
    rw [hT1_all p q] at hmat
    rw [← hmat]
    have hfilt : lx S1 (fun t => (u t ⟨3 + p.val / 4, by omega⟩ && w t ⟨4 + p.val % 4, by omega⟩) && v t q) =
        lx (List.finRange r) (fun t => a1 t && ((u t ⟨3 + p.val / 4, by omega⟩ && w t ⟨4 + p.val % 4, by omega⟩) && v t q)) :=
      (lx_filter (List.finRange r) a1 _).symm
    rw [hfilt]
    apply lx_congr; intro t _
    cases hu : u t ⟨3 + p.val / 4, by omega⟩
    · simp
    · have ha : a1 t = true := List.any_eq_true.mpr ⟨⟨p.val / 4, by omega⟩, List.mem_finRange _, hu⟩
      rw [ha]; cases v t q <;> cases w t ⟨4 + p.val % 4, by omega⟩ <;> rfl
  have hS2 : 12 ≤ S2.length := by
    apply span_full_12_le_length S2 v
      (fun p t => (u t ⟨p.val / 4, by omega⟩ ^^ u t ⟨3 + p.val / 4, by omega⟩) && w t ⟨p.val % 4, by omega⟩)
    intro p q
    have hmat0 := hsch ⟨p.val / 4, by omega⟩ q ⟨p.val % 4, by omega⟩
    have hmat1 := hsch ⟨3 + p.val / 4, by omega⟩ q ⟨p.val % 4, by omega⟩
    rw [hT0_all p q] at hmat0; rw [hT1z_all p q] at hmat1
    have hcomb : lx (List.finRange r) (fun t =>
        (u t ⟨p.val / 4, by omega⟩ ^^ u t ⟨3 + p.val / 4, by omega⟩) && v t q && w t ⟨p.val % 4, by omega⟩) =
        decide (p = q) := by
      have hxor : (decide (p = q) ^^ false) = decide (p = q) := Bool.xor_false _
      rw [← hxor, ← hmat0, ← hmat1, ← MatMulKernel.lx_xor]
      apply lx_congr; intro t _
      cases u t ⟨p.val / 4, by omega⟩ <;> cases u t ⟨3 + p.val / 4, by omega⟩ <;>
      cases v t q <;> cases w t ⟨p.val % 4, by omega⟩ <;> rfl
    rw [← hcomb]
    have hfilt : lx S2 (fun t => ((u t ⟨p.val / 4, by omega⟩ ^^ u t ⟨3 + p.val / 4, by omega⟩) && w t ⟨p.val % 4, by omega⟩) && v t q) =
        lx (List.finRange r) (fun t => a2 t && (((u t ⟨p.val / 4, by omega⟩ ^^ u t ⟨3 + p.val / 4, by omega⟩) && w t ⟨p.val % 4, by omega⟩) && v t q)) :=
      (lx_filter (List.finRange r) a2 _).symm
    rw [hfilt]
    apply lx_congr; intro t _
    cases hu : (u t ⟨p.val / 4, by omega⟩ ^^ u t ⟨3 + p.val / 4, by omega⟩)
    · simp
    · have ha : a2 t = true := List.any_eq_true.mpr ⟨⟨p.val / 4, by omega⟩, List.mem_finRange _, hu⟩
      rw [ha]; cases v t q <;> cases w t ⟨p.val % 4, by omega⟩ <;> rfl
  have hper : ∀ t : Fin r,
      (if a0 t then 1 else 0) + (if a1 t then 1 else 0) + (if a2 t then 1 else 0) ≤ 2 := by
    intro t
    rcases hrk1 t with h0 | h1 | h2
    · have hf : a0 t = false := Bool.eq_false_iff.mpr (fun h => by
        rcases List.any_eq_true.mp h with ⟨j, _, hj⟩; rw [h0 j] at hj; exact Bool.noConfusion hj)
      rw [hf]; cases a1 t <;> cases a2 t <;> decide
    · have hf : a1 t = false := Bool.eq_false_iff.mpr (fun h => by
        rcases List.any_eq_true.mp h with ⟨j, _, hj⟩; rw [h1 j] at hj; exact Bool.noConfusion hj)
      rw [hf]; cases a0 t <;> cases a2 t <;> decide
    · have hf : a2 t = false := Bool.eq_false_iff.mpr (fun h => by
        rcases List.any_eq_true.mp h with ⟨j, _, hj⟩; rw [h2 j, Bool.xor_self] at hj; exact Bool.noConfusion hj)
      rw [hf]; cases a0 t <;> cases a1 t <;> decide
  have hsum_le : S0.length + S1.length + S2.length ≤ 2 * r := by
    rw [length_filter_eq_sum, length_filter_eq_sum, length_filter_eq_sum,
        ← sum_map_add, ← sum_map_add]
    have hmono : ∀ (l : List (Fin r)) (f g : Fin r → Nat), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g h
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have := h x (List.mem_cons_self ..)
        have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        omega
    have hle := hmono (List.finRange r)
      (fun t => (if a0 t then 1 else 0) + (if a1 t then 1 else 0) + (if a2 t then 1 else 0))
      (fun _ => 2)
      (fun t _ => hper t)
    rw [sum_map_const, List.length_finRange] at hle
    exact hle
  omega

end GroupAlgebraLadder

#print axioms GroupAlgebraLadder.ideal_ladder_f2_bound
#print axioms GroupAlgebraLadder.GroupQ8_F2_ge_18
#print axioms GroupAlgebraLadder.GroupD4_F2_ge_17
#print axioms GroupAlgebraLadder.GroupQ8_r20_exists
#print axioms GroupAlgebraLadder.GroupD4_r20_exists
#print axioms GroupAlgebraLadder.MatMul234_F2_rk1_only_ge_18
