import Meaning
import Spec
import CoreLemmas
import F3Meaning
import F3Lemma23
import BilinearGeneralizations
import F3AlgebraCascade

/-!
# Matroid-Union Direct-Sum Additivity and Exact CRT Reductions (`DirectSumMatroid.lean`)

Zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`.
Proves in the pure Lean 4.36.0 kernel (axioms strictly `[propext, Classical.choice, Quot.sound]`):

1. **Exact `+3` Direct-Sum Additivity for `F_9` (`F_3`) and `T_2` (`F_2`)**:
   - `F3_direct_sum_F9_add3`: for ANY `F_3` tensor `T`, `rk_{F_3}(T ⊕ F_9) ≥ rk_{F_3}(T) + 3`
     (upgrading Wave-2's `+2` drop to the sharp `+3` exact additivity!).
   - `F3_Cneg10_drop3_Cneg8`: `rk_{F_3}(Cneg_{10}) ≥ rk_{F_3}(Cneg_8) + 3`!
   - `F2_direct_sum_T2_add3`: for ANY `F_2` tensor `T`, `rk_{F_2}(T ⊕ T_2) ≥ rk_{F_2}(T) + 3`!
   - `tensor_iso_F2_C10` & `F2_C10_drop3_F16y2`: explicit CRT isomorphism
     `F_2[x]/(x^10 - 1) ≅ F_{16}[y]/(y^2) ⊕ T_2`, giving `rk_{F_2}(C_{10}) ≥ rk_{F_2}(F_{16}[y]/(y^2)) + 3`!

2. **Edmonds' Matroid-Union Theorem for Two Linear Matroids over `F_3` (`matroid_union_F3`)**:
   Constructive shortest-augmenting-path proof (zero Mathlib) for arbitrary finite vector families
   `U, V : Fin s → Fin d → F3`: given a maximum-size disjoint independent pair `(I, J)`,
   there exists `Y : List (Fin s)` (`Y.Nodup`) such that `U|_Y ⊆ span(U|_{I ∩ Y})`,
   `V|_Y ⊆ span(V|_{J ∩ Y})`, and `|I| + |J| = |I ∩ Y| + |J ∩ Y| + (s - |Y|)`.

3. **Direct-Sum `+8` Theorem for `F_{81}` over `F_3` & Cascading Polynomial Lower Bounds**:
   - `F3_direct_sum_F81_add8`: assuming `rk_{F_3}(F_{81}) ≥ 9`, for ANY `F_3` tensor `T`,
     `rk_{F_3}(T ⊕ F_{81}) ≥ rk_{F_3}(T) + 8`!
   - `tensor_iso_Cneg8_F81`: explicit 3-step CRT isomorphism `F_3[x]/(x^8 + 1) ≅ F_{81} ⊕ F_{81}`!
   - `F3_Cneg8_ge_17_of_F81_ge_9`: `rk_{F_3}(F_{81}) ≥ 9 → rk_{F_3}(Cneg_8) ≥ 17` (`[16,18] → [17,18]`)!
   - `F3_C10_ge_19_of_F81_ge_9`: `rk_{F_3}(F_{81}) ≥ 9 → rk_{F_3}(C_{10}) ≥ 19` (`[18,20] → [19,20]`)!
   - `F3_Cneg10_ge_20_of_F81_ge_9`: `rk_{F_3}(F_{81}) ≥ 9 → rk_{F_3}(Cneg_{10}) ≥ 20` (`[18,21] → [20,21]`, +2 jump!)!
-/

open Meaning

namespace F2Schemata

/-! ### 1. Generic `F_3` and `F_2` Tensor Definitions & Scheme Helpers -/

/-- `F_81 = F_3[z]/(z^4 + z^2 + 2)` multiplication tensor (`z^4 = 2z^2 + 1`), matching `Field_F81_F3_r9.json`. -/
def F81Tensor : Fin 4 → Fin 4 → Fin 4 → F3 :=
  fun i j k =>
    match i.val + j.val, k.val with
    | 0, 0 => f3One
    | 1, 1 => f3One
    | 2, 2 => f3One
    | 3, 3 => f3One
    | 4, 0 => f3One
    | 4, 2 => f3Two
    | 5, 1 => f3One
    | 5, 3 => f3Two
    | 6, 0 => f3Two
    | 6, 2 => f3Two
    | _, _ => f3Zero

/-- Direct sum `T1 ⊕ T2` of two `F_2` tensors. -/
def DirectSumF2 {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool) :
    Fin (na1 + na2) → Fin (nb1 + nb2) → Fin (nc1 + nc2) → Bool :=
  fun i j k =>
    if hi : i.val < na1 then
      if hj : j.val < nb1 then
        if hk : k.val < nc1 then
          T1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
        else false
      else false
    else
      if hj : j.val < nb1 then false
      else if hk : k.val < nc1 then false
      else T2 ⟨i.val - na1, by omega⟩ ⟨j.val - nb1, by omega⟩ ⟨k.val - nc1, by omega⟩

/-- Multiplication in `F_{16} = F_2[w]/(w^4 + w + 1)` on 4-bit integers. -/
def mulF16Nat (a b : Nat) : Nat :=
  let r0 := (if a % 2 = 1 then b else 0) ^^^
            (if (a / 2) % 2 = 1 then b * 2 else 0) ^^^
            (if (a / 4) % 2 = 1 then b * 4 else 0) ^^^
            (if (a / 8) % 2 = 1 then b * 8 else 0)
  let r1 := if (r0 / 64) % 2 = 1 then r0 ^^^ (19 * 4) else r0
  let r2 := if (r1 / 32) % 2 = 1 then r1 ^^^ (19 * 2) else r1
  if (r2 / 16) % 2 = 1 then r2 ^^^ 19 else r2

/-- Tangent algebra `F_{16}[y]/(y^2)` multiplication tensor (8×8×8 over `F_2`). -/
def F16y2Tensor : Fin 8 → Fin 8 → Fin 8 → Bool :=
  fun i j k =>
    let a0 := if i.val < 4 then 1 <<< i.val else 0
    let a1 := if i.val < 4 then 0 else 1 <<< (i.val - 4)
    let b0 := if j.val < 4 then 1 <<< j.val else 0
    let b1 := if j.val < 4 then 0 else 1 <<< (j.val - 4)
    let c0 := mulF16Nat a0 b0
    let c1 := (mulF16Nat a0 b1) ^^^ (mulF16Nat a1 b0)
    if k.val < 4 then ((c0 / (1 <<< k.val)) % 2) == 1
    else ((c1 / (1 <<< (k.val - 4))) % 2) == 1

/-- `F_2` 3-step factored tensor contraction (O(n^4) kernel work instead of O(n^6)). -/
theorem transformTensor_of_steps {na nb nc na' nb' nc' : Nat}
    {T_src : Fin na → Fin nb → Fin nc → Bool}
    {T_dst : Fin na' → Fin nb' → Fin nc' → Bool}
    {A : Fin na' → Fin na → Bool} {B : Fin nb' → Fin nb → Bool} {C : Fin nc' → Fin nc → Bool}
    {M1 : Fin na' → Fin nb → Fin nc → Bool}
    {M2 : Fin na' → Fin nb' → Fin nc → Bool}
    (h1 : ∀ i' j k, lx (List.finRange na) (fun i => A i' i && T_src i j k) = M1 i' j k)
    (h2 : ∀ i' j' k, lx (List.finRange nb) (fun j => B j' j && M1 i' j k) = M2 i' j' k)
    (h3 : ∀ i' j' k', lx (List.finRange nc) (fun k => C k' k && M2 i' j' k) = T_dst i' j' k') :
    ∀ i' j' k', transformTensor T_src A B C i' j' k' = T_dst i' j' k' := by
  intro i' j' k'
  unfold transformTensor
  have step_in : ∀ i j,
      lx (List.finRange nc) (fun k => A i' i && B j' j && C k' k && T_src i j k) =
      lx (List.finRange nc) (fun k => C k' k && (B j' j && (A i' i && T_src i j k))) := by
    intro i j; apply lx_congr; intro k _
    cases A i' i <;> cases B j' j <;> cases C k' k <;> cases T_src i j k <;> rfl
  simp only [step_in]
  have sw1 : ∀ i,
      lx (List.finRange nb) (fun j => lx (List.finRange nc) (fun k => C k' k && (B j' j && (A i' i && T_src i j k)))) =
      lx (List.finRange nc) (fun k => lx (List.finRange nb) (fun j => C k' k && (B j' j && (A i' i && T_src i j k)))) :=
    fun i => lx_comm (List.finRange nb) (List.finRange nc) _
  simp only [sw1]
  rw [lx_comm (List.finRange na) (List.finRange nc), ← h3 i' j' k']
  apply lx_congr; intro k _
  rw [lx_comm (List.finRange na) (List.finRange nb), ← h2 i' j' k, lx_and_left]
  apply lx_congr; intro j _
  rw [← h1 i' j k, lx_and_left, lx_and_left]

/-! ### 2. General Linear-List Subset-Scheme & Reindexing Infrastructure (`F_3` and `F_2`) -/

private theorem sumF3_nil {α : Type} (f : α → F3) : sumF3 [] f = f3Zero := rfl

private theorem sumF3_finRange_eq {a b : Nat} (he : a = b) (f : Fin b → F3) :
    sumF3 (List.finRange a) (fun idx => f ⟨idx.val, by omega⟩) = sumF3 (List.finRange b) f := by
  subst he; rfl

private theorem f3_bne_zero_of_ne (x : F3) (h : x ≠ f3Zero) : (x != f3Zero) = true := by
  have hk : ∀ y : F3, y ≠ f3Zero → (y != f3Zero) = true := by decide
  exact hk x h

private theorem f3_ne_zero_neg (x : F3) (h : x ≠ f3Zero) : f3Neg x ≠ f3Zero := by
  have hk : ∀ y : F3, y ≠ f3Zero → f3Neg y ≠ f3Zero := by decide
  exact hk x h

private theorem f3_mul_neg_self (x : F3) (h : x ≠ f3Zero) : f3Mul (f3Neg x) x = f3Two := by
  have hk : ∀ y : F3, y ≠ f3Zero → f3Mul (f3Neg y) y = f3Two := by decide
  exact hk x h

private theorem f3_det_rank1 (c v0 v1 w0 w1 : F3) :
    f3Add (f3Mul (f3Mul c (f3Mul v0 w0)) (f3Mul c (f3Mul v1 w1)))
          (f3Neg (f3Mul (f3Mul c (f3Mul v0 w1)) (f3Mul c (f3Mul v1 w0)))) = f3Zero := by
  have h1 : f3Mul (f3Mul c (f3Mul v0 w0)) (f3Mul c (f3Mul v1 w1)) =
            f3Mul (f3Mul c (f3Mul v0 w1)) (f3Mul c (f3Mul v1 w0)) := by
    have ha : ∀ x y z t : F3, f3Mul (f3Mul x y) (f3Mul z t) = f3Mul (f3Mul x z) (f3Mul y t) := by decide
    rw [ha c (f3Mul v0 w0) c (f3Mul v1 w1), ha c (f3Mul v0 w1) c (f3Mul v1 w0),
        ha v0 w0 v1 w1, ha v0 w1 v1 w0, f3Mul_comm w0 w1]
  rw [h1, f3Add_neg_self]

private theorem sumF3_singleton {α : Type} (x : α) (f : α → F3) : sumF3 [x] f = f x := by
  change f3Add (f x) f3Zero = f x; exact f3Add_zero_right _

private theorem det2_list_ge2 {α : Type} (c v0 v1 w0 w1 : α → F3) (L : List α)
    (h : f3Add (f3Mul (sumF3 L (fun t => f3Mul (c t) (f3Mul (v0 t) (w0 t))))
                      (sumF3 L (fun t => f3Mul (c t) (f3Mul (v1 t) (w1 t)))))
               (f3Neg (f3Mul (sumF3 L (fun t => f3Mul (c t) (f3Mul (v0 t) (w1 t))))
                             (sumF3 L (fun t => f3Mul (c t) (f3Mul (v1 t) (w0 t)))))) ≠ f3Zero) :
    2 ≤ L.length := by
  cases L with
  | nil =>
    rw [sumF3_nil, sumF3_nil, sumF3_nil, sumF3_nil] at h
    exact False.elim (h (by decide))
  | cons t rest =>
    cases rest with
    | nil =>
      rw [sumF3_singleton, sumF3_singleton, sumF3_singleton, sumF3_singleton] at h
      exact False.elim (h (f3_det_rank1 (c t) (v0 t) (v1 t) (w0 t) (w1 t)))
    | cons _ _ => simp

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hf _ _ heq)) h

private theorem f3_cramer_1 (a b c d x y : F3)
    (hdet : f3Add (f3Mul a d) (f3Neg (f3Mul b c)) ≠ f3Zero) :
    f3Add x (f3Add (f3Mul (f3Mul (f3Add (f3Mul a d) (f3Neg (f3Mul b c)))
                                 (f3Add (f3Mul (f3Neg x) d) (f3Neg (f3Mul (f3Neg y) b)))) a)
                   (f3Mul (f3Mul (f3Add (f3Mul a d) (f3Neg (f3Mul b c)))
                                 (f3Add (f3Mul a (f3Neg y)) (f3Neg (f3Mul c (f3Neg x))))) b)) = f3Zero := by
  let det := f3Add (f3Mul a d) (f3Neg (f3Mul b c))
  have hsq : f3Mul det det = f3One := by
    have hk : ∀ u : F3, u ≠ f3Zero → f3Mul u u = f3One := by decide
    exact hk det hdet
  have hexp :
      f3Add (f3Mul (f3Mul det (f3Add (f3Mul (f3Neg x) d) (f3Neg (f3Mul (f3Neg y) b)))) a)
            (f3Mul (f3Mul det (f3Add (f3Mul a (f3Neg y)) (f3Neg (f3Mul c (f3Neg x))))) b) =
      f3Mul det (f3Mul det (f3Neg x)) := by
    have hfac : ∀ u p q r s : F3,
        f3Add (f3Mul (f3Mul u p) q) (f3Mul (f3Mul u r) s) = f3Mul u (f3Add (f3Mul p q) (f3Mul r s)) := by decide
    rw [hfac]
    congr 1
    -- Show ( (-x)*d - (-y)*b )*a + ( a*(-y) - c*(-x) )*b = (a*d - b*c)*(-x)
    have h1 : ∀ p q r : F3, f3Mul (f3Add p (f3Neg q)) r = f3Add (f3Mul p r) (f3Neg (f3Mul q r)) := by decide
    rw [h1, h1]
    have hmid : f3Mul (f3Mul (f3Neg y) b) a = f3Mul (f3Mul a (f3Neg y)) b := by
      have hk : ∀ u v w : F3, f3Mul (f3Mul u v) w = f3Mul (f3Mul w u) v := by decide
      exact hk _ _ _
    rw [hmid]
    have hcan : ∀ p q r : F3, f3Add (f3Add p (f3Neg q)) (f3Add q (f3Neg r)) = f3Add p (f3Neg r) := by decide
    rw [hcan]
    have h2 : f3Mul (f3Mul (f3Neg x) d) a = f3Mul (f3Mul a d) (f3Neg x) := by
      have hk : ∀ u v w : F3, f3Mul (f3Mul u v) w = f3Mul (f3Mul w v) u := by decide
      exact hk _ _ _
    have h3 : f3Mul (f3Mul c (f3Neg x)) b = f3Mul (f3Mul b c) (f3Neg x) := by
      have hk : ∀ u v w : F3, f3Mul (f3Mul u v) w = f3Mul (f3Mul w u) v := by decide
      exact hk _ _ _
    rw [h2, h3, ← h1]
  change f3Add x (f3Add (f3Mul (f3Mul det _) a) (f3Mul (f3Mul det _) b)) = f3Zero
  rw [hexp, ← f3Mul_assoc, hsq, f3Mul_one_left, f3Add_neg_self]

private theorem f3_cramer_2 (a b c d x y : F3)
    (hdet : f3Add (f3Mul a d) (f3Neg (f3Mul b c)) ≠ f3Zero) :
    f3Add y (f3Add (f3Mul (f3Mul (f3Add (f3Mul a d) (f3Neg (f3Mul b c)))
                                 (f3Add (f3Mul (f3Neg x) d) (f3Neg (f3Mul (f3Neg y) b)))) c)
                   (f3Mul (f3Mul (f3Add (f3Mul a d) (f3Neg (f3Mul b c)))
                                 (f3Add (f3Mul a (f3Neg y)) (f3Neg (f3Mul c (f3Neg x))))) d)) = f3Zero := by
  let det := f3Add (f3Mul a d) (f3Neg (f3Mul b c))
  have hsq : f3Mul det det = f3One := by
    have hk : ∀ u : F3, u ≠ f3Zero → f3Mul u u = f3One := by decide
    exact hk det hdet
  have hexp :
      f3Add (f3Mul (f3Mul det (f3Add (f3Mul (f3Neg x) d) (f3Neg (f3Mul (f3Neg y) b)))) c)
            (f3Mul (f3Mul det (f3Add (f3Mul a (f3Neg y)) (f3Neg (f3Mul c (f3Neg x))))) d) =
      f3Mul det (f3Mul det (f3Neg y)) := by
    have hfac : ∀ u p q r s : F3,
        f3Add (f3Mul (f3Mul u p) q) (f3Mul (f3Mul u r) s) = f3Mul u (f3Add (f3Mul p q) (f3Mul r s)) := by decide
    rw [hfac]
    congr 1
    have h1 : ∀ p q r : F3, f3Mul (f3Add p (f3Neg q)) r = f3Add (f3Mul p r) (f3Neg (f3Mul q r)) := by decide
    rw [h1, h1]
    have hmid : f3Mul (f3Mul (f3Neg x) d) c = f3Mul (f3Mul c (f3Neg x)) d := by
      have hk : ∀ u v w : F3, f3Mul (f3Mul u v) w = f3Mul (f3Mul w u) v := by decide
      exact hk _ _ _
    rw [hmid]
    have hcan : ∀ p q r : F3, f3Add (f3Add p (f3Neg q)) (f3Add r (f3Neg p)) = f3Add r (f3Neg q) := by decide
    rw [hcan]
    have h2 : f3Mul (f3Mul a (f3Neg y)) d = f3Mul (f3Mul a d) (f3Neg y) := by
      have hk : ∀ u v w : F3, f3Mul (f3Mul u v) w = f3Mul (f3Mul u w) v := by decide
      exact hk _ _ _
    have h3 : f3Mul (f3Mul (f3Neg y) b) c = f3Mul (f3Mul b c) (f3Neg y) := by
      have hk : ∀ u v w : F3, f3Mul (f3Mul u v) w = f3Mul (f3Mul v w) u := by decide
      exact hk _ _ _
    rw [h2, h3, ← h1]
  change f3Add y (f3Add (f3Mul (f3Mul det _) c) (f3Mul (f3Mul det _) d)) = f3Zero
  rw [hexp, ← f3Mul_assoc, hsq, f3Mul_one_left, f3Add_neg_self]

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  have hgen : ∀ n, (∃ k ≤ n, P k) → ∃ m ≤ n, P m ∧ ∀ k < m, ¬ P k := by
    intro n
    induction n with
    | zero =>
      intro ⟨k, hk, hpk⟩
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨0, Nat.le_refl 0, hpk, fun j hj => by omega⟩
    | succ n ih =>
      intro hex
      by_cases hlt : ∃ k ≤ n, P k
      · obtain ⟨m, hmn, hpm, hmin⟩ := ih hlt
        exact ⟨m, by omega, hpm, hmin⟩
      · obtain ⟨k, hk, hpk⟩ := hex
        have hkeq : k = n + 1 := by
          apply Classical.byContradiction; intro hne
          exact hlt ⟨k, by omega, hpk⟩
        subst hkeq
        exact ⟨n + 1, Nat.le_refl _, hpk, fun j hj hpj => hlt ⟨j, by omega, hpj⟩⟩
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, _, hpm, hmin⟩ := hgen n ⟨n, Nat.le_refl n, hn⟩
  exact ⟨m, hpm, hmin⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro l2 hnd hsub
    have ha2 : a ∈ l2 := hsub a (by simp)
    have hna : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht_sub : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h => hna (by subst h; exact hx))).mpr (hsub x (by simp [hx]))
    have hle := ih (l2.erase a) (List.nodup_cons.mp hnd).2 ht_sub
    have hpos := List.length_pos_of_mem ha2
    rw [List.length_erase_of_mem ha2] at hle
    simp only [List.length_cons]; omega

private theorem nodup_iff_inj_getElem {α : Type} :
    ∀ (l : List α), l.Nodup ↔ ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
  intro l
  induction l with
  | nil =>
    constructor
    · intro _ i _ hi; simp at hi
    · intro _; exact List.nodup_nil
  | cons a t ih =>
    constructor
    · intro hnd i j hi hj heq
      have hna := (List.nodup_cons.mp hnd).1
      have hndt := (List.nodup_cons.mp hnd).2
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          have hj' : j' < t.length := by simp at hj; omega
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact False.elim (hna (heq ▸ List.getElem_mem hj'))
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < t.length := by simp at hi; omega
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact False.elim (hna (heq.symm ▸ List.getElem_mem hi'))
        | succ j' =>
          have hi' : i' < t.length := by simp at hi; omega
          have hj' : j' < t.length := by simp at hj; omega
          simp only [List.getElem_cons_succ] at heq
          exact congrArg Nat.succ ((ih.mp hndt) i' j' hi' hj' heq)
    · intro hinj
      apply List.nodup_cons.mpr
      constructor
      · intro ha
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ha
        have h0 := hinj 0 (k + 1) (by simp) (by simp [hk]) (by simpa using hget.symm)
        omega
      · apply ih.mpr
        intro i j hi hj heq
        have h := hinj (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by simpa using heq)
        omega

private theorem pairwise_lt_range : ∀ n : Nat, (List.range n).Pairwise (· < ·) := by
  intro n
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ]
    apply List.pairwise_append.mpr
    refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

private theorem list_idxOf_getElem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.Nodup → ∀ (i : Nat) (hi : i < l.length), l.idxOf l[i] = i := by
  intro l
  induction l with
  | nil => intro _ i hi; simp at hi
  | cons a t ih =>
    intro hnd i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.idxOf_cons, beq_self_eq_true, ↓reduceIte]
    | succ k =>
      have hk : k < t.length := by simp at hi; omega
      have hne : (a == t[k]) = false := by
        cases hb : (a == t[k])
        · rfl
        · exfalso; exact (List.nodup_cons.mp hnd).1 ((beq_iff_eq.mp hb) ▸ List.getElem_mem hk)
      simp only [List.getElem_cons_succ, List.idxOf_cons, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih (List.nodup_cons.mp hnd).2 k hk]

private theorem sumF3_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → F3) :
    sumF3 l f = f3Add (sumF3 (l.filter p) f) (sumF3 (l.filter (fun x => !p x)) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.not_false, Bool.false_eq_true, ↓reduceIte, sumF3]
      rw [ih]
      have hcomm : ∀ x y z : F3, f3Add x (f3Add y z) = f3Add y (f3Add x z) := by decide
      exact hcomm (f a) _ _
    · simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sumF3]
      rw [ih, f3Add_assoc]

private theorem sumF3_zero_of_all {α : Type} (l : List α) (f : α → F3)
    (hz : ∀ x ∈ l, f x = f3Zero) : sumF3 l f = f3Zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumF3, hz a (by simp), f3Add_zero_left]
    exact ih (fun x hx => hz x (by simp [hx]))

private theorem sumF3_of_list_fin {α : Type} (L : List α) (g : α → F3) :
    sumF3 (List.finRange L.length) (fun idx => g (L.get idx)) = sumF3 L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have hfr : List.finRange (t.length + 1) =
        (0 : Fin (t.length + 1)) :: (List.finRange t.length).map Fin.succ := List.finRange_succ
    simp only [List.length_cons, hfr, sumF3, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
    congr 1
    have hmap : ∀ (xs : List (Fin t.length)) (h : Fin t.length → F3),
        sumF3 (xs.map Fin.succ) (fun idx => g ((a :: t)[idx.val])) =
        sumF3 xs (fun idx => g (t[idx.val])) := by
      intro xs _; induction xs with
      | nil => rfl
      | cons x ys ihy => simp only [List.map_cons, sumF3, Fin.val_succ, List.getElem_cons_succ, ihy]
    rw [hmap (List.finRange t.length) (fun idx => g (t[idx.val]))]
    simpa [List.get_eq_getElem] using ih

private theorem lx_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → Bool) :
    lx l f = xor (lx (l.filter p) f) (lx (l.filter (fun x => !p x)) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.not_false, Bool.false_eq_true, ↓reduceIte, lx]
      rw [ih]
      cases f a <;> cases lx (t.filter p) f <;> cases lx (t.filter (fun x => !p x)) f <;> rfl
    · simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lx]
      rw [ih]
      cases f a <;> cases lx (t.filter p) f <;> cases lx (t.filter (fun x => !p x)) f <;> rfl

private theorem lx_zero_of_all {α : Type} (l : List α) (f : α → Bool)
    (hz : ∀ x ∈ l, f x = false) : lx l f = false := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [lx, hz a (by simp), Bool.false_xor]
    exact ih (fun x hx => hz x (by simp [hx]))

private theorem lx_of_list_fin {α : Type} (L : List α) (g : α → Bool) :
    lx (List.finRange L.length) (fun idx => g (L.get idx)) = lx L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have hfr : List.finRange (t.length + 1) =
        (0 : Fin (t.length + 1)) :: (List.finRange t.length).map Fin.succ := List.finRange_succ
    simp only [List.length_cons, hfr, lx, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
    congr 1
    have hmap : ∀ (xs : List (Fin t.length)),
        lx (xs.map Fin.succ) (fun idx => g ((a :: t)[idx.val])) =
        lx xs (fun idx => g (t[idx.val])) := by
      intro xs; induction xs with
      | nil => rfl
      | cons x ys ihy => simp only [List.map_cons, lx, Fin.val_succ, List.getElem_cons_succ, ihy]
    rw [hmap (List.finRange t.length)]
    simpa [List.get_eq_getElem] using ih

private theorem filter_split_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hpa : p a <;> simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem filter_sublist_nodup {α : Type} {l : List α} (hnd : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup := hnd.filter p

/-- A `DirectSumF3 T K` scheme whose dropped terms vanish on `T` reduces to a scheme on the kept list `L`. -/
private theorem directSumF3_scheme_on_list {na nb nc ka kb kc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {K : Fin ka → Fin kb → Fin kc → F3}
    {u : Fin r → Fin (na + ka) → F3}
    {v : Fin r → Fin (nb + kb) → F3}
    {w : Fin r → Fin (nc + kc) → F3}
    (h : IsScheme3F3 (DirectSumF3 T K) r u v w)
    (L : List (Fin r)) (hnd : L.Nodup)
    (A : Fin na → Fin ka → F3) (B : Fin nb → Fin kb → F3)
    (hvanish : ∀ t : Fin r, t ∉ L → ∀ (i : Fin na) (j : Fin nb) (k : Fin nc),
      f3Mul (f3Mul
        (f3Add (u t ⟨i.val, by omega⟩) (sumF3 (List.finRange ka) (fun p => f3Mul (A i p) (u t ⟨na + p.val, by omega⟩))))
        (f3Add (v t ⟨j.val, by omega⟩) (sumF3 (List.finRange kb) (fun q => f3Mul (B j q) (v t ⟨nb + q.val, by omega⟩)))))
        (w t ⟨k.val, by omega⟩) = f3Zero) :
    ∃ (u' : Fin L.length → Fin na → F3) (v' : Fin L.length → Fin nb → F3) (w' : Fin L.length → Fin nc → F3),
      IsScheme3F3 T L.length u' v' w' := by
  let uFull : Fin r → Fin na → F3 := fun t i =>
    f3Add (u t ⟨i.val, by omega⟩) (sumF3 (List.finRange ka) (fun p => f3Mul (A i p) (u t ⟨na + p.val, by omega⟩)))
  let vFull : Fin r → Fin nb → F3 := fun t j =>
    f3Add (v t ⟨j.val, by omega⟩) (sumF3 (List.finRange kb) (fun q => f3Mul (B j q) (v t ⟨nb + q.val, by omega⟩)))
  have hfull : ∀ (i : Fin na) (j : Fin nb) (k : Fin nc),
      sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (uFull t i) (vFull t j)) (w t ⟨k.val, by omega⟩)) = T i j k := by
    intro i j k
    have hTij : sumF3 (List.finRange r)
        (fun t => f3Mul (f3Mul (u t ⟨i.val, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)) = T i j k := by
      have hi := h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
      simp only [DirectSumF3, i.isLt, j.isLt, k.isLt, ↓reduceDIte] at hi; exact hi
    have h0a : ∀ (p : Fin ka) (j' : Fin (nb + kb)),
        sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u t ⟨na + p.val, by omega⟩) (v t j')) (w t ⟨k.val, by omega⟩)) = f3Zero := by
      intro p j'
      have hi := h ⟨na + p.val, by omega⟩ j' ⟨k.val, by omega⟩
      have hna : ¬ (na + p.val < na) := by omega
      simp only [DirectSumF3, hna, k.isLt, ↓reduceDIte] at hi
      by_cases hjb : j'.val < nb
      · simp only [hjb, ↓reduceDIte] at hi; exact hi
      · simp only [hjb, ↓reduceDIte] at hi; exact hi
    have h0b : ∀ (i' : Fin (na + ka)) (q : Fin kb),
        sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u t i') (v t ⟨nb + q.val, by omega⟩)) (w t ⟨k.val, by omega⟩)) = f3Zero := by
      intro i' q
      have hi := h i' ⟨nb + q.val, by omega⟩ ⟨k.val, by omega⟩
      have hnb : ¬ (nb + q.val < nb) := by omega
      simp only [DirectSumF3, hnb, k.isLt, ↓reduceDIte] at hi
      by_cases hia : i'.val < na
      · simp only [hia, ↓reduceDIte] at hi; exact hi
      · simp only [hia, ↓reduceDIte] at hi; exact hi
    -- Expand uFull * vFull * w into 4 sums: (u*v)*w + (u*sum B*v2)*w + (sum A*u2 * v)*w + (sum A*u2 * sum B*v2)*w
    have hexp : ∀ t : Fin r,
        f3Mul (f3Mul (uFull t i) (vFull t j)) (w t ⟨k.val, by omega⟩) =
        f3Add
          (f3Add
            (f3Mul (f3Mul (u t ⟨i.val, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩))
            (sumF3 (List.finRange kb) (fun q => f3Mul (B j q) (f3Mul (f3Mul (u t ⟨i.val, by omega⟩) (v t ⟨nb + q.val, by omega⟩)) (w t ⟨k.val, by omega⟩)))))
          (f3Add
            (sumF3 (List.finRange ka) (fun p => f3Mul (A i p) (f3Mul (f3Mul (u t ⟨na + p.val, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩))))
            (sumF3 (List.finRange ka) (fun p => sumF3 (List.finRange kb) (fun q =>
              f3Mul (f3Mul (A i p) (B j q)) (f3Mul (f3Mul (u t ⟨na + p.val, by omega⟩) (v t ⟨nb + q.val, by omega⟩)) (w t ⟨k.val, by omega⟩)))))) := by
      intro t
      dsimp only [uFull, vFull]
      rw [f3Mul_add_right, f3Mul_add_left, f3Mul_add_left, f3Mul_add_right, f3Mul_add_right, f3Mul_add_right]
      congr 1
      · congr 1
        rw [sumF3_mul_left, sumF3_mul_right]
        apply sumF3_congr; intro q _
        have hm : ∀ a b c d : F3, f3Mul (f3Mul a (f3Mul b c)) d = f3Mul b (f3Mul (f3Mul a c) d) := by decide
        exact hm _ _ _ _
      · congr 1
        · rw [sumF3_mul_right, sumF3_mul_right]
          apply sumF3_congr; intro p _
          have hm : ∀ a b c d : F3, f3Mul (f3Mul (f3Mul a b) c) d = f3Mul a (f3Mul (f3Mul b c) d) := by decide
          exact hm _ _ _ _
        · rw [sumF3_mul_right, sumF3_mul_right]
          apply sumF3_congr; intro p _
          rw [sumF3_mul_left, sumF3_mul_right]
          apply sumF3_congr; intro q _
          have hm : ∀ a b c d e : F3, f3Mul (f3Mul (f3Mul a b) (f3Mul c d)) e = f3Mul (f3Mul a c) (f3Mul (f3Mul b d) e) := by decide
          exact hm _ _ _ _ _
    simp only [hexp, sumF3_add]
    rw [hTij]
    have hs1 : sumF3 (List.finRange r) (fun t => sumF3 (List.finRange kb) (fun q =>
        f3Mul (B j q) (f3Mul (f3Mul (u t ⟨i.val, by omega⟩) (v t ⟨nb + q.val, by omega⟩)) (w t ⟨k.val, by omega⟩)))) = f3Zero := by
      rw [sumF3_comm]
      apply sumF3_zero_of_all; intro q _
      rw [← sumF3_mul_left, h0b ⟨i.val, by omega⟩ q, f3Mul_zero_right]
    have hs2 : sumF3 (List.finRange r) (fun t => sumF3 (List.finRange ka) (fun p =>
        f3Mul (A i p) (f3Mul (f3Mul (u t ⟨na + p.val, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)))) = f3Zero := by
      rw [sumF3_comm]
      apply sumF3_zero_of_all; intro p _
      rw [← sumF3_mul_left, h0a p ⟨j.val, by omega⟩, f3Mul_zero_right]
    have hs3 : sumF3 (List.finRange r) (fun t => sumF3 (List.finRange ka) (fun p => sumF3 (List.finRange kb) (fun q =>
        f3Mul (f3Mul (A i p) (B j q)) (f3Mul (f3Mul (u t ⟨na + p.val, by omega⟩) (v t ⟨nb + q.val, by omega⟩)) (w t ⟨k.val, by omega⟩))))) = f3Zero := by
      rw [sumF3_comm]
      apply sumF3_zero_of_all; intro p _
      rw [sumF3_comm]
      apply sumF3_zero_of_all; intro q _
      rw [← sumF3_mul_left, h0a p ⟨nb + q.val, by omega⟩, f3Mul_zero_right]
    rw [hs1, hs2, hs3, f3Add_zero_right, f3Add_zero_right, f3Add_zero_right]
  refine ⟨fun idx => uFull (L.get idx), fun idx => vFull (L.get idx),
          fun idx k => w (L.get idx) ⟨k.val, by omega⟩, ?_⟩
  intro i j k
  rw [sumF3_of_list_fin L (fun t => f3Mul (f3Mul (uFull t i) (vFull t j)) (w t ⟨k.val, by omega⟩))]
  rw [← hfull i j k]
  let p : Fin r → Bool := fun t => L.contains t
  rw [sumF3_filter_split (List.finRange r) p]
  have hzero : sumF3 ((List.finRange r).filter (fun t => !p t))
      (fun t => f3Mul (f3Mul (uFull t i) (vFull t j)) (w t ⟨k.val, by omega⟩)) = f3Zero := by
    apply sumF3_zero_of_all; intro t ht
    have hnot : t ∉ L := by
      have hp := (List.mem_filter.mp ht).2
      simp only [p, Bool.not_eq_true'] at hp
      intro hmem
      have hct : L.contains t = true := List.contains_iff_mem.mpr hmem
      rw [hct] at hp; exact Bool.noConfusion hp
    exact hvanish t hnot i j k
  rw [hzero, f3Add_zero_right]
  -- `L` is a permutation of `(List.finRange r).filter p`
  have hperm : L.Perm ((List.finRange r).filter p) := by
    apply (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange r).filter p)).mpr
    intro t
    simp only [List.mem_filter, List.mem_finRange, true_and, p, List.contains_iff_mem]
  exact sumF3_perm hperm _

/-- `F_2` version: a `DirectSumF2 T K` scheme whose dropped terms vanish on `T` reduces to `L`. -/
private theorem directSumF2_scheme_on_list {na nb nc ka kb kc r : Nat}
    {T : Fin na → Fin nb → Fin nc → Bool}
    {K : Fin ka → Fin kb → Fin kc → Bool}
    {u : Fin r → Fin (na + ka) → Bool}
    {v : Fin r → Fin (nb + kb) → Bool}
    {w : Fin r → Fin (nc + kc) → Bool}
    (h : IsScheme3 (DirectSumF2 T K) r u v w)
    (L : List (Fin r)) (hnd : L.Nodup)
    (A : Fin na → Fin ka → Bool) (B : Fin nb → Fin kb → Bool)
    (hvanish : ∀ t : Fin r, t ∉ L → ∀ (i : Fin na) (j : Fin nb) (k : Fin nc),
      (xor (u t ⟨i.val, by omega⟩) (lx (List.finRange ka) (fun p => A i p && u t ⟨na + p.val, by omega⟩)) &&
       xor (v t ⟨j.val, by omega⟩) (lx (List.finRange kb) (fun q => B j q && v t ⟨nb + q.val, by omega⟩)) &&
       w t ⟨k.val, by omega⟩) = false) :
    ∃ (u' : Fin L.length → Fin na → Bool) (v' : Fin L.length → Fin nb → Bool) (w' : Fin L.length → Fin nc → Bool),
      IsScheme3 T L.length u' v' w' := by
  let uFull : Fin r → Fin na → Bool := fun t i =>
    xor (u t ⟨i.val, by omega⟩) (lx (List.finRange ka) (fun p => A i p && u t ⟨na + p.val, by omega⟩))
  let vFull : Fin r → Fin nb → Bool := fun t j =>
    xor (v t ⟨j.val, by omega⟩) (lx (List.finRange kb) (fun q => B j q && v t ⟨nb + q.val, by omega⟩))
  have hfull : ∀ (i : Fin na) (j : Fin nb) (k : Fin nc),
      lx (List.finRange r) (fun t => uFull t i && vFull t j && w t ⟨k.val, by omega⟩) = T i j k := by
    intro i j k
    have hTij : lx (List.finRange r)
        (fun t => u t ⟨i.val, by omega⟩ && v t ⟨j.val, by omega⟩ && w t ⟨k.val, by omega⟩) = T i j k := by
      have hi := h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
      simp only [DirectSumF2, i.isLt, j.isLt, k.isLt, ↓reduceDIte] at hi; exact hi
    have h0a : ∀ (p : Fin ka) (j' : Fin (nb + kb)),
        lx (List.finRange r) (fun t => u t ⟨na + p.val, by omega⟩ && v t j' && w t ⟨k.val, by omega⟩) = false := by
      intro p j'
      have hi := h ⟨na + p.val, by omega⟩ j' ⟨k.val, by omega⟩
      have hna : ¬ (na + p.val < na) := by omega
      simp only [DirectSumF2, hna, k.isLt, ↓reduceDIte] at hi
      by_cases hjb : j'.val < nb <;> (simp only [hjb, ↓reduceDIte] at hi; exact hi)
    have h0b : ∀ (i' : Fin (na + ka)) (q : Fin kb),
        lx (List.finRange r) (fun t => u t i' && v t ⟨nb + q.val, by omega⟩ && w t ⟨k.val, by omega⟩) = false := by
      intro i' q
      have hi := h i' ⟨nb + q.val, by omega⟩ ⟨k.val, by omega⟩
      have hnb : ¬ (nb + q.val < nb) := by omega
      simp only [DirectSumF2, hnb, k.isLt, ↓reduceDIte] at hi
      by_cases hia : i'.val < na <;> (simp only [hia, ↓reduceDIte] at hi; exact hi)
    have hexp : ∀ t : Fin r,
        (uFull t i && vFull t j && w t ⟨k.val, by omega⟩) =
        xor
          (xor
            (u t ⟨i.val, by omega⟩ && v t ⟨j.val, by omega⟩ && w t ⟨k.val, by omega⟩)
            (lx (List.finRange kb) (fun q => B j q && (u t ⟨i.val, by omega⟩ && v t ⟨nb + q.val, by omega⟩ && w t ⟨k.val, by omega⟩))))
          (xor
            (lx (List.finRange ka) (fun p => A i p && (u t ⟨na + p.val, by omega⟩ && v t ⟨j.val, by omega⟩ && w t ⟨k.val, by omega⟩)))
            (lx (List.finRange ka) (fun p => lx (List.finRange kb) (fun q =>
              (A i p && B j q) && (u t ⟨na + p.val, by omega⟩ && v t ⟨nb + q.val, by omega⟩ && w t ⟨k.val, by omega⟩))))) := by
      intro t
      dsimp only [uFull, vFull]
      have hbx : ∀ a b c d e : Bool,
          (xor a b && xor c d && e) =
          xor (xor (a && c && e) (a && d && e)) (xor (b && c && e) (b && d && e)) := by
        intro a b c d e; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
      rw [hbx]
      congr 1
      · congr 1
        rw [lx_and_left, lx_and_right]
        apply lx_congr; intro q _
        cases u t ⟨i.val, by omega⟩ <;> cases B j q <;> cases v t ⟨nb + q.val, by omega⟩ <;> cases w t ⟨k.val, by omega⟩ <;> rfl
      · congr 1
        · rw [lx_and_right, lx_and_right]
          apply lx_congr; intro p _
          cases A i p <;> cases u t ⟨na + p.val, by omega⟩ <;> cases v t ⟨j.val, by omega⟩ <;> cases w t ⟨k.val, by omega⟩ <;> rfl
        · rw [lx_and_right, lx_and_right]
          apply lx_congr; intro p _
          rw [lx_and_left, lx_and_right]
          apply lx_congr; intro q _
          cases A i p <;> cases u t ⟨na + p.val, by omega⟩ <;> cases B j q <;> cases v t ⟨nb + q.val, by omega⟩ <;> cases w t ⟨k.val, by omega⟩ <;> rfl
    simp only [hexp, lx_xor]
    rw [hTij]
    have hs1 : lx (List.finRange r) (fun t => lx (List.finRange kb) (fun q =>
        B j q && (u t ⟨i.val, by omega⟩ && v t ⟨nb + q.val, by omega⟩ && w t ⟨k.val, by omega⟩))) = false := by
      rw [lx_comm]; apply lx_zero_of_all; intro q _
      rw [← lx_and_left, h0b ⟨i.val, by omega⟩ q, Bool.and_false]
    have hs2 : lx (List.finRange r) (fun t => lx (List.finRange ka) (fun p =>
        A i p && (u t ⟨na + p.val, by omega⟩ && v t ⟨j.val, by omega⟩ && w t ⟨k.val, by omega⟩))) = false := by
      rw [lx_comm]; apply lx_zero_of_all; intro p _
      rw [← lx_and_left, h0a p ⟨j.val, by omega⟩, Bool.and_false]
    have hs3 : lx (List.finRange r) (fun t => lx (List.finRange ka) (fun p => lx (List.finRange kb) (fun q =>
        (A i p && B j q) && (u t ⟨na + p.val, by omega⟩ && v t ⟨nb + q.val, by omega⟩ && w t ⟨k.val, by omega⟩)))) = false := by
      rw [lx_comm]; apply lx_zero_of_all; intro p _
      rw [lx_comm]; apply lx_zero_of_all; intro q _
      rw [← lx_and_left, h0a p ⟨nb + q.val, by omega⟩, Bool.and_false]
    rw [hs1, hs2, hs3, Bool.xor_false, Bool.xor_false, Bool.xor_false]
  refine ⟨fun idx => uFull (L.get idx), fun idx => vFull (L.get idx),
          fun idx k => w (L.get idx) ⟨k.val, by omega⟩, ?_⟩
  intro i j k
  rw [lx_of_list_fin L (fun t => uFull t i && vFull t j && w t ⟨k.val, by omega⟩)]
  rw [← hfull i j k]
  let p : Fin r → Bool := fun t => L.contains t
  rw [lx_filter_split (List.finRange r) p]
  have hzero : lx ((List.finRange r).filter (fun t => !p t))
      (fun t => uFull t i && vFull t j && w t ⟨k.val, by omega⟩) = false := by
    apply lx_zero_of_all; intro t ht
    have hnot : t ∉ L := by
      have hp := (List.mem_filter.mp ht).2
      simp only [p, Bool.not_eq_true'] at hp
      intro hmem
      have hct : L.contains t = true := List.contains_iff_mem.mpr hmem
      rw [hct] at hp; exact Bool.noConfusion hp
    exact hvanish t hnot i j k
  rw [hzero, Bool.xor_false]
  have hperm : L.Perm ((List.finRange r).filter p) := by
    apply (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange r).filter p)).mpr
    intro t; simp only [List.mem_filter, List.mem_finRange, true_and, p, List.contains_iff_mem]
  exact lx_perm hperm _

/-- Restriction of a `DirectSumF3 T K` scheme to the second summand `K` on a subset `L` when all terms outside `L` vanish on `K`. -/
private theorem directSumF3_restrict_K {na nb nc ka kb kc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {K : Fin ka → Fin kb → Fin kc → F3}
    {u : Fin r → Fin (na + ka) → F3}
    {v : Fin r → Fin (nb + kb) → F3}
    {w : Fin r → Fin (nc + kc) → F3}
    (h : IsScheme3F3 (DirectSumF3 T K) r u v w)
    (L : List (Fin r)) (hnd : L.Nodup)
    (hvanish : ∀ t : Fin r, t ∉ L → ∀ (i : Fin ka) (j : Fin kb) (k : Fin kc),
      f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩) = f3Zero) :
    ∃ (u' : Fin L.length → Fin ka → F3) (v' : Fin L.length → Fin kb → F3) (w' : Fin L.length → Fin kc → F3),
      IsScheme3F3 K L.length u' v' w' := by
  refine ⟨fun idx i => u (L.get idx) ⟨na + i.val, by omega⟩,
          fun idx j => v (L.get idx) ⟨nb + j.val, by omega⟩,
          fun idx k => w (L.get idx) ⟨nc + k.val, by omega⟩, ?_⟩
  intro i j k
  rw [sumF3_of_list_fin L (fun t => f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩))]
  have hK : sumF3 (List.finRange r)
      (fun t => f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩)) = K i j k := by
    have hi := h ⟨na + i.val, by omega⟩ ⟨nb + j.val, by omega⟩ ⟨nc + k.val, by omega⟩
    have h1 : ¬ (na + i.val < na) := by omega
    have h2 : ¬ (nb + j.val < nb) := by omega
    have h3 : ¬ (nc + k.val < nc) := by omega
    simp only [DirectSumF3, h1, h2, h3, ↓reduceDIte] at hi
    have e1 : (⟨na + i.val - na, by omega⟩ : Fin ka) = i := Fin.ext (by dsimp only; omega)
    have e2 : (⟨nb + j.val - nb, by omega⟩ : Fin kb) = j := Fin.ext (by dsimp only; omega)
    have e3 : (⟨nc + k.val - nc, by omega⟩ : Fin kc) = k := Fin.ext (by dsimp only; omega)
    rw [e1, e2, e3] at hi; exact hi
  rw [← hK]
  let p : Fin r → Bool := fun t => L.contains t
  rw [sumF3_filter_split (List.finRange r) p]
  have hzero : sumF3 ((List.finRange r).filter (fun t => !p t))
      (fun t => f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩)) = f3Zero := by
    apply sumF3_zero_of_all; intro t ht
    have hnot : t ∉ L := by
      have hp := (List.mem_filter.mp ht).2
      simp only [p, Bool.not_eq_true'] at hp
      intro hmem; rw [List.contains_iff_mem.mpr hmem] at hp; exact Bool.noConfusion hp
    exact hvanish t hnot i j k
  rw [hzero, f3Add_zero_right]
  have hperm : L.Perm ((List.finRange r).filter p) := by
    apply (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange r).filter p)).mpr
    intro t; simp only [List.mem_filter, List.mem_finRange, true_and, p, List.contains_iff_mem]
  exact sumF3_perm hperm _

/-- `F_2` version: restriction of `DirectSumF2 T K` to `K` on subset `L`. -/
private theorem directSumF2_restrict_K {na nb nc ka kb kc r : Nat}
    {T : Fin na → Fin nb → Fin nc → Bool}
    {K : Fin ka → Fin kb → Fin kc → Bool}
    {u : Fin r → Fin (na + ka) → Bool}
    {v : Fin r → Fin (nb + kb) → Bool}
    {w : Fin r → Fin (nc + kc) → Bool}
    (h : IsScheme3 (DirectSumF2 T K) r u v w)
    (L : List (Fin r)) (hnd : L.Nodup)
    (hvanish : ∀ t : Fin r, t ∉ L → ∀ (i : Fin ka) (j : Fin kb) (k : Fin kc),
      (u t ⟨na + i.val, by omega⟩ && v t ⟨nb + j.val, by omega⟩ && w t ⟨nc + k.val, by omega⟩) = false) :
    ∃ (u' : Fin L.length → Fin ka → Bool) (v' : Fin L.length → Fin kb → Bool) (w' : Fin L.length → Fin kc → Bool),
      IsScheme3 K L.length u' v' w' := by
  refine ⟨fun idx i => u (L.get idx) ⟨na + i.val, by omega⟩,
          fun idx j => v (L.get idx) ⟨nb + j.val, by omega⟩,
          fun idx k => w (L.get idx) ⟨nc + k.val, by omega⟩, ?_⟩
  intro i j k
  rw [lx_of_list_fin L (fun t => u t ⟨na + i.val, by omega⟩ && v t ⟨nb + j.val, by omega⟩ && w t ⟨nc + k.val, by omega⟩)]
  have hK : lx (List.finRange r)
      (fun t => u t ⟨na + i.val, by omega⟩ && v t ⟨nb + j.val, by omega⟩ && w t ⟨nc + k.val, by omega⟩) = K i j k := by
    have hi := h ⟨na + i.val, by omega⟩ ⟨nb + j.val, by omega⟩ ⟨nc + k.val, by omega⟩
    have h1 : ¬ (na + i.val < na) := by omega
    have h2 : ¬ (nb + j.val < nb) := by omega
    have h3 : ¬ (nc + k.val < nc) := by omega
    simp only [DirectSumF2, h1, h2, h3, ↓reduceDIte] at hi
    have e1 : (⟨na + i.val - na, by omega⟩ : Fin ka) = i := Fin.ext (by dsimp only; omega)
    have e2 : (⟨nb + j.val - nb, by omega⟩ : Fin kb) = j := Fin.ext (by dsimp only; omega)
    have e3 : (⟨nc + k.val - nc, by omega⟩ : Fin kc) = k := Fin.ext (by dsimp only; omega)
    rw [e1, e2, e3] at hi; exact hi
  rw [← hK]
  let p : Fin r → Bool := fun t => L.contains t
  rw [lx_filter_split (List.finRange r) p]
  have hzero : lx ((List.finRange r).filter (fun t => !p t))
      (fun t => u t ⟨na + i.val, by omega⟩ && v t ⟨nb + j.val, by omega⟩ && w t ⟨nc + k.val, by omega⟩) = false := by
    apply lx_zero_of_all; intro t ht
    have hnot : t ∉ L := by
      have hp := (List.mem_filter.mp ht).2
      simp only [p, Bool.not_eq_true'] at hp
      intro hmem; rw [List.contains_iff_mem.mpr hmem] at hp; exact Bool.noConfusion hp
    exact hvanish t hnot i j k
  rw [hzero, Bool.xor_false]
  have hperm : L.Perm ((List.finRange r).filter p) := by
    apply (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange r).filter p)).mpr
    intro t; simp only [List.mem_filter, List.mem_finRange, true_and, p, List.contains_iff_mem]
  exact lx_perm hperm _

/-! ### 3. Base Lower Bounds: `rk_{F_3}(F_9) ≥ 3` and `rk_{F_2}(T_2) ≥ 3` -/

/-- `rk_{F_3}(F_9) ≥ 3`: no 2-term (or smaller) scheme exists for `F_9 = F_3[x]/(x^2+1)`. -/
theorem F9_no_scheme_le2 {r : Nat} (hr : r ≤ 2)
    {u v w : Fin r → Fin 2 → F3} (h : IsScheme3F3 F9Tensor r u v w) : False := by
  -- Every nonzero `a ∈ F_3^2` (4 projective points: (1,0), (0,1), (1,1), (1,2)) has slice rank 2 in F_9,
  -- so for each of these 4 points `a`, BOTH terms (when r=2) must satisfy `dotF3 (u t) a ≠ 0`!
  -- Wait: for ANY vector `u0 ∈ F_3^2`, one of the 4 points `(1,0),(0,1),(1,1),(1,2)` is orthogonal to `u0`!
  have hall_orth : ∀ u0 : Fin 2 → F3,
      ∃ a : Fin 2 → F3, (a ⟨0, by decide⟩ ≠ f3Zero ∨ a ⟨1, by decide⟩ ≠ f3Zero) ∧
        f3Add (f3Mul (u0 ⟨0, by decide⟩) (a ⟨0, by decide⟩))
              (f3Mul (u0 ⟨1, by decide⟩) (a ⟨1, by decide⟩)) = f3Zero := by
    intro u0
    by_cases h0 : u0 ⟨0, by decide⟩ = f3Zero
    · refine ⟨fun i => if i.val = 0 then f3One else f3Zero, Or.inl (by decide), ?_⟩
      simp only [h0, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, f3Mul_zero_left, f3Mul_zero_right, f3Add_zero_left]
    · refine ⟨fun i => if i.val = 0 then f3Neg (u0 ⟨1, by decide⟩) else u0 ⟨0, by decide⟩,
              Or.inr h0, ?_⟩
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      have hc : ∀ x y : F3, f3Add (f3Mul x (f3Neg y)) (f3Mul y x) = f3Zero := by decide
      exact hc _ _
  -- Moreover, for any nonzero `a ∈ F_3^2`, the 2×2 matrix `M_a(j, k) = F9(a, j, k)` is invertible (det = a0^2 + a1^2 ≠ 0 mod 3)!
  -- So at least 2 terms must have `u t · a ≠ 0`!
  have hslice_rk2 : ∀ (a : Fin 2 → F3),
      (a ⟨0, by decide⟩ ≠ f3Zero ∨ a ⟨1, by decide⟩ ≠ f3Zero) →
      2 ≤ ((List.finRange r).filter (fun t =>
        f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
              (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) != f3Zero)).length := by
    intro a ha
    let S := (List.finRange r).filter (fun t =>
      f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
            (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) != f3Zero)
    -- If |S| ≤ 1, then on a 2×2 matrix M_a = sum_{t ∈ S} (u_t · a) v_t w_t^T, det(M_a) = 0, contradicting a0^2 + a1^2 ≠ 0!
    have hM : ∀ j k : Fin 2,
        sumF3 S (fun t =>
          f3Mul (f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                       (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)))
                (f3Mul (v t j) (w t k))) =
        f3Add (f3Mul (a ⟨0, by decide⟩) (F9Tensor ⟨0, by decide⟩ j k))
              (f3Mul (a ⟨1, by decide⟩) (F9Tensor ⟨1, by decide⟩ j k)) := by
      intro j k
      have h0 := h ⟨0, by decide⟩ j k
      have h1 := h ⟨1, by decide⟩ j k
      rw [← h0, ← h1, sumF3_mul_left, sumF3_mul_left, ← sumF3_add]
      have hcongr : sumF3 (List.finRange r) (fun t =>
          f3Add (f3Mul (a ⟨0, by decide⟩) (f3Mul (f3Mul (u t ⟨0, by decide⟩) (v t j)) (w t k)))
                (f3Mul (a ⟨1, by decide⟩) (f3Mul (f3Mul (u t ⟨1, by decide⟩) (v t j)) (w t k)))) =
          sumF3 (List.finRange r) (fun t =>
            f3Mul (f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                         (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)))
                  (f3Mul (v t j) (w t k))) := by
        apply sumF3_congr; intro t _
        have halg : ∀ a0 a1 u0 u1 v0 w0 : F3,
            f3Add (f3Mul a0 (f3Mul (f3Mul u0 v0) w0)) (f3Mul a1 (f3Mul (f3Mul u1 v0) w0)) =
            f3Mul (f3Add (f3Mul u0 a0) (f3Mul u1 a1)) (f3Mul v0 w0) := by decide
        exact halg _ _ _ _ _ _
      rw [hcongr]
      rw [sumF3_filter_split (List.finRange r) (fun t =>
        f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
              (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) != f3Zero)]
      have hrest : sumF3 ((List.finRange r).filter (fun t =>
          !(f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                  (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) != f3Zero)))
          (fun t => f3Mul (f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                                 (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)))
                          (f3Mul (v t j) (w t k))) = f3Zero := by
        apply sumF3_zero_of_all; intro t ht
        have hp := (List.mem_filter.mp ht).2
        have heq : f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                         (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) = f3Zero := by
          apply f3_eq_zero_of_bne_false
          cases hb : (f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                            (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) != f3Zero)
          · rfl
          · rw [hb] at hp; exact Bool.noConfusion hp
        rw [heq, f3Mul_zero_left]
      rw [hrest, f3Add_zero_right]
    -- Check det = M(0,0)*M(1,1) - M(0,1)*M(1,0) ≠ 0, whereas if S = [] or S = [t], det = 0!
    have hdet_nz :
        f3Add (f3Mul (f3Add (f3Mul (a ⟨0, by decide⟩) (F9Tensor ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
                            (f3Mul (a ⟨1, by decide⟩) (F9Tensor ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)))
                     (f3Add (f3Mul (a ⟨0, by decide⟩) (F9Tensor ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
                            (f3Mul (a ⟨1, by decide⟩) (F9Tensor ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))))
              (f3Neg (f3Mul (f3Add (f3Mul (a ⟨0, by decide⟩) (F9Tensor ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
                                   (f3Mul (a ⟨1, by decide⟩) (F9Tensor ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)))
                            (f3Add (f3Mul (a ⟨0, by decide⟩) (F9Tensor ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩))
                                   (f3Mul (a ⟨1, by decide⟩) (F9Tensor ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩))))) ≠ f3Zero := by
      have hck : ∀ a0 a1 : F3, (a0 ≠ f3Zero ∨ a1 ≠ f3Zero) →
          f3Add (f3Mul (f3Add (f3Mul a0 (F9Tensor ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
                              (f3Mul a1 (F9Tensor ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)))
                       (f3Add (f3Mul a0 (F9Tensor ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
                              (f3Mul a1 (F9Tensor ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))))
                (f3Neg (f3Mul (f3Add (f3Mul a0 (F9Tensor ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
                                     (f3Mul a1 (F9Tensor ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)))
                              (f3Add (f3Mul a0 (F9Tensor ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩))
                                     (f3Mul a1 (F9Tensor ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩))))) ≠ f3Zero := by decide
      exact hck (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) ha
    rw [← hM ⟨0, by decide⟩ ⟨0, by decide⟩, ← hM ⟨1, by decide⟩ ⟨1, by decide⟩,
        ← hM ⟨0, by decide⟩ ⟨1, by decide⟩, ← hM ⟨1, by decide⟩ ⟨0, by decide⟩] at hdet_nz
    exact det2_list_ge2
      (fun t => f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩)) (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)))
      (fun t => v t ⟨0, by decide⟩) (fun t => v t ⟨1, by decide⟩)
      (fun t => w t ⟨0, by decide⟩) (fun t => w t ⟨1, by decide⟩)
      S hdet_nz
  -- If r = 0, pick a = (1, 0): 2 ≤ 0, contradiction. If r ≥ 1, pick t0 = ⟨0, _⟩, take a ⊥ u t0 -> |S| ≤ r - 1 ≤ 1 < 2!
  by_cases hr0 : r = 0
  · subst hr0
    have h2 := hslice_rk2 (fun i => if i.val = 0 then f3One else f3Zero) (Or.inl (by decide))
    simp at h2
  · have hpos : 0 < r := Nat.pos_of_ne_zero hr0
    let t0 : Fin r := ⟨0, hpos⟩
    obtain ⟨a, ha, horth⟩ := hall_orth (u t0)
    have h2 := hslice_rk2 a ha
    have hnot : t0 ∉ (List.finRange r).filter (fun t =>
        f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
              (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) != f3Zero) := by
      intro hmem
      have hp := (List.mem_filter.mp hmem).2
      rw [horth] at hp; revert hp; decide
    have hle : ((List.finRange r).filter (fun t =>
        f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
              (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) != f3Zero)).length + 1 ≤ r := by
      have hsp := filter_split_length (List.finRange r) (fun t =>
        f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
              (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) != f3Zero)
      have ht0_in : t0 ∈ (List.finRange r).filter (fun t =>
          !(f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                  (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) != f3Zero)) := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_finRange t0, ?_⟩; rw [horth]; decide
      have hlen_pos : 1 ≤ ((List.finRange r).filter (fun t =>
          !(f3Add (f3Mul (u t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                  (f3Mul (u t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) != f3Zero))).length :=
        List.length_pos_of_mem ht0_in
      rw [List.length_finRange] at hsp; omega
    omega

/-- `rk_{F_2}(T_2) ≥ 3`: no scheme of rank `≤ 2` exists for `T_2 = F_2[y]/(y^2)`. -/
theorem T2_no_scheme_le2 {r : Nat} (hr : r ≤ 2)
    {u v w : Fin r → Fin 2 → Bool} (h : IsScheme3 (PolyTruncF2 2) r u v w) : False := by
  -- For `a = (1, 0)` (slice I_2, rank 2), at least 2 terms have u t 0 = true -> forces r = 2 and u 0 0 = true, u 1 0 = true!
  -- For `a = (0, 1)` (slice E_{0,1}, rank 1), at least 1 term has u t 1 = true!
  -- Wait: if u 0 1 = true, then for `a = (1, 1)` (slice I_2 + E_{0,1}, rank 2!), term 0 has dot(u 0, (1,1)) = false,
  -- leaving at most 1 active term on `a = (1, 1)` (rank 2), CONTRADICTION!!
  -- Even simpler: direct brute-force over `r = 0, 1, 2`! Wait: for r ≤ 2, `u, v, w` are just 2×2 Bool functions (tiny `decide`!!)!
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl | rfl
  · have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    simp [PolyTruncF2, lx] at h0
  · have h00 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    have h01 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
    have h001 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    have h010 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    have hfr1 : List.finRange 1 = [⟨0, by decide⟩] := by decide
    rw [hfr1] at h00 h01 h001 h010
    simp only [PolyTruncF2, lx] at h00 h01 h001 h010
    have hck1 : ∀ u00 v00 v01 w00 w01 : Bool,
        xor (u00 && v00 && w00) false = true →
        xor (u00 && v01 && w01) false = true →
        xor (u00 && v00 && w01) false = false →
        xor (u00 && v01 && w00) false = false → False := by decide
    exact hck1 (u ⟨0, by decide⟩ ⟨0, by decide⟩) (v ⟨0, by decide⟩ ⟨0, by decide⟩)
               (v ⟨0, by decide⟩ ⟨1, by decide⟩) (w ⟨0, by decide⟩ ⟨0, by decide⟩)
               (w ⟨0, by decide⟩ ⟨1, by decide⟩) h00 h01 h001 h010
  · -- r = 2: 2 * 6 = 12 Bool variables, check all 8 entries of T_2!
    have e000 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    have e001 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    have e010 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    have e011 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
    have e100 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    have e101 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    have e110 := h ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    have e111 := h ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
    have hfr2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
    rw [hfr2] at e000 e001 e010 e011 e100 e101 e110 e111
    simp only [PolyTruncF2, lx] at e000 e001 e010 e011 e100 e101 e110 e111
    have hck : ∀ (u00 u01 u10 u11 v00 v01 v10 v11 w00 w01 w10 w11 : Bool),
        (xor (u00 && v00 && w00) (xor (u10 && v10 && w10) false) = true) →
        (xor (u00 && v00 && w01) (xor (u10 && v10 && w11) false) = false) →
        (xor (u00 && v01 && w00) (xor (u10 && v11 && w10) false) = false) →
        (xor (u00 && v01 && w01) (xor (u10 && v11 && w11) false) = true) →
        (xor (u01 && v00 && w00) (xor (u11 && v10 && w10) false) = false) →
        (xor (u01 && v00 && w01) (xor (u11 && v10 && w11) false) = true) →
        (xor (u01 && v01 && w00) (xor (u11 && v11 && w10) false) = false) →
        (xor (u01 && v01 && w01) (xor (u11 && v11 && w11) false) = false) → False := by decide
    exact hck (u ⟨0, by decide⟩ ⟨0, by decide⟩) (u ⟨0, by decide⟩ ⟨1, by decide⟩)
              (u ⟨1, by decide⟩ ⟨0, by decide⟩) (u ⟨1, by decide⟩ ⟨1, by decide⟩)
              (v ⟨0, by decide⟩ ⟨0, by decide⟩) (v ⟨0, by decide⟩ ⟨1, by decide⟩)
              (v ⟨1, by decide⟩ ⟨0, by decide⟩) (v ⟨1, by decide⟩ ⟨1, by decide⟩)
              (w ⟨0, by decide⟩ ⟨0, by decide⟩) (w ⟨0, by decide⟩ ⟨1, by decide⟩)
              (w ⟨1, by decide⟩ ⟨0, by decide⟩) (w ⟨1, by decide⟩ ⟨1, by decide⟩)
              e000 e001 e010 e011 e100 e101 e110 e111

/-! ### 4. Exact `+3` Direct-Sum Additivity for `F_9` (`F_3`) and `T_2` (`F_2`) -/

/-- Solve `1`-term linear elimination in 2 coordinates over `F_3`: given `s ≠ 0` in `Fin 2 → F3`,
    find `c : Fin 2 → F3` with `dot(c, s) = -x`. -/
private theorem elim1_f3_2d (s : Fin 2 → F3) (hs : s ⟨0, by decide⟩ ≠ f3Zero ∨ s ⟨1, by decide⟩ ≠ f3Zero) :
    ∃ d : Fin 2 → F3,
      f3Add (f3Mul (d ⟨0, by decide⟩) (s ⟨0, by decide⟩))
            (f3Mul (d ⟨1, by decide⟩) (s ⟨1, by decide⟩)) = f3Two := by
  by_cases h0 : s ⟨0, by decide⟩ = f3Zero
  · have h1 : s ⟨1, by decide⟩ ≠ f3Zero := hs.resolve_left (fun h => h h0)
    refine ⟨fun p => if p.val = 0 then f3Zero else f3Neg (s ⟨1, by decide⟩), ?_⟩
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, h0, f3Mul_zero_left, f3Add_zero_left]
    exact f3_mul_neg_self _ h1
  · refine ⟨fun p => if p.val = 0 then f3Neg (s ⟨0, by decide⟩) else f3Zero, ?_⟩
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, f3Mul_zero_left, f3Add_zero_right]
    exact f3_mul_neg_self _ h0

/-- Solve `2`-term linear elimination in 2 coordinates over `F_3`: given invertible 2×2 matrix `(s1, s2)`,
    for any target `(x1, x2)` find `c : Fin 2 → F3` solving `c · s1 = -x1` and `c · s2 = -x2`. -/
private theorem elim2_f3_2d (s1 s2 : Fin 2 → F3)
    (hdet : f3Add (f3Mul (s1 ⟨0, by decide⟩) (s2 ⟨1, by decide⟩))
                  (f3Neg (f3Mul (s1 ⟨1, by decide⟩) (s2 ⟨0, by decide⟩))) ≠ f3Zero) :
    ∀ x1 x2 : F3, ∃ c : Fin 2 → F3,
      f3Add x1 (f3Add (f3Mul (c ⟨0, by decide⟩) (s1 ⟨0, by decide⟩))
                      (f3Mul (c ⟨1, by decide⟩) (s1 ⟨1, by decide⟩))) = f3Zero ∧
      f3Add x2 (f3Add (f3Mul (c ⟨0, by decide⟩) (s2 ⟨0, by decide⟩))
                      (f3Mul (c ⟨1, by decide⟩) (s2 ⟨1, by decide⟩))) = f3Zero := by
  intro x1 x2
  let det := f3Add (f3Mul (s1 ⟨0, by decide⟩) (s2 ⟨1, by decide⟩))
                   (f3Neg (f3Mul (s1 ⟨1, by decide⟩) (s2 ⟨0, by decide⟩)))
  let c0 := f3Mul det (f3Add (f3Mul (f3Neg x1) (s2 ⟨1, by decide⟩))
                             (f3Neg (f3Mul (f3Neg x2) (s1 ⟨1, by decide⟩))))
  let c1 := f3Mul det (f3Add (f3Mul (s1 ⟨0, by decide⟩) (f3Neg x2))
                             (f3Neg (f3Mul (s2 ⟨0, by decide⟩) (f3Neg x1))))
  refine ⟨fun p => if p.val = 0 then c0 else c1, ?_, ?_⟩
  · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, c0, c1, det]
    exact f3_cramer_1 _ _ _ _ x1 x2 hdet
  · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, c0, c1, det]
    exact f3_cramer_2 _ _ _ _ x1 x2 hdet

private theorem sumF3_fin2 (g : Fin 2 → F3) :
    sumF3 (List.finRange 2) g = f3Add (g ⟨0, by decide⟩) (g ⟨1, by decide⟩) := by
  have hfr : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
  rw [hfr, sumF3, sumF3, sumF3_nil, f3Add_zero_right]

private theorem lx_fin2 (g : Fin 2 → Bool) :
    lx (List.finRange 2) g = xor (g ⟨0, by decide⟩) (g ⟨1, by decide⟩) := by
  have hfr : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
  rw [hfr, lx, lx, lx, Bool.xor_false]

/-- **EXACT `+3` Direct-Sum Additivity for `F_9` over `F_3`**:
    For ANY `F_3` tensor `T`, `rk_{F_3}(T ⊕ F_9) ≥ rk_{F_3}(T) + 3`! -/
theorem F3_direct_sum_F9_add3 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin (na + 2) → F3}
    {v : Fin r → Fin (nb + 2) → F3}
    {w : Fin r → Fin (nc + 2) → F3}
    (h : IsScheme3F3 (DirectSumF3 T F9Tensor) r u v w) :
    3 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 3 ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' := by
  -- Partition Fin r into S = {t : ∃ k < nc, w t k ≠ 0} and A = {t : ∀ k < nc, w t k = 0}
  let hasWT : Fin r → Bool := fun t => (List.finRange nc).any (fun k => w t ⟨k.val, by omega⟩ != f3Zero)
  let S := (List.finRange r).filter hasWT
  let A := (List.finRange r).filter (fun t => !hasWT t)
  have hS_nd : S.Nodup := (List.nodup_finRange r).filter _
  have hA_nd : A.Nodup := (List.nodup_finRange r).filter _
  have hSA_len : S.length + A.length = r := by
    have hs := filter_split_length (List.finRange r) hasWT
    rw [List.length_finRange] at hs; exact hs
  have hA_wzero : ∀ t : Fin r, t ∉ S → ∀ k : Fin nc, w t ⟨k.val, by omega⟩ = f3Zero := by
    intro t ht k
    apply Classical.byContradiction; intro hnz
    apply ht
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange t, ?_⟩
    apply List.any_eq_true.mpr
    exact ⟨k, List.mem_finRange k, f3_bne_zero_of_ne _ hnz⟩
  have h_notS_memA : ∀ t : Fin r, t ∉ S → t ∈ A := by
    intro t ht
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange t, ?_⟩
    cases hwt : hasWT t
    · rfl
    · exact absurd (List.mem_filter.mpr ⟨List.mem_finRange t, hwt⟩) ht
  -- Helper: any subset of S of size |S| - drop gives a scheme for T of size |L|
  -- Case 1: |A| ≥ 3 -> drop all of A!
  by_cases hA3 : 3 ≤ A.length
  · have hr3 : 3 ≤ r := by omega
    obtain ⟨u', v', w', hT⟩ := directSumF3_scheme_on_list h S hS_nd
      (fun _ _ => f3Zero) (fun _ _ => f3Zero)
      (fun t ht i j k => by rw [hA_wzero t ht k, f3Mul_zero_right])
    exact ⟨hr3, S.length, by omega, u', v', w', hT⟩
  -- Helper: check if u2 on S is all zero
  let u2 : Fin r → Fin 2 → F3 := fun t p => u t ⟨na + p.val, by omega⟩
  let v2 : Fin r → Fin 2 → F3 := fun t p => v t ⟨nb + p.val, by omega⟩
  -- Case 2: |A| = 2 -> must exist t0 ∈ S with u2 t0 ≠ 0 (else A of size 2 computes F_9!)
  by_cases hA2 : A.length = 2
  · have hex_u2 : ∃ t0 ∈ S, u2 t0 ⟨0, by decide⟩ ≠ f3Zero ∨ u2 t0 ⟨1, by decide⟩ ≠ f3Zero := by
      apply Classical.byContradiction; intro hnone
      have hall0 : ∀ t : Fin r, t ∉ A → ∀ i : Fin 2, u t ⟨na + i.val, by omega⟩ = f3Zero := by
        intro t htA i
        have htS : t ∈ S := by
          apply Classical.byContradiction; intro htS; exact htA (h_notS_memA t htS)
        have hboth : ¬ (u2 t ⟨0, by decide⟩ ≠ f3Zero ∨ u2 t ⟨1, by decide⟩ ≠ f3Zero) :=
          fun h' => hnone ⟨t, htS, h'⟩
        rcases i with ⟨iv, hiv⟩
        have hc : iv = 0 ∨ iv = 1 := by omega
        rcases hc with rfl | rfl
        · exact Classical.byContradiction (fun hz => hboth (Or.inl hz))
        · exact Classical.byContradiction (fun hz => hboth (Or.inr hz))
      obtain ⟨uK, vK, wK, hK⟩ := directSumF3_restrict_K h A hA_nd
        (fun t htA i j k => by rw [hall0 t htA i, f3Mul_zero_left, f3Mul_zero_left])
      exact F9_no_scheme_le2 (by omega) hK
    obtain ⟨t0, ht0S, ht0nz⟩ := hex_u2
    obtain ⟨d, hd⟩ := elim1_f3_2d (u2 t0) ht0nz
    let L := S.erase t0
    have hL_nd : L.Nodup := hS_nd.erase t0
    have hL_len : L.length = S.length - 1 := by
      rw [List.length_erase_of_mem ht0S]
    have hS_pos : 1 ≤ S.length := List.length_pos_of_mem ht0S
    let Amat : Fin na → Fin 2 → F3 := fun i p => f3Mul (u t0 ⟨i.val, by omega⟩) (d p)
    obtain ⟨u', v', w', hT⟩ := directSumF3_scheme_on_list h L hL_nd Amat (fun _ _ => f3Zero)
      (fun t htL i j k => by
        by_cases hteq : t = t0
        · subst hteq
          have hu_zero : f3Add (u t ⟨i.val, by omega⟩)
              (sumF3 (List.finRange 2) (fun p => f3Mul (Amat i p) (u t ⟨na + p.val, by omega⟩))) = f3Zero := by
            rw [sumF3_fin2]
            dsimp only [Amat]
            have hfac : ∀ x d0 u0 d1 u1 : F3,
                f3Add (f3Mul (f3Mul x d0) u0) (f3Mul (f3Mul x d1) u1) =
                f3Mul x (f3Add (f3Mul d0 u0) (f3Mul d1 u1)) := by decide
            rw [hfac, hd]
            have h2 : ∀ x : F3, f3Add x (f3Mul x f3Two) = f3Zero := by decide
            exact h2 _
          rw [hu_zero, f3Mul_zero_left, f3Mul_zero_left]
        · have htS : t ∉ S := fun hm => htL ((List.mem_erase_of_ne hteq).mpr hm)
          rw [hA_wzero t htS k, f3Mul_zero_right])
    exact ⟨by omega, L.length, by omega, u', v', w', hT⟩
  -- Remaining: |A| ≤ 1! First prove: in BOTH |A| = 1 and |A| = 0, there exist t1, t2 ∈ S with det(u2 t1, u2 t2) ≠ 0!
  -- Wait: for |A| = 1, we only need ANY pair (t1, t2) with det(u2) ≠ 0, OR distinct (t1, t2) with u2 t1 ≠ 0 and v2 t2 ≠ 0!
  -- Even simpler: prove `∃ t1 ∈ S, ∃ t2 ∈ S, det(u2 t1, u2 t2) ≠ 0` directly for `|A| ≤ 1`!
  -- Proof: if ALL pairs in S have det(u2 t1, u2 t2) = 0, then ∃ nonzero `a ∈ F_3^2` orthogonal to ALL `u2 t` for `t ∈ S`!
  -- Wait: if `u2 t · a = 0` for all `t ∈ S`, then on `a ∈ F_9 \ {0}`, ALL terms in S vanish!
  -- So `A` (size ≤ 1) computes `b ↦ a * b` (an invertible 2×2 matrix of rank 2!), CONTRADICTION!
  have h_ex_u2_indep : ∃ t1 ∈ S, ∃ t2 ∈ S,
      f3Add (f3Mul (u2 t1 ⟨0, by decide⟩) (u2 t2 ⟨1, by decide⟩))
            (f3Neg (f3Mul (u2 t1 ⟨1, by decide⟩) (u2 t2 ⟨0, by decide⟩))) ≠ f3Zero := by
    apply Classical.byContradiction; intro hnodet
    have hex_a : ∃ a : Fin 2 → F3,
        (a ⟨0, by decide⟩ ≠ f3Zero ∨ a ⟨1, by decide⟩ ≠ f3Zero) ∧
        ∀ t ∈ S, f3Add (f3Mul (u2 t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                       (f3Mul (u2 t ⟨1, by decide⟩) (a ⟨1, by decide⟩)) = f3Zero := by
      by_cases hallz : ∀ t ∈ S, u2 t ⟨0, by decide⟩ = f3Zero ∧ u2 t ⟨1, by decide⟩ = f3Zero
      · refine ⟨fun i => if i.val = 0 then f3One else f3Zero, Or.inl (by decide), fun t ht => ?_⟩
        simp only [(hallz t ht).1, (hallz t ht).2, f3Mul_zero_left, f3Add_zero_left]
      · have hex1 : ∃ t1 ∈ S, u2 t1 ⟨0, by decide⟩ ≠ f3Zero ∨ u2 t1 ⟨1, by decide⟩ ≠ f3Zero := by
          apply Classical.byContradiction; intro hno1; apply hallz; intro t ht
          exact ⟨Classical.byContradiction (fun h0 => hno1 ⟨t, ht, Or.inl h0⟩),
                 Classical.byContradiction (fun h1 => hno1 ⟨t, ht, Or.inr h1⟩)⟩
        obtain ⟨t1, ht1S, ht1nz⟩ := hex1
        refine ⟨fun i => if i.val = 0 then f3Neg (u2 t1 ⟨1, by decide⟩) else u2 t1 ⟨0, by decide⟩, ?_, ?_⟩
        · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
          rcases ht1nz with h0 | h1
          · exact Or.inr h0
          · exact Or.inl (f3_ne_zero_neg _ h1)
        · intro t htS
          have hdet0 : f3Add (f3Mul (u2 t1 ⟨0, by decide⟩) (u2 t ⟨1, by decide⟩))
                             (f3Neg (f3Mul (u2 t1 ⟨1, by decide⟩) (u2 t ⟨0, by decide⟩))) = f3Zero :=
            Classical.byContradiction (fun hnz => hnodet ⟨t1, ht1S, t, htS, hnz⟩)
          simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
          have hsw : ∀ a b c d : F3,
              f3Add (f3Mul a d) (f3Neg (f3Mul b c)) = f3Zero →
              f3Add (f3Mul c (f3Neg b)) (f3Mul d a) = f3Zero := by decide
          exact hsw _ _ _ _ hdet0
    obtain ⟨a, ha, ha_orth⟩ := hex_a
    -- Now on slice `a` of F_9 (invertible 2×2!), ALL terms in S vanish, leaving ONLY A (size ≤ 1), so det = 0, contradiction!
    have hM : ∀ j k : Fin 2,
        sumF3 A (fun t =>
          f3Mul (f3Add (f3Mul (u2 t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                       (f3Mul (u2 t ⟨1, by decide⟩) (a ⟨1, by decide⟩)))
                (f3Mul (v2 t j) (w t ⟨nc + k.val, by omega⟩))) =
        f3Add (f3Mul (a ⟨0, by decide⟩) (F9Tensor ⟨0, by decide⟩ j k))
              (f3Mul (a ⟨1, by decide⟩) (F9Tensor ⟨1, by decide⟩ j k)) := by
      intro j k
      have get_K : ∀ i : Fin 2,
          sumF3 (List.finRange r) (fun t =>
            f3Mul (f3Mul (u2 t i) (v2 t j)) (w t ⟨nc + k.val, by omega⟩)) = F9Tensor i j k := by
        intro i
        have hi := h ⟨na + i.val, by omega⟩ ⟨nb + j.val, by omega⟩ ⟨nc + k.val, by omega⟩
        have h1 : ¬ (na + i.val < na) := by omega
        have h2 : ¬ (nb + j.val < nb) := by omega
        have h3 : ¬ (nc + k.val < nc) := by omega
        simp only [DirectSumF3, h1, h2, h3, ↓reduceDIte] at hi
        have e1 : (⟨na + i.val - na, by omega⟩ : Fin 2) = i := Fin.ext (by dsimp only; omega)
        have e2 : (⟨nb + j.val - nb, by omega⟩ : Fin 2) = j := Fin.ext (by dsimp only; omega)
        have e3 : (⟨nc + k.val - nc, by omega⟩ : Fin 2) = k := Fin.ext (by dsimp only; omega)
        rw [e1, e2, e3] at hi; exact hi
      rw [← get_K ⟨0, by decide⟩, ← get_K ⟨1, by decide⟩, sumF3_mul_left, sumF3_mul_left, ← sumF3_add]
      have hcongr : sumF3 (List.finRange r) (fun t =>
          f3Add (f3Mul (a ⟨0, by decide⟩) (f3Mul (f3Mul (u2 t ⟨0, by decide⟩) (v2 t j)) (w t ⟨nc + k.val, by omega⟩)))
                (f3Mul (a ⟨1, by decide⟩) (f3Mul (f3Mul (u2 t ⟨1, by decide⟩) (v2 t j)) (w t ⟨nc + k.val, by omega⟩)))) =
          sumF3 (List.finRange r) (fun t =>
            f3Mul (f3Add (f3Mul (u2 t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                         (f3Mul (u2 t ⟨1, by decide⟩) (a ⟨1, by decide⟩)))
                  (f3Mul (v2 t j) (w t ⟨nc + k.val, by omega⟩))) := by
        apply sumF3_congr; intro t _
        have halg : ∀ a0 a1 u0 u1 v0 w0 : F3,
            f3Add (f3Mul a0 (f3Mul (f3Mul u0 v0) w0)) (f3Mul a1 (f3Mul (f3Mul u1 v0) w0)) =
            f3Mul (f3Add (f3Mul u0 a0) (f3Mul u1 a1)) (f3Mul v0 w0) := by decide
        exact halg _ _ _ _ _ _
      rw [hcongr, sumF3_filter_split (List.finRange r) hasWT]
      have hS0 : sumF3 S (fun t =>
          f3Mul (f3Add (f3Mul (u2 t ⟨0, by decide⟩) (a ⟨0, by decide⟩))
                       (f3Mul (u2 t ⟨1, by decide⟩) (a ⟨1, by decide⟩)))
                (f3Mul (v2 t j) (w t ⟨nc + k.val, by omega⟩))) = f3Zero := by
        apply sumF3_zero_of_all; intro t ht; rw [ha_orth t ht, f3Mul_zero_left]
      rw [hS0, f3Add_zero_left]
    have hdet_nz :
        f3Add (f3Mul (f3Add (f3Mul (a ⟨0, by decide⟩) (F9Tensor ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
                            (f3Mul (a ⟨1, by decide⟩) (F9Tensor ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)))
                     (f3Add (f3Mul (a ⟨0, by decide⟩) (F9Tensor ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
                            (f3Mul (a ⟨1, by decide⟩) (F9Tensor ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))))
              (f3Neg (f3Mul (f3Add (f3Mul (a ⟨0, by decide⟩) (F9Tensor ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
                                   (f3Mul (a ⟨1, by decide⟩) (F9Tensor ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)))
                            (f3Add (f3Mul (a ⟨0, by decide⟩) (F9Tensor ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩))
                                   (f3Mul (a ⟨1, by decide⟩) (F9Tensor ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩))))) ≠ f3Zero := by
      have hck : ∀ a0 a1 : F3, (a0 ≠ f3Zero ∨ a1 ≠ f3Zero) →
          f3Add (f3Mul (f3Add (f3Mul a0 (F9Tensor ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
                              (f3Mul a1 (F9Tensor ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)))
                       (f3Add (f3Mul a0 (F9Tensor ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
                              (f3Mul a1 (F9Tensor ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))))
                (f3Neg (f3Mul (f3Add (f3Mul a0 (F9Tensor ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
                                     (f3Mul a1 (F9Tensor ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)))
                              (f3Add (f3Mul a0 (F9Tensor ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩))
                                     (f3Mul a1 (F9Tensor ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩))))) ≠ f3Zero := by decide
      exact hck _ _ ha
    rw [← hM ⟨0, by decide⟩ ⟨0, by decide⟩, ← hM ⟨1, by decide⟩ ⟨1, by decide⟩,
        ← hM ⟨0, by decide⟩ ⟨1, by decide⟩, ← hM ⟨1, by decide⟩ ⟨0, by decide⟩] at hdet_nz
    have hAle1 : A.length ≤ 1 := by omega
    have hA2 := det2_list_ge2
      (fun t => f3Add (f3Mul (u2 t ⟨0, by decide⟩) (a ⟨0, by decide⟩)) (f3Mul (u2 t ⟨1, by decide⟩) (a ⟨1, by decide⟩)))
      (fun t => v2 t ⟨0, by decide⟩) (fun t => v2 t ⟨1, by decide⟩)
      (fun t => w t ⟨nc + 0, by omega⟩) (fun t => w t ⟨nc + 1, by omega⟩)
      A hdet_nz
    omega
  obtain ⟨t1, ht1S, t2, ht2S, hdet⟩ := h_ex_u2_indep
  have h12_ne : t1 ≠ t2 := by
    intro heq; subst heq
    have hz : ∀ a b : F3, f3Add (f3Mul a b) (f3Neg (f3Mul b a)) = f3Zero := by decide
    exact hdet (hz _ _)
  -- Build matrix A_elim killing both t1 and t2 via u2!
  have hA_ex : ∀ i : Fin na, ∃ c : Fin 2 → F3,
      f3Add (u t1 ⟨i.val, by omega⟩) (sumF3 (List.finRange 2) (fun p => f3Mul (c p) (u2 t1 p))) = f3Zero ∧
      f3Add (u t2 ⟨i.val, by omega⟩) (sumF3 (List.finRange 2) (fun p => f3Mul (c p) (u2 t2 p))) = f3Zero := by
    intro i
    obtain ⟨c, hc1, hc2⟩ := elim2_f3_2d (u2 t1) (u2 t2) hdet (u t1 ⟨i.val, by omega⟩) (u t2 ⟨i.val, by omega⟩)
    exact ⟨c, by rw [sumF3_fin2]; exact hc1, by rw [sumF3_fin2]; exact hc2⟩
  let Amat : Fin na → Fin 2 → F3 := fun i => Classical.choose (hA_ex i)
  have hA_t1 : ∀ i : Fin na, f3Add (u t1 ⟨i.val, by omega⟩) (sumF3 (List.finRange 2) (fun p => f3Mul (Amat i p) (u2 t1 p))) = f3Zero :=
    fun i => (Classical.choose_spec (hA_ex i)).1
  have hA_t2 : ∀ i : Fin na, f3Add (u t2 ⟨i.val, by omega⟩) (sumF3 (List.finRange 2) (fun p => f3Mul (Amat i p) (u2 t2 p))) = f3Zero :=
    fun i => (Classical.choose_spec (hA_ex i)).2
  let S12 := (S.erase t1).erase t2
  have ht2_in : t2 ∈ S.erase t1 := (List.mem_erase_of_ne h12_ne.symm).mpr ht2S
  have hS12_nd : S12.Nodup := (hS_nd.erase t1).erase t2
  have hS12_len : S12.length + 2 = S.length := by
    have l1 := List.length_erase_of_mem ht1S
    have l2 := List.length_erase_of_mem ht2_in
    have hge1 : 1 ≤ S.length := List.length_pos_of_mem ht1S
    have hge2 : 1 ≤ (S.erase t1).length := List.length_pos_of_mem ht2_in
    dsimp only [S12]; omega
  -- Case 3: |A| = 1 -> drop A (1) + {t1, t2} (2) = 3 terms!
  by_cases hA1 : A.length = 1
  · obtain ⟨u', v', w', hT⟩ := directSumF3_scheme_on_list h S12 hS12_nd Amat (fun _ _ => f3Zero)
      (fun t ht i j k => by
        by_cases h1 : t = t1
        · subst h1; rw [hA_t1 i, f3Mul_zero_left, f3Mul_zero_left]
        · by_cases h2 : t = t2
          · subst h2; rw [hA_t2 i, f3Mul_zero_left, f3Mul_zero_left]
          · have htS : t ∉ S := fun hm => ht ((List.mem_erase_of_ne h2).mpr ((List.mem_erase_of_ne h1).mpr hm))
            rw [hA_wzero t htS k, f3Mul_zero_right])
    exact ⟨by omega, S12.length, by omega, u', v', w', hT⟩
  -- Case 4: |A| = 0 -> must exist t3 ∈ S12 with v2 t3 ≠ 0 (else {t1, t2} of size 2 computes F_9!)
  · have hA0 : A.length = 0 := by omega
    have hex_t3 : ∃ t3 ∈ S12, v2 t3 ⟨0, by decide⟩ ≠ f3Zero ∨ v2 t3 ⟨1, by decide⟩ ≠ f3Zero := by
      apply Classical.byContradiction; intro hno3
      have hnd12 : ([t1, t2] : List (Fin r)).Nodup := by simp [h12_ne]
      obtain ⟨uK, vK, wK, hK⟩ := directSumF3_restrict_K h [t1, t2] hnd12
        (fun t ht12 i j k => by
          have htS : t ∈ S := by
            apply Classical.byContradiction; intro hnotS
            have hmemA := h_notS_memA t hnotS
            have hpos := List.length_pos_of_mem hmemA; omega
          have hne1 : t ≠ t1 := fun he => ht12 (by simp [he])
          have hne2 : t ≠ t2 := fun he => ht12 (by simp [he])
          have htS12 : t ∈ S12 := (List.mem_erase_of_ne hne2).mpr ((List.mem_erase_of_ne hne1).mpr htS)
          have hvb : ¬ (v2 t ⟨0, by decide⟩ ≠ f3Zero ∨ v2 t ⟨1, by decide⟩ ≠ f3Zero) :=
            fun h' => hno3 ⟨t, htS12, h'⟩
          have hvz : v t ⟨nb + j.val, by omega⟩ = f3Zero := by
            rcases j with ⟨jv, hjv⟩
            have hc : jv = 0 ∨ jv = 1 := by omega
            rcases hc with rfl | rfl
            · exact Classical.byContradiction (fun hz => hvb (Or.inl hz))
            · exact Classical.byContradiction (fun hz => hvb (Or.inr hz))
          rw [hvz, f3Mul_zero_right, f3Mul_zero_left])
      exact F9_no_scheme_le2 (Nat.le_refl 2) hK
    obtain ⟨t3, ht3S12, ht3nz⟩ := hex_t3
    obtain ⟨d, hd⟩ := elim1_f3_2d (v2 t3) ht3nz
    let Bmat : Fin nb → Fin 2 → F3 := fun j q => f3Mul (v t3 ⟨j.val, by omega⟩) (d q)
    let L := S12.erase t3
    have hL_nd : L.Nodup := hS12_nd.erase t3
    have hL_len : L.length + 1 = S12.length := by
      have hpos := List.length_pos_of_mem ht3S12
      rw [List.length_erase_of_mem ht3S12]; omega
    obtain ⟨u', v', w', hT⟩ := directSumF3_scheme_on_list h L hL_nd Amat Bmat
      (fun t htL i j k => by
        by_cases h1 : t = t1
        · subst h1; rw [hA_t1 i, f3Mul_zero_left, f3Mul_zero_left]
        · by_cases h2 : t = t2
          · subst h2; rw [hA_t2 i, f3Mul_zero_left, f3Mul_zero_left]
          · by_cases h3 : t = t3
            · subst h3
              have hv_zero : f3Add (v t ⟨j.val, by omega⟩)
                  (sumF3 (List.finRange 2) (fun q => f3Mul (Bmat j q) (v t ⟨nb + q.val, by omega⟩))) = f3Zero := by
                rw [sumF3_fin2]
                dsimp only [Bmat]
                have hfac : ∀ x d0 v0 d1 v1 : F3,
                    f3Add (f3Mul (f3Mul x d0) v0) (f3Mul (f3Mul x d1) v1) =
                    f3Mul x (f3Add (f3Mul d0 v0) (f3Mul d1 v1)) := by decide
                rw [hfac, hd]
                have h2 : ∀ x : F3, f3Add x (f3Mul x f3Two) = f3Zero := by decide
                exact h2 _
              rw [hv_zero, f3Mul_zero_right, f3Mul_zero_left]
            · have htS : t ∉ S := fun hm =>
                htL ((List.mem_erase_of_ne h3).mpr ((List.mem_erase_of_ne h2).mpr ((List.mem_erase_of_ne h1).mpr hm)))
              rw [hA_wzero t htS k, f3Mul_zero_right])
    exact ⟨by omega, L.length, by omega, u', v', w', hT⟩

/-- **`F_3: rk(Cneg_{10}) ≥ rk(Cneg_8) + 3`** (upgrading Wave-2's `+2` to exact `+3`!). -/
theorem F3_Cneg10_drop3_Cneg8 {r : Nat}
    {u v w : Fin r → Fin 10 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 10) r u v w) :
    3 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 3 ∧
      ∃ (u' v' w' : Fin r' → Fin 8 → F3), IsScheme3F3 (PolyNegCycF3 8) r' u' v' w' := by
  have htr := IsScheme3F3_transform h mat_Cneg10_A mat_Cneg10_B mat_Cneg10_C
  have hds : IsScheme3F3 (DirectSumF3 (PolyNegCycF3 8) F9Tensor) r
      (fun t => matVecF3 mat_Cneg10_A (u t))
      (fun t => matVecF3 mat_Cneg10_B (v t))
      (fun t => matVecF3 mat_Cneg10_C (w t)) := by
    intro i j k; rw [← tensor_iso_Cneg10 i j k]; exact htr i j k
  exact F3_direct_sum_F9_add3 hds

/-! ### 5. Exact `+3` Direct-Sum Additivity for `T_2` over `F_2` and CRT `F_2: C_{10} ≅ F_{16}[y]/(y^2) ⊕ T_2` -/

private theorem elim1_f2_2d (s : Fin 2 → Bool) (hs : s ⟨0, by decide⟩ = true ∨ s ⟨1, by decide⟩ = true) :
    ∃ d : Fin 2 → Bool,
      xor (d ⟨0, by decide⟩ && s ⟨0, by decide⟩) (d ⟨1, by decide⟩ && s ⟨1, by decide⟩) = true := by
  by_cases h0 : s ⟨0, by decide⟩ = true
  · refine ⟨fun p => p.val == 0, ?_⟩
    rw [h0]; rfl
  · have h1 : s ⟨1, by decide⟩ = true := hs.resolve_left h0
    refine ⟨fun p => p.val == 1, ?_⟩
    rw [h1]; rfl

private theorem elim2_f2_2d (s1 s2 : Fin 2 → Bool)
    (hdet : xor (s1 ⟨0, by decide⟩ && s2 ⟨1, by decide⟩) (s1 ⟨1, by decide⟩ && s2 ⟨0, by decide⟩) = true) :
    ∀ x1 x2 : Bool, ∃ c : Fin 2 → Bool,
      xor x1 (xor (c ⟨0, by decide⟩ && s1 ⟨0, by decide⟩) (c ⟨1, by decide⟩ && s1 ⟨1, by decide⟩)) = false ∧
      xor x2 (xor (c ⟨0, by decide⟩ && s2 ⟨0, by decide⟩) (c ⟨1, by decide⟩ && s2 ⟨1, by decide⟩)) = false := by
  intro x1 x2
  let c0 := xor (x1 && s2 ⟨1, by decide⟩) (x2 && s1 ⟨1, by decide⟩)
  let c1 := xor (s1 ⟨0, by decide⟩ && x2) (s2 ⟨0, by decide⟩ && x1)
  refine ⟨fun p => if p.val = 0 then c0 else c1, ?_, ?_⟩
  · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, c0, c1]
    have hck : ∀ a b c d x y : Bool,
        xor (a && d) (b && c) = true →
        xor x (xor (xor (x && d) (y && b) && a) (xor (a && y) (c && x) && b)) = false := by decide
    exact hck _ _ _ _ x1 x2 hdet
  · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, c0, c1]
    have hck : ∀ a b c d x y : Bool,
        xor (a && d) (b && c) = true →
        xor y (xor (xor (x && d) (y && b) && c) (xor (a && y) (c && x) && d)) = false := by decide
    exact hck _ _ _ _ x1 x2 hdet

/-- **EXACT `+3` Direct-Sum Additivity for `T_2 = F_2[y]/(y^2)` over `F_2`**:
    For ANY `F_2` tensor `T`, `rk_{F_2}(T ⊕ T_2) ≥ rk_{F_2}(T) + 3`! -/
theorem F2_direct_sum_T2_add3 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin (na + 2) → Bool}
    {v : Fin r → Fin (nb + 2) → Bool}
    {w : Fin r → Fin (nc + 2) → Bool}
    (h : IsScheme3 (DirectSumF2 T (PolyTruncF2 2)) r u v w) :
    3 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 3 ∧
      ∃ (u' : Fin r' → Fin na → Bool) (v' : Fin r' → Fin nb → Bool) (w' : Fin r' → Fin nc → Bool),
        IsScheme3 T r' u' v' w' := by
  let hasWT : Fin r → Bool := fun t => (List.finRange nc).any (fun k => w t ⟨k.val, by omega⟩)
  let S := (List.finRange r).filter hasWT
  let A := (List.finRange r).filter (fun t => !hasWT t)
  have hS_nd : S.Nodup := (List.nodup_finRange r).filter _
  have hA_nd : A.Nodup := (List.nodup_finRange r).filter _
  have hSA_len : S.length + A.length = r := by
    have hs := filter_split_length (List.finRange r) hasWT
    rw [List.length_finRange] at hs; exact hs
  have hA_wzero : ∀ t : Fin r, t ∉ S → ∀ k : Fin nc, w t ⟨k.val, by omega⟩ = false := by
    intro t ht k
    apply Classical.byContradiction; intro hnz
    have htrue : w t ⟨k.val, by omega⟩ = true := by
      cases hb : w t ⟨k.val, by omega⟩
      · exact absurd hb hnz
      · rfl
    apply ht; apply List.mem_filter.mpr
    refine ⟨List.mem_finRange t, List.any_eq_true.mpr ⟨k, List.mem_finRange k, htrue⟩⟩
  have h_notS_memA : ∀ t : Fin r, t ∉ S → t ∈ A := by
    intro t ht; apply List.mem_filter.mpr; refine ⟨List.mem_finRange t, ?_⟩
    cases hwt : hasWT t
    · rfl
    · exact absurd (List.mem_filter.mpr ⟨List.mem_finRange t, hwt⟩) ht
  let u2 : Fin r → Fin 2 → Bool := fun t p => u t ⟨na + p.val, by omega⟩
  let v2 : Fin r → Fin 2 → Bool := fun t p => v t ⟨nb + p.val, by omega⟩
  -- Case 1: |A| ≥ 3
  by_cases hA3 : 3 ≤ A.length
  · obtain ⟨u', v', w', hT⟩ := directSumF2_scheme_on_list h S hS_nd
      (fun _ _ => false) (fun _ _ => false)
      (fun t ht i j k => by rw [hA_wzero t ht k, Bool.and_false])
    exact ⟨by omega, S.length, by omega, u', v', w', hT⟩
  -- Case 2: |A| = 2 -> must exist t0 ∈ S with u2 t0 ≠ 0 (else A computes T_2!)
  by_cases hA2 : A.length = 2
  · have hex_u2 : ∃ t0 ∈ S, u2 t0 ⟨0, by decide⟩ = true ∨ u2 t0 ⟨1, by decide⟩ = true := by
      apply Classical.byContradiction; intro hno
      obtain ⟨uK, vK, wK, hK⟩ := directSumF2_restrict_K h A hA_nd
        (fun t htA i j k => by
          have htS : t ∈ S := Classical.byContradiction (fun hs => htA (h_notS_memA t hs))
          have hboth : ¬ (u2 t ⟨0, by decide⟩ = true ∨ u2 t ⟨1, by decide⟩ = true) := fun h' => hno ⟨t, htS, h'⟩
          have hf : u t ⟨na + i.val, by omega⟩ = false := by
            rcases i with ⟨iv, hiv⟩
            have hc : iv = 0 ∨ iv = 1 := by omega
            rcases hc with rfl | rfl
            · cases hu : u2 t ⟨0, by decide⟩
              · exact hu
              · exact absurd (Or.inl hu) hboth
            · cases hu : u2 t ⟨1, by decide⟩
              · exact hu
              · exact absurd (Or.inr hu) hboth
          rw [hf, Bool.false_and, Bool.false_and])
      exact T2_no_scheme_le2 (by omega) hK
    obtain ⟨t0, ht0S, ht0nz⟩ := hex_u2
    obtain ⟨d, hd⟩ := elim1_f2_2d (u2 t0) ht0nz
    let L := S.erase t0
    have hL_nd : L.Nodup := hS_nd.erase t0
    have hL_len : L.length + 1 = S.length := by
      have hpos := List.length_pos_of_mem ht0S
      rw [List.length_erase_of_mem ht0S]; omega
    let Amat : Fin na → Fin 2 → Bool := fun i p => u t0 ⟨i.val, by omega⟩ && d p
    obtain ⟨u', v', w', hT⟩ := directSumF2_scheme_on_list h L hL_nd Amat (fun _ _ => false)
      (fun t htL i j k => by
        by_cases hteq : t = t0
        · subst hteq
          have hu0 : xor (u t ⟨i.val, by omega⟩) (lx (List.finRange 2) (fun p => Amat i p && u2 t p)) = false := by
            rw [lx_fin2]; dsimp only [Amat]
            have hf : ∀ x d0 u0 d1 u1 : Bool,
                xor ((x && d0) && u0) ((x && d1) && u1) = (x && xor (d0 && u0) (d1 && u1)) := by decide
            rw [hf, hd, Bool.and_true, Bool.xor_self]
          rw [hu0, Bool.false_and, Bool.false_and]
        · have htS : t ∉ S := fun hm => htL ((List.mem_erase_of_ne hteq).mpr hm)
          rw [hA_wzero t htS k, Bool.and_false])
    exact ⟨by omega, L.length, by omega, u', v', w', hT⟩
  -- Case 3: |A| = 1 -> need 2 distinct terms t1, t2 ∈ S with u2 t1 ≠ 0 ∧ v2 t2 ≠ 0!
  -- Proof: if no such distinct pair exists, either all u2=0 on S (A computes T_2), or all v2=0 on S (A computes T_2),
  -- or all nonzero u2 and v2 on S sit on a single t0 ∈ S (then A ∪ {t0} of size 2 computes T_2, contradiction!)!
  by_cases hA1 : A.length = 1
  · have hex_pair : ∃ t1 ∈ S, ∃ t2 ∈ S, t1 ≠ t2 ∧
        (u2 t1 ⟨0, by decide⟩ = true ∨ u2 t1 ⟨1, by decide⟩ = true) ∧
        (v2 t2 ⟨0, by decide⟩ = true ∨ v2 t2 ⟨1, by decide⟩ = true) := by
      apply Classical.byContradiction; intro hnopair
      -- Check if ∃ t0 ∈ S with u2 t0 ≠ 0
      by_cases hexu : ∃ t0 ∈ S, u2 t0 ⟨0, by decide⟩ = true ∨ u2 t0 ⟨1, by decide⟩ = true
      · obtain ⟨t0, ht0S, ht0u⟩ := hexu
        -- Then for EVERY t ∈ S with t ≠ t0, v2 t = 0! So t0 :: A (size 2!) computes T_2!
        have ht0_notA : t0 ∉ A := by
          intro hmemA
          have h1 := (List.mem_filter.mp ht0S).2
          have h2 := (List.mem_filter.mp hmemA).2
          simp [h1] at h2
        have hnd2 : (t0 :: A).Nodup := List.nodup_cons.mpr ⟨ht0_notA, hA_nd⟩
        obtain ⟨uK, vK, wK, hK⟩ := directSumF2_restrict_K h (t0 :: A) hnd2
          (fun t ht2 i j k => by
            have hne0 : t ≠ t0 := fun he => ht2 (by simp [he])
            have htnotA : t ∉ A := fun hm => ht2 (by simp [hm])
            have htS : t ∈ S := Classical.byContradiction (fun hs => htnotA (h_notS_memA t hs))
            have hvb : ¬ (v2 t ⟨0, by decide⟩ = true ∨ v2 t ⟨1, by decide⟩ = true) :=
              fun hv => hnopair ⟨t0, ht0S, t, htS, hne0.symm, ht0u, hv⟩
            have hvf : v t ⟨nb + j.val, by omega⟩ = false := by
              rcases j with ⟨jv, hjv⟩
              have hc : jv = 0 ∨ jv = 1 := by omega
              rcases hc with rfl | rfl
              · cases hv : v2 t ⟨0, by decide⟩
                · exact hv
                · exact absurd (Or.inl hv) hvb
              · cases hv : v2 t ⟨1, by decide⟩
                · exact hv
                · exact absurd (Or.inr hv) hvb
            rw [hvf, Bool.and_false, Bool.false_and])
        exact T2_no_scheme_le2 (by simp [hA1]) hK
      · -- u2 = 0 on all of S -> A (size 1) computes T_2!
        obtain ⟨uK, vK, wK, hK⟩ := directSumF2_restrict_K h A hA_nd
          (fun t htA i j k => by
            have htS : t ∈ S := Classical.byContradiction (fun hs => htA (h_notS_memA t hs))
            have hub : ¬ (u2 t ⟨0, by decide⟩ = true ∨ u2 t ⟨1, by decide⟩ = true) := fun hu => hexu ⟨t, htS, hu⟩
            have huf : u t ⟨na + i.val, by omega⟩ = false := by
              rcases i with ⟨iv, hiv⟩
              have hc : iv = 0 ∨ iv = 1 := by omega
              rcases hc with rfl | rfl
              · cases hu : u2 t ⟨0, by decide⟩
                · exact hu
                · exact absurd (Or.inl hu) hub
              · cases hu : u2 t ⟨1, by decide⟩
                · exact hu
                · exact absurd (Or.inr hu) hub
            rw [huf, Bool.false_and, Bool.false_and])
        exact T2_no_scheme_le2 (by omega) hK
    obtain ⟨t1, ht1S, t2, ht2S, hne12, ht1u, ht2v⟩ := hex_pair
    obtain ⟨du, hdu⟩ := elim1_f2_2d (u2 t1) ht1u
    obtain ⟨dv, hdv⟩ := elim1_f2_2d (v2 t2) ht2v
    let Amat : Fin na → Fin 2 → Bool := fun i p => u t1 ⟨i.val, by omega⟩ && du p
    let Bmat : Fin nb → Fin 2 → Bool := fun j q => v t2 ⟨j.val, by omega⟩ && dv q
    let L := (S.erase t1).erase t2
    have ht2_in : t2 ∈ S.erase t1 := (List.mem_erase_of_ne hne12.symm).mpr ht2S
    have hL_nd : L.Nodup := (hS_nd.erase t1).erase t2
    have hL_len : L.length + 2 = S.length := by
      have l1 := List.length_erase_of_mem ht1S
      have l2 := List.length_erase_of_mem ht2_in
      have p1 := List.length_pos_of_mem ht1S
      have p2 := List.length_pos_of_mem ht2_in
      dsimp only [L]; omega
    obtain ⟨u', v', w', hT⟩ := directSumF2_scheme_on_list h L hL_nd Amat Bmat
      (fun t htL i j k => by
        by_cases h1 : t = t1
        · subst h1
          have hu0 : xor (u t ⟨i.val, by omega⟩) (lx (List.finRange 2) (fun p => Amat i p && u2 t p)) = false := by
            rw [lx_fin2]; dsimp only [Amat]
            have hf : ∀ x d0 u0 d1 u1 : Bool,
                xor ((x && d0) && u0) ((x && d1) && u1) = (x && xor (d0 && u0) (d1 && u1)) := by decide
            rw [hf, hdu, Bool.and_true, Bool.xor_self]
          rw [hu0, Bool.false_and, Bool.false_and]
        · by_cases h2 : t = t2
          · subst h2
            have hv0 : xor (v t ⟨j.val, by omega⟩) (lx (List.finRange 2) (fun q => Bmat j q && v2 t q)) = false := by
              rw [lx_fin2]; dsimp only [Bmat]
              have hf : ∀ x d0 v0 d1 v1 : Bool,
                  xor ((x && d0) && v0) ((x && d1) && v1) = (x && xor (d0 && v0) (d1 && v1)) := by decide
              rw [hf, hdv, Bool.and_true, Bool.xor_self]
            rw [hv0, Bool.and_false, Bool.false_and]
          · have htS : t ∉ S := fun hm => htL ((List.mem_erase_of_ne h2).mpr ((List.mem_erase_of_ne h1).mpr hm))
            rw [hA_wzero t htS k, Bool.and_false])
    exact ⟨by omega, L.length, by omega, u', v', w', hT⟩
  -- Case 4: |A| = 0 -> S = all of Fin r! Pick det(u2 t1, u2 t2) = true, then ∃ t3 ∉ {t1,t2} with v2 t3 ≠ 0!
  · have hA0 : A.length = 0 := by omega
    have hS_all : ∀ t : Fin r, t ∈ S := fun t => Classical.byContradiction (fun hs => by
      have hpos := List.length_pos_of_mem (h_notS_memA t hs); omega)
    have hex_u2_ind : ∃ t1 t2 : Fin r,
        xor (u2 t1 ⟨0, by decide⟩ && u2 t2 ⟨1, by decide⟩)
            (u2 t1 ⟨1, by decide⟩ && u2 t2 ⟨0, by decide⟩) = true := by
      apply Classical.byContradiction; intro hnodet
      have hex_a : ∃ a0 a1 : Bool, (a0 = true ∨ a1 = true) ∧
          ∀ t : Fin r, xor (a0 && u2 t ⟨0, by decide⟩) (a1 && u2 t ⟨1, by decide⟩) = false := by
        by_cases hallz : ∀ t : Fin r, u2 t ⟨0, by decide⟩ = false ∧ u2 t ⟨1, by decide⟩ = false
        · exact ⟨true, false, Or.inl rfl, fun t => by rw [(hallz t).1]; rfl⟩
        · have hex1 : ∃ t1 : Fin r, u2 t1 ⟨0, by decide⟩ = true ∨ u2 t1 ⟨1, by decide⟩ = true := by
            apply Classical.byContradiction; intro hno1; apply hallz; intro t
            exact ⟨by cases hu : u2 t ⟨0, by decide⟩; rfl; exact absurd ⟨t, Or.inl hu⟩ hno1,
                   by cases hu : u2 t ⟨1, by decide⟩; rfl; exact absurd ⟨t, Or.inr hu⟩ hno1⟩
          obtain ⟨t1, ht1⟩ := hex1
          refine ⟨u2 t1 ⟨1, by decide⟩, u2 t1 ⟨0, by decide⟩, ht1.symm, fun t => ?_⟩
          have hd0 : xor (u2 t1 ⟨0, by decide⟩ && u2 t ⟨1, by decide⟩)
                         (u2 t1 ⟨1, by decide⟩ && u2 t ⟨0, by decide⟩) = false := by
            cases hd : xor (u2 t1 ⟨0, by decide⟩ && u2 t ⟨1, by decide⟩) (u2 t1 ⟨1, by decide⟩ && u2 t ⟨0, by decide⟩)
            · rfl
            · exact absurd ⟨t1, t, hd⟩ hnodet
          rw [Bool.xor_comm]; exact hd0
      obtain ⟨a0, a1, ha, ha_orth⟩ := hex_a
      -- Evaluate a * (1, 0) in T_2: gives a ≠ 0, contradicting sum = 0!
      have hT2_eval : ∀ k : Fin 2,
          xor (a0 && PolyTruncF2 2 ⟨0, by decide⟩ ⟨0, by decide⟩ k)
              (a1 && PolyTruncF2 2 ⟨1, by decide⟩ ⟨0, by decide⟩ k) = false := by
        intro k
        have getK : ∀ i : Fin 2,
            lx (List.finRange r) (fun t => u2 t i && v2 t ⟨0, by decide⟩ && w t ⟨nc + k.val, by omega⟩) =
            PolyTruncF2 2 i ⟨0, by decide⟩ k := by
          intro i
          have hi := h ⟨na + i.val, by omega⟩ ⟨nb, by omega⟩ ⟨nc + k.val, by omega⟩
          have h1 : ¬ (na + i.val < na) := by omega
          have h2 : ¬ (nb < nb) := by omega
          have h3 : ¬ (nc + k.val < nc) := by omega
          simp only [DirectSumF2, h1, h2, h3, ↓reduceDIte] at hi
          have e1 : (⟨na + i.val - na, by omega⟩ : Fin 2) = i := Fin.ext (by dsimp only; omega)
          have e2 : (⟨nb - nb, by omega⟩ : Fin 2) = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
          have e3 : (⟨nc + k.val - nc, by omega⟩ : Fin 2) = k := Fin.ext (by dsimp only; omega)
          rw [e1, e2, e3] at hi; exact hi
        rw [← getK ⟨0, by decide⟩, ← getK ⟨1, by decide⟩, lx_and_left, lx_and_left, ← lx_xor]
        apply lx_zero_of_all; intro t _
        have hf : ∀ a0 a1 u0 u1 v0 w0 : Bool,
            xor (a0 && (u0 && v0 && w0)) (a1 && (u1 && v0 && w0)) =
            (xor (a0 && u0) (a1 && u1) && (v0 && w0)) := by decide
        rw [hf, ha_orth t, Bool.false_and]
      have h0 := hT2_eval ⟨0, by decide⟩
      have h1 := hT2_eval ⟨1, by decide⟩
      simp [PolyTruncF2] at h0 h1
      rcases ha with rfl | rfl <;> simp at h0 h1
    obtain ⟨t1, t2, hdet⟩ := hex_u2_ind
    have hne12 : t1 ≠ t2 := by
      intro he; subst he
      have hz : ∀ a b : Bool, xor (a && b) (b && a) = false := by decide
      rw [hz] at hdet; exact Bool.noConfusion hdet
    have hex_t3 : ∃ t3 : Fin r, t3 ≠ t1 ∧ t3 ≠ t2 ∧
        (v2 t3 ⟨0, by decide⟩ = true ∨ v2 t3 ⟨1, by decide⟩ = true) := by
      apply Classical.byContradiction; intro hno3
      have hnd12 : ([t1, t2] : List (Fin r)).Nodup := by simp [hne12]
      obtain ⟨uK, vK, wK, hK⟩ := directSumF2_restrict_K h [t1, t2] hnd12
        (fun t ht12 i j k => by
          have hne1 : t ≠ t1 := fun he => ht12 (by simp [he])
          have hne2 : t ≠ t2 := fun he => ht12 (by simp [he])
          have hvb : ¬ (v2 t ⟨0, by decide⟩ = true ∨ v2 t ⟨1, by decide⟩ = true) :=
            fun hv => hno3 ⟨t, hne1, hne2, hv⟩
          have hvf : v t ⟨nb + j.val, by omega⟩ = false := by
            rcases j with ⟨jv, hjv⟩
            have hc : jv = 0 ∨ jv = 1 := by omega
            rcases hc with rfl | rfl
            · cases hv : v2 t ⟨0, by decide⟩
              · exact hv
              · exact absurd (Or.inl hv) hvb
            · cases hv : v2 t ⟨1, by decide⟩
              · exact hv
              · exact absurd (Or.inr hv) hvb
          rw [hvf, Bool.and_false, Bool.false_and])
      exact T2_no_scheme_le2 (Nat.le_refl 2) hK
    obtain ⟨t3, hne31, hne32, ht3v⟩ := hex_t3
    have hA_ex : ∀ i : Fin na, ∃ c : Fin 2 → Bool,
        xor (u t1 ⟨i.val, by omega⟩) (lx (List.finRange 2) (fun p => c p && u2 t1 p)) = false ∧
        xor (u t2 ⟨i.val, by omega⟩) (lx (List.finRange 2) (fun p => c p && u2 t2 p)) = false := by
      intro i
      obtain ⟨c, hc1, hc2⟩ := elim2_f2_2d (u2 t1) (u2 t2) hdet (u t1 ⟨i.val, by omega⟩) (u t2 ⟨i.val, by omega⟩)
      exact ⟨c, by rw [lx_fin2]; exact hc1, by rw [lx_fin2]; exact hc2⟩
    let Amat : Fin na → Fin 2 → Bool := fun i => Classical.choose (hA_ex i)
    have hA_t1 : ∀ i : Fin na, xor (u t1 ⟨i.val, by omega⟩) (lx (List.finRange 2) (fun p => Amat i p && u2 t1 p)) = false :=
      fun i => (Classical.choose_spec (hA_ex i)).1
    have hA_t2 : ∀ i : Fin na, xor (u t2 ⟨i.val, by omega⟩) (lx (List.finRange 2) (fun p => Amat i p && u2 t2 p)) = false :=
      fun i => (Classical.choose_spec (hA_ex i)).2
    obtain ⟨dv, hdv⟩ := elim1_f2_2d (v2 t3) ht3v
    let Bmat : Fin nb → Fin 2 → Bool := fun j q => v t3 ⟨j.val, by omega⟩ && dv q
    let L := (((List.finRange r).erase t1).erase t2).erase t3
    have ht1_m : t1 ∈ List.finRange r := List.mem_finRange t1
    have ht2_m : t2 ∈ (List.finRange r).erase t1 := (List.mem_erase_of_ne hne12.symm).mpr (List.mem_finRange t2)
    have ht3_m : t3 ∈ ((List.finRange r).erase t1).erase t2 :=
      (List.mem_erase_of_ne hne32).mpr ((List.mem_erase_of_ne hne31).mpr (List.mem_finRange t3))
    have hL_nd : L.Nodup := (((List.nodup_finRange r).erase t1).erase t2).erase t3
    have hL_len : L.length + 3 = r := by
      have l1 := List.length_erase_of_mem ht1_m
      have l2 := List.length_erase_of_mem ht2_m
      have l3 := List.length_erase_of_mem ht3_m
      have p1 := List.length_pos_of_mem ht1_m
      have p2 := List.length_pos_of_mem ht2_m
      have p3 := List.length_pos_of_mem ht3_m
      rw [List.length_finRange] at l1 p1
      dsimp only [L]; omega
    obtain ⟨u', v', w', hT⟩ := directSumF2_scheme_on_list h L hL_nd Amat Bmat
      (fun t htL i j k => by
        by_cases h1 : t = t1
        · subst h1; rw [hA_t1 i, Bool.false_and, Bool.false_and]
        · by_cases h2 : t = t2
          · subst h2; rw [hA_t2 i, Bool.false_and, Bool.false_and]
          · by_cases h3 : t = t3
            · subst h3
              have hv0 : xor (v t ⟨j.val, by omega⟩) (lx (List.finRange 2) (fun q => Bmat j q && v2 t q)) = false := by
                rw [lx_fin2]; dsimp only [Bmat]
                have hf : ∀ x d0 v0 d1 v1 : Bool,
                    xor ((x && d0) && v0) ((x && d1) && v1) = (x && xor (d0 && v0) (d1 && v1)) := by decide
                rw [hf, hdv, Bool.and_true, Bool.xor_self]
              rw [hv0, Bool.and_false, Bool.false_and]
            · exact absurd ((List.mem_erase_of_ne h3).mpr ((List.mem_erase_of_ne h2).mpr ((List.mem_erase_of_ne h1).mpr (List.mem_finRange t)))) htL)
    exact ⟨by omega, L.length, by omega, u', v', w', hT⟩

/-! ### 6. Explicit CRT Isomorphisms: `F_2: C_{10} ≅ F_{16}[y]/(y^2) ⊕ T_2` and `F_3: Cneg_8 ≅ F_{81} ⊕ F_{81}` -/

private def bitOfRow10 (rows : List Nat) (i j : Fin 10) : Bool :=
  ((rows.getD i.val 0 / (1 <<< j.val)) % 2) == 1

/-- CRT input matrix `A = B = M_inv^T` for `F_2: C_{10} → F_{16}[y]/(y^2) ⊕ T_2`. -/
def A_F2_C10_rows : List Nat :=
  [340, 320, 68, 277, 957, 660, 396, 891, 341, 1023]

/-- CRT output matrix `C = M_fwd` for `F_2: C_{10} → F_{16}[y]/(y^2) ⊕ T_2`. -/
def C_F2_C10_rows : List Nat :=
  [561, 792, 660, 990, 34, 544, 40, 680, 1023, 682]

def A_F2_C10 (i j : Fin 10) : Bool := bitOfRow10 A_F2_C10_rows i j
def C_F2_C10 (i j : Fin 10) : Bool := bitOfRow10 C_F2_C10_rows i j

private def M1_F2_C10 (i' j k : Fin 10) : Bool :=
  lx (List.finRange 10) (fun i => A_F2_C10 i' i && PolyCycF2 10 i j k)
private def M2_F2_C10 (i' j' k : Fin 10) : Bool :=
  lx (List.finRange 10) (fun j => A_F2_C10 j' j && M1_F2_C10 i' j k)

private theorem C10_F2_step3 :
    ∀ i' j' k' : Fin 10,
      lx (List.finRange 10) (fun k => C_F2_C10 k' k && M2_F2_C10 i' j' k) =
      DirectSumF2 F16y2Tensor (PolyTruncF2 2) i' j' k' := by
  decide

/-- Exact CRT tensor isomorphism `F_2: C_{10} ≅ F_{16}[y]/(y^2) ⊕ T_2`. -/
theorem tensor_iso_F2_C10 :
    ∀ i' j' k' : Fin 10,
      transformTensor (PolyCycF2 10) A_F2_C10 A_F2_C10 C_F2_C10 i' j' k' =
      DirectSumF2 F16y2Tensor (PolyTruncF2 2) i' j' k' :=
  transformTensor_of_steps (fun _ _ _ => rfl) (fun _ _ _ => rfl) C10_F2_step3

/-- **`F_2: rk(C_{10}) ≥ rk(F_{16}[y]/(y^2)) + 3`** (pure Lean-4 kernel theorem!). -/
theorem F2_C10_drop3_F16y2 {r : Nat}
    {u v w : Fin r → Fin 10 → Bool}
    (h : IsScheme3 (PolyCycF2 10) r u v w) :
    3 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 3 ∧
      ∃ (u' v' w' : Fin r' → Fin 8 → Bool), IsScheme3 F16y2Tensor r' u' v' w' := by
  have htr := IsScheme3_transform h A_F2_C10 A_F2_C10 C_F2_C10
  have hds : IsScheme3 (DirectSumF2 F16y2Tensor (PolyTruncF2 2)) r
      (fun t => matVec A_F2_C10 (u t))
      (fun t => matVec A_F2_C10 (v t))
      (fun t => matVec C_F2_C10 (w t)) := by
    intro i j k; rw [← tensor_iso_F2_C10 i j k]; exact htr i j k
  exact F2_direct_sum_T2_add3 hds

private def f3OfNat (n : Nat) : F3 :=
  match n % 3 with
  | 0 => f3Zero
  | 1 => f3One
  | _ => f3Two

/-- CRT input matrix `A = B = M_inv^T` for `F_3: Cneg_8 → F_{81} ⊕ F_{81}`. -/
def A_F3_Cneg8 (i j : Fin 8) : F3 :=
  let rows : List (List Nat) := [
    [2, 0, 1, 0, 0, 0, 1, 0],
    [0, 2, 0, 1, 0, 0, 0, 1],
    [2, 0, 2, 0, 1, 0, 0, 0],
    [0, 2, 0, 2, 0, 1, 0, 0],
    [2, 0, 2, 0, 0, 0, 2, 0],
    [0, 2, 0, 0, 0, 2, 0, 1],
    [2, 0, 0, 0, 2, 0, 1, 0],
    [0, 0, 0, 2, 0, 1, 0, 1]
  ]
  f3OfNat ((rows.getD i.val []).getD j.val 0)

/-- CRT output matrix `C = M_fwd` for `F_3: Cneg_8 → F_{81} ⊕ F_{81}`. -/
def C_F3_Cneg8 (i j : Fin 8) : F3 :=
  let rows : List (List Nat) := [
    [1, 0, 0, 0, 1, 0, 2, 0],
    [0, 1, 0, 0, 0, 1, 0, 2],
    [0, 0, 1, 0, 2, 0, 2, 0],
    [0, 0, 0, 1, 0, 2, 0, 2],
    [1, 0, 1, 0, 2, 0, 0, 0],
    [0, 1, 0, 2, 0, 0, 0, 2],
    [0, 0, 1, 0, 1, 0, 2, 0],
    [0, 1, 0, 1, 0, 2, 0, 0]
  ]
  f3OfNat ((rows.getD i.val []).getD j.val 0)

private def M1_F3_Cneg8 (i' j k : Fin 8) : F3 :=
  sumF3 (List.finRange 8) (fun i => f3Mul (A_F3_Cneg8 i' i) (PolyNegCycF3 8 i j k))
private def M2_F3_Cneg8 (i' j' k : Fin 8) : F3 :=
  sumF3 (List.finRange 8) (fun j => f3Mul (A_F3_Cneg8 j' j) (M1_F3_Cneg8 i' j k))

private theorem Cneg8_F3_step3 :
    ∀ i' j' k' : Fin 8,
      sumF3 (List.finRange 8) (fun k => f3Mul (C_F3_Cneg8 k' k) (M2_F3_Cneg8 i' j' k)) =
      DirectSumF3 F81Tensor F81Tensor i' j' k' := by
  decide

/-- Exact CRT tensor isomorphism `F_3: Cneg_8 ≅ F_{81} ⊕ F_{81}`. -/
theorem tensor_iso_Cneg8_F81 :
    ∀ i' j' k' : Fin 8,
      transformTensorF3 (PolyNegCycF3 8) A_F3_Cneg8 A_F3_Cneg8 C_F3_Cneg8 i' j' k' =
      DirectSumF3 F81Tensor F81Tensor i' j' k' :=
  transformTensorF3_of_steps (fun _ _ _ => rfl) (fun _ _ _ => rfl) Cneg8_F3_step3

/-! ### 7. Linear Algebra over `F_3^d` & Edmonds' Matroid-Union Theorem (`matroid_union_F3`) -/

/-- `x` lies in the `F_3`-linear span of `{f t : t ∈ L}`. -/
def InSpanF3 {s d : Nat} (f : Fin s → Fin d → F3) (L : List (Fin s)) (x : Fin d → F3) : Prop :=
  ∃ c : Fin s → F3, ∀ i : Fin d, sumF3 L (fun t => f3Mul (c t) (f t i)) = x i

/-- `{f t : t ∈ L}` is `F_3`-linearly independent (and `L` has no duplicates). -/
def LinIndepF3 {s d : Nat} (f : Fin s → Fin d → F3) (L : List (Fin s)) : Prop :=
  L.Nodup ∧ ∀ c : Fin s → F3,
    (∀ i : Fin d, sumF3 L (fun t => f3Mul (c t) (f t i)) = f3Zero) →
    ∀ t ∈ L, c t = f3Zero

private theorem f3_inv_mul (a : F3) (ha : a ≠ f3Zero) : f3Mul a a = f3One := by
  have hk : ∀ x : F3, x ≠ f3Zero → f3Mul x x = f3One := by decide
  exact hk a ha

private theorem inSpan_zero {s d : Nat} (f : Fin s → Fin d → F3) (L : List (Fin s)) :
    InSpanF3 f L (fun _ => f3Zero) :=
  ⟨fun _ => f3Zero, fun _ => sumF3_zero_of_all L _ (fun _ _ => f3Mul_zero_left _)⟩

private theorem inSpan_mem {s d : Nat} (f : Fin s → Fin d → F3) {L : List (Fin s)}
    (hnd : L.Nodup) {x : Fin s} (hx : x ∈ L) : InSpanF3 f L (f x) := by
  refine ⟨fun t => if t = x then f3One else f3Zero, fun i => ?_⟩
  have hperm : L.Perm (x :: L.erase x) := List.perm_cons_erase hx
  rw [sumF3_perm hperm]
  simp only [sumF3, ↓reduceIte, f3Mul_one_left]
  have hrest : sumF3 (L.erase x) (fun t => f3Mul (if t = x then f3One else f3Zero) (f t i)) = f3Zero := by
    apply sumF3_zero_of_all; intro t ht
    have hne : t ≠ x := fun he => by
      subst he; exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1 ht
    simp [hne, f3Mul_zero_left]
  rw [hrest, f3Add_zero_right]

private theorem inSpan_mono {s d : Nat} (f : Fin s → Fin d → F3) {L1 L2 : List (Fin s)}
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup) (hsub : ∀ t ∈ L1, t ∈ L2) {x : Fin d → F3}
    (hx : InSpanF3 f L1 x) : InSpanF3 f L2 x := by
  obtain ⟨c, hc⟩ := hx
  let c' : Fin s → F3 := fun t => if L1.contains t then c t else f3Zero
  refine ⟨c', fun i => ?_⟩
  let p : Fin s → Bool := fun t => L1.contains t
  rw [sumF3_filter_split L2 p]
  have hrest : sumF3 (L2.filter (fun t => !p t)) (fun t => f3Mul (c' t) (f t i)) = f3Zero := by
    apply sumF3_zero_of_all; intro t ht
    have hp := (List.mem_filter.mp ht).2
    have hct : L1.contains t = false := by
      cases hc' : L1.contains t
      · rfl
      · simp only [p, hc'] at hp; exact Bool.noConfusion hp
    dsimp only [c']; rw [hct]; simp only [Bool.false_eq_true, ↓reduceIte, f3Mul_zero_left]
  rw [hrest, f3Add_zero_right]
  have hperm : (L2.filter p).Perm L1 := by
    apply (List.perm_ext_iff_of_nodup (hnd2.filter p) hnd1).mpr
    intro t; simp only [List.mem_filter, p, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨hsub t h, h⟩⟩
  rw [sumF3_perm hperm]
  rw [← hc i]
  apply sumF3_congr; intro t ht
  dsimp only [c']; rw [List.contains_iff_mem.mpr ht]; rfl

private theorem inSpan_scale {s d : Nat} (f : Fin s → Fin d → F3) {L : List (Fin s)}
    {x : Fin d → F3} (a : F3) (hx : InSpanF3 f L x) :
    InSpanF3 f L (fun i => f3Mul a (x i)) := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨fun t => f3Mul a (c t), fun i => ?_⟩
  dsimp only
  rw [← hc i, sumF3_mul_left]
  apply sumF3_congr; intro t _; exact f3Mul_assoc _ _ _

private theorem inSpan_add {s d : Nat} (f : Fin s → Fin d → F3) {L : List (Fin s)}
    {x y : Fin d → F3} (hx : InSpanF3 f L x) (hy : InSpanF3 f L y) :
    InSpanF3 f L (fun i => f3Add (x i) (y i)) := by
  obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
  refine ⟨fun t => f3Add (cx t) (cy t), fun i => ?_⟩
  dsimp only
  rw [← hcx i, ← hcy i, ← sumF3_add]
  apply sumF3_congr; intro t _; exact f3Mul_add_right _ _ _

private theorem inSpan_trans {s d : Nat} (f : Fin s → Fin d → F3) {L1 L2 : List (Fin s)}
    (h12 : ∀ t ∈ L1, InSpanF3 f L2 (f t)) {x : Fin d → F3} (hx : InSpanF3 f L1 x) :
    InSpanF3 f L2 x := by
  obtain ⟨c, hc⟩ := hx
  have hsum : ∀ (K : List (Fin s)), (∀ t ∈ K, InSpanF3 f L2 (f t)) →
      InSpanF3 f L2 (fun i => sumF3 K (fun t => f3Mul (c t) (f t i))) := by
    intro K hK
    induction K with
    | nil => exact inSpan_zero f L2
    | cons a t ih =>
      exact inSpan_add f (inSpan_scale f (c a) (hK a (by simp))) (ih (fun z hz => hK z (by simp [hz])))
  obtain ⟨c2, hc2⟩ := hsum L1 h12
  exact ⟨c2, fun i => (hc2 i).trans (hc i)⟩

private theorem inSpan_perm {s d : Nat} (f : Fin s → Fin d → F3) {L1 L2 : List (Fin s)}
    (hperm : L1.Perm L2) {x : Fin d → F3} : InSpanF3 f L1 x ↔ InSpanF3 f L2 x :=
  ⟨fun ⟨c, hc⟩ => ⟨c, fun i => by rw [← sumF3_perm hperm]; exact hc i⟩,
   fun ⟨c, hc⟩ => ⟨c, fun i => by rw [sumF3_perm hperm]; exact hc i⟩⟩

private theorem linIndep_perm {s d : Nat} (f : Fin s → Fin d → F3) {L1 L2 : List (Fin s)}
    (hperm : L1.Perm L2) (h1 : LinIndepF3 f L1) : LinIndepF3 f L2 := by
  refine ⟨hperm.nodup_iff.mp h1.1, fun c hc t ht => h1.2 c (fun i => by rw [sumF3_perm hperm]; exact hc i) t (hperm.mem_iff.mpr ht)⟩

private theorem linIndep_cons_of_not_inSpan {s d : Nat} (f : Fin s → Fin d → F3) {I : List (Fin s)}
    (hI : LinIndepF3 f I) {e : Fin s} (he : e ∉ I) (hns : ¬ InSpanF3 f I (f e)) :
    LinIndepF3 f (e :: I) := by
  refine ⟨List.nodup_cons.mpr ⟨he, hI.1⟩, fun c hc t ht => ?_⟩
  have hce : c e = f3Zero := by
    apply Classical.byContradiction; intro hnz
    apply hns
    refine ⟨fun t' => f3Mul (f3Neg (c e)) (c t'), fun i => ?_⟩
    have hi := hc i
    simp only [sumF3] at hi
    dsimp only
    have hmul : sumF3 I (fun t' => f3Mul (f3Mul (f3Neg (c e)) (c t')) (f t' i)) =
        f3Mul (f3Neg (c e)) (sumF3 I (fun t' => f3Mul (c t') (f t' i))) := by
      rw [sumF3_mul_left]; apply sumF3_congr; intro t' _; exact f3Mul_assoc _ _ _
    rw [hmul]
    have hstep : ∀ a b x : F3, a ≠ f3Zero → f3Add (f3Mul a x) b = f3Zero → f3Mul (f3Neg a) b = x := by decide
    exact hstep (c e) _ (f e i) hnz hi
  rcases List.mem_cons.mp ht with rfl | htI
  · exact hce
  · apply hI.2 c (fun i => ?_) t htI
    have hi := hc i
    simp only [sumF3, hce, f3Mul_zero_left, f3Add_zero_left] at hi
    exact hi

/-- Unique linear-combination expansion of `x` in a linearly independent list `I`. -/
private theorem linIndep_unique_coeff {s d : Nat} (f : Fin s → Fin d → F3) {I : List (Fin s)}
    (hI : LinIndepF3 f I) {c1 c2 : Fin s → F3}
    (heq : ∀ i : Fin d, sumF3 I (fun t => f3Mul (c1 t) (f t i)) = sumF3 I (fun t => f3Mul (c2 t) (f t i))) :
    ∀ t ∈ I, c1 t = c2 t := by
  have hdiff : ∀ i : Fin d, sumF3 I (fun t => f3Mul (f3Add (c1 t) (f3Neg (c2 t))) (f t i)) = f3Zero := by
    intro i
    have hsp : sumF3 I (fun t => f3Mul (f3Add (c1 t) (f3Neg (c2 t))) (f t i)) =
        f3Add (sumF3 I (fun t => f3Mul (c1 t) (f t i)))
              (f3Mul f3Two (sumF3 I (fun t => f3Mul (c2 t) (f t i)))) := by
      rw [sumF3_mul_left, ← sumF3_add]
      apply sumF3_congr; intro t _
      have halg : ∀ a b x : F3, f3Mul (f3Add a (f3Neg b)) x = f3Add (f3Mul a x) (f3Mul f3Two (f3Mul b x)) := by decide
      exact halg _ _ _
    rw [hsp, heq i]
    have h0 : ∀ x : F3, f3Add x (f3Mul f3Two x) = f3Zero := by decide
    exact h0 _
  intro t ht
  have hz := hI.2 _ hdiff t ht
  have heq0 : ∀ a b : F3, f3Add a (f3Neg b) = f3Zero → a = b := by decide
  exact heq0 _ _ hz

/-- Single-element basis swap: if `e ∈ span(I)` uses `a ∈ I` (`e ∉ span(I.erase a)`), then
    `e :: I.erase a` is linearly independent with the EXACT SAME span as `I`! -/
private theorem linIndep_swap {s d : Nat} (f : Fin s → Fin d → F3) {I : List (Fin s)}
    (hI : LinIndepF3 f I) {a e : Fin s} (ha : a ∈ I) (he : e ∉ I)
    (hsp : InSpanF3 f I (f e)) (hdep : ¬ InSpanF3 f (I.erase a) (f e)) :
    LinIndepF3 f (e :: I.erase a) ∧
    (∀ x, InSpanF3 f (e :: I.erase a) x ↔ InSpanF3 f I x) := by
  have hperm : I.Perm (a :: I.erase a) := List.perm_cons_erase ha
  have hI_er : LinIndepF3 f (I.erase a) := by
    have hp := linIndep_perm f hperm hI
    refine ⟨(List.nodup_cons.mp hp.1).2, fun c hc t ht => ?_⟩
    let c' : Fin s → F3 := fun x => if x = a then f3Zero else c x
    have hc' : ∀ i, sumF3 (a :: I.erase a) (fun x => f3Mul (c' x) (f x i)) = f3Zero := by
      intro i
      simp only [sumF3, c', ↓reduceIte, f3Mul_zero_left, f3Add_zero_left]
      rw [← hc i]
      apply sumF3_congr; intro x hx
      have hne : x ≠ a := fun hxa => by subst hxa; exact (List.nodup_cons.mp hp.1).1 hx
      simp [hne]
    have hres := hp.2 c' hc' t (by simp [ht])
    have hne : t ≠ a := fun hta => by subst hta; exact (List.nodup_cons.mp hp.1).1 ht
    simpa [c', hne] using hres
  have he_not_er : e ∉ I.erase a := fun hm => he (List.mem_of_mem_erase hm)
  have hind' : LinIndepF3 f (e :: I.erase a) := linIndep_cons_of_not_inSpan f hI_er he_not_er hdep
  -- Express `f a` in terms of `e :: I.erase a`
  obtain ⟨c, hc⟩ := (inSpan_perm f hperm).mp hsp
  have hca_nz : c a ≠ f3Zero := by
    intro hca0
    apply hdep
    refine ⟨c, fun i => ?_⟩
    have hi := hc i
    simp only [sumF3, hca0, f3Mul_zero_left, f3Add_zero_left] at hi
    exact hi
  have hfa_in : InSpanF3 f (e :: I.erase a) (f a) := by
    refine ⟨fun t => if t = e then c a else f3Mul (f3Neg (c a)) (c t), fun i => ?_⟩
    simp only [sumF3, ↓reduceIte]
    have hi := hc i
    simp only [sumF3] at hi
    have hrest : sumF3 (I.erase a) (fun t => f3Mul (if t = e then c a else f3Mul (f3Neg (c a)) (c t)) (f t i)) =
        f3Mul (f3Neg (c a)) (sumF3 (I.erase a) (fun t => f3Mul (c t) (f t i))) := by
      rw [sumF3_mul_left]
      apply sumF3_congr; intro t ht
      have hne : t ≠ e := fun hte => by subst hte; exact he_not_er ht
      simp only [hne, ↓reduceIte, f3Mul_assoc]
    rw [hrest, ← hi]
    have halg : ∀ ca x s : F3, ca ≠ f3Zero →
        f3Add (f3Mul ca (f3Add (f3Mul ca x) s)) (f3Mul (f3Neg ca) s) = x := by decide
    exact halg (c a) (f a i) _ hca_nz
  refine ⟨hind', fun x => ⟨?_, ?_⟩⟩
  · apply inSpan_trans f
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hter
    · exact hsp
    · exact inSpan_mem f hI.1 (List.mem_of_mem_erase hter)
  · apply inSpan_trans f
    intro t ht
    by_cases hta : t = a
    · subst hta; exact hfa_in
    · exact inSpan_mem f hind'.1 (by simp [(List.mem_erase_of_ne hta).mpr ht])

/-- **Chordless multi-swap lemma (15-line induction)**:
    Simultaneously replacing `as = [a_1, ..., a_k] ⊆ I` by `bs = [b_1, ..., b_k]` (disjoint from `I`)
    preserves linear independence AND span whenever `b_m` uses `a_m` and no `b_j` (`j > m`) uses `a_m`! -/
private theorem linIndep_multi_swap {s d : Nat} (f : Fin s → Fin d → F3) :
    ∀ (pairs : List (Fin s × Fin s)) (I : List (Fin s)),
      LinIndepF3 f I →
      (pairs.map Prod.fst).Nodup →
      (pairs.map Prod.snd).Nodup →
      (∀ p ∈ pairs, p.1 ∈ I) →
      (∀ p ∈ pairs, p.2 ∉ I) →
      (∀ p ∈ pairs, InSpanF3 f I (f p.2) ∧ ¬ InSpanF3 f (I.erase p.1) (f p.2)) →
      (∀ (i j : Nat) (hi : i < pairs.length) (hj : j < pairs.length), i < j →
        InSpanF3 f (I.erase pairs[i].1) (f pairs[j].2)) →
      ∃ I' : List (Fin s),
        LinIndepF3 f I' ∧
        I'.length = I.length ∧
        (∀ x, InSpanF3 f I' x ↔ InSpanF3 f I x) ∧
        (∀ t : Fin s, t ∈ I' ↔ (t ∈ pairs.map Prod.snd ∨ (t ∈ I ∧ t ∉ pairs.map Prod.fst))) := by
  intro pairs
  induction pairs with
  | nil =>
    intro I hI _ _ _ _ _ _
    exact ⟨I, hI, rfl, fun _ => Iff.rfl, fun t => by simp⟩
  | cons p rest ih =>
    intro I hI hnd1 hnd2 h1I h2nI hdep hnochord
    have hp1I : p.1 ∈ I := h1I p (by simp)
    have hp2nI : p.2 ∉ I := h2nI p (by simp)
    have hpdep := hdep p (by simp)
    obtain ⟨hI1, hspan1⟩ := linIndep_swap f hI hp1I hp2nI hpdep.1 hpdep.2
    let I1 := p.2 :: I.erase p.1
    have hI1_len : I1.length = I.length := by
      have hpos := List.length_pos_of_mem hp1I
      simp only [I1, List.length_cons, List.length_erase_of_mem hp1I]; omega
    have hp1_not_rest1 : p.1 ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd1).1
    have hp2_not_rest2 : p.2 ∉ rest.map Prod.snd := (List.nodup_cons.mp hnd2).1
    have hrest_in_I1 : ∀ q ∈ rest, q.1 ∈ I1 := by
      intro q hq
      have hne : q.1 ≠ p.1 := fun he => hp1_not_rest1 (List.mem_map.mpr ⟨q, hq, he⟩)
      exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hne).mpr (h1I q (by simp [hq])))
    have hrest_not_I1 : ∀ q ∈ rest, q.2 ∉ I1 := by
      intro q hq hm
      rcases List.mem_cons.mp hm with heq | her
      · exact hp2_not_rest2 (List.mem_map.mpr ⟨q, hq, heq⟩)
      · exact h2nI q (by simp [hq]) (List.mem_of_mem_erase her)
    -- Key: every `q ∈ rest` lies in `span(I.erase p.1)` (no chord from `p.1` to `q.2`!),
    -- so its unique expansion in `I1 = p.2 :: I.erase p.1` has coeff `0` on `p.2` and matches its `I`-expansion!
    have hq_in_er1 : ∀ q ∈ rest, InSpanF3 f (I.erase p.1) (f q.2) := by
      intro q hq
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq
      have hnc := hnochord 0 (idx + 1) (by simp) (by simp [hidx]) (Nat.zero_lt_succ idx)
      simpa [hget] using hnc
    have hrest_dep : ∀ q ∈ rest, InSpanF3 f I1 (f q.2) ∧ ¬ InSpanF3 f (I1.erase q.1) (f q.2) := by
      intro q hq
      refine ⟨(hspan1 _).mpr (hdep q (by simp [hq])).1, fun hbad => (hdep q (by simp [hq])).2 ?_⟩
      -- If `f q.2 ∈ span(I1.erase q.1)`, compare with its expansion in `I.erase p.1 ⊆ I1`!
      -- By unique expansion in `I1`, the `p.2` coefficient MUST be 0, so `f q.2 ∈ span((I.erase p.1).erase q.1) ⊆ span(I.erase q.1)`!
      obtain ⟨cA, hcA⟩ := hbad
      obtain ⟨cB, hcB⟩ := hq_in_er1 q hq
      have hne_qp : q.1 ≠ p.1 := fun he => hp1_not_rest1 (List.mem_map.mpr ⟨q, hq, he⟩)
      have hne_p2q1 : p.2 ≠ q.1 := fun he => h2nI p (by simp) (he ▸ h1I q (by simp [hq]))
      have hI1_er_eq : I1.erase q.1 = p.2 :: (I.erase p.1).erase q.1 := by
        simp only [I1, List.erase_cons, beq_iff_eq, hne_p2q1, ↓reduceIte]
      have hq1_er1 : q.1 ∈ I.erase p.1 := (List.mem_erase_of_ne hne_qp).mpr (h1I q (by simp [hq]))
      have hperm1 : I1.Perm (q.1 :: I1.erase q.1) := List.perm_cons_erase (hrest_in_I1 q hq)
      -- Extend cA to I1 (setting cA'(q.1) = 0) and cB to I1 (setting cB'(p.2) = 0)
      let cA' : Fin s → F3 := fun t => if t = q.1 then f3Zero else cA t
      let cB' : Fin s → F3 := fun t => if t = p.2 then f3Zero else cB t
      have heq_AB : ∀ i, sumF3 I1 (fun t => f3Mul (cA' t) (f t i)) = sumF3 I1 (fun t => f3Mul (cB' t) (f t i)) := by
        intro i
        have hL : sumF3 I1 (fun t => f3Mul (cA' t) (f t i)) = f q.2 i := by
          rw [sumF3_perm hperm1]
          simp only [sumF3, cA', ↓reduceIte, f3Mul_zero_left, f3Add_zero_left]
          rw [← hcA i]
          apply sumF3_congr; intro t ht
          have hnt : t ≠ q.1 := fun h => by subst h; exact (List.nodup_cons.mp (hperm1.nodup_iff.mp hI1.1)).1 ht
          simp [hnt]
        have hR : sumF3 I1 (fun t => f3Mul (cB' t) (f t i)) = f q.2 i := by
          simp only [I1, sumF3, cB', ↓reduceIte, f3Mul_zero_left, f3Add_zero_left]
          rw [← hcB i]
          apply sumF3_congr; intro t ht
          have hnt : t ≠ p.2 := fun h => by subst h; exact (List.nodup_cons.mp hI1.1).1 ht
          simp [hnt]
        rw [hL, hR]
      have huniq := linIndep_unique_coeff f hI1 heq_AB
      have hca_p2 : cA p.2 = f3Zero := by
        have hp2_eq := huniq p.2 (by simp)
        simpa [cA', cB', hne_p2q1] using hp2_eq
      -- Therefore cA restricted to (I.erase p.1).erase q.1 expands f q.2!
      have hin_sub : InSpanF3 f ((I.erase p.1).erase q.1) (f q.2) := by
        refine ⟨cA, fun i => ?_⟩
        have hi := hcA i
        rw [hI1_er_eq, sumF3, hca_p2, f3Mul_zero_left, f3Add_zero_left] at hi
        exact hi
      exact inSpan_mono f ((hI.1.erase p.1).erase q.1) (hI.1.erase q.1)
        (fun t ht => by
          have hne_tq : t ≠ q.1 := fun he => by
            subst he; exact (List.nodup_cons.mp ((List.perm_cons_erase hq1_er1).nodup_iff.mp (hI.1.erase p.1))).1 ht
          exact (List.mem_erase_of_ne hne_tq).mpr (List.mem_of_mem_erase (List.mem_of_mem_erase ht)))
        hin_sub
    have hrest_nc : ∀ (i j : Nat) (hi : i < rest.length) (hj : j < rest.length), i < j →
        InSpanF3 f (I1.erase rest[i].1) (f rest[j].2) := by
      intro i j hi hj hij
      have hnc := hnochord (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (Nat.succ_lt_succ hij)
      simp only [List.getElem_cons_succ] at hnc
      -- Also `rest[j].2 ∈ span(I.erase p.1)`! Compare unique I-expansions: both `p.1` and `rest[i].1` have coeff 0!
      have hj_er1 := hq_in_er1 rest[j] (List.getElem_mem hj)
      obtain ⟨c1, hc1⟩ := hnc
      obtain ⟨c2, hc2⟩ := hj_er1
      let c1' : Fin s → F3 := fun t => if t = rest[i].1 then f3Zero else c1 t
      let c2' : Fin s → F3 := fun t => if t = p.1 then f3Zero else c2 t
      have hperm_ri : I.Perm (rest[i].1 :: I.erase rest[i].1) := List.perm_cons_erase (h1I rest[i] (by simp))
      have hperm_p1 : I.Perm (p.1 :: I.erase p.1) := List.perm_cons_erase hp1I
      have heq_12 : ∀ k, sumF3 I (fun t => f3Mul (c1' t) (f t k)) = sumF3 I (fun t => f3Mul (c2' t) (f t k)) := by
        intro k
        have hL : sumF3 I (fun t => f3Mul (c1' t) (f t k)) = f rest[j].2 k := by
          rw [sumF3_perm hperm_ri]; simp only [sumF3, c1', ↓reduceIte, f3Mul_zero_left, f3Add_zero_left]
          rw [← hc1 k]; apply sumF3_congr; intro t ht
          have hne : t ≠ rest[i].1 := fun h => by subst h; exact (List.nodup_cons.mp (hperm_ri.nodup_iff.mp hI.1)).1 ht
          simp [hne]
        have hR : sumF3 I (fun t => f3Mul (c2' t) (f t k)) = f rest[j].2 k := by
          rw [sumF3_perm hperm_p1]; simp only [sumF3, c2', ↓reduceIte, f3Mul_zero_left, f3Add_zero_left]
          rw [← hc2 k]; apply sumF3_congr; intro t ht
          have hne : t ≠ p.1 := fun h => by subst h; exact (List.nodup_cons.mp (hperm_p1.nodup_iff.mp hI.1)).1 ht
          simp [hne]
        rw [hL, hR]
      have huniq := linIndep_unique_coeff f hI heq_12
      have hne_rip1 : rest[i].1 ≠ p.1 := fun he => hp1_not_rest1 (List.mem_map.mpr ⟨rest[i], List.getElem_mem hi, he⟩)
      have hc2_ri : c2 rest[i].1 = f3Zero := by
        have hri_eq := huniq rest[i].1 (h1I rest[i] (by simp))
        simpa [c1', c2', hne_rip1] using hri_eq.symm
      have hin_both : InSpanF3 f ((I.erase p.1).erase rest[i].1) (f rest[j].2) := by
        have hpr : (I.erase p.1).Perm (rest[i].1 :: (I.erase p.1).erase rest[i].1) :=
          List.perm_cons_erase ((List.mem_erase_of_ne hne_rip1).mpr (h1I rest[i] (by simp)))
        refine ⟨c2, fun k => ?_⟩
        have hk := hc2 k
        rw [sumF3_perm hpr, sumF3, hc2_ri, f3Mul_zero_left, f3Add_zero_left] at hk
        exact hk
      have hne_p2ri : p.2 ≠ rest[i].1 := fun he => hp2nI (he ▸ h1I rest[i] (by simp))
      exact inSpan_mono f ((hI.1.erase p.1).erase rest[i].1) (hI1.1.erase rest[i].1)
        (fun t ht => by
          have : I1.erase rest[i].1 = p.2 :: (I.erase p.1).erase rest[i].1 := by
            simp only [I1, List.erase_cons, beq_iff_eq, hne_p2ri, ↓reduceIte]
          rw [this]; exact List.mem_cons_of_mem _ ht)
        hin_both
    obtain ⟨I', hI', hlen', hspan', hmem'⟩ :=
      ih I1 hI1 (List.nodup_cons.mp hnd1).2 (List.nodup_cons.mp hnd2).2
        hrest_in_I1 hrest_not_I1 hrest_dep hrest_nc
    refine ⟨I', hI', hlen'.trans hI1_len, fun x => (hspan' x).trans (hspan1 x), fun t => ?_⟩
    rw [hmem']
    constructor
    · rintro (hr2 | ⟨htI1, ht_nr1⟩)
      · exact Or.inl (List.mem_cons_of_mem _ hr2)
      · rcases List.mem_cons.mp htI1 with rfl | hter
        · exact Or.inl (by simp)
        · exact Or.inr ⟨List.mem_of_mem_erase hter, fun hm => by
            rcases List.mem_cons.mp hm with rfl | hmr
            · exact (List.nodup_cons.mp ((List.perm_cons_erase hp1I).nodup_iff.mp hI.1)).1 hter
            · exact ht_nr1 hmr⟩
    · rintro (h2 | ⟨htI, hnr1⟩)
      · rcases List.mem_cons.mp h2 with rfl | hmr2
        · refine Or.inr ⟨by simp [I1], fun hm => ?_⟩
          obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
          exact hp2nI (hqe ▸ h1I q (by simp [hq]))
        · exact Or.inl hmr2
      · have hne1 : t ≠ p.1 := fun he => hnr1 (by simp [he])
        exact Or.inr ⟨List.mem_cons_of_mem _ ((List.mem_erase_of_ne hne1).mpr htI),
                      fun hm => hnr1 (List.mem_cons_of_mem _ hm)⟩

private def isPathF3 {s : Nat} (inF : Fin s → Prop) (Edge : Fin s → Fin s → Prop) : List (Fin s) → Prop
  | [] => False
  | [x] => inF x
  | x :: y :: rest => Edge x y ∧ isPathF3 inF Edge (y :: rest)

/-- **Edmonds' Matroid-Union Theorem for Two Linear Matroids over `F_3` (`matroid_union_F3`)**:
    For any `U, V : Fin s → Fin d → F3`, there exist disjoint independent lists `I, J : List (Fin s)`
    and a subset `Y : List (Fin s)` (`Y.Nodup`) such that:
    1. `∀ y ∈ Y, InSpanF3 U (I.filter (fun t => Y.contains t)) (U y)`
    2. `∀ y ∈ Y, InSpanF3 V (J.filter (fun t => Y.contains t)) (V y)`
    3. `I.length + J.length = (I.filter (fun t => Y.contains t)).length + (J.filter (fun t => Y.contains t)).length + (s - Y.length)`. -/
theorem matroid_union_F3 {s d : Nat} (U V : Fin s → Fin d → F3) :
    ∃ (I J Y : List (Fin s)),
      LinIndepF3 U I ∧ LinIndepF3 V J ∧ (∀ t, t ∈ I → t ∉ J) ∧ Y.Nodup ∧
      (∀ y ∈ Y, InSpanF3 U (I.filter (fun t => Y.contains t)) (U y)) ∧
      (∀ y ∈ Y, InSpanF3 V (J.filter (fun t => Y.contains t)) (V y)) ∧
      I.length + J.length =
        (I.filter (fun t => Y.contains t)).length +
        (J.filter (fun t => Y.contains t)).length + (s - Y.length) := by
  -- Step 1: Pick a disjoint independent pair (I, J) of MAXIMUM total length k = I.length + J.length (bounded by s)!
  let Valid (k : Nat) : Prop :=
    ∃ I J : List (Fin s), LinIndepF3 U I ∧ LinIndepF3 V J ∧ (∀ t, t ∈ I → t ∉ J) ∧ I.length + J.length = k
  have hvalid0 : Valid 0 :=
    ⟨[], [], ⟨List.nodup_nil, fun _ _ _ h => False.elim (List.not_mem_nil h)⟩,
             ⟨List.nodup_nil, fun _ _ _ h => False.elim (List.not_mem_nil h)⟩,
             fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  have hbound : ∀ k, Valid k → k ≤ s := by
    intro k ⟨I, J, hI, hJ, hdisj, hlen⟩
    have hnd : (I ++ J).Nodup := List.nodup_append.mpr ⟨hI.1, hJ.1, fun a ha b hb he => hdisj a ha (he ▸ hb)⟩
    have hsub : ∀ x ∈ I ++ J, x ∈ List.finRange s := fun x _ => List.mem_finRange x
    have hle := nodup_length_le_of_subset (I ++ J) (List.finRange s) hnd hsub
    rw [List.length_append, List.length_finRange] at hle; omega
  -- Extract maximum k ≤ s with Valid k by downward induction
  have hex_max : ∃ k, Valid k ∧ ∀ k', Valid k' → k' ≤ k := by
    have hgen : ∀ n, (∃ k ≤ n, Valid k) → ∃ m ≤ n, Valid m ∧ ∀ k' ≤ n, Valid k' → k' ≤ m := by
      intro n
      induction n with
      | zero =>
        intro ⟨k, hk, hv⟩; have hk0 : k = 0 := by omega
        subst hk0; exact ⟨0, Nat.le_refl 0, hv, fun k' hk' _ => hk'⟩
      | succ n ih =>
        intro hex
        by_cases htop : Valid (n + 1)
        · exact ⟨n + 1, Nat.le_refl _, htop, fun k' hk' _ => hk'⟩
        · obtain ⟨k, hk, hv⟩ := hex
          have hkle : k ≤ n := by
            by_cases he : k = n + 1
            · subst he; exact absurd hv htop
            · omega
          obtain ⟨m, hmn, hvm, hmax⟩ := ih ⟨k, hkle, hv⟩
          exact ⟨m, by omega, hvm, fun k' hk' hv' => by
            by_cases he : k' = n + 1
            · subst he; exact absurd hv' htop
            · exact hmax k' (by omega) hv'⟩
    obtain ⟨m, _, hvm, hmax⟩ := hgen s ⟨0, Nat.zero_le s, hvalid0⟩
    exact ⟨m, hvm, fun k' hv' => hmax k' (hbound k' hv') hv'⟩
  obtain ⟨kmax, ⟨I, J, hI, hJ, hdisj, hlen_max⟩, hmax⟩ := hex_max
  -- Step 2: Define the exchange graph `Edge x y` and backward reachability to `F = Fin s \ (I ∪ J)`!
  let inF (t : Fin s) : Prop := t ∉ I ∧ t ∉ J
  let IEdge (x y : Fin s) : Prop := x ∈ I ∧ y ∉ I ∧ InSpanF3 U I (U y) ∧ ¬ InSpanF3 U (I.erase x) (U y)
  let JEdge (x y : Fin s) : Prop := x ∈ J ∧ y ∉ J ∧ InSpanF3 V J (V y) ∧ ¬ InSpanF3 V (J.erase x) (V y)
  let Edge (x y : Fin s) : Prop := IEdge x y ∨ JEdge x y
  -- Every f ∈ F must lie in BOTH span(U|_I) and span(V|_J) by maximality!
  have hF_span : ∀ f : Fin s, inF f → InSpanF3 U I (U f) ∧ InSpanF3 V J (V f) := by
    intro f ⟨hfnI, hfnJ⟩
    constructor
    · exact Classical.byContradiction (fun hns => by
        have hI' := linIndep_cons_of_not_inSpan U hI hfnI hns
        have hdisj' : ∀ t, t ∈ f :: I → t ∉ J := fun t ht => by
          rcases List.mem_cons.mp ht with rfl | htI
          · exact hfnJ
          · exact hdisj t htI
        have hle := hmax (kmax + 1) ⟨f :: I, J, hI', hJ, hdisj', by simp; omega⟩
        omega)
    · exact Classical.byContradiction (fun hns => by
        have hJ' := linIndep_cons_of_not_inSpan V hJ hfnJ hns
        have hdisj' : ∀ t, t ∈ I → t ∉ f :: J := fun t ht hm => by
          rcases List.mem_cons.mp hm with rfl | htJ
          · exact hfnI ht
          · exact hdisj t ht htJ
        have hle := hmax (kmax + 1) ⟨I, f :: J, hI, hJ', hdisj', by simp; omega⟩
        omega)
  let isPath : List (Fin s) → Prop := isPathF3 inF Edge
  let canReach (z : Fin s) : Prop := ∃ p : List (Fin s), p.head? = some z ∧ isPath p
  -- Helper: any path can be shortened to a chordless (shortest) path!
  -- Specifically, prove: NO vertex z with `canReach z` can satisfy `¬ InSpanF3 U I (U z)` OR `¬ InSpanF3 V J (V z)`!
  have hReach_span : ∀ z : Fin s, canReach z → InSpanF3 U I (U z) ∧ InSpanF3 V J (V z) := by
    apply Classical.byContradiction; intro hbad
    have hex_bad : ∃ n : Nat, ∃ p : List (Fin s), p.length = n ∧ isPath p ∧
        ∃ z, p.head? = some z ∧ (¬ InSpanF3 U I (U z) ∨ ¬ InSpanF3 V J (V z)) := by
      have hexz : ∃ z, canReach z ∧ (¬ InSpanF3 U I (U z) ∨ ¬ InSpanF3 V J (V z)) := by
        apply Classical.byContradiction; intro hno; apply hbad
        intro z hz; exact ⟨Classical.byContradiction (fun h1 => hno ⟨z, hz, Or.inl h1⟩),
                           Classical.byContradiction (fun h2 => hno ⟨z, hz, Or.inr h2⟩)⟩
      obtain ⟨z, ⟨p, hhd, hp⟩, hns⟩ := hexz
      exact ⟨p.length, p, rfl, hp, z, hhd, hns⟩
    -- Pick a SHORTEST bad path p via `exists_min_nat`!
    obtain ⟨nmin, hmin_spec, hmin_le⟩ := exists_min_nat
      (fun n => ∃ p : List (Fin s), p.length = n ∧ isPath p ∧
        ∃ z, p.head? = some z ∧ (¬ InSpanF3 U I (U z) ∨ ¬ InSpanF3 V J (V z))) hex_bad
    obtain ⟨p, hp_len, hp_path, z0, hp_hd, hz0_ns⟩ := hmin_spec
    -- Every suffix of p starting at index i ≥ 1 is a valid path of strictly smaller length, so its head satisfies BOTH spans!
    have h_path_get : ∀ (q : List (Fin s)), isPath q →
        (∀ i (hi : i + 1 < q.length), Edge q[i] q[i + 1]) ∧
        (∀ (hpos : 0 < q.length), inF q[q.length - 1]) := by
      intro q
      induction q with
      | nil => intro h; exact False.elim h
      | cons a t ih =>
        cases t with
        | nil =>
          intro h; exact ⟨fun i hi => by simp at hi, fun _ => h⟩
        | cons b rest =>
          intro ⟨hab, hrest⟩
          obtain ⟨he, hlast⟩ := ih hrest
          refine ⟨fun i hi => ?_, fun _ => ?_⟩
          · cases i with
            | zero => exact hab
            | succ k => exact he k (by simp at hi ⊢; omega)
          · have hlt : 0 < (b :: rest).length := by simp
            simpa using hlast hlt
    obtain ⟨hp_edges, hp_last⟩ := h_path_get p hp_path
    have hp_pos : 0 < p.length := by
      cases p with
      | nil => exact False.elim hp_path
      | cons _ _ => simp
    have hz0_eq : p[0] = z0 := by
      cases p with
      | nil => exact False.elim hp_path
      | cons a _ => simp at hp_hd; exact hp_hd
    -- Path length must be ≥ 2 (if length = 1, z0 ∈ F, contradicting hF_span!)
    have hp_ge2 : 2 ≤ p.length := by
      apply Classical.byContradiction; intro hlt2
      have h1 : p.length = 1 := by omega
      have hlast := hp_last hp_pos
      have heq0 : p[p.length - 1] = z0 := by
        have hidx : p.length - 1 = 0 := by omega
        simpa [hidx] using hz0_eq
      rw [heq0] at hlast
      have hsp := hF_span z0 hlast
      rcases hz0_ns with h1 | h2
      · exact h1 hsp.1
      · exact h2 hsp.2
    -- Any strict suffix `p.drop k` (0 < k < p.length) is a valid path!
    have hdrop_path : ∀ (q : List (Fin s)) (k : Nat), isPath q → k < q.length → isPath (q.drop k) := by
      intro q; induction q with
      | nil => intro _ h; exact False.elim h
      | cons a t ih =>
        intro k hq hk
        cases k with
        | zero => simpa using hq
        | succ k' =>
          cases t with
          | nil => simp at hk
          | cons b rest => exact ih k' hq.2 (by simp at hk ⊢; omega)
    -- No chord `Edge p[i] p[j]` for `i + 1 < j < p.length`! (Otherwise splicing `p.take (i+1) ++ p.drop j` gives a strictly shorter bad path!)
    have h_cat_path : ∀ (q1 q2 : List (Fin s)) (hq1 : 0 < q1.length) (hq2 : 0 < q2.length),
        (∀ i (hi : i + 1 < q1.length), Edge q1[i] q1[i + 1]) →
        Edge q1[q1.length - 1] q2[0] →
        isPath q2 →
        isPath (q1 ++ q2) := by
      intro q1
      induction q1 with
      | nil => intro _ h; simp at h
      | cons a t ih =>
        intro q2 _ hq2 he1 hlink hq2p
        cases t with
        | nil =>
          cases q2 with
          | nil => simp at hq2
          | cons b r2 => exact ⟨hlink, hq2p⟩
        | cons b r1 =>
          refine ⟨he1 0 (by simp), ih q2 (by simp) hq2 (fun i hi => he1 (i + 1) (by simp at hi ⊢; omega)) ?_ hq2p⟩
          simpa using hlink
    have hno_chord : ∀ (i j : Nat) (hi : i < p.length) (hj : j < p.length), i + 1 < j → ¬ Edge p[i] p[j] := by
      intro i j hi hj hij hedge
      let q1 := p.take (i + 1)
      let q2 := p.drop j
      have hq1_len : q1.length = i + 1 := List.length_take_of_le (by omega)
      have hq2_len : q2.length = p.length - j := List.length_drop
      have hq_path : isPath (q1 ++ q2) := by
        apply h_cat_path q1 q2 (by omega) (by omega)
        · intro m hm
          have hm' : m + 1 < i + 1 := by omega
          have he := hp_edges m (by omega)
          simpa [q1, List.getElem_take] using he
        · have h1 : q1[q1.length - 1]'(by omega) = p[i] := by simp [q1, hq1_len]
          have h2 : q2[0]'(by omega) = p[j] := by simp [q2]
          rw [h1, h2]; exact hedge
        · exact hdrop_path p j hp_path hj
      have hq_hd : (q1 ++ q2).head? = some z0 := by
        cases p with
        | nil => exact False.elim hp_path
        | cons a t => simp [q1, List.take_succ_cons] at hp_hd ⊢; exact hp_hd
      have hq_len_lt : (q1 ++ q2).length < nmin := by
        rw [List.length_append, hq1_len, hq2_len]; omega
      exact hmin_le (q1 ++ q2).length hq_len_lt ⟨q1 ++ q2, rfl, hq_path, z0, hq_hd, hz0_ns⟩
    -- Every vertex p[k] for k ≥ 1 satisfies BOTH spans (else p.drop k is a shorter bad path!)
    have htail_span : ∀ k (hk : k < p.length), 0 < k → InSpanF3 U I (U p[k]) ∧ InSpanF3 V J (V p[k]) := by
      intro k hk hk0
      apply Classical.byContradiction; intro hnb
      have hns : ¬ InSpanF3 U I (U p[k]) ∨ ¬ InSpanF3 V J (V p[k]) := by
        by_cases h1 : InSpanF3 U I (U p[k])
        · exact Or.inr (fun h2 => hnb ⟨h1, h2⟩)
        · exact Or.inl h1
      have hdp := hdrop_path p k hp_path hk
      have hhd : (p.drop k).head? = some p[k] := by
        rw [List.head?_eq_getElem?]
        simp [List.getElem?_drop, hk]
      have hlt : (p.drop k).length < nmin := by rw [List.length_drop]; omega
      exact hmin_le (p.drop k).length hlt ⟨p.drop k, rfl, hdp, p[k], hhd, hns⟩
    -- All vertices of p are distinct!
    have hp_nodup : p.Nodup := by
      rw [nodup_iff_inj_getElem]
      have hcontra_lt : ∀ (a b : Nat) (ha : a < p.length) (hb : b < p.length), a < b → p[a] = p[b] → False := by
        intro a b ha hb hlt heq
        by_cases ha0 : a = 0
        · subst ha0
          have hdp := hdrop_path p b hp_path hb
          have hhd : (p.drop b).head? = some z0 := by
            rw [List.head?_eq_getElem?]; simp [List.getElem?_drop, hb, ← heq, hz0_eq]
          exact hmin_le (p.drop b).length (by rw [List.length_drop]; omega) ⟨p.drop b, rfl, hdp, z0, hhd, hz0_ns⟩
        · have he := hp_edges (a - 1) (by omega)
          have hget_eq : p[a - 1 + 1]'(by omega) = p[b]'hb := by
            rw [← heq]; congr 1; omega
          rw [hget_eq] at he
          exact hno_chord (a - 1) b (by omega) hb (by omega) he
      intro i j hi hj heq
      apply Classical.byContradiction; intro hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hcontra_lt i j hi hj hlt heq
      · exact hcontra_lt j i hj hi hgt heq.symm
    -- Now check which side z0 fails on! Because `Edge z0 p[1]` holds, z0 ∈ I ∪ J!
    -- If z0 ∈ I, then `U z0 ∈ span(U|_I)` automatically, so z0 MUST fail `V`: `¬ InSpanF3 V J (V z0)`!
    -- If z0 ∈ J, then `V z0 ∈ span(V|_J)` automatically, so z0 MUST fail `U`: `¬ InSpanF3 U I (U z0)`!
    -- Handle both cases symmetrically by abstracting the alternating augmentation!
    have h_augment_from_J :
        ∀ (I0 J0 : List (Fin s)) (U0 V0 : Fin s → Fin d → F3),
          LinIndepF3 U0 I0 → LinIndepF3 V0 J0 → (∀ t, t ∈ I0 → t ∉ J0) →
          (∀ (q : List (Fin s)), q.Nodup → (hq_ge2 : 2 ≤ q.length) →
            (∀ k (hk : k + 1 < q.length),
              (k % 2 = 0 → q[k]'(by omega) ∈ J0 ∧ q[k+1]'hk ∉ J0 ∧ InSpanF3 V0 J0 (V0 (q[k+1]'hk)) ∧ ¬ InSpanF3 V0 (J0.erase (q[k]'(by omega))) (V0 (q[k+1]'hk))) ∧
              (k % 2 = 1 → q[k]'(by omega) ∈ I0 ∧ q[k+1]'hk ∉ I0 ∧ InSpanF3 U0 I0 (U0 (q[k+1]'hk)) ∧ ¬ InSpanF3 U0 (I0.erase (q[k]'(by omega))) (U0 (q[k+1]'hk)))) →
            (∀ i j (hi : i < q.length) (hj : j < q.length), i + 1 < j →
              (i % 2 = 0 → ¬ (q[j]'hj ∉ J0 ∧ InSpanF3 V0 J0 (V0 (q[j]'hj)) ∧ ¬ InSpanF3 V0 (J0.erase (q[i]'hi)) (V0 (q[j]'hj)))) ∧
              (i % 2 = 1 → ¬ (q[j]'hj ∉ I0 ∧ InSpanF3 U0 I0 (U0 (q[j]'hj)) ∧ ¬ InSpanF3 U0 (I0.erase (q[i]'hi)) (U0 (q[j]'hj))))) →
            (q[q.length - 1]'(by omega) ∉ I0 ∧ q[q.length - 1]'(by omega) ∉ J0) →
            (∀ k (hk : k < q.length), 0 < k → InSpanF3 U0 I0 (U0 (q[k]'hk)) ∧ InSpanF3 V0 J0 (V0 (q[k]'hk))) →
            ¬ InSpanF3 U0 I0 (U0 (q[0]'(by omega))) →
            ∃ I' J' : List (Fin s), LinIndepF3 U0 I' ∧ LinIndepF3 V0 J' ∧
              (∀ t, t ∈ I' → t ∉ J') ∧ I'.length + J'.length = I0.length + J0.length + 1) := by
      intro I0 J0 U0 V0 hI0 hJ0 hdisj0 q hq_nd hq_ge2 hq_alt hq_nc hq_last hq_tsp hq0_ns
      have hq_pos : 0 < q.length := by omega
      -- Extract the J-swap pairs `(q[2m], q[2m+1])` and I-swap pairs `(q[2m+1], q[2m+2])`!
      let jIdxs := (List.range (q.length - 1)).filter (fun k => k % 2 == 0)
      let iIdxs := (List.range (q.length - 1)).filter (fun k => k % 2 == 1)
      let mkPair : Nat → Fin s × Fin s := fun k =>
        if hk : k + 1 < q.length then (q[k]'(by omega), q[k + 1]'hk) else (q[0]'hq_pos, q[0]'hq_pos)
      let jPairs := jIdxs.map mkPair
      let iPairs := iIdxs.map mkPair
      have hj_get : ∀ m (hm : m < jPairs.length),
          ∃ (k : Nat) (hk : k + 1 < q.length), k % 2 = 0 ∧ jPairs[m] = (q[k]'(by omega), q[k + 1]'hk) ∧
            (∀ m2 (hm2 : m2 < jPairs.length), m < m2 →
              ∃ (k2 : Nat) (hk2 : k2 + 1 < q.length), k + 1 < k2 ∧ jPairs[m2] = (q[k2]'(by omega), q[k2 + 1]'hk2)) := by
        -- Prove monotonicity of sorted filter of List.range directly!
        have hsorted : ∀ (l : List Nat), l.Pairwise (· < ·) →
            ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length), a < b → l[a] < l[b] := by
          intro l hp; exact List.pairwise_iff_getElem.mp hp
        have hj_pw : jIdxs.Pairwise (· < ·) := (pairwise_lt_range _).filter _
        intro m hm
        have hm' : m < jIdxs.length := by simpa [jPairs] using hm
        let k := jIdxs[m]
        have hk_mem : k ∈ jIdxs := List.getElem_mem hm'
        have hk_lt : k + 1 < q.length := by
          have h1 := List.mem_range.mp (List.mem_filter.mp hk_mem).1; omega
        have hk_ev : k % 2 = 0 := by simpa using (List.mem_filter.mp hk_mem).2
        refine ⟨k, hk_lt, hk_ev, by simp [jPairs, mkPair, hk_lt, k], ?_⟩
        intro m2 hm2 hmm2
        have hm2' : m2 < jIdxs.length := by simpa [jPairs] using hm2
        let k2 := jIdxs[m2]
        have hk2_mem : k2 ∈ jIdxs := List.getElem_mem hm2'
        have hk2_lt : k2 + 1 < q.length := by
          have h1 := List.mem_range.mp (List.mem_filter.mp hk2_mem).1; omega
        have hk2_ev : k2 % 2 = 0 := by simpa using (List.mem_filter.mp hk2_mem).2
        have hlt_k : k < k2 := hsorted jIdxs hj_pw m m2 hm' hm2' hmm2
        exact ⟨k2, hk2_lt, by omega, by simp [jPairs, mkPair, hk2_lt, k2]⟩
      have hi_get : ∀ m (hm : m < iPairs.length),
          ∃ (k : Nat) (hk : k + 1 < q.length), k % 2 = 1 ∧ iPairs[m] = (q[k]'(by omega), q[k + 1]'hk) ∧
            (∀ m2 (hm2 : m2 < iPairs.length), m < m2 →
              ∃ (k2 : Nat) (hk2 : k2 + 1 < q.length), k + 1 < k2 ∧ iPairs[m2] = (q[k2]'(by omega), q[k2 + 1]'hk2)) := by
        have hsorted : ∀ (l : List Nat), l.Pairwise (· < ·) →
            ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length), a < b → l[a] < l[b] :=
          fun l hp => List.pairwise_iff_getElem.mp hp
        have hi_pw : iIdxs.Pairwise (· < ·) := (pairwise_lt_range _).filter _
        intro m hm
        have hm' : m < iIdxs.length := by simpa [iPairs] using hm
        let k := iIdxs[m]
        have hk_mem : k ∈ iIdxs := List.getElem_mem hm'
        have hk_lt : k + 1 < q.length := by
          have h1 := List.mem_range.mp (List.mem_filter.mp hk_mem).1; omega
        have hk_od : k % 2 = 1 := by simpa using (List.mem_filter.mp hk_mem).2
        refine ⟨k, hk_lt, hk_od, by simp [iPairs, mkPair, hk_lt, k], ?_⟩
        intro m2 hm2 hmm2
        have hm2' : m2 < iIdxs.length := by simpa [iPairs] using hm2
        let k2 := iIdxs[m2]
        have hk2_mem : k2 ∈ iIdxs := List.getElem_mem hm2'
        have hk2_lt : k2 + 1 < q.length := by
          have h1 := List.mem_range.mp (List.mem_filter.mp hk2_mem).1; omega
        have hk2_od : k2 % 2 = 1 := by simpa using (List.mem_filter.mp hk2_mem).2
        have hlt_k : k < k2 := hsorted iIdxs hi_pw m m2 hm' hm2' hmm2
        exact ⟨k2, hk2_lt, by omega, by simp [iPairs, mkPair, hk2_lt, k2]⟩
      -- Helper: nodup of projected indices from q.Nodup
      have hq_inj := (nodup_iff_inj_getElem q).mp hq_nd
      -- Apply linIndep_multi_swap to J0 with jPairs!
      have hj_nd1 : (jPairs.map Prod.fst).Nodup := by
        rw [nodup_iff_inj_getElem]
        intro a b ha hb heq
        have ha' : a < jPairs.length := by simpa using ha
        have hb' : b < jPairs.length := by simpa using hb
        obtain ⟨ka, hka, _, hpa, hga⟩ := hj_get a ha'
        obtain ⟨kb, hkb, _, hpb, hgb⟩ := hj_get b hb'
        have hqe : q[ka] = q[kb] := by
          have h1 : (jPairs.map Prod.fst)[a] = jPairs[a].1 := by simp
          have h2 : (jPairs.map Prod.fst)[b] = jPairs[b].1 := by simp
          rw [h1, h2, hpa, hpb] at heq; exact heq
        have hkab : ka = kb := hq_inj ka kb (by omega) (by omega) hqe
        apply Classical.byContradiction; intro hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨kb2, _, hlt2, hpb2⟩ := hga b hb' hlt
          have hqe2 : q[kb2] = q[kb] := (Prod.mk.inj (hpb2.symm.trans hpb)).1
          have : kb2 = kb := hq_inj kb2 kb (by omega) (by omega) hqe2; omega
        · obtain ⟨ka2, _, hlt2, hpa2⟩ := hgb a ha' hgt
          have hqe2 : q[ka2] = q[ka] := (Prod.mk.inj (hpa2.symm.trans hpa)).1
          have : ka2 = ka := hq_inj ka2 ka (by omega) (by omega) hqe2; omega
      have hj_nd2 : (jPairs.map Prod.snd).Nodup := by
        rw [nodup_iff_inj_getElem]
        intro a b ha hb heq
        have ha' : a < jPairs.length := by simpa using ha
        have hb' : b < jPairs.length := by simpa using hb
        obtain ⟨ka, hka, _, hpa, hga⟩ := hj_get a ha'
        obtain ⟨kb, hkb, _, hpb, hgb⟩ := hj_get b hb'
        have hqe : q[ka + 1] = q[kb + 1] := by
          have h1 : (jPairs.map Prod.snd)[a] = jPairs[a].2 := by simp
          have h2 : (jPairs.map Prod.snd)[b] = jPairs[b].2 := by simp
          rw [h1, h2, hpa, hpb] at heq; exact heq
        have hkab : ka + 1 = kb + 1 := hq_inj (ka + 1) (kb + 1) hka hkb hqe
        apply Classical.byContradiction; intro hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨kb2, _, hlt2, hpb2⟩ := hga b hb' hlt
          have hqe2 : q[kb2 + 1] = q[kb + 1] := (Prod.mk.inj (hpb2.symm.trans hpb)).2
          have : kb2 + 1 = kb + 1 := hq_inj (kb2 + 1) (kb + 1) (by omega) hkb hqe2; omega
        · obtain ⟨ka2, _, hlt2, hpa2⟩ := hgb a ha' hgt
          have hqe2 : q[ka2 + 1] = q[ka + 1] := (Prod.mk.inj (hpa2.symm.trans hpa)).2
          have : ka2 + 1 = ka + 1 := hq_inj (ka2 + 1) (ka + 1) (by omega) hka hqe2; omega
      obtain ⟨J', hJ', hJ'_len, _, hJ'_mem⟩ := linIndep_multi_swap V0 jPairs J0 hJ0 hj_nd1 hj_nd2
        (fun pr hpr => by
          obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hpr
          obtain ⟨k, hk, hev, hpk, _⟩ := hj_get m hm
          rw [← hget, hpk]; exact (hq_alt k hk).1 hev |>.1)
        (fun pr hpr => by
          obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hpr
          obtain ⟨k, hk, hev, hpk, _⟩ := hj_get m hm
          rw [← hget, hpk]; exact (hq_alt k hk).1 hev |>.2.1)
        (fun pr hpr => by
          obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hpr
          obtain ⟨k, hk, hev, hpk, _⟩ := hj_get m hm
          rw [← hget, hpk]; exact ⟨(hq_alt k hk).1 hev |>.2.2.1, (hq_alt k hk).1 hev |>.2.2.2⟩)
        (fun a b ha hb hab => by
          obtain ⟨ka, hka, heva, hpa, hga⟩ := hj_get a ha
          obtain ⟨kb, hkb, _, hpb⟩ := hga b hb hab
          rw [hpa, hpb]
          have hnc := (hq_nc ka (kb + 1) (by omega) hkb (by omega)).1 heva
          have hsp := (hq_tsp (kb + 1) hkb (by omega)).2
          have hkb_ev : kb % 2 = 0 := by
            obtain ⟨kb', _, hevb, hpb', _⟩ := hj_get b hb
            have hqe : q[kb] = q[kb'] := (Prod.mk.inj (hpb.symm.trans hpb')).1
            have : kb = kb' := hq_inj kb kb' (by omega) (by omega) hqe
            omega
          have hnotJ := (hq_alt kb hkb).1 hkb_ev |>.2.1
          exact Classical.byContradiction (fun hns => hnc ⟨hnotJ, hsp, hns⟩))
      -- Apply linIndep_multi_swap to I0 with iPairs!
      have hi_nd1 : (iPairs.map Prod.fst).Nodup := by
        rw [nodup_iff_inj_getElem]
        intro a b ha hb heq
        have ha' : a < iPairs.length := by simpa using ha
        have hb' : b < iPairs.length := by simpa using hb
        obtain ⟨ka, hka, _, hpa, hga⟩ := hi_get a ha'
        obtain ⟨kb, hkb, _, hpb, hgb⟩ := hi_get b hb'
        have hqe : q[ka] = q[kb] := by
          have h1 : (iPairs.map Prod.fst)[a] = iPairs[a].1 := by simp
          have h2 : (iPairs.map Prod.fst)[b] = iPairs[b].1 := by simp
          rw [h1, h2, hpa, hpb] at heq; exact heq
        have hkab : ka = kb := hq_inj ka kb (by omega) (by omega) hqe
        apply Classical.byContradiction; intro hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨kb2, _, hlt2, hpb2⟩ := hga b hb' hlt
          have hqe2 : q[kb2] = q[kb] := (Prod.mk.inj (hpb2.symm.trans hpb)).1
          have : kb2 = kb := hq_inj kb2 kb (by omega) (by omega) hqe2; omega
        · obtain ⟨ka2, _, hlt2, hpa2⟩ := hgb a ha' hgt
          have hqe2 : q[ka2] = q[ka] := (Prod.mk.inj (hpa2.symm.trans hpa)).1
          have : ka2 = ka := hq_inj ka2 ka (by omega) (by omega) hqe2; omega
      have hi_nd2 : (iPairs.map Prod.snd).Nodup := by
        rw [nodup_iff_inj_getElem]
        intro a b ha hb heq
        have ha' : a < iPairs.length := by simpa using ha
        have hb' : b < iPairs.length := by simpa using hb
        obtain ⟨ka, hka, _, hpa, hga⟩ := hi_get a ha'
        obtain ⟨kb, hkb, _, hpb, hgb⟩ := hi_get b hb'
        have hqe : q[ka + 1] = q[kb + 1] := by
          have h1 : (iPairs.map Prod.snd)[a] = iPairs[a].2 := by simp
          have h2 : (iPairs.map Prod.snd)[b] = iPairs[b].2 := by simp
          rw [h1, h2, hpa, hpb] at heq; exact heq
        have hkab : ka + 1 = kb + 1 := hq_inj (ka + 1) (kb + 1) hka hkb hqe
        apply Classical.byContradiction; intro hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨kb2, _, hlt2, hpb2⟩ := hga b hb' hlt
          have hqe2 : q[kb2 + 1] = q[kb + 1] := (Prod.mk.inj (hpb2.symm.trans hpb)).2
          have : kb2 + 1 = kb + 1 := hq_inj (kb2 + 1) (kb + 1) (by omega) hkb hqe2; omega
        · obtain ⟨ka2, _, hlt2, hpa2⟩ := hgb a ha' hgt
          have hqe2 : q[ka2 + 1] = q[ka + 1] := (Prod.mk.inj (hpa2.symm.trans hpa)).2
          have : ka2 + 1 = ka + 1 := hq_inj (ka2 + 1) (ka + 1) (by omega) hka hqe2; omega
      obtain ⟨Imid, hImid, hImid_len, hImid_span, hImid_mem⟩ := linIndep_multi_swap U0 iPairs I0 hI0 hi_nd1 hi_nd2
        (fun pr hpr => by
          obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hpr
          obtain ⟨k, hk, hod, hpk, _⟩ := hi_get m hm
          rw [← hget, hpk]; exact (hq_alt k hk).2 hod |>.1)
        (fun pr hpr => by
          obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hpr
          obtain ⟨k, hk, hod, hpk, _⟩ := hi_get m hm
          rw [← hget, hpk]; exact (hq_alt k hk).2 hod |>.2.1)
        (fun pr hpr => by
          obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hpr
          obtain ⟨k, hk, hod, hpk, _⟩ := hi_get m hm
          rw [← hget, hpk]; exact ⟨(hq_alt k hk).2 hod |>.2.2.1, (hq_alt k hk).2 hod |>.2.2.2⟩)
        (fun a b ha hb hab => by
          obtain ⟨ka, hka, hoda, hpa, hga⟩ := hi_get a ha
          obtain ⟨kb, hkb, _, hpb⟩ := hga b hb hab
          rw [hpa, hpb]
          have hnc := (hq_nc ka (kb + 1) (by omega) hkb (by omega)).2 hoda
          have hsp := (hq_tsp (kb + 1) hkb (by omega)).1
          have hkb_od : kb % 2 = 1 := by
            obtain ⟨kb', _, hodb, hpb', _⟩ := hi_get b hb
            have hqe : q[kb] = q[kb'] := (Prod.mk.inj (hpb.symm.trans hpb')).1
            have : kb = kb' := hq_inj kb kb' (by omega) (by omega) hqe
            omega
          have hnotI := (hq_alt kb hkb).2 hkb_od |>.2.1
          exact Classical.byContradiction (fun hns => hnc ⟨hnotI, hsp, hns⟩))
      -- Insert q[0] into Imid!
      have hq0_not_Imid : q[0] ∉ Imid := fun hm => hq0_ns ((hImid_span _).mp (inSpan_mem U0 hImid.1 hm))
      have hI' : LinIndepF3 U0 (q[0] :: Imid) :=
        linIndep_cons_of_not_inSpan U0 hImid hq0_not_Imid (fun hsp => hq0_ns ((hImid_span _).mp hsp))
      -- Check disjointness of `(q[0] :: Imid)` and `J'`!
      have hdisj' : ∀ t, t ∈ q[0] :: Imid → t ∉ J' := by
        intro t htI' htJ'
        rw [hJ'_mem] at htJ'
        have hq0_in_j1 : q[0] ∈ jPairs.map Prod.fst := by
          have h0 : 0 ∈ jIdxs := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by decide⟩
          exact List.mem_map.mpr ⟨mkPair 0, List.mem_map.mpr ⟨0, h0, rfl⟩, by simp [mkPair, show 1 < q.length by omega]⟩
        rcases List.mem_cons.mp htI' with rfl | htIm
        · rcases htJ' with hj2 | ⟨_, hnot_j1⟩
          · obtain ⟨pr, hpr, hpe⟩ := List.mem_map.mp hj2
            obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hpr
            obtain ⟨k, hk, _, hpk, _⟩ := hj_get m hm
            rw [← hget, hpk] at hpe
            have : k + 1 = 0 := hq_inj (k + 1) 0 hk (by omega) hpe; omega
          · exact hnot_j1 hq0_in_j1
        · rw [hImid_mem] at htIm
          rcases htIm with hi2 | ⟨htI0, hnot_i1⟩
          · -- t = q[k+1] for some odd k (so k+1 is even and ≥ 2!)
            obtain ⟨pr, hpr, hpe⟩ := List.mem_map.mp hi2
            obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hpr
            obtain ⟨k, hk, hod, hpk, _⟩ := hi_get m hm
            rw [← hget, hpk] at hpe
            rcases htJ' with hj2 | ⟨htJ0, hnot_j1⟩
            · obtain ⟨pr2, hpr2, hpe2⟩ := List.mem_map.mp hj2
              obtain ⟨m2, hm2, hget2⟩ := List.getElem_of_mem hpr2
              obtain ⟨k2, hk2, hev2, hpk2, _⟩ := hj_get m2 hm2
              rw [← hget2, hpk2] at hpe2
              have : k + 1 = k2 + 1 := hq_inj (k + 1) (k2 + 1) hk hk2 (hpe.trans hpe2.symm)
              omega
            · -- If k + 1 < q.length - 1, then k+1 is even so q[k+1] ∈ jPairs.map fst!
              -- If k + 1 = q.length - 1, then q[k+1] ∉ J0 by hq_last!
              by_cases hlastk : k + 1 = q.length - 1
              · dsimp only at hpe
                have hql : q[k + 1]'hk = q[q.length - 1]'(by omega) := by congr 1
                rw [← hpe, hql] at htJ0; exact hq_last.2 htJ0
              · apply hnot_j1
                have hk1_in : k + 1 ∈ jIdxs :=
                  List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp; omega⟩
                exact List.mem_map.mpr ⟨mkPair (k + 1), List.mem_map.mpr ⟨k + 1, hk1_in, rfl⟩,
                  by simp only [mkPair, show k + 1 + 1 < q.length by omega, ↓reduceDIte]; exact hpe⟩
          · -- t ∈ I0 ∧ t ∉ iPairs.map fst
            rcases htJ' with hj2 | ⟨htJ0, _⟩
            · -- t = q[k+1] for some even k -> k+1 is odd!
              obtain ⟨pr2, hpr2, hpe2⟩ := List.mem_map.mp hj2
              obtain ⟨m2, hm2, hget2⟩ := List.getElem_of_mem hpr2
              obtain ⟨k2, hk2, hev2, hpk2, _⟩ := hj_get m2 hm2
              rw [← hget2, hpk2] at hpe2
              by_cases hlastk : k2 + 1 = q.length - 1
              · dsimp only at hpe2
                have hql : q[k2 + 1]'hk2 = q[q.length - 1]'(by omega) := by congr 1
                rw [← hpe2, hql] at htI0; exact hq_last.1 htI0
              · apply hnot_i1
                have hk1_in : k2 + 1 ∈ iIdxs :=
                  List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp; omega⟩
                exact List.mem_map.mpr ⟨mkPair (k2 + 1), List.mem_map.mpr ⟨k2 + 1, hk1_in, rfl⟩,
                  by simp only [mkPair, show k2 + 1 + 1 < q.length by omega, ↓reduceDIte]; exact hpe2⟩
            · exact hdisj0 t htI0 htJ0
      exact ⟨q[0] :: Imid, J', hI', hJ', hdisj', by simp [hImid_len, hJ'_len]; omega⟩
    -- Prove strict alternation of edges along p!
    have hp_0_edge : Edge p[0] p[1] := hp_edges 0 (by omega)
    have h_alt_from_parity : ∀ (startJ : Bool),
        (startJ = true → JEdge p[0] p[1]) →
        (startJ = false → IEdge p[0] p[1]) →
        ∀ k (hk : k + 1 < p.length),
          ((k % 2 = 0) → if startJ then JEdge p[k] p[k + 1] else IEdge p[k] p[k + 1]) ∧
          ((k % 2 = 1) → if startJ then IEdge p[k] p[k + 1] else JEdge p[k] p[k + 1]) := by
      intro startJ hJ0 hI0 k
      induction k with
      | zero =>
        intro _; refine ⟨fun _ => ?_, fun h => by omega⟩
        cases startJ
        · exact hI0 rfl
        · exact hJ0 rfl
      | succ k ih =>
        intro hk
        obtain ⟨hev, hod⟩ := ih (by omega)
        have hed := hp_edges (k + 1) hk
        have hprev_k := hp_edges k (by omega)
        by_cases hkp : k % 2 = 0
        · refine ⟨fun h => by omega, fun _ => ?_⟩
          have hp_prev := hev hkp
          cases startJ
          · rcases hed with hI_ed | hJ_ed
            · exact absurd hI_ed.1 hp_prev.2.1
            · exact hJ_ed
          · rcases hed with hI_ed | hJ_ed
            · exact hI_ed
            · exact absurd hJ_ed.1 hp_prev.2.1
        · have hkp1 : k % 2 = 1 := by omega
          refine ⟨fun _ => ?_, fun h => by omega⟩
          have hp_prev := hod hkp1
          cases startJ
          · rcases hed with hI_ed | hJ_ed
            · exact hI_ed
            · exact absurd hJ_ed.1 hp_prev.2.1
          · rcases hed with hI_ed | hJ_ed
            · exact absurd hI_ed.1 hp_prev.2.1
            · exact hJ_ed
    rcases hp_0_edge with hI0_ed | hJ0_ed
    · -- p[0] ∈ I -> U p[0] ∈ span(U|_I), so ¬ InSpanF3 V J (V p[0])! Swap roles of (I, U) and (J, V)!
      have hz0_inU : InSpanF3 U I (U z0) := hz0_eq ▸ inSpan_mem U hI.1 hI0_ed.1
      have hz0_nV : ¬ InSpanF3 V J (V p[0]) := by
        rw [hz0_eq]; exact hz0_ns.resolve_left (fun h => h hz0_inU)
      have halt := h_alt_from_parity false (fun h => by contradiction) (fun _ => hI0_ed)
      obtain ⟨J', I', hJ', hI', hdisj', hlen'⟩ :=
        h_augment_from_J J I V U hJ hI (fun t htJ htI => hdisj t htI htJ) p hp_nodup hp_ge2
          (fun k hk => ⟨fun he => (halt k hk).1 he, fun ho => (halt k hk).2 ho⟩)
          (fun i j hi hj hij => ⟨fun he hbad => by
              have hiI : p[i] ∈ I := ((halt i (by omega)).1 he).1
              exact hno_chord i j hi hj hij (Or.inl ⟨hiI, hbad⟩),
            fun ho hbad => by
              have hiJ : p[i] ∈ J := ((halt i (by omega)).2 ho).1
              exact hno_chord i j hi hj hij (Or.inr ⟨hiJ, hbad⟩)⟩)
          ⟨(hp_last hp_pos).2, (hp_last hp_pos).1⟩
          (fun k hk hk0 => ⟨(htail_span k hk hk0).2, (htail_span k hk hk0).1⟩)
          hz0_nV
      have hle := hmax (kmax + 1) ⟨I', J', hI', hJ', fun t htI htJ => hdisj' t htJ htI, by omega⟩
      omega
    · -- p[0] ∈ J -> V p[0] ∈ span(V|_J), so ¬ InSpanF3 U I (U p[0])!
      have hz0_inV : InSpanF3 V J (V z0) := hz0_eq ▸ inSpan_mem V hJ.1 hJ0_ed.1
      have hz0_nU : ¬ InSpanF3 U I (U p[0]) := by
        rw [hz0_eq]; exact hz0_ns.resolve_right (fun h => h hz0_inV)
      have halt := h_alt_from_parity true (fun _ => hJ0_ed) (fun h => by contradiction)
      obtain ⟨I', J', hI', hJ', hdisj', hlen'⟩ :=
        h_augment_from_J I J U V hI hJ hdisj p hp_nodup hp_ge2
          (fun k hk => ⟨fun he => (halt k hk).1 he, fun ho => (halt k hk).2 ho⟩)
          (fun i j hi hj hij => ⟨fun he hbad => by
              have hiJ : p[i] ∈ J := ((halt i (by omega)).1 he).1
              exact hno_chord i j hi hj hij (Or.inr ⟨hiJ, hbad⟩),
            fun ho hbad => by
              have hiI : p[i] ∈ I := ((halt i (by omega)).2 ho).1
              exact hno_chord i j hi hj hij (Or.inl ⟨hiI, hbad⟩)⟩)
          (hp_last hp_pos)
          (fun k hk hk0 => htail_span k hk hk0)
          hz0_nU
      have hle := hmax (kmax + 1) ⟨I', J', hI', hJ', hdisj', by omega⟩
      omega
  -- Step 3: Build `Y` as the list of all `z : Fin s` with `canReach z`, and conclude!
  let decReach : Fin s → Bool := fun z => @decide (canReach z) (Classical.propDecidable _)
  let Y := (List.finRange s).filter decReach
  have hY_nd : Y.Nodup := (List.nodup_finRange s).filter _
  have hY_mem : ∀ z : Fin s, z ∈ Y ↔ canReach z := by
    intro z
    simp only [Y, List.mem_filter, List.mem_finRange, true_and, decReach, decide_eq_true_eq]
  have hY_contains : ∀ z : Fin s, Y.contains z = true ↔ canReach z := by
    intro z; rw [List.contains_iff_mem, hY_mem]
  -- Backward closure: if y ∈ Y and Edge x y, then x ∈ Y!
  have hY_back : ∀ x y : Fin s, Edge x y → y ∈ Y → x ∈ Y := by
    intro x y hed hy
    obtain ⟨p, hhd, hp⟩ := (hY_mem y).mp hy
    apply (hY_mem x).mpr
    cases p with
    | nil => exact False.elim hp
    | cons a t =>
      simp at hhd; subst hhd
      exact ⟨x :: a :: t, rfl, ⟨hed, hp⟩⟩
  -- For every y ∈ Y: U y ∈ span(U|_{I ∩ Y}) and V y ∈ span(V|_{J ∩ Y})!
  have hY_spanU : ∀ y ∈ Y, InSpanF3 U (I.filter (fun t => Y.contains t)) (U y) := by
    intro y hy
    by_cases hyI : y ∈ I
    · exact inSpan_mem U (hI.1.filter _) (List.mem_filter.mpr ⟨hyI, List.contains_iff_mem.mpr hy⟩)
    · have hspU : InSpanF3 U I (U y) := (hReach_span y ((hY_mem y).mp hy)).1
      obtain ⟨c, hc⟩ := hspU
      refine ⟨c, fun i => ?_⟩
      rw [← hc i]
      rw [sumF3_filter_split I (fun t => Y.contains t)]
      have hrest0 : sumF3 (I.filter (fun t => !Y.contains t)) (fun t => f3Mul (c t) (U t i)) = f3Zero := by
        apply sumF3_zero_of_all; intro x hx
        have hxI := (List.mem_filter.mp hx).1
        have hxnY : x ∉ Y := by
          have hb := (List.mem_filter.mp hx).2
          simp only [Bool.not_eq_true'] at hb
          intro hm; rw [List.contains_iff_mem.mpr hm] at hb; exact Bool.noConfusion hb
        -- If c x ≠ 0, then U y ∉ span(U|_{I.erase x}), so IEdge x y => x ∈ Y, contradiction!
        have hcx0 : c x = f3Zero := by
          apply Classical.byContradiction; intro hnz
          have hdep : ¬ InSpanF3 U (I.erase x) (U y) := by
            intro ⟨c2, hc2⟩
            let c2' : Fin s → F3 := fun t => if t = x then f3Zero else c2 t
            have hperm := List.perm_cons_erase hxI
            have heq : ∀ k, sumF3 I (fun t => f3Mul (c t) (U t k)) = sumF3 I (fun t => f3Mul (c2' t) (U t k)) := by
              intro k
              rw [hc k, sumF3_perm hperm]
              simp only [sumF3, c2', ↓reduceIte, f3Mul_zero_left, f3Add_zero_left]
              rw [← hc2 k]; apply sumF3_congr; intro t ht
              have hne : t ≠ x := fun h => by subst h; exact (List.nodup_cons.mp (hperm.nodup_iff.mp hI.1)).1 ht
              simp [hne]
            have hux := linIndep_unique_coeff U hI heq x hxI
            simp [c2'] at hux; exact hnz hux
          exact hxnY (hY_back x y (Or.inl ⟨hxI, hyI, ⟨c, hc⟩, hdep⟩) hy)
        rw [hcx0, f3Mul_zero_left]
      rw [hrest0, f3Add_zero_right]
  have hY_spanV : ∀ y ∈ Y, InSpanF3 V (J.filter (fun t => Y.contains t)) (V y) := by
    intro y hy
    by_cases hyJ : y ∈ J
    · exact inSpan_mem V (hJ.1.filter _) (List.mem_filter.mpr ⟨hyJ, List.contains_iff_mem.mpr hy⟩)
    · have hspV : InSpanF3 V J (V y) := (hReach_span y ((hY_mem y).mp hy)).2
      obtain ⟨c, hc⟩ := hspV
      refine ⟨c, fun i => ?_⟩
      rw [← hc i]
      rw [sumF3_filter_split J (fun t => Y.contains t)]
      have hrest0 : sumF3 (J.filter (fun t => !Y.contains t)) (fun t => f3Mul (c t) (V t i)) = f3Zero := by
        apply sumF3_zero_of_all; intro x hx
        have hxJ := (List.mem_filter.mp hx).1
        have hxnY : x ∉ Y := by
          have hb := (List.mem_filter.mp hx).2
          simp only [Bool.not_eq_true'] at hb
          intro hm; rw [List.contains_iff_mem.mpr hm] at hb; exact Bool.noConfusion hb
        have hcx0 : c x = f3Zero := by
          apply Classical.byContradiction; intro hnz
          have hdep : ¬ InSpanF3 V (J.erase x) (V y) := by
            intro ⟨c2, hc2⟩
            let c2' : Fin s → F3 := fun t => if t = x then f3Zero else c2 t
            have hperm := List.perm_cons_erase hxJ
            have heq : ∀ k, sumF3 J (fun t => f3Mul (c t) (V t k)) = sumF3 J (fun t => f3Mul (c2' t) (V t k)) := by
              intro k
              rw [hc k, sumF3_perm hperm]
              simp only [sumF3, c2', ↓reduceIte, f3Mul_zero_left, f3Add_zero_left]
              rw [← hc2 k]; apply sumF3_congr; intro t ht
              have hne : t ≠ x := fun h => by subst h; exact (List.nodup_cons.mp (hperm.nodup_iff.mp hJ.1)).1 ht
              simp [hne]
            have hux := linIndep_unique_coeff V hJ heq x hxJ
            simp [c2'] at hux; exact hnz hux
          exact hxnY (hY_back x y (Or.inr ⟨hxJ, hyJ, ⟨c, hc⟩, hdep⟩) hy)
        rw [hcx0, f3Mul_zero_left]
      rw [hrest0, f3Add_zero_right]
  -- Counting: every z ∉ Y belongs to I ∪ J (since F ⊆ Y!), and I, J are disjoint!
  have hX_perm : ((List.finRange s).filter (fun t => !Y.contains t)).Perm
      (I.filter (fun t => !Y.contains t) ++ J.filter (fun t => !Y.contains t)) := by
    have hndL : ((List.finRange s).filter (fun t => !Y.contains t)).Nodup := (List.nodup_finRange s).filter _
    have hndR : (I.filter (fun t => !Y.contains t) ++ J.filter (fun t => !Y.contains t)).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hI.1.filter _, hJ.1.filter _, fun a ha b hb he =>
        hdisj a (List.mem_filter.mp ha).1 (he ▸ (List.mem_filter.mp hb).1)⟩
    apply (List.perm_ext_iff_of_nodup hndL hndR).mpr
    intro t
    simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_append]
    constructor
    · intro hnt
      have htnY : t ∉ Y := fun hm => by
        simp only [Bool.not_eq_true'] at hnt
        rw [List.contains_iff_mem.mpr hm] at hnt; exact Bool.noConfusion hnt
      have hnotF : ¬ inF t := fun hf => htnY ((hY_mem t).mpr ⟨[t], rfl, hf⟩)
      by_cases htI : t ∈ I
      · exact Or.inl ⟨htI, hnt⟩
      · have htJ : t ∈ J := Classical.byContradiction (fun hnj => hnotF ⟨htI, hnj⟩)
        exact Or.inr ⟨htJ, hnt⟩
    · rintro (⟨_, hnt⟩ | ⟨_, hnt⟩) <;> exact hnt
  have hI_sp := filter_split_length I (fun t => Y.contains t)
  have hJ_sp := filter_split_length J (fun t => Y.contains t)
  have hS_sp := filter_split_length (List.finRange s) (fun t => Y.contains t)
  have hY_len_eq : ((List.finRange s).filter (fun t => Y.contains t)).length = Y.length := by
    have hp : ((List.finRange s).filter (fun t => Y.contains t)).Perm Y := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange s).filter _) hY_nd).mpr
      intro t; simp
    exact hp.length_eq
  have hX_len := hX_perm.length_eq
  rw [List.length_append] at hX_len
  rw [List.length_finRange, hY_len_eq] at hS_sp
  exact ⟨I, J, Y, hI, hJ, hdisj, hY_nd, hY_spanU, hY_spanV, by omega⟩

/-! ### 8. Linear-System Elimination & `F_{81}` Direct-Sum `+8` Theorem -/

/-- Any linearly independent list `I` in `F_3^d` has length `≤ d` and admits a right inverse
    (`solve_linIndep_F3`): for ANY target vector `rhs : Fin s → F3`, there exists `c : Fin d → F3`
    satisfying `sum_{p < d} c p * f t p = rhs t` for EVERY `t ∈ I`! -/
private theorem solve_linIndep_F3 {s d : Nat} (f : Fin s → Fin d → F3) :
    ∀ (I : List (Fin s)), LinIndepF3 f I →
      I.length ≤ d ∧
      ∀ rhs : Fin s → F3, ∃ c : Fin d → F3,
        ∀ t ∈ I, sumF3 (List.finRange d) (fun p => f3Mul (c p) (f t p)) = rhs t := by
  -- Prove by induction on `I` via explicit orthogonal-complement / dual-vector construction!
  -- Actually, dualizing: a linear map `M : F_3^d → F_3^{|I|}` (`c ↦ (c · f t)_{t ∈ I}`) is surjective
  -- iff its transpose `M^T : F_3^{|I|} → F_3^d` is injective, which IS `LinIndepF3 f I`!
  -- Proving `rank-nullity` on finite vector spaces over `F_3` by cardinality (`3^d = |ker| * |im|`):
  -- EVEN FASTER & DIRECT: build `b_t : Fin d → F3` for each `t ∈ I` with `b_t · f t' = δ_{t, t'}` by induction on `I`!
  -- Base `I = []`: trivial.
  -- Step `a :: L`: by IH we have dual vectors `b_t` (`t ∈ L`) with `b_t · f t' = δ_{t, t'}` on `L`!
  -- Let `v_a := f a - sum_{t ∈ L} (b_t · f a) * f t`!
  -- Since `a :: L` is independent, `v_a ≠ 0`, so pick coordinate `p0` with `v_a p0 ≠ 0`!
  -- Let `e0 : Fin d → F3 := fun p => if p = p0 then f3One else f3Zero`, wait: `e0` might NOT vanish on `L`!
  -- Better: define the orthogonal projection on functionals `ψ ↦ ψ - sum_{t ∈ L} (ψ · f t) b_t`!
  -- Apply it to `e_{p0}`: `b_a' := e_{p0} - sum_{t ∈ L} (f t p0) b_t`!
  -- CHECK `b_a' · f t'` for `t' ∈ L`:
  --   `f t' p0 - sum_{t ∈ L} (f t p0) δ_{t, t'} = f t' p0 - f t' p0 = 0`!!
  -- CHECK `b_a' · f a`:
  --   `f a p0 - sum_{t ∈ L} (f t p0) (b_t · f a) = v_a p0 ≠ 0`!!
  -- Scale `b_a := (v_a p0) * b_a'` (remember `x * x = 1` in `F_3` for `x ≠ 0`!!) => `b_a · f a = 1` and `b_a · f t' = 0`!!
  -- And update `b_t' := b_t - (b_t · f a) * b_a` => `b_t' · f a = 0` and `b_t' · f t'' = δ_{t, t''}`!!
  -- OH!! THAT GRAM-SCHMIDT DUAL CONSTRUCTION IS 30 LINES AND PROVES BOTH SURJECTIVITY AND `I.length ≤ d`!!
  have hdual : ∀ (I : List (Fin s)), LinIndepF3 f I →
      ∃ b : Fin s → Fin d → F3,
        ∀ t ∈ I, ∀ t' ∈ I,
          sumF3 (List.finRange d) (fun p => f3Mul (b t p) (f t' p)) = if t = t' then f3One else f3Zero := by
    intro I
    induction I with
    | nil => intro _; exact ⟨fun _ _ => f3Zero, fun _ h => nomatch h⟩
    | cons a L ih =>
      intro hI
      have ha_nL : a ∉ L := (List.nodup_cons.mp hI.1).1
      have hL : LinIndepF3 f L := by
        refine ⟨(List.nodup_cons.mp hI.1).2, fun c hc t ht => ?_⟩
        let c' : Fin s → F3 := fun x => if x = a then f3Zero else c x
        have hc' : ∀ i, sumF3 (a :: L) (fun x => f3Mul (c' x) (f x i)) = f3Zero := by
          intro i; simp only [sumF3, c', ↓reduceIte, f3Mul_zero_left, f3Add_zero_left]
          rw [← hc i]; apply sumF3_congr; intro x hx
          have hne : x ≠ a := fun h => by subst h; exact ha_nL hx
          simp [hne]
        have hres := hI.2 c' hc' t (by simp [ht])
        have hne : t ≠ a := fun h => by subst h; exact ha_nL ht
        simpa [c', hne] using hres
      obtain ⟨b, hb⟩ := ih hL
      let dot_b : Fin s → F3 := fun t => sumF3 (List.finRange d) (fun p => f3Mul (b t p) (f a p))
      let va : Fin d → F3 := fun p => f3Add (f a p) (f3Neg (sumF3 L (fun t => f3Mul (dot_b t) (f t p))))
      have hva_nz : ∃ p0 : Fin d, va p0 ≠ f3Zero := by
        apply Classical.byContradiction; intro hallz
        have hall0 : ∀ p : Fin d, va p = f3Zero := fun p => Classical.byContradiction (fun h => hallz ⟨p, h⟩)
        let c : Fin s → F3 := fun x => if x = a then f3One else f3Neg (dot_b x)
        have hc0 : ∀ p : Fin d, sumF3 (a :: L) (fun x => f3Mul (c x) (f x p)) = f3Zero := by
          intro p
          simp only [sumF3, c, ↓reduceIte, f3Mul_one_left]
          have hneg : sumF3 L (fun x => f3Mul (if x = a then f3One else f3Neg (dot_b x)) (f x p)) =
              f3Neg (sumF3 L (fun x => f3Mul (dot_b x) (f x p))) := by
            have hmul2 : ∀ (xs : List (Fin s)) (g : Fin s → F3),
                f3Neg (sumF3 xs g) = sumF3 xs (fun x => f3Neg (g x)) := by
              intro xs g; induction xs with
              | nil => simp only [sumF3_nil]; decide
              | cons u vs ihv =>
                simp only [sumF3]; rw [← ihv]
                have h : ∀ x y : F3, f3Neg (f3Add x y) = f3Add (f3Neg x) (f3Neg y) := by decide
                exact h _ _
            rw [hmul2]; apply sumF3_congr; intro x hx
            have hne : x ≠ a := fun h => by subst h; exact ha_nL hx
            simp only [hne, ↓reduceIte]
            have h : ∀ x y : F3, f3Mul (f3Neg x) y = f3Neg (f3Mul x y) := by decide
            exact h _ _
          rw [hneg]; exact hall0 p
        have hca := hI.2 c hc0 a (by simp)
        simp [c] at hca; revert hca; decide
      obtain ⟨p0, hp0⟩ := hva_nz
      let ba_raw : Fin d → F3 := fun p =>
        f3Add (if p = p0 then f3One else f3Zero) (f3Neg (sumF3 L (fun t => f3Mul (f t p0) (b t p))))
      let ba : Fin d → F3 := fun p => f3Mul (va p0) (ba_raw p)
      have hba_dot : ∀ g : Fin d → F3,
          sumF3 (List.finRange d) (fun p => f3Mul (ba_raw p) (g p)) =
          f3Add (g p0) (f3Neg (sumF3 L (fun t => f3Mul (f t p0) (sumF3 (List.finRange d) (fun p => f3Mul (b t p) (g p)))))) := by
        intro g
        have hsp : sumF3 (List.finRange d) (fun p => f3Mul (ba_raw p) (g p)) =
            f3Add (sumF3 (List.finRange d) (fun p => f3Mul (if p = p0 then f3One else f3Zero) (g p)))
                  (f3Neg (sumF3 (List.finRange d) (fun p => f3Mul (sumF3 L (fun t => f3Mul (f t p0) (b t p))) (g p)))) := by
          have hneg : ∀ (xs : List (Fin d)) (h1 h2 : Fin d → F3),
              sumF3 xs (fun p => f3Mul (f3Add (h1 p) (f3Neg (h2 p))) (g p)) =
              f3Add (sumF3 xs (fun p => f3Mul (h1 p) (g p))) (f3Neg (sumF3 xs (fun p => f3Mul (h2 p) (g p)))) := by
            intro xs h1 h2; induction xs with
            | nil => simp only [sumF3_nil]; decide
            | cons x ts iht =>
              simp only [sumF3, iht]
              have h : ∀ a1 a2 g0 s1 s2 : F3,
                  f3Add (f3Mul (f3Add a1 (f3Neg a2)) g0) (f3Add s1 (f3Neg s2)) =
                  f3Add (f3Add (f3Mul a1 g0) s1) (f3Neg (f3Add (f3Mul a2 g0) s2)) := by decide
              exact h _ _ _ _ _
          exact hneg _ _ _
        rw [hsp]
        congr 1
        · have hp : (List.finRange d).Perm (p0 :: (List.finRange d).erase p0) := List.perm_cons_erase (List.mem_finRange p0)
          rw [sumF3_perm hp]; simp only [sumF3, ↓reduceIte, f3Mul_one_left]
          have h0 : sumF3 ((List.finRange d).erase p0) (fun p => f3Mul (if p = p0 then f3One else f3Zero) (g p)) = f3Zero := by
            apply sumF3_zero_of_all; intro p hp'
            have hne : p ≠ p0 := fun h => by subst h; exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange d))).1 hp'
            simp [hne, f3Mul_zero_left]
          rw [h0, f3Add_zero_right]
        · congr 1
          have hinner : ∀ p : Fin d,
              f3Mul (sumF3 L (fun t => f3Mul (f t p0) (b t p))) (g p) =
              sumF3 L (fun t => f3Mul (f t p0) (f3Mul (b t p) (g p))) := by
            intro p; rw [sumF3_mul_right]
            apply sumF3_congr; intro t _; exact f3Mul_assoc _ _ _
          simp only [hinner]; rw [sumF3_comm]
          apply sumF3_congr; intro t _; rw [sumF3_mul_left]
      have hba_a : sumF3 (List.finRange d) (fun p => f3Mul (ba p) (f a p)) = f3One := by
        have hfac : sumF3 (List.finRange d) (fun p => f3Mul (ba p) (f a p)) =
            f3Mul (va p0) (sumF3 (List.finRange d) (fun p => f3Mul (ba_raw p) (f a p))) := by
          rw [sumF3_mul_left]; apply sumF3_congr; intro p _; exact f3Mul_assoc _ _ _
        rw [hfac, hba_dot (f a)]
        have heq : f3Add (f a p0) (f3Neg (sumF3 L (fun t => f3Mul (f t p0) (dot_b t)))) = va p0 := by
          dsimp only [va]; congr 1; congr 1; apply sumF3_congr; intro t _; exact f3Mul_comm _ _
        rw [heq]; exact f3_inv_mul (va p0) hp0
      have hba_L : ∀ t' ∈ L, sumF3 (List.finRange d) (fun p => f3Mul (ba p) (f t' p)) = f3Zero := by
        intro t' ht'
        have hfac : sumF3 (List.finRange d) (fun p => f3Mul (ba p) (f t' p)) =
            f3Mul (va p0) (sumF3 (List.finRange d) (fun p => f3Mul (ba_raw p) (f t' p))) := by
          rw [sumF3_mul_left]; apply sumF3_congr; intro p _; exact f3Mul_assoc _ _ _
        rw [hfac, hba_dot (f t')]
        have hsum : sumF3 L (fun t => f3Mul (f t p0) (sumF3 (List.finRange d) (fun p => f3Mul (b t p) (f t' p)))) = f t' p0 := by
          have hp : L.Perm (t' :: L.erase t') := List.perm_cons_erase ht'
          rw [sumF3_perm hp]; simp only [sumF3, hb t' ht' t' ht', ↓reduceIte, f3Mul_one_right]
          have h0 : sumF3 (L.erase t') (fun t => f3Mul (f t p0) (sumF3 (List.finRange d) (fun p => f3Mul (b t p) (f t' p)))) = f3Zero := by
            apply sumF3_zero_of_all; intro t ht
            have hne : t ≠ t' := fun h => by subst h; exact (List.nodup_cons.mp (hp.nodup_iff.mp hL.1)).1 ht
            rw [hb t (List.mem_of_mem_erase ht) t' ht', ite_eq_right hne, f3Mul_zero_right]
          rw [h0, f3Add_zero_right]
        rw [hsum]
        have h0 : ∀ x y : F3, f3Mul x (f3Add y (f3Neg y)) = f3Zero := by decide
        exact h0 _ _
      let b' : Fin s → Fin d → F3 := fun t p =>
        if t = a then ba p else f3Add (b t p) (f3Neg (f3Mul (dot_b t) (ba p)))
      refine ⟨b', fun t ht t' ht' => ?_⟩
      rcases List.mem_cons.mp ht with rfl | htL
      · simp only [b', ↓reduceIte]
        rcases List.mem_cons.mp ht' with rfl | ht'L
        · simp [hba_a]
        · have hne : t ≠ t' := fun h => ha_nL (h ▸ ht'L)
          simp [hne, hba_L t' ht'L]
      · have hnta : t ≠ a := fun h => ha_nL (h ▸ htL)
        simp only [b', hnta, ↓reduceIte]
        have hsp : sumF3 (List.finRange d) (fun p => f3Mul (f3Add (b t p) (f3Neg (f3Mul (dot_b t) (ba p)))) (f t' p)) =
            f3Add (sumF3 (List.finRange d) (fun p => f3Mul (b t p) (f t' p)))
                  (f3Neg (f3Mul (dot_b t) (sumF3 (List.finRange d) (fun p => f3Mul (ba p) (f t' p))))) := by
          have h1 : ∀ (xs : List (Fin d)) (h1 h2 : Fin d → F3),
              sumF3 xs (fun p => f3Mul (f3Add (h1 p) (f3Neg (f3Mul (dot_b t) (h2 p)))) (f t' p)) =
              f3Add (sumF3 xs (fun p => f3Mul (h1 p) (f t' p)))
                    (f3Neg (f3Mul (dot_b t) (sumF3 xs (fun p => f3Mul (h2 p) (f t' p))))) := by
            intro xs h1 h2; induction xs with
            | nil => simp only [sumF3_nil, f3Mul_zero_right]; decide
            | cons x ts iht =>
              simp only [sumF3, iht]
              have h : ∀ a1 a2 c g0 s1 s2 : F3,
                  f3Add (f3Mul (f3Add a1 (f3Neg (f3Mul c a2))) g0) (f3Add s1 (f3Neg (f3Mul c s2))) =
                  f3Add (f3Add (f3Mul a1 g0) s1) (f3Neg (f3Mul c (f3Add (f3Mul a2 g0) s2))) := by decide
              exact h _ _ _ _ _ _
          exact h1 _ _ _
        rw [hsp]
        rcases List.mem_cons.mp ht' with rfl | ht'L
        · rw [hba_a, f3Mul_one_right, ite_eq_right hnta]
          have h0 : ∀ x : F3, f3Add x (f3Neg x) = f3Zero := by decide
          exact h0 (dot_b t)
        · rw [hb t htL t' ht'L, hba_L t' ht'L, f3Mul_zero_right]
          have h0 : ∀ x : F3, f3Add x (f3Neg f3Zero) = x := by decide
          exact h0 _
  intro I hI
  obtain ⟨b, hb⟩ := hdual I hI
  constructor
  · -- Prove `I.length ≤ d` via cardinality: map `α : (Fin I.length → F3) → (Fin d → F3)` is injective!
    -- Even simpler: prove `d < I.length → False` by showing `b` gives an injection `(Fin I.length → F3) ↪ (Fin d → F3)`!
    -- Wait: we can prove `I.length ≤ d` directly by showing every `I` can be transformed to a pivot list, OR by counting
    -- using `List.finRange (3^k)`? Even simpler: prove by induction on `d` (dropping 1 coordinate when some vector has coord ≠ 0)!
    have hdim_le : ∀ (m : Nat) (g : Fin s → Fin m → F3) (L : List (Fin s)), LinIndepF3 g L → L.length ≤ m := by
      intro m
      induction m with
      | zero =>
        intro g L hL
        cases L with
        | nil => exact Nat.le_refl 0
        | cons a t =>
          have h0 := hL.2 (fun _ => f3One) (fun i => Fin.elim0 i) a (by simp)
          exact False.elim ((by decide : f3One ≠ f3Zero) h0)
      | succ m ih =>
        intro g L hL
        let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        by_cases hall0 : ∀ t ∈ L, g t last = f3Zero
        · -- All last coords are 0 -> projection onto Fin m is STILL LinIndepF3!
          let g' : Fin s → Fin m → F3 := fun t i => g t ⟨i.val, by omega⟩
          have hL' : LinIndepF3 g' L := by
            refine ⟨hL.1, fun c hc t ht => hL.2 c (fun i => ?_) t ht⟩
            by_cases him : i.val < m
            · exact hc ⟨i.val, him⟩
            · have hie : i = last := Fin.ext (by dsimp only [last]; omega)
              rw [hie]; exact sumF3_zero_of_all L _ (fun x hx => by rw [hall0 x hx, f3Mul_zero_right])
          exact Nat.le_trans (ih g' L hL') (Nat.le_succ m)
        · -- Pick t0 ∈ L with g t0 last ≠ 0, eliminate last coord from L.erase t0!
          have hex : ∃ t0 ∈ L, g t0 last ≠ f3Zero := by
            apply Classical.byContradiction; intro hno; apply hall0; intro t ht; exact Classical.byContradiction (fun h => hno ⟨t, ht, h⟩)
          obtain ⟨t0, ht0L, ht0nz⟩ := hex
          let g' : Fin s → Fin m → F3 := fun t i =>
            f3Add (g t ⟨i.val, by omega⟩) (f3Neg (f3Mul (f3Mul (g t last) (g t0 last)) (g t0 ⟨i.val, by omega⟩)))
          have hL' : LinIndepF3 g' (L.erase t0) := by
            refine ⟨hL.1.erase t0, fun c hc t ht => ?_⟩
            have hperm := List.perm_cons_erase ht0L
            let c0 : F3 := f3Neg (f3Mul (g t0 last) (sumF3 (L.erase t0) (fun x => f3Mul (c x) (g x last))))
            let cFull : Fin s → F3 := fun x => if x = t0 then c0 else c x
            have hcFull : ∀ i : Fin (m + 1), sumF3 (t0 :: L.erase t0) (fun x => f3Mul (cFull x) (g x i)) = f3Zero := by
              intro i
              simp only [sumF3, cFull, ↓reduceIte]
              have hrest_eq : sumF3 (L.erase t0) (fun x => f3Mul (if x = t0 then c0 else c x) (g x i)) =
                  sumF3 (L.erase t0) (fun x => f3Mul (c x) (g x i)) := by
                apply sumF3_congr; intro x hx
                have hne : x ≠ t0 := fun h => by subst h; exact (List.nodup_cons.mp (hperm.nodup_iff.mp hL.1)).1 hx
                simp [hne]
              rw [hrest_eq]
              by_cases him : i.val < m
              · have hi' := hc ⟨i.val, him⟩
                have hie : (⟨i.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
                have hsp : sumF3 (L.erase t0) (fun x => f3Mul (c x) (g' x ⟨i.val, him⟩)) =
                    f3Add (sumF3 (L.erase t0) (fun x => f3Mul (c x) (g x i)))
                          (f3Mul c0 (g t0 i)) := by
                  dsimp only [g', c0]; rw [hie]
                  have h1 : f3Mul (f3Neg (f3Mul (g t0 last) (sumF3 (L.erase t0) (fun x => f3Mul (c x) (g x last))))) (g t0 i) =
                      sumF3 (L.erase t0) (fun x => f3Mul (c x) (f3Neg (f3Mul (f3Mul (g x last) (g t0 last)) (g t0 i)))) := by
                    have hmul_out : ∀ (xs : List (Fin s)) (s0 a0 : F3),
                        f3Mul (f3Neg (f3Mul s0 (sumF3 xs (fun x => f3Mul (c x) (g x last))))) a0 =
                        sumF3 xs (fun x => f3Mul (c x) (f3Neg (f3Mul (f3Mul (g x last) s0) a0))) := by
                      intro xs s0 a0; induction xs with
                      | nil => simp only [sumF3_nil, f3Mul_zero_right, show f3Neg f3Zero = f3Zero by decide, f3Mul_zero_left]
                      | cons u vs ihv =>
                        simp only [sumF3, ← ihv]
                        have h : ∀ s0 a0 cx gx rest : F3,
                            f3Mul (f3Neg (f3Mul s0 (f3Add (f3Mul cx gx) rest))) a0 =
                            f3Add (f3Mul cx (f3Neg (f3Mul (f3Mul gx s0) a0))) (f3Mul (f3Neg (f3Mul s0 rest)) a0) := by decide
                        exact h _ _ _ _ _
                    exact hmul_out _ _ _
                  rw [h1, ← sumF3_add]
                  apply sumF3_congr; intro x _; exact f3Mul_add_left _ _ _
                rw [hsp] at hi'; rw [f3Add_comm]; exact hi'
              · have hie : i = last := Fin.ext (by dsimp only [last]; omega)
                rw [hie]; dsimp only [c0]
                have h0 : ∀ s0 tsum : F3, s0 ≠ f3Zero →
                    f3Add (f3Mul (f3Neg (f3Mul s0 tsum)) s0) tsum = f3Zero := by decide
                exact h0 (g t0 last) _ ht0nz
            have hres := (linIndep_perm g hperm hL).2 cFull hcFull t (by simp [ht])
            have hne : t ≠ t0 := fun h => by subst h; exact (List.nodup_cons.mp (hperm.nodup_iff.mp hL.1)).1 ht
            simpa [cFull, hne] using hres
          have hle := ih g' (L.erase t0) hL'
          have hpos := List.length_pos_of_mem ht0L
          rw [List.length_erase_of_mem ht0L] at hle; omega
    exact hdim_le d f I hI
  · -- Surjectivity directly from dual basis `b`: `c p := sum_{t ∈ I} rhs t * b t p`!
    intro rhs
    refine ⟨fun p => sumF3 I (fun t => f3Mul (rhs t) (b t p)), fun t0 ht0 => ?_⟩
    have hinner : ∀ p : Fin d,
        f3Mul (sumF3 I (fun t => f3Mul (rhs t) (b t p))) (f t0 p) =
        sumF3 I (fun t => f3Mul (rhs t) (f3Mul (b t p) (f t0 p))) := by
      intro p; rw [sumF3_mul_right]
      apply sumF3_congr; intro t _; exact f3Mul_assoc _ _ _
    simp only [hinner]; rw [sumF3_comm]
    have hperm : I.Perm (t0 :: I.erase t0) := List.perm_cons_erase ht0
    rw [sumF3_perm hperm]; simp only [sumF3]
    have hterm : sumF3 (List.finRange d) (fun p => f3Mul (rhs t0) (f3Mul (b t0 p) (f t0 p))) = rhs t0 := by
      rw [← sumF3_mul_left, hb t0 ht0 t0 ht0, ite_eq_left rfl, f3Mul_one_right]
    have hrest : sumF3 (I.erase t0) (fun t => sumF3 (List.finRange d) (fun p => f3Mul (rhs t) (f3Mul (b t p) (f t0 p)))) = f3Zero := by
      apply sumF3_zero_of_all; intro t ht
      have hne : t ≠ t0 := fun h => by subst h; exact (List.nodup_cons.mp (hperm.nodup_iff.mp hI.1)).1 ht
      rw [← sumF3_mul_left, hb t (List.mem_of_mem_erase ht) t0 ht0, ite_eq_right hne, f3Mul_zero_right]
    rw [hterm, hrest, f3Add_zero_right]

/-- Orthogonal complement in `F_3^4`: any list of `p ≤ 3` vectors `g_1..g_p` in `F_3^4` has a
    linearly independent list `W` of `4 - p` vectors in `F_3^4` orthogonal to all `g_i`!
    (Proven constructively via 1-step Gaussian nullspace induction for general `d`!) -/
private theorem exists_orth_basis_F3 {s d : Nat} (f : Fin s → Fin d → F3) :
    ∀ (K : List (Fin s)), K.length ≤ d →
      ∃ (W : List (Fin d → F3)), W.length = d - K.length ∧
        (∀ c : Nat → F3, (∀ i : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = f3Zero) →
          ∀ idx : Fin W.length, c idx.val = f3Zero) ∧
        (∀ w ∈ W, ∀ t ∈ K, sumF3 (List.finRange d) (fun p => f3Mul (w p) (f t p)) = f3Zero) := by
  -- Induction on K: base K = [] has standard basis e_0..e_{d-1}; step a :: rest takes kernel of one linear functional on W!
  intro K
  induction K with
  | nil =>
    intro _
    let W : List (Fin d → F3) := (List.finRange d).map (fun q p => if p = q then f3One else f3Zero)
    refine ⟨W, by simp [W], ?_, fun _ _ _ h => nomatch h⟩
    intro c hc idx
    have hlen : W.length = d := by simp [W]
    have hval := hc ⟨idx.val, by omega⟩
    have hperm : (List.finRange W.length).Perm (idx :: (List.finRange W.length).erase idx) :=
      List.perm_cons_erase (List.mem_finRange idx)
    rw [sumF3_perm hperm, sumF3] at hval
    have hself : W[idx.val] ⟨idx.val, by omega⟩ = f3One := by simp [W]
    have hrest : sumF3 ((List.finRange W.length).erase idx) (fun j => f3Mul (c j.val) (W[j.val] ⟨idx.val, by omega⟩)) = f3Zero := by
      apply sumF3_zero_of_all; intro j hj
      have hne : j ≠ idx := fun h => by subst h; exact (List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_finRange _))).1 hj
      have hne_val : j.val ≠ idx.val := fun h => hne (Fin.ext h)
      have hw0 : W[j.val] ⟨idx.val, by omega⟩ = f3Zero := by
        simp [W, Fin.ext_iff, Ne.symm hne_val]
      rw [hw0, f3Mul_zero_right]
    rw [hself, f3Mul_one_right, hrest, f3Add_zero_right] at hval
    exact hval
  | cons a rest ih =>
    intro hle
    obtain ⟨W, hW_len, hW_ind, hW_orth⟩ := ih (by simp at hle; omega)
    let evalA : Fin W.length → F3 := fun idx => sumF3 (List.finRange d) (fun p => f3Mul (W[idx.val] p) (f a p))
    have hW_pos : 1 ≤ W.length := by simp at hle; omega
    -- Either all evalA idx = 0 (drop last vector of W!), or pick idx0 with evalA idx0 ≠ 0 and combine!
    by_cases hall0 : ∀ idx : Fin W.length, evalA idx = f3Zero
    · -- Drop index 0 from W!
      let W' := W.tail
      have hW'_len : W'.length = d - (a :: rest).length := by
        simp only [W', List.length_tail, hW_len, List.length_cons]; simp at hle; omega
      refine ⟨W', hW'_len, ?_, ?_⟩
      · intro c hc idx
        let cFull : Nat → F3 := fun k => if k = 0 then f3Zero else c (k - 1)
        have hcFull : ∀ i : Fin d, sumF3 (List.finRange W.length) (fun j => f3Mul (cFull j.val) (W[j.val] i)) = f3Zero := by
          intro i
          have htail_eq : ∀ (L : List (Fin d → F3)), 1 ≤ L.length →
              sumF3 (List.finRange L.length) (fun j => f3Mul (if j.val = 0 then f3Zero else c (j.val - 1)) (L[j.val] i)) =
              sumF3 (List.finRange L.tail.length) (fun idx => f3Mul (c idx.val) (L.tail[idx.val] i)) := by
            intro L hLp
            cases L with
            | nil => simp at hLp
            | cons w0 ws =>
              have hfr : List.finRange (ws.length + 1) = (0 : Fin (ws.length + 1)) :: (List.finRange ws.length).map Fin.succ := List.finRange_succ
              simp only [List.length_cons, hfr, sumF3, Fin.val_zero, ↓reduceIte, f3Mul_zero_left, f3Add_zero_left, List.tail_cons]
              have hmap : ∀ (xs : List (Fin ws.length)),
                  sumF3 (xs.map Fin.succ) (fun j => f3Mul (if j.val = 0 then f3Zero else c (j.val - 1)) ((w0 :: ws)[j.val] i)) =
                  sumF3 xs (fun j => f3Mul (c j.val) (ws[j.val] i)) := by
                intro xs; induction xs with
                | nil => rfl
                | cons x ys ihy => simp only [List.map_cons, sumF3, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ, ihy]
              exact hmap (List.finRange ws.length)
          rw [htail_eq W hW_pos]; exact hc i
        have hidx_lt : idx.val + 1 < W.length := by
          have h1 := idx.isLt; simp only [W', List.length_tail] at h1; omega
        have hres := hW_ind cFull hcFull ⟨idx.val + 1, hidx_lt⟩
        simpa [cFull] using hres
      · intro w hw t ht
        have hwW : w ∈ W := List.mem_of_mem_tail hw
        rcases List.mem_cons.mp ht with rfl | htr
        · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hwW
          rw [← hget]; exact hall0 ⟨idx, hidx⟩
        · exact hW_orth w hwW t htr
    · have hex : ∃ idx0 : Fin W.length, evalA idx0 ≠ f3Zero := by
        apply Classical.byContradiction; intro hno; apply hall0; intro idx; exact Classical.byContradiction (fun h => hno ⟨idx, h⟩)
      obtain ⟨idx0, hidx0⟩ := hex
      let kept : List (Fin W.length) := (List.finRange W.length).erase idx0
      have hkept_nd : kept.Nodup := (List.nodup_finRange W.length).erase idx0
      have hkept_len : kept.length = W.length - 1 := by
        rw [List.length_erase_of_mem (List.mem_finRange idx0), List.length_finRange]
      let mkW : Fin W.length → Fin d → F3 := fun j p =>
        f3Add (W[j.val] p) (f3Neg (f3Mul (f3Mul (evalA j) (evalA idx0)) (W[idx0.val] p)))
      let W' : List (Fin d → F3) := kept.map mkW
      have hW'_len : W'.length = d - (a :: rest).length := by
        simp only [W', List.length_map, hkept_len, hW_len, List.length_cons]; simp at hle; omega
      refine ⟨W', hW'_len, ?_, ?_⟩
      · intro c hc idx
        let cW : Nat → F3 := fun k =>
          if hk : k < W.length then
            let jf : Fin W.length := ⟨k, hk⟩
            if jf = idx0 then
              f3Neg (sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (f3Mul (evalA kept[m.val]) (evalA idx0))))
            else
              c (kept.idxOf jf)
          else f3Zero
        have hkept_idx : ∀ (m : Fin kept.length), kept.idxOf kept[m.val] = m.val := fun m =>
          list_idxOf_getElem kept hkept_nd m.val m.isLt
        have hcW : ∀ i : Fin d, sumF3 (List.finRange W.length) (fun j => f3Mul (cW j.val) (W[j.val] i)) = f3Zero := by
          intro i
          have hperm : (List.finRange W.length).Perm (idx0 :: kept) := List.perm_cons_erase (List.mem_finRange idx0)
          rw [sumF3_perm hperm, sumF3]
          have h0 : cW idx0.val = f3Neg (sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (f3Mul (evalA kept[m.val]) (evalA idx0)))) := by
            simp [cW, idx0.isLt]
          rw [h0]
          have hrest : sumF3 kept (fun j => f3Mul (cW j.val) (W[j.val] i)) =
              sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (W[(kept[m.val]).val] i)) := by
            rw [← sumF3_of_list_fin kept (fun j => f3Mul (cW j.val) (W[j.val] i))]
            apply sumF3_congr; intro m _
            have hne : kept[m.val] ≠ idx0 := fun h => by
              exact (List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_finRange _))).1 (h ▸ List.getElem_mem m.isLt)
            have hcm : cW (kept[m.val]).val = c m.val := by
              simp only [cW, (kept[m.val]).isLt, ↓reduceDIte, Fin.eta, hne, ↓reduceIte, hkept_idx m]
            simp [List.get_eq_getElem, hcm]
          rw [hrest]
          have hci := hc i
          have hlen_eq : W'.length = kept.length := by simp [W']
          have hci2 : sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (mkW kept[m.val] i)) = f3Zero := by
            rw [← hci]
            rw [← sumF3_finRange_eq hlen_eq]
            apply sumF3_congr; intro m _
            simp [W']
          rw [← hci2]
          -- Show both sides are equal!
          have hneg_in : f3Mul (f3Neg (sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (f3Mul (evalA kept[m.val]) (evalA idx0))))) (W[idx0.val] i) =
              sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (f3Neg (f3Mul (f3Mul (evalA kept[m.val]) (evalA idx0)) (W[idx0.val] i)))) := by
            have hgen : ∀ (xs : List (Fin kept.length)) (w0 : F3),
                f3Mul (f3Neg (sumF3 xs (fun m => f3Mul (c m.val) (f3Mul (evalA kept[m.val]) (evalA idx0))))) w0 =
                sumF3 xs (fun m => f3Mul (c m.val) (f3Neg (f3Mul (f3Mul (evalA kept[m.val]) (evalA idx0)) w0))) := by
              intro xs w0; induction xs with
              | nil => simp only [sumF3_nil, show f3Neg f3Zero = f3Zero by decide, f3Mul_zero_left]
              | cons u vs ihv =>
                simp only [sumF3, ← ihv]
                have h : ∀ w0 cm e1 rest : F3,
                    f3Mul (f3Neg (f3Add (f3Mul cm e1) rest)) w0 =
                    f3Add (f3Mul cm (f3Neg (f3Mul e1 w0))) (f3Mul (f3Neg rest) w0) := by decide
                exact h _ _ _ _
            exact hgen _ _
          rw [hneg_in, f3Add_comm, ← sumF3_add]
          apply sumF3_congr; intro m _
          dsimp only [mkW]; rw [f3Mul_add_left]
        have hlen_eq : W'.length = kept.length := by simp [W']
        let m0 : Fin kept.length := ⟨idx.val, by omega⟩
        let j0 : Fin W.length := kept[m0.val]
        have hres := hW_ind cW hcW j0
        have hne : j0 ≠ idx0 := fun h => by
          have hperm := List.perm_cons_erase (List.mem_finRange idx0)
          have hmem : j0 ∈ kept := List.getElem_mem m0.isLt
          rw [h] at hmem
          exact (List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_finRange _))).1 hmem
        have hcj : cW j0.val = c m0.val := by
          simp only [cW, j0.isLt, ↓reduceDIte, Fin.eta, hne, ↓reduceIte, j0, hkept_idx m0]
        rw [hcj] at hres; exact hres
      · intro w hw t ht
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        have hsp : sumF3 (List.finRange d) (fun p => f3Mul (mkW j p) (f t p)) =
            f3Add (sumF3 (List.finRange d) (fun p => f3Mul (W[j.val] p) (f t p)))
                  (f3Neg (f3Mul (f3Mul (evalA j) (evalA idx0)) (sumF3 (List.finRange d) (fun p => f3Mul (W[idx0.val] p) (f t p))))) := by
          have hgen : ∀ (xs : List (Fin d)) (sc : F3),
              sumF3 xs (fun p => f3Mul (f3Add (W[j.val] p) (f3Neg (f3Mul sc (W[idx0.val] p)))) (f t p)) =
              f3Add (sumF3 xs (fun p => f3Mul (W[j.val] p) (f t p)))
                    (f3Neg (f3Mul sc (sumF3 xs (fun p => f3Mul (W[idx0.val] p) (f t p))))) := by
            intro xs sc; induction xs with
            | nil => simp only [sumF3_nil, f3Mul_zero_right]; decide
            | cons x ts iht =>
              simp only [sumF3, iht]
              have h : ∀ a1 a2 sc ft s1 s2 : F3,
                  f3Add (f3Mul (f3Add a1 (f3Neg (f3Mul sc a2))) ft) (f3Add s1 (f3Neg (f3Mul sc s2))) =
                  f3Add (f3Add (f3Mul a1 ft) s1) (f3Neg (f3Mul sc (f3Add (f3Mul a2 ft) s2))) := by decide
              exact h _ _ _ _ _ _
          exact hgen _ _
        rw [hsp]
        rcases List.mem_cons.mp ht with rfl | htr
        · change f3Add (evalA j) (f3Neg (f3Mul (f3Mul (evalA j) (evalA idx0)) (evalA idx0))) = f3Zero
          have h0 : ∀ x y : F3, y ≠ f3Zero → f3Add x (f3Neg (f3Mul (f3Mul x y) y)) = f3Zero := by decide
          exact h0 _ _ hidx0
        · rw [hW_orth W[j.val] (List.getElem_mem j.isLt) t htr,
              hW_orth W[idx0.val] (List.getElem_mem idx0.isLt) t htr, f3Mul_zero_right]
          decide

private def F81_inv_tbl : List Nat :=
  [0, 1, 2, 30, 68, 76, 60, 44, 52, 10, 9, 19, 73, 23, 47, 46, 26, 74, 20, 11, 18, 65, 37, 13, 38,
   64, 16, 33, 49, 41, 3, 53, 43, 27, 69, 78, 45, 22, 24, 58, 70, 29, 66, 32, 7, 36, 15, 14, 59,
   28, 80, 75, 8, 31, 57, 79, 71, 54, 39, 48, 6, 77, 67, 72, 25, 21, 42, 62, 4, 34, 40, 56, 63,
   12, 17, 51, 5, 61, 35, 55, 50]

/-- Every nonzero element `a ∈ F_{81}` has a 4×4 multiplication slice of full rank 4!
    Specifically, for ANY nonzero `a ∈ F_3^4`, its multiplication matrix `M_a(j, k) = sum_i a_i F81(i, j, k)`
    is invertible: `∃ inv : Fin 4 → Fin 4 → F3` with `M_a * inv = I_4`! -/
private theorem F81_slice_invertible :
    ∀ a : Fin 4 → F3,
      (∃ i : Fin 4, a i ≠ f3Zero) →
      ∃ inv : Fin 4 → Fin 4 → F3,
        ∀ j k : Fin 4,
          sumF3 (List.finRange 4) (fun m =>
            f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j m))) (inv m k)) =
          if j = k then f3One else f3Zero := by
  let toVec4 (n : Nat) : Fin 4 → F3 := fun i => f3OfNat (n / (3 ^ i.val))
  have hf3_of_val : ∀ x : F3, f3OfNat x.val = x := by decide
  have hcode : ∀ a : Fin 4 → F3, ∃ n < 81, toVec4 n = a := by
    intro a
    let d0 := (a ⟨0, by decide⟩).val
    let d1 := (a ⟨1, by decide⟩).val
    let d2 := (a ⟨2, by decide⟩).val
    let d3 := (a ⟨3, by decide⟩).val
    have h0 := (a ⟨0, by decide⟩).isLt
    have h1 := (a ⟨1, by decide⟩).isLt
    have h2 := (a ⟨2, by decide⟩).isLt
    have h3 := (a ⟨3, by decide⟩).isLt
    refine ⟨d0 + 3 * d1 + 9 * d2 + 27 * d3, by omega, ?_⟩
    funext i
    rcases i with ⟨iv, hiv⟩
    have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · have hdiv : (d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 0 % 3 = d0 := by omega
      change f3OfNat ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 0) = a ⟨0, by decide⟩
      have heq : f3OfNat ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 0) = f3OfNat d0 := by
        unfold f3OfNat; rw [hdiv, Nat.mod_eq_of_lt h0]
      rw [heq]; exact hf3_of_val _
    · have hdiv : (d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 1 % 3 = d1 := by omega
      change f3OfNat ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 1) = a ⟨1, by decide⟩
      have heq : f3OfNat ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 1) = f3OfNat d1 := by
        unfold f3OfNat; rw [hdiv, Nat.mod_eq_of_lt h1]
      rw [heq]; exact hf3_of_val _
    · have hdiv : (d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 2 % 3 = d2 := by omega
      change f3OfNat ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 2) = a ⟨2, by decide⟩
      have heq : f3OfNat ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 2) = f3OfNat d2 := by
        unfold f3OfNat; rw [hdiv, Nat.mod_eq_of_lt h2]
      rw [heq]; exact hf3_of_val _
    · have hdiv : (d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 3 % 3 = d3 := by omega
      change f3OfNat ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 3) = a ⟨3, by decide⟩
      have heq : f3OfNat ((d0 + 3 * d1 + 9 * d2 + 27 * d3) / 3 ^ 3) = f3OfNat d3 := by
        unfold f3OfNat; rw [hdiv, Nat.mod_eq_of_lt h3]
      rw [heq]; exact hf3_of_val _
  -- Check `M_a * M_{inv(a)} = I_4` for all 80 nonzero elements of `F_{81}` using the precomputed table!
  have hall_inv : ∀ n : Fin 81, 0 < n.val →
      ∀ j k : Fin 4,
        sumF3 (List.finRange 4) (fun m =>
          f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (toVec4 n.val i) (F81Tensor i j m)))
                (sumF3 (List.finRange 4) (fun i => f3Mul (toVec4 (F81_inv_tbl.getD n.val 0) i) (F81Tensor i m k)))) =
        if j = k then f3One else f3Zero := by
    decide
  intro a hanz
  obtain ⟨n, hnlt, hna⟩ := hcode a
  have hn_pos : 0 < n := by
    apply Classical.byContradiction; intro h0
    have hn0 : n = 0 := by omega
    subst hn0; obtain ⟨i, hi⟩ := hanz
    rw [← hna] at hi; revert hi; revert i; decide
  refine ⟨fun m k => sumF3 (List.finRange 4) (fun i => f3Mul (toVec4 (F81_inv_tbl.getD n 0) i) (F81Tensor i m k)), ?_⟩
  rw [← hna]; exact hall_inv ⟨n, hnlt⟩ hn_pos

/-- Any `F_3`-scheme on a list `L` computing the slice `a` of `F_{81}` (`a ≠ 0`) must have `|L| ≥ 4`! -/
private theorem F81_slice_min_terms {r : Nat}
    {u v w : Fin r → Fin 4 → F3}
    (L : List (Fin r)) (a : Fin 4 → F3) (ha : ∃ i : Fin 4, a i ≠ f3Zero)
    (hL : ∀ j k : Fin 4,
      sumF3 L (fun t => f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t i))) (f3Mul (v t j) (w t k))) =
      sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k))) :
    4 ≤ L.length := by
  -- Use `F81_slice_invertible` + `rank_le_F3`? Even faster: prove directly via `solve_linIndep_F3` / linear independence of `v|_L`!
  -- If `|L| < 4`, then the `|L|` vectors `{v t : t ∈ L}` in `F_3^4` have a nonzero orthogonal vector `b ∈ F_3^4` (by `exists_orth_basis_F3`)!
  -- Then `M_a * b = 0`, contradicting invertibility `M_a * inv = I_4` (or `inv * M_a = I_4`)!
  apply Classical.byContradiction; intro hlt4
  have hle : L.length ≤ 4 := by omega
  -- Take orthogonal complement of `{v t : t ∈ L}` (size `4 - L.length ≥ 1`)!
  obtain ⟨W, hW_len, hW_ind, hW_orth⟩ := exists_orth_basis_F3 v L hle
  have hW_pos : 0 < W.length := by omega
  let b : Fin 4 → F3 := W[0]
  have hbnz2 : ∃ j : Fin 4, b j ≠ f3Zero := by
    apply Classical.byContradiction; intro hall0
    have h0 : ∀ j : Fin 4, b j = f3Zero := fun j => Classical.byContradiction (fun h => hall0 ⟨j, h⟩)
    have hcontra := hW_ind (fun idx => if idx = 0 then f3One else f3Zero) (fun i => by
      let z0 : Fin W.length := ⟨0, hW_pos⟩
      have hp := List.perm_cons_erase (List.mem_finRange z0)
      rw [sumF3_perm hp, sumF3]
      simp only [z0, ↓reduceIte, f3Mul_one_left]
      rw [show W[0] i = f3Zero from h0 i, f3Add_zero_left]
      apply sumF3_zero_of_all; intro x hx
      have hne : x ≠ z0 := fun h => by subst h; exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange _))).1 hx
      have hnv : x.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [hnv, f3Mul_zero_left]) ⟨0, hW_pos⟩
    simp at hcontra; revert hcontra; decide
  obtain ⟨inv, hinv⟩ := F81_slice_invertible a ha
  obtain ⟨l0, hl0⟩ := hbnz2
  have hzero_k : ∀ k : Fin 4,
      sumF3 (List.finRange 4) (fun j => f3Mul (b j) (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k)))) = f3Zero := by
    intro k
    have h1 : sumF3 (List.finRange 4) (fun j => f3Mul (b j) (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k)))) =
        sumF3 (List.finRange 4) (fun j => f3Mul (b j) (sumF3 L (fun t =>
          f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t i))) (f3Mul (v t j) (w t k))))) := by
      apply sumF3_congr; intro j _; rw [hL j k]
    rw [h1]
    have h2 : ∀ j : Fin 4,
        f3Mul (b j) (sumF3 L (fun t => f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t i))) (f3Mul (v t j) (w t k)))) =
        sumF3 L (fun t => f3Mul (f3Mul (b j) (v t j)) (f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t i))) (w t k))) := by
      intro j; rw [sumF3_mul_left]; apply sumF3_congr; intro t _
      have hm : ∀ b0 c0 v0 w0 : F3, f3Mul b0 (f3Mul c0 (f3Mul v0 w0)) = f3Mul (f3Mul b0 v0) (f3Mul c0 w0) := by decide
      exact hm _ _ _ _
    simp only [h2]; rw [sumF3_comm]
    apply sumF3_zero_of_all; intro t ht
    rw [← sumF3_mul_right, hW_orth b (List.getElem_mem hW_pos) t ht, f3Mul_zero_left]
  have hbl0 : b l0 = f3Zero := by
    have hcalc : sumF3 (List.finRange 4) (fun k =>
        f3Mul (sumF3 (List.finRange 4) (fun j => f3Mul (b j) (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k))))) (inv k l0)) = f3Zero := by
      apply sumF3_zero_of_all; intro k _; rw [hzero_k k, f3Mul_zero_left]
    have hswap : sumF3 (List.finRange 4) (fun k =>
        f3Mul (sumF3 (List.finRange 4) (fun j => f3Mul (b j) (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k))))) (inv k l0)) =
        b l0 := by
      have h1 : ∀ k : Fin 4,
          f3Mul (sumF3 (List.finRange 4) (fun j => f3Mul (b j) (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k))))) (inv k l0) =
          sumF3 (List.finRange 4) (fun j => f3Mul (b j) (f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k))) (inv k l0))) := by
        intro k; rw [sumF3_mul_right]; apply sumF3_congr; intro j _; exact f3Mul_assoc _ _ _
      simp only [h1]; rw [sumF3_comm]
      have h2 : ∀ j : Fin 4,
          sumF3 (List.finRange 4) (fun k => f3Mul (b j) (f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k))) (inv k l0))) =
          if j = l0 then b j else f3Zero := by
        intro j; rw [← sumF3_mul_left, hinv j l0]
        by_cases hjl : j = l0
        · simp [hjl, f3Mul_one_right]
        · simp [hjl, f3Mul_zero_right]
      simp only [h2]
      have hp := List.perm_cons_erase (List.mem_finRange l0)
      rw [sumF3_perm hp, sumF3, ite_eq_left rfl]
      have h0 : sumF3 ((List.finRange 4).erase l0) (fun j => if j = l0 then b j else f3Zero) = f3Zero := by
        apply sumF3_zero_of_all; intro j hj
        have hne : j ≠ l0 := fun h => by subst h; exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange _))).1 hj
        simp [hne]
      rw [h0, f3Add_zero_right]
    rw [← hswap]; exact hcalc
  exact hl0 hbl0

/-- Multi-step substitution inside a `k`-dimensional subspace `W` of `F_{81}` (`k ≥ 1`):
    any subset `L` computing `W × F_{81} → F_{81}` must have `|L| ≥ k + 3` (`(k - 1) + 4`)! -/
private theorem F81_subspace_min_terms {r : Nat}
    {u v w : Fin r → Fin 4 → F3} :
    ∀ (k : Nat) (W : List (Fin 4 → F3)), 1 ≤ k → W.length = k →
      (∀ c : Nat → F3, (∀ i : Fin 4, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = f3Zero) →
        ∀ idx : Fin W.length, c idx.val = f3Zero) →
      ∀ (L : List (Fin r)), L.Nodup →
        (∀ (a : Fin 4 → F3),
          (∃ c : Nat → F3, ∀ i : Fin 4, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = a i) →
          ∀ j k' : Fin 4,
            sumF3 L (fun t => f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t i))) (f3Mul (v t j) (w t k'))) =
            sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k'))) →
        k + 3 ≤ L.length := by
  intro k
  induction k with
  | zero => intro _ h1; omega
  | succ k' ih =>
    intro W _ hW_len hW_ind L hL_nd hL_comp
    by_cases hk0 : k' = 0
    · subst hk0
      -- k = 1: W = [w0] with w0 ≠ 0 -> apply F81_slice_min_terms!
      have hpos : 0 < W.length := by omega
      let a := W[0]
      have ha_nz : ∃ i : Fin 4, a i ≠ f3Zero := by
        apply Classical.byContradiction; intro hall0
        have h0 : ∀ i : Fin 4, a i = f3Zero := fun i => Classical.byContradiction (fun h => hall0 ⟨i, h⟩)
        have hc := hW_ind (fun _ => f3One) (fun i => by
          rw [← sumF3_finRange_eq hW_len.symm]
          have hfr1 : List.finRange 1 = [⟨0, by decide⟩] := by decide
          rw [hfr1, sumF3_singleton, f3Mul_one_left]; exact h0 i) ⟨0, hpos⟩
        exact False.elim ((by decide : f3One ≠ f3Zero) hc)
      have ha_in : ∃ c : Nat → F3, ∀ i : Fin 4, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = a i := by
        refine ⟨fun idx => if idx = 0 then f3One else f3Zero, fun i => ?_⟩
        rw [← sumF3_finRange_eq hW_len.symm]
        have hfr1 : List.finRange 1 = [⟨0, by decide⟩] := by decide
        rw [hfr1, sumF3_singleton]; simp [a, f3Mul_one_left]
      have h4 := F81_slice_min_terms L a ha_nz (hL_comp a ha_in)
      omega
    · -- k' ≥ 1: take a0 = W[0] ≠ 0! Since L computes slice a0 (nonzero), ∃ t0 ∈ L with dot(a0, u t0) ≠ 0!
      -- Replace W by W' = {w ∈ span(W) : dot(w, u t0) = 0} (dim = k' ≥ 1!) and drop t0 from L!
      have hpos : 0 < W.length := by omega
      have ha0_in : ∃ c : Nat → F3, ∀ i : Fin 4, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = W[0] i := by
        refine ⟨fun idx => if idx = 0 then f3One else f3Zero, fun i => ?_⟩
        let z0 : Fin W.length := ⟨0, hpos⟩
        have hp := List.perm_cons_erase (List.mem_finRange z0)
        rw [sumF3_perm hp, sumF3]; simp only [z0, ↓reduceIte, f3Mul_one_left]
        have h0 : sumF3 ((List.finRange W.length).erase z0) (fun x => f3Mul (if x.val = 0 then f3One else f3Zero) (W[x.val] i)) = f3Zero := by
          apply sumF3_zero_of_all; intro x hx
          have hne : x.val ≠ 0 := fun h => by
            have hx0 : x = z0 := Fin.ext h
            subst hx0; exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange _))).1 hx
          simp [hne, f3Mul_zero_left]
        rw [h0, f3Add_zero_right]
      have ha0_nz : ∃ i : Fin 4, W[0] i ≠ f3Zero := by
        apply Classical.byContradiction; intro hall0
        have h0 : ∀ i : Fin 4, W[0] i = f3Zero := fun i => Classical.byContradiction (fun h => hall0 ⟨i, h⟩)
        have hc := hW_ind (fun idx => if idx = 0 then f3One else f3Zero) (fun i => by
          let z0 : Fin W.length := ⟨0, hpos⟩
          have hp := List.perm_cons_erase (List.mem_finRange z0)
          rw [sumF3_perm hp, sumF3]; simp only [z0, ↓reduceIte, f3Mul_one_left, h0 i, f3Add_zero_left]
          apply sumF3_zero_of_all; intro x hx
          have hne : x.val ≠ 0 := fun h => by
            have hx0 : x = z0 := Fin.ext h
            subst hx0; exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange _))).1 hx
          simp [hne, f3Mul_zero_left]) ⟨0, hpos⟩
        simp at hc; revert hc; decide
      -- Must exist t0 ∈ L with dot(W[0], u t0) ≠ 0 (else L = [] would compute nonzero slice W[0]!)
      have hex_t0 : ∃ t0 ∈ L, sumF3 (List.finRange 4) (fun i => f3Mul (W[0] i) (u t0 i)) ≠ f3Zero := by
        apply Classical.byContradiction; intro hnone
        have hall0 : ∀ t ∈ L, sumF3 (List.finRange 4) (fun i => f3Mul (W[0] i) (u t i)) = f3Zero :=
          fun t ht => Classical.byContradiction (fun h => hnone ⟨t, ht, h⟩)
        have h4 := F81_slice_min_terms (u := u) (v := v) (w := w) ([] : List (Fin r)) W[0] ha0_nz (fun j m => by
          rw [← hL_comp W[0] ha0_in j m]
          symm; apply sumF3_zero_of_all; intro t ht; rw [hall0 t ht, f3Mul_zero_left])
        simp at h4
      obtain ⟨t0, ht0L, ht0nz⟩ := hex_t0
      let d0 := sumF3 (List.finRange 4) (fun i => f3Mul (W[0] i) (u t0 i))
      -- Build k'-element independent basis W' of {w ∈ span(W) : dot(w, u t0) = 0}:
      -- W'[m] := W[m+1] - (dot(W[m+1], u t0) * d0) * W[0]  for m = 0..k'-1!
      let mkV : Fin k' → Fin 4 → F3 := fun m i =>
        let dm := sumF3 (List.finRange 4) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))
        f3Add ((W[m.val + 1]'(by omega)) i) (f3Neg (f3Mul (f3Mul dm d0) (W[0] i)))
      let W' : List (Fin 4 → F3) := (List.finRange k').map mkV
      have hW'_len : W'.length = k' := by simp [W']
      have hW'_ind : ∀ c : Nat → F3,
          (∀ i : Fin 4, sumF3 (List.finRange W'.length) (fun idx => f3Mul (c idx.val) (W'[idx.val] i)) = f3Zero) →
          ∀ idx : Fin W'.length, c idx.val = f3Zero := by
        intro c hc idx
        let c0 := f3Neg (sumF3 (List.finRange k') (fun m =>
          f3Mul (c m.val) (f3Mul (sumF3 (List.finRange 4) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))) d0)))
        let cFull : Nat → F3 := fun q => if q = 0 then c0 else c (q - 1)
        have hcFull : ∀ i : Fin 4, sumF3 (List.finRange W.length) (fun j => f3Mul (cFull j.val) (W[j.val] i)) = f3Zero := by
          intro i
          rw [← sumF3_finRange_eq hW_len.symm]
          rw [List.finRange_succ, sumF3]; simp only [Fin.val_zero, cFull, ↓reduceIte]
          have hmap : ∀ (xs : List (Fin k')),
              sumF3 (xs.map Fin.succ) (fun j => f3Mul (if j.val = 0 then c0 else c (j.val - 1)) ((W[j.val]'(by omega)) i)) =
              sumF3 xs (fun m => f3Mul (c m.val) ((W[m.val + 1]'(by omega)) i)) := by
            intro xs; induction xs with
            | nil => rfl
            | cons u vs ihv => simp only [List.map_cons, sumF3, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ihv]
          rw [hmap]
          have hci := hc i
          have hci2 : sumF3 (List.finRange k') (fun m => f3Mul (c m.val) (mkV m i)) = f3Zero := by
            rw [← hci, ← sumF3_finRange_eq hW'_len]
            apply sumF3_congr; intro m _; simp [W']
          rw [← hci2]
          have hneg_in : f3Mul c0 (W[0] i) =
              sumF3 (List.finRange k') (fun m => f3Mul (c m.val) (f3Neg (f3Mul (f3Mul (sumF3 (List.finRange 4) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))) d0) (W[0] i)))) := by
            dsimp only [c0]
            have hgen : ∀ (xs : List (Fin k')) (w0 : F3),
                f3Mul (f3Neg (sumF3 xs (fun m => f3Mul (c m.val) (f3Mul (sumF3 (List.finRange 4) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))) d0)))) w0 =
                sumF3 xs (fun m => f3Mul (c m.val) (f3Neg (f3Mul (f3Mul (sumF3 (List.finRange 4) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))) d0) w0))) := by
              intro xs w0; induction xs with
              | nil => simp only [sumF3_nil, show f3Neg f3Zero = f3Zero by decide, f3Mul_zero_left]
              | cons u vs ihv =>
                simp only [sumF3, ← ihv]
                have h : ∀ w0 cm e1 rest : F3,
                    f3Mul (f3Neg (f3Add (f3Mul cm e1) rest)) w0 =
                    f3Add (f3Mul cm (f3Neg (f3Mul e1 w0))) (f3Mul (f3Neg rest) w0) := by decide
                exact h _ _ _ _
            exact hgen _ _
          change f3Add (f3Mul c0 (W[0] i)) (sumF3 (List.finRange k') (fun m => f3Mul (c m.val) ((W[m.val + 1]'(by omega)) i))) =
            sumF3 (List.finRange k') (fun m => f3Mul (c m.val) (mkV m i))
          rw [hneg_in, f3Add_comm, ← sumF3_add]
          apply sumF3_congr; intro m _; dsimp only [mkV]; rw [f3Mul_add_left]
        have hres := hW_ind cFull hcFull ⟨idx.val + 1, by omega⟩
        simpa [cFull] using hres
      -- Every a ∈ span(W') satisfies a ∈ span(W) AND dot(a, u t0) = 0, so L.erase t0 computes slice a!
      have hW'_orth : ∀ m : Fin k', sumF3 (List.finRange 4) (fun i => f3Mul (mkV m i) (u t0 i)) = f3Zero := by
        intro m
        let dm := sumF3 (List.finRange 4) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))
        have hgen : ∀ (xs : List (Fin 4)) (sc : F3),
            sumF3 xs (fun i => f3Mul (f3Add ((W[m.val + 1]'(by omega)) i) (f3Neg (f3Mul sc (W[0] i)))) (u t0 i)) =
            f3Add (sumF3 xs (fun i => f3Mul ((W[m.val + 1]'(by omega)) i) (u t0 i)))
                  (f3Neg (f3Mul sc (sumF3 xs (fun i => f3Mul (W[0] i) (u t0 i))))) := by
          intro xs sc; induction xs with
          | nil => simp only [sumF3_nil, f3Mul_zero_right]; decide
          | cons x ts iht =>
            simp only [sumF3, iht]
            have h : ∀ a1 a2 sc u0 s1 s2 : F3,
                f3Add (f3Mul (f3Add a1 (f3Neg (f3Mul sc a2))) u0) (f3Add s1 (f3Neg (f3Mul sc s2))) =
                f3Add (f3Add (f3Mul a1 u0) s1) (f3Neg (f3Mul sc (f3Add (f3Mul a2 u0) s2))) := by decide
            exact h _ _ _ _ _ _
        change sumF3 (List.finRange 4) (fun i => f3Mul (f3Add ((W[m.val + 1]'(by omega)) i) (f3Neg (f3Mul (f3Mul dm d0) (W[0] i)))) (u t0 i)) = f3Zero
        rw [hgen]
        change f3Add dm (f3Neg (f3Mul (f3Mul dm d0) d0)) = f3Zero
        have h0 : ∀ x y : F3, y ≠ f3Zero → f3Add x (f3Neg (f3Mul (f3Mul x y) y)) = f3Zero := by decide
        exact h0 dm d0 ht0nz
      have hsub_comp : ∀ (a : Fin 4 → F3),
          (∃ c : Nat → F3, ∀ i : Fin 4, sumF3 (List.finRange W'.length) (fun idx => f3Mul (c idx.val) (W'[idx.val] i)) = a i) →
          ∀ j m : Fin 4,
            sumF3 (L.erase t0) (fun t => f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t i))) (f3Mul (v t j) (w t m))) =
            sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j m)) := by
        intro a hex j m
        obtain ⟨c, hc⟩ := hex
        -- First show a ∈ span(W)!
        have haW : ∃ cW : Nat → F3, ∀ i : Fin 4, sumF3 (List.finRange W.length) (fun idx => f3Mul (cW idx.val) (W[idx.val] i)) = a i := by
          let c0 := f3Neg (sumF3 (List.finRange k') (fun idx =>
            f3Mul (c idx.val) (f3Mul (sumF3 (List.finRange 4) (fun p => f3Mul ((W[idx.val + 1]'(by omega)) p) (u t0 p))) d0)))
          refine ⟨fun q => if q = 0 then c0 else c (q - 1), fun i => ?_⟩
          rw [← sumF3_finRange_eq hW_len.symm]
          rw [List.finRange_succ, sumF3]; simp only [Fin.val_zero, ↓reduceIte]
          have hmap : ∀ (xs : List (Fin k')),
              sumF3 (xs.map Fin.succ) (fun q => f3Mul (if q.val = 0 then c0 else c (q.val - 1)) ((W[q.val]'(by omega)) i)) =
              sumF3 xs (fun idx => f3Mul (c idx.val) ((W[idx.val + 1]'(by omega)) i)) := by
            intro xs; induction xs with
            | nil => rfl
            | cons x ts iht => simp only [List.map_cons, sumF3, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, iht]
          have hci2 : sumF3 (List.finRange k') (fun idx => f3Mul (c idx.val) (mkV idx i)) = a i := by
            rw [← hc i, ← sumF3_finRange_eq hW'_len.symm]
            apply sumF3_congr; intro idx _; simp only [W', List.getElem_map, List.getElem_finRange]
            exact congrArg (f3Mul (c idx.val)) (congrArg (fun x => mkV x i) (Fin.ext rfl))
          rw [hmap, ← hci2]
          have hneg_in : f3Mul c0 (W[0] i) =
              sumF3 (List.finRange k') (fun idx => f3Mul (c idx.val) (f3Neg (f3Mul (f3Mul (sumF3 (List.finRange 4) (fun p => f3Mul ((W[idx.val + 1]'(by omega)) p) (u t0 p))) d0) (W[0] i)))) := by
            dsimp only [c0]
            have hgen : ∀ (xs : List (Fin k')) (w0 : F3),
                f3Mul (f3Neg (sumF3 xs (fun idx => f3Mul (c idx.val) (f3Mul (sumF3 (List.finRange 4) (fun p => f3Mul ((W[idx.val + 1]'(by omega)) p) (u t0 p))) d0)))) w0 =
                sumF3 xs (fun idx => f3Mul (c idx.val) (f3Neg (f3Mul (f3Mul (sumF3 (List.finRange 4) (fun p => f3Mul ((W[idx.val + 1]'(by omega)) p) (u t0 p))) d0) w0))) := by
              intro xs w0; induction xs with
              | nil => simp only [sumF3_nil, show f3Neg f3Zero = f3Zero by decide, f3Mul_zero_left]
              | cons x ts iht =>
                simp only [sumF3, ← iht]
                have h : ∀ w0 cm e1 rest : F3,
                    f3Mul (f3Neg (f3Add (f3Mul cm e1) rest)) w0 =
                    f3Add (f3Mul cm (f3Neg (f3Mul e1 w0))) (f3Mul (f3Neg rest) w0) := by decide
                exact h _ _ _ _
            exact hgen _ _
          change f3Add (f3Mul c0 (W[0] i)) (sumF3 (List.finRange k') (fun idx => f3Mul (c idx.val) ((W[idx.val + 1]'(by omega)) i))) =
            sumF3 (List.finRange k') (fun idx => f3Mul (c idx.val) (mkV idx i))
          rw [hneg_in, f3Add_comm, ← sumF3_add]
          apply sumF3_congr; intro idx _; dsimp only [mkV]; rw [f3Mul_add_left]
        -- Second show dot(a, u t0) = 0!
        have ha_t0 : sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t0 i)) = f3Zero := by
          have h1 : ∀ i : Fin 4, f3Mul (a i) (u t0 i) =
              sumF3 (List.finRange k') (fun idx => f3Mul (c idx.val) (f3Mul (mkV idx i) (u t0 i))) := by
            intro i; rw [← hc i, ← sumF3_finRange_eq hW'_len.symm, sumF3_mul_right]
            apply sumF3_congr; intro idx _; simp only [W', List.getElem_map, List.getElem_finRange]; exact f3Mul_assoc _ _ _
          simp only [h1]; rw [sumF3_comm]
          apply sumF3_zero_of_all; intro idx _
          rw [← sumF3_mul_left, hW'_orth idx, f3Mul_zero_right]
        have hfull := hL_comp a haW j m
        have hperm := List.perm_cons_erase ht0L
        rw [sumF3_perm hperm, sumF3, ha_t0, f3Mul_zero_left, f3Add_zero_left] at hfull
        exact hfull
      have hih := ih W' (by omega) hW'_len hW'_ind (L.erase t0) (hL_nd.erase t0) hsub_comp
      have hposL := List.length_pos_of_mem ht0L
      rw [List.length_erase_of_mem ht0L] at hih; omega

/-- Symmetry of `F81Tensor`: `F81Tensor i j k = F81Tensor j i k` (commutativity of `F_{81}`). -/
private theorem F81Tensor_comm (i j k : Fin 4) : F81Tensor i j k = F81Tensor j i k := by
  revert i j k; decide

/-- **MAIN MATROID-UNION DIRECT-SUM THEOREM FOR `F_{81}` (`F3_direct_sum_F81_add8`)**:
    Assuming `rk_{F_3}(F_{81}) ≥ 9` (no scheme of rank `≤ 8`), for ANY `F_3` tensor `T`,
    `rk_{F_3}(T ⊕ F_{81}) ≥ rk_{F_3}(T) + 8`! -/
theorem F3_direct_sum_F81_add8 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin (na + 4) → F3}
    {v : Fin r → Fin (nb + 4) → F3}
    {w : Fin r → Fin (nc + 4) → F3}
    (hF81 : ∀ r' ≤ 8, ¬ ∃ (u' v' w' : Fin r' → Fin 4 → F3), IsScheme3F3 F81Tensor r' u' v' w')
    (h : IsScheme3F3 (DirectSumF3 T F81Tensor) r u v w) :
    8 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 8 ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' := by
  -- Partition Fin r into S = {t : w_t|_T ≠ 0} and A = {t : w_t|_T = 0}
  let hasWT : Fin r → Bool := fun t => (List.finRange nc).any (fun k => w t ⟨k.val, by omega⟩ != f3Zero)
  let S := (List.finRange r).filter hasWT
  let A := (List.finRange r).filter (fun t => !hasWT t)
  have hS_nd : S.Nodup := (List.nodup_finRange r).filter _
  have hA_nd : A.Nodup := (List.nodup_finRange r).filter _
  have hSA_len : S.length + A.length = r := by
    have hs := filter_split_length (List.finRange r) hasWT
    rw [List.length_finRange] at hs; exact hs
  have hA_wzero : ∀ t : Fin r, t ∉ S → ∀ k : Fin nc, w t ⟨k.val, by omega⟩ = f3Zero := by
    intro t ht k; apply Classical.byContradiction; intro hnz; apply ht; apply List.mem_filter.mpr
    exact ⟨List.mem_finRange t, List.any_eq_true.mpr ⟨k, List.mem_finRange k, f3_bne_zero_of_ne _ hnz⟩⟩
  -- Index S by `Fin S.length` and apply Edmonds' `matroid_union_F3` to `(U_S, V_S)`!
  let U_S : Fin S.length → Fin 4 → F3 := fun idx p => u (S.get idx) ⟨na + p.val, by omega⟩
  let V_S : Fin S.length → Fin 4 → F3 := fun idx p => v (S.get idx) ⟨nb + p.val, by omega⟩
  obtain ⟨I, J, Y, hI, hJ, hdisj, hY_nd, hY_spanU, hY_spanV, hMU_eq⟩ := matroid_union_F3 U_S V_S
  -- Step 1: Prove `8 ≤ A.length + I.length + J.length`!
  have h8_le : 8 ≤ A.length + I.length + J.length := by
    apply Classical.byContradiction; intro hlt8
    let IY := I.filter (fun t => Y.contains t)
    let JY := J.filter (fun t => Y.contains t)
    have hMU' : I.length + J.length = IY.length + JY.length + (S.length - Y.length) := hMU_eq
    have hIY_ind : LinIndepF3 U_S IY := by
      refine ⟨hI.1.filter _, fun c hc t ht => ?_⟩
      let c' : Fin S.length → F3 := fun x => if Y.contains x then c x else f3Zero
      have hc' : ∀ i, sumF3 I (fun x => f3Mul (c' x) (U_S x i)) = f3Zero := by
        intro i; rw [sumF3_filter_split I (fun x => Y.contains x)]
        have h1 : sumF3 IY (fun x => f3Mul (c' x) (U_S x i)) = f3Zero := by
          rw [← hc i]; apply sumF3_congr; intro x hx
          dsimp only [c']; rw [(List.mem_filter.mp hx).2]; rfl
        have h2 : sumF3 (I.filter (fun x => !Y.contains x)) (fun x => f3Mul (c' x) (U_S x i)) = f3Zero := by
          apply sumF3_zero_of_all; intro x hx
          have hp := (List.mem_filter.mp hx).2
          have hf : Y.contains x = false := by
            cases hc' : Y.contains x
            · rfl
            · rw [hc'] at hp; exact Bool.noConfusion hp
          dsimp only [c']; rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, f3Mul_zero_left]
        rw [h1, h2, f3Add_zero_right]
      have hres := hI.2 c' hc' t (List.mem_filter.mp ht).1
      dsimp only [c'] at hres; rw [(List.mem_filter.mp ht).2] at hres; simpa using hres
    have hJY_ind : LinIndepF3 V_S JY := by
      refine ⟨hJ.1.filter _, fun c hc t ht => ?_⟩
      let c' : Fin S.length → F3 := fun x => if Y.contains x then c x else f3Zero
      have hc' : ∀ i, sumF3 J (fun x => f3Mul (c' x) (V_S x i)) = f3Zero := by
        intro i; rw [sumF3_filter_split J (fun x => Y.contains x)]
        have h1 : sumF3 JY (fun x => f3Mul (c' x) (V_S x i)) = f3Zero := by
          rw [← hc i]; apply sumF3_congr; intro x hx
          dsimp only [c']; rw [(List.mem_filter.mp hx).2]; rfl
        have h2 : sumF3 (J.filter (fun x => !Y.contains x)) (fun x => f3Mul (c' x) (V_S x i)) = f3Zero := by
          apply sumF3_zero_of_all; intro x hx
          have hp := (List.mem_filter.mp hx).2
          have hf : Y.contains x = false := by
            cases hc' : Y.contains x
            · rfl
            · rw [hc'] at hp; exact Bool.noConfusion hp
          dsimp only [c']; rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, f3Mul_zero_left]
        rw [h1, h2, f3Add_zero_right]
      have hres := hJ.2 c' hc' t (List.mem_filter.mp ht).1
      dsimp only [c'] at hres; rw [(List.mem_filter.mp ht).2] at hres; simpa using hres
    have hp_le4 : IY.length ≤ 4 := (solve_linIndep_F3 U_S IY hIY_ind).1
    have hq_le4 : JY.length ≤ 4 := (solve_linIndep_F3 V_S JY hJY_ind).1
    -- X_idx = S indices NOT in Y; X_orig = their Fin r values; XA = X_orig ++ A has size (S.length - Y.length) + A.length!
    let X_idx := (List.finRange S.length).filter (fun idx => !Y.contains idx)
    have hX_idx_len : X_idx.length = S.length - Y.length := by
      have hsp := filter_split_length (List.finRange S.length) (fun idx => Y.contains idx)
      have hYp : ((List.finRange S.length).filter (fun idx => Y.contains idx)).Perm Y := by
        apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) hY_nd).mpr
        intro idx; simp
      rw [hYp.length_eq, List.length_finRange] at hsp
      dsimp only [X_idx]; omega
    let X_orig : List (Fin r) := X_idx.map S.get
    have hS_inj : ∀ a b : Fin S.length, S.get a = S.get b → a = b := by
      intro a b hab
      have h := (nodup_iff_inj_getElem S).mp hS_nd a.val b.val a.isLt b.isLt hab
      exact Fin.ext h
    have hX_orig_nd : X_orig.Nodup := nodup_map_of_inj hS_inj ((List.nodup_finRange S.length).filter _)
    have hXA_disj : ∀ x ∈ X_orig, x ∉ A := by
      intro x hx hxA
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
      have h1 := (List.mem_filter.mp (List.get_mem S idx)).2
      have h2 := (List.mem_filter.mp hxA).2
      simp only [List.get_eq_getElem] at h1
      simp only [List.get_eq_getElem, h1] at h2
      exact Bool.noConfusion h2
    let XA : List (Fin r) := X_orig ++ A
    have hXA_nd : XA.Nodup := List.nodup_append.mpr ⟨hX_orig_nd, hA_nd, fun a ha b hb he => hXA_disj a ha (he ▸ hb)⟩
    have hXA_len : XA.length = (S.length - Y.length) + A.length := by
      simp [XA, X_orig, hX_idx_len]
    -- Every t ∈ Fin r with t ∉ XA belongs to S with idx ∈ Y!
    have hnotXA_inY : ∀ t : Fin r, t ∉ XA → ∃ idx : Fin S.length, S.get idx = t ∧ idx ∈ Y := by
      intro t htXA
      have htS : t ∈ S := by
        apply Classical.byContradiction; intro hnotS
        have htA : t ∈ A := by
          apply List.mem_filter.mpr; refine ⟨List.mem_finRange t, ?_⟩
          cases hwt : hasWT t
          · rfl
          · exact absurd (List.mem_filter.mpr ⟨List.mem_finRange t, hwt⟩) hnotS
        exact htXA (List.mem_append_right _ htA)
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem htS
      let idx : Fin S.length := ⟨k, hk⟩
      refine ⟨idx, hget, ?_⟩
      apply Classical.byContradiction; intro hnotY
      have hct : Y.contains idx = false := by
        cases hc : Y.contains idx
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hnotY
      have hidxX : idx ∈ X_idx := List.mem_filter.mpr ⟨List.mem_finRange idx, by rw [hct]; rfl⟩
      exact htXA (List.mem_append_left _ (List.mem_map.mpr ⟨idx, hidxX, hget⟩))
    -- Now split on `(p, q) = (IY.length, JY.length)` (`p + q + XA.length ≤ 7`, `p, q ≤ 4`)!
    by_cases hpq0 : IY.length = 0 ∧ JY.length = 0
    · -- p = 0 and q = 0: every y ∈ Y has U_S y = 0, so XA (size ≤ 7 ≤ 8) computes ALL of F_81!
      obtain ⟨uK, vK, wK, hK⟩ := directSumF3_restrict_K h XA hXA_nd
        (fun t htXA i j k => by
          obtain ⟨idx, hget, hidxY⟩ := hnotXA_inY t htXA
          obtain ⟨c, hc⟩ := hY_spanU idx hidxY
          have hnil : IY = [] := List.eq_nil_of_length_eq_zero hpq0.1
          dsimp only [IY] at hnil
          have hu0 : U_S idx i = f3Zero := by rw [← hc i, hnil]; rfl
          dsimp only [U_S] at hu0; rw [hget] at hu0
          rw [hu0, f3Mul_zero_left, f3Mul_zero_left])
      exact hF81 XA.length (by omega) ⟨uK, vK, wK, hK⟩
    · -- Either p ≤ 3 ∧ p ≤ q (so q ≥ 1), OR q ≤ 3 ∧ q < p (so p ≥ 1)! (p = 4 ∧ q = 4 gives p+q = 8 > 7!)
      by_cases hcaseU : IY.length ≤ 3 ∧ IY.length ≤ JY.length
      · have hq1 : 1 ≤ JY.length := by omega
        -- Orthogonal complement W of IY in F_3^4 has dim 4 - p ≥ 1, and XA computes W × F_81 -> F_81!
        obtain ⟨W, hW_len, hW_ind, hW_orth⟩ := exists_orth_basis_F3 U_S IY hp_le4
        have hcomp : ∀ (a : Fin 4 → F3),
            (∃ c : Nat → F3, ∀ i : Fin 4, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = a i) →
            ∀ j k : Fin 4,
              sumF3 XA (fun t => f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t ⟨na + i.val, by omega⟩)))
                                       (f3Mul (v t ⟨nb + j.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) =
              sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k)) := by
          intro a hex j k
          obtain ⟨ca, hca⟩ := hex
          -- Full sum over Fin r equals RHS; every t ∉ XA has idx ∈ Y, so dot(a, u_2 t) = 0!
          have hfull : sumF3 (List.finRange r) (fun t =>
              f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t ⟨na + i.val, by omega⟩)))
                    (f3Mul (v t ⟨nb + j.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) =
              sumF3 (List.finRange 4) (fun i => f3Mul (a i) (F81Tensor i j k)) := by
            have hK : ∀ i : Fin 4, sumF3 (List.finRange r) (fun t =>
                f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩)) = F81Tensor i j k := by
              intro i; have hi := h ⟨na + i.val, by omega⟩ ⟨nb + j.val, by omega⟩ ⟨nc + k.val, by omega⟩
              have h1 : ¬ (na + i.val < na) := by omega
              have h2 : ¬ (nb + j.val < nb) := by omega
              have h3 : ¬ (nc + k.val < nc) := by omega
              simp only [DirectSumF3, h1, h2, h3, ↓reduceDIte] at hi
              have e1 : (⟨na + i.val - na, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp only; omega)
              have e2 : (⟨nb + j.val - nb, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
              have e3 : (⟨nc + k.val - nc, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
              rw [e1, e2, e3] at hi; exact hi
            have hinner : ∀ t : Fin r,
                f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t ⟨na + i.val, by omega⟩)))
                      (f3Mul (v t ⟨nb + j.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩)) =
                sumF3 (List.finRange 4) (fun i => f3Mul (a i) (f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩))) := by
              intro t; rw [sumF3_mul_right]; apply sumF3_congr; intro i _
              have hm : ∀ a0 u0 v0 w0 : F3, f3Mul (f3Mul a0 u0) (f3Mul v0 w0) = f3Mul a0 (f3Mul (f3Mul u0 v0) w0) := by decide
              exact hm _ _ _ _
            simp only [hinner]; rw [sumF3_comm]
            apply sumF3_congr; intro i _; rw [← sumF3_mul_left, hK i]
          rw [← hfull]
          let pXA : Fin r → Bool := fun t => XA.contains t
          rw [sumF3_filter_split (List.finRange r) pXA]
          have hrest0 : sumF3 ((List.finRange r).filter (fun t => !pXA t)) (fun t =>
              f3Mul (sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t ⟨na + i.val, by omega⟩)))
                    (f3Mul (v t ⟨nb + j.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) = f3Zero := by
            apply sumF3_zero_of_all; intro t ht
            have htnot : t ∉ XA := by
              have hb := (List.mem_filter.mp ht).2
              simp only [pXA, Bool.not_eq_true'] at hb
              intro hm; rw [List.contains_iff_mem.mpr hm] at hb; exact Bool.noConfusion hb
            obtain ⟨idx, hget, hidxY⟩ := hnotXA_inY t htnot
            obtain ⟨cu, hcu⟩ := hY_spanU idx hidxY
            have hdot0 : sumF3 (List.finRange 4) (fun i => f3Mul (a i) (u t ⟨na + i.val, by omega⟩)) = f3Zero := by
              have hu_eq : ∀ i : Fin 4, u t ⟨na + i.val, by omega⟩ = sumF3 IY (fun x => f3Mul (cu x) (U_S x i)) := by
                intro i; rw [hcu i]; dsimp only [U_S]; rw [hget]
              have h1 : ∀ i : Fin 4, f3Mul (a i) (u t ⟨na + i.val, by omega⟩) =
                  sumF3 IY (fun x => f3Mul (cu x) (f3Mul (a i) (U_S x i))) := by
                intro i; rw [hu_eq i, sumF3_mul_left]; apply sumF3_congr; intro x _
                have hm : ∀ a0 c0 u0 : F3, f3Mul a0 (f3Mul c0 u0) = f3Mul c0 (f3Mul a0 u0) := by decide
                exact hm _ _ _
              simp only [h1]; rw [sumF3_comm]
              apply sumF3_zero_of_all; intro x hx
              rw [← sumF3_mul_left]
              have hax0 : sumF3 (List.finRange 4) (fun i => f3Mul (a i) (U_S x i)) = f3Zero := by
                have h2 : ∀ i : Fin 4, f3Mul (a i) (U_S x i) =
                    sumF3 (List.finRange W.length) (fun m => f3Mul (ca m.val) (f3Mul (W[m.val] i) (U_S x i))) := by
                  intro i; rw [← hca i, sumF3_mul_right]; apply sumF3_congr; intro m _; exact f3Mul_assoc _ _ _
                simp only [h2]; rw [sumF3_comm]
                apply sumF3_zero_of_all; intro m _
                rw [← sumF3_mul_left, hW_orth W[m.val] (List.getElem_mem m.isLt) x hx, f3Mul_zero_right]
              rw [hax0, f3Mul_zero_right]
            rw [hdot0, f3Mul_zero_left]
          rw [hrest0, f3Add_zero_right]
          have hperm : XA.Perm ((List.finRange r).filter pXA) := by
            apply (List.perm_ext_iff_of_nodup hXA_nd ((List.nodup_finRange r).filter pXA)).mpr
            intro t; simp [pXA]
          exact sumF3_perm hperm _
        have hmin := F81_subspace_min_terms (u := fun t p => u t ⟨na + p.val, by omega⟩)
          (v := fun t p => v t ⟨nb + p.val, by omega⟩)
          (w := fun t p => w t ⟨nc + p.val, by omega⟩)
          (4 - IY.length) W (by omega) hW_len hW_ind XA hXA_nd hcomp
        omega
      · -- Symmetric on V_S: q ≤ 3 ∧ p ≥ 1!
        have hq_le3 : JY.length ≤ 3 := by omega
        have hp1 : 1 ≤ IY.length := by omega
        obtain ⟨W, hW_len, hW_ind, hW_orth⟩ := exists_orth_basis_F3 V_S JY hq_le4
        have hcomp : ∀ (b : Fin 4 → F3),
            (∃ c : Nat → F3, ∀ j : Fin 4, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] j)) = b j) →
            ∀ i k : Fin 4,
              sumF3 XA (fun t => f3Mul (sumF3 (List.finRange 4) (fun j => f3Mul (b j) (v t ⟨nb + j.val, by omega⟩)))
                                       (f3Mul (u t ⟨na + i.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) =
              sumF3 (List.finRange 4) (fun j => f3Mul (b j) (F81Tensor j i k)) := by
          intro b hex i k
          obtain ⟨cb, hcb⟩ := hex
          have hfull : sumF3 (List.finRange r) (fun t =>
              f3Mul (sumF3 (List.finRange 4) (fun j => f3Mul (b j) (v t ⟨nb + j.val, by omega⟩)))
                    (f3Mul (u t ⟨na + i.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) =
              sumF3 (List.finRange 4) (fun j => f3Mul (b j) (F81Tensor j i k)) := by
            have hK : ∀ j : Fin 4, sumF3 (List.finRange r) (fun t =>
                f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩)) = F81Tensor j i k := by
              intro j; rw [F81Tensor_comm j i k]
              have hi := h ⟨na + i.val, by omega⟩ ⟨nb + j.val, by omega⟩ ⟨nc + k.val, by omega⟩
              have h1 : ¬ (na + i.val < na) := by omega
              have h2 : ¬ (nb + j.val < nb) := by omega
              have h3 : ¬ (nc + k.val < nc) := by omega
              simp only [DirectSumF3, h1, h2, h3, ↓reduceDIte] at hi
              have e1 : (⟨na + i.val - na, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp only; omega)
              have e2 : (⟨nb + j.val - nb, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
              have e3 : (⟨nc + k.val - nc, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
              rw [e1, e2, e3] at hi; exact hi
            have hinner : ∀ t : Fin r,
                f3Mul (sumF3 (List.finRange 4) (fun j => f3Mul (b j) (v t ⟨nb + j.val, by omega⟩)))
                      (f3Mul (u t ⟨na + i.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩)) =
                sumF3 (List.finRange 4) (fun j => f3Mul (b j) (f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩))) := by
              intro t; rw [sumF3_mul_right]; apply sumF3_congr; intro j _
              have hm : ∀ b0 v0 u0 w0 : F3, f3Mul (f3Mul b0 v0) (f3Mul u0 w0) = f3Mul b0 (f3Mul (f3Mul u0 v0) w0) := by decide
              exact hm _ _ _ _
            simp only [hinner]; rw [sumF3_comm]
            apply sumF3_congr; intro j _; rw [← sumF3_mul_left, hK j]
          rw [← hfull]
          let pXA : Fin r → Bool := fun t => XA.contains t
          rw [sumF3_filter_split (List.finRange r) pXA]
          have hrest0 : sumF3 ((List.finRange r).filter (fun t => !pXA t)) (fun t =>
              f3Mul (sumF3 (List.finRange 4) (fun j => f3Mul (b j) (v t ⟨nb + j.val, by omega⟩)))
                    (f3Mul (u t ⟨na + i.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) = f3Zero := by
            apply sumF3_zero_of_all; intro t ht
            have htnot : t ∉ XA := by
              have hb := (List.mem_filter.mp ht).2
              simp only [pXA, Bool.not_eq_true'] at hb
              intro hm; rw [List.contains_iff_mem.mpr hm] at hb; exact Bool.noConfusion hb
            obtain ⟨idx, hget, hidxY⟩ := hnotXA_inY t htnot
            obtain ⟨cv, hcv⟩ := hY_spanV idx hidxY
            have hdot0 : sumF3 (List.finRange 4) (fun j => f3Mul (b j) (v t ⟨nb + j.val, by omega⟩)) = f3Zero := by
              have hv_eq : ∀ j : Fin 4, v t ⟨nb + j.val, by omega⟩ = sumF3 JY (fun x => f3Mul (cv x) (V_S x j)) := by
                intro j; rw [hcv j]; dsimp only [V_S]; rw [hget]
              have h1 : ∀ j : Fin 4, f3Mul (b j) (v t ⟨nb + j.val, by omega⟩) =
                  sumF3 JY (fun x => f3Mul (cv x) (f3Mul (b j) (V_S x j))) := by
                intro j; rw [hv_eq j, sumF3_mul_left]; apply sumF3_congr; intro x _
                have hm : ∀ b0 c0 v0 : F3, f3Mul b0 (f3Mul c0 v0) = f3Mul c0 (f3Mul b0 v0) := by decide
                exact hm _ _ _
              simp only [h1]; rw [sumF3_comm]
              apply sumF3_zero_of_all; intro x hx
              rw [← sumF3_mul_left]
              have hbx0 : sumF3 (List.finRange 4) (fun j => f3Mul (b j) (V_S x j)) = f3Zero := by
                have h2 : ∀ j : Fin 4, f3Mul (b j) (V_S x j) =
                    sumF3 (List.finRange W.length) (fun m => f3Mul (cb m.val) (f3Mul (W[m.val] j) (V_S x j))) := by
                  intro j; rw [← hcb j, sumF3_mul_right]; apply sumF3_congr; intro m _; exact f3Mul_assoc _ _ _
                simp only [h2]; rw [sumF3_comm]
                apply sumF3_zero_of_all; intro m _
                rw [← sumF3_mul_left, hW_orth W[m.val] (List.getElem_mem m.isLt) x hx, f3Mul_zero_right]
              rw [hbx0, f3Mul_zero_right]
            rw [hdot0, f3Mul_zero_left]
          rw [hrest0, f3Add_zero_right]
          have hperm : XA.Perm ((List.finRange r).filter pXA) := by
            apply (List.perm_ext_iff_of_nodup hXA_nd ((List.nodup_finRange r).filter pXA)).mpr
            intro t; simp [pXA]
          exact sumF3_perm hperm _
        have hmin := F81_subspace_min_terms (u := fun t p => v t ⟨nb + p.val, by omega⟩)
          (v := fun t p => u t ⟨na + p.val, by omega⟩)
          (w := fun t p => w t ⟨nc + p.val, by omega⟩)
          (4 - JY.length) W (by omega) hW_len hW_ind XA hXA_nd hcomp
        omega
  -- Step 2: Eliminate all terms in `I` (via `Amat`) and `J` (via `Bmat`) and drop `A` -> scheme for `T` of size `|S| - |I| - |J| ≤ r - 8`!
  have hA_sol : ∀ i : Fin na, ∃ c : Fin 4 → F3,
      ∀ idx ∈ I, sumF3 (List.finRange 4) (fun p => f3Mul (c p) (U_S idx p)) = f3Neg (u (S.get idx) ⟨i.val, by omega⟩) :=
    fun i => (solve_linIndep_F3 U_S I hI).2 (fun idx => f3Neg (u (S.get idx) ⟨i.val, by omega⟩))
  have hB_sol : ∀ j : Fin nb, ∃ c : Fin 4 → F3,
      ∀ idx ∈ J, sumF3 (List.finRange 4) (fun q => f3Mul (c q) (V_S idx q)) = f3Neg (v (S.get idx) ⟨j.val, by omega⟩) :=
    fun j => (solve_linIndep_F3 V_S J hJ).2 (fun idx => f3Neg (v (S.get idx) ⟨j.val, by omega⟩))
  let Amat : Fin na → Fin 4 → F3 := fun i => Classical.choose (hA_sol i)
  let Bmat : Fin nb → Fin 4 → F3 := fun j => Classical.choose (hB_sol j)
  let keep_idx := (List.finRange S.length).filter (fun idx => !I.contains idx && !J.contains idx)
  let L : List (Fin r) := keep_idx.map S.get
  have hS_inj : ∀ a b : Fin S.length, S.get a = S.get b → a = b := fun a b hab =>
    Fin.ext ((nodup_iff_inj_getElem S).mp hS_nd a.val b.val a.isLt b.isLt hab)
  have hL_nd : L.Nodup := nodup_map_of_inj hS_inj ((List.nodup_finRange S.length).filter _)
  -- Compute `L.length = S.length - I.length - J.length`!
  have hIJ_perm : ((List.finRange S.length).filter (fun idx => I.contains idx || J.contains idx)).Perm (I ++ J) := by
    have hndR : (I ++ J).Nodup := List.nodup_append.mpr ⟨hI.1, hJ.1, fun a ha b hb he => hdisj a ha (he ▸ hb)⟩
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) hndR).mpr
    intro idx; simp
  have hsp_keep := filter_split_length (List.finRange S.length) (fun idx => I.contains idx || J.contains idx)
  have hkeep_eq : keep_idx = (List.finRange S.length).filter (fun idx => !(I.contains idx || J.contains idx)) := by
    apply List.filter_congr; intro idx _; cases I.contains idx <;> cases J.contains idx <;> rfl
  have hL_len : L.length + I.length + J.length = S.length := by
    have h1 := hIJ_perm.length_eq
    rw [List.length_append] at h1
    rw [h1, ← hkeep_eq, List.length_finRange] at hsp_keep
    simp only [L, List.length_map]; omega
  obtain ⟨u', v', w', hT⟩ := directSumF3_scheme_on_list h L hL_nd Amat Bmat
    (fun t htL i j k => by
      by_cases htS : t ∈ S
      · obtain ⟨m, hm, hget⟩ := List.getElem_of_mem htS
        let idx : Fin S.length := ⟨m, hm⟩
        have hnot_keep : idx ∉ keep_idx := fun hk => htL (List.mem_map.mpr ⟨idx, hk, hget⟩)
        have hinIJ : idx ∈ I ∨ idx ∈ J := by
          apply Classical.byContradiction; intro hno
          have h1 : I.contains idx = false := by
            cases hc : I.contains idx; rfl; exact absurd (Or.inl (List.contains_iff_mem.mp hc)) hno
          have h2 : J.contains idx = false := by
            cases hc : J.contains idx; rfl; exact absurd (Or.inr (List.contains_iff_mem.mp hc)) hno
          exact hnot_keep (List.mem_filter.mpr ⟨List.mem_finRange idx, by rw [h1, h2]; rfl⟩)
        rcases hinIJ with hidxI | hidxJ
        · have hu0 : f3Add (u t ⟨i.val, by omega⟩)
              (sumF3 (List.finRange 4) (fun p => f3Mul (Amat i p) (u t ⟨na + p.val, by omega⟩))) = f3Zero := by
            have hs := Classical.choose_spec (hA_sol i) idx hidxI
            dsimp only [Amat, U_S] at hs ⊢
            change f3Add (u t ⟨i.val, by omega⟩) (sumF3 (List.finRange 4) (fun p => f3Mul (Classical.choose (hA_sol i) p) (u t ⟨na + p.val, by omega⟩))) = f3Zero
            have hge : S.get idx = t := hget
            rw [hge] at hs; rw [hs]
            have h0 : ∀ x : F3, f3Add x (f3Neg x) = f3Zero := by decide
            exact h0 _
          rw [hu0, f3Mul_zero_left, f3Mul_zero_left]
        · have hv0 : f3Add (v t ⟨j.val, by omega⟩)
              (sumF3 (List.finRange 4) (fun q => f3Mul (Bmat j q) (v t ⟨nb + q.val, by omega⟩))) = f3Zero := by
            have hs := Classical.choose_spec (hB_sol j) idx hidxJ
            dsimp only [Bmat, V_S] at hs ⊢
            change f3Add (v t ⟨j.val, by omega⟩) (sumF3 (List.finRange 4) (fun q => f3Mul (Classical.choose (hB_sol j) q) (v t ⟨nb + q.val, by omega⟩))) = f3Zero
            have hge : S.get idx = t := hget
            rw [hge] at hs; rw [hs]
            have h0 : ∀ x : F3, f3Add x (f3Neg x) = f3Zero := by decide
            exact h0 _
          rw [hv0, f3Mul_zero_right, f3Mul_zero_left]
      · rw [hA_wzero t htS k, f3Mul_zero_right])
  exact ⟨by omega, L.length, by omega, u', v', w', hT⟩

/-! ### 9. Headline Cascading Polynomial Lower Bounds over `F_3` -/

/-- **`F_3: Cneg_8 ≥ 17`** (from `rk_{F_3}(F_{81}) ≥ 9` + CRT `Cneg_8 ≅ F_{81} ⊕ F_{81}` + Matroid-Union `+8`!). -/
theorem F3_Cneg8_ge_17_of_F81_ge_9
    (hF81 : ∀ r' ≤ 8, ¬ ∃ (u' v' w' : Fin r' → Fin 4 → F3), IsScheme3F3 F81Tensor r' u' v' w')
    {r : Nat} {u v w : Fin r → Fin 8 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 8) r u v w) : 17 ≤ r := by
  apply Classical.byContradiction; intro hlt
  have htr := IsScheme3F3_transform h A_F3_Cneg8 A_F3_Cneg8 C_F3_Cneg8
  have hds : IsScheme3F3 (DirectSumF3 F81Tensor F81Tensor) r
      (fun t => matVecF3 A_F3_Cneg8 (u t))
      (fun t => matVecF3 A_F3_Cneg8 (v t))
      (fun t => matVecF3 C_F3_Cneg8 (w t)) := by
    intro i j k; rw [← tensor_iso_Cneg8_F81 i j k]; exact htr i j k
  obtain ⟨_, r', hr', u', v', w', hT⟩ := F3_direct_sum_F81_add8 hF81 hds
  exact hF81 r' (by omega) ⟨u', v', w', hT⟩

/-- **`F_3: C_{10} ≥ 19`** (from `rk_{F_3}(F_{81}) ≥ 9` + `F3_C10_drop2_Cneg8`!). -/
theorem F3_C10_ge_19_of_F81_ge_9
    (hF81 : ∀ r' ≤ 8, ¬ ∃ (u' v' w' : Fin r' → Fin 4 → F3), IsScheme3F3 F81Tensor r' u' v' w')
    {r : Nat} {u v w : Fin r → Fin 10 → F3}
    (h : IsScheme3F3 (PolyCycF3 10) r u v w) : 19 ≤ r := by
  obtain ⟨h2, u', v', w', h8⟩ := F3_C10_drop2_Cneg8 h
  have h17 := F3_Cneg8_ge_17_of_F81_ge_9 hF81 h8
  omega

/-- **`F_3: Cneg_{10} ≥ 20`** (+2 jump from `18` -> `20` via `F3_Cneg10_drop3_Cneg8` + `F3_Cneg8_ge_17`!). -/
theorem F3_Cneg10_ge_20_of_F81_ge_9
    (hF81 : ∀ r' ≤ 8, ¬ ∃ (u' v' w' : Fin r' → Fin 4 → F3), IsScheme3F3 F81Tensor r' u' v' w')
    {r : Nat} {u v w : Fin r → Fin 10 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 10) r u v w) : 20 ≤ r := by
  obtain ⟨h3, r', hr', u', v', w', h8⟩ := F3_Cneg10_drop3_Cneg8 h
  have h17 := F3_Cneg8_ge_17_of_F81_ge_9 hF81 h8
  omega

#print axioms F9_no_scheme_le2
#print axioms T2_no_scheme_le2
#print axioms F3_direct_sum_F9_add3
#print axioms F3_Cneg10_drop3_Cneg8
#print axioms F2_direct_sum_T2_add3
#print axioms tensor_iso_F2_C10
#print axioms F2_C10_drop3_F16y2
#print axioms tensor_iso_Cneg8_F81
#print axioms matroid_union_F3
#print axioms F3_direct_sum_F81_add8
#print axioms F3_Cneg8_ge_17_of_F81_ge_9
#print axioms F3_C10_ge_19_of_F81_ge_9
#print axioms F3_Cneg10_ge_20_of_F81_ge_9

end F2Schemata
