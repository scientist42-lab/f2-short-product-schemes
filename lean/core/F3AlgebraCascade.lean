import Spec
import F3Meaning
import F3Lemma23
import BilinearGeneralizations

/-!
# Exact Algebraic Isomorphisms, Direct-Sum Rank Drops, and F_3 Table Cascades (`F3AlgebraCascade.lean`)

Zero Mathlib, zero `sorry`, zero `native_decide`.
Proves in the pure Lean 4.36.0 kernel:
1. Exact rank-drop theorems for direct sums with `UnitTensorF3` (`<1>`, drop 1) and `F9Tensor` (`F_9`, drop 2).
2. Exact CRT and characteristic-3 shift isomorphisms (O(n^4) 3-step factored kernel verification):
   - `F3: C_7 ≅ F3: Cneg_7 ≅ F_729 ⊕ <1>` => `rk(C_7) = rk(Cneg_7) ≥ 1 + rk(F_729)`
   - `F3: C_9 ≅ F3: Cneg_9 ≅ F3: T_9` (via `x ↦ y ± 1` in char 3!)
   - `F3: C_10 ≅ F3: Cneg_8 ⊕ <1> ⊕ <1>` => `rk(C_10) ≥ 2 + rk(Cneg_8)`
   - `F3: Cneg_10 ≅ F3: Cneg_8 ⊕ F_9` => `rk(Cneg_10) ≥ 2 + rk(Cneg_8)`
3. Output-truncation monotonicity (`M(n, l) ≥ T_n` for `n ≤ l`, `M(n, l') ≥ M(n, l)` for `l ≤ l'`).
-/

namespace F2Schemata

/-! ### Additional F_3 algebra tensors (reusing `PolyCycF3` from `BilinearGeneralizations`) -/

/-- Negacyclic multiplication tensor `Cneg_n = F_3[x]/(x^n + 1)`. -/
def PolyNegCycF3 (n : Nat) : Fin n → Fin n → Fin n → F3 :=
  fun i j k =>
    if i.val + j.val = k.val then f3One
    else if i.val + j.val = k.val + n then f3Two
    else f3Zero

/-- 1x1x1 unit tensor `<1>` over F_3. -/
def UnitTensorF3 : Fin 1 → Fin 1 → Fin 1 → F3 :=
  fun _ _ _ => f3One

/-- Field `F_9 = F_3[x]/(x^2 + 1)` multiplication tensor (2x2x2). -/
def F9Tensor : Fin 2 → Fin 2 → Fin 2 → F3 :=
  PolyNegCycF3 2

/-- Field `F_729 = F_3[x]/(x^6 + x^5 + x^4 + x^3 + x^2 + x + 1)` multiplication tensor (6x6x6). -/
def F729Tensor : Fin 6 → Fin 6 → Fin 6 → F3 :=
  fun i j k =>
    let s := i.val + j.val
    if s < 6 then
      if s = k.val then f3One else f3Zero
    else if s = 6 then
      f3Two
    else
      if s - 7 = k.val then f3One else f3Zero

/-- Direct sum `T1 ⊕ T2` of two F_3 tensors. -/
def DirectSumF3 {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → F3)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → F3) :
    Fin (na1 + na2) → Fin (nb1 + nb2) → Fin (nc1 + nc2) → F3 :=
  fun i j k =>
    if hi : i.val < na1 then
      if hj : j.val < nb1 then
        if hk : k.val < nc1 then
          T1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
        else f3Zero
      else f3Zero
    else
      if hj : j.val < nb1 then f3Zero
      else if hk : k.val < nc1 then f3Zero
      else T2 ⟨i.val - na1, by omega⟩ ⟨j.val - nb1, by omega⟩ ⟨k.val - nc1, by omega⟩

/-! ### Helper F_3 algebra, Fin-skipping, and 3-step factored tensor contraction -/

private theorem f3_elim_zero (s u0 : F3) (hs : s ≠ f3Zero) :
    f3Add u0 (f3Mul (f3Neg (f3Mul s u0)) s) = f3Zero := by
  revert hs; revert s u0; decide

private theorem f3_exists_nonzero_of_sum_ne_zero {α : Type} (l : List α) (f : α → F3)
    (h : sumF3 l f ≠ f3Zero) : ∃ x ∈ l, f x ≠ f3Zero := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    by_cases ha : f a = f3Zero
    · simp only [sumF3, ha, f3Add_zero_left] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, by simp [hx], hfx⟩
    · exact ⟨a, by simp, ha⟩

private theorem sumF3_append_p {α : Type} (l1 l2 : List α) (g : α → F3) :
    sumF3 (l1 ++ l2) g = f3Add (sumF3 l1 g) (sumF3 l2 g) := by
  induction l1 with
  | nil =>
    change sumF3 l2 g = f3Add f3Zero (sumF3 l2 g)
    exact (f3Add_zero_left _).symm
  | cons a t ih => simp only [List.cons_append, sumF3, ih, f3Add_assoc]

private theorem sumF3_map_p {α β : Type} (l : List α) (h : α → β) (g : β → F3) :
    sumF3 (l.map h) g = sumF3 l (fun x => g (h x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumF3, ih]

private def skipIdxA {r : Nat} (t0 : Fin r) (s : Fin (r - 1)) : Fin r :=
  ⟨if s.val < t0.val then s.val else s.val + 1, by
    have ht := t0.isLt; have hs := s.isLt
    split <;> omega⟩

private theorem sumF3_finRange_eq {a b : Nat} (he : a = b) (f : Fin b → F3) :
    sumF3 (List.finRange a) (fun idx => f ⟨idx.val, by omega⟩) = sumF3 (List.finRange b) f := by
  subst he; rfl

private theorem sumF3_finRange_skip {r : Nat} (t0 : Fin r) (f : Fin r → F3) (h0 : f t0 = f3Zero) :
    sumF3 (List.finRange r) f = sumF3 (List.finRange (r - 1)) (fun s => f (skipIdxA t0 s)) := by
  have hgen : ∀ (n : Nat) (hn : n ≤ r),
      sumF3 (List.finRange n) (fun x => f ⟨x.val, by omega⟩) =
        if hlt : t0.val < n then
          sumF3 (List.finRange (n - 1)) (fun s => f ⟨if s.val < t0.val then s.val else s.val + 1, by
            have := s.isLt; split <;> omega⟩)
        else
          sumF3 (List.finRange n) (fun x => f ⟨x.val, by omega⟩) := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      split
      · next hlt =>
        have hk : k ≤ r := by omega
        have hfin1 : List.finRange (k + 1) =
            (List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (k + 1))) ++ [⟨k, by omega⟩] := by
          rw [List.finRange_succ_last]; rfl
        rw [hfin1, sumF3_append_p, sumF3_map_p]
        by_cases htk : t0.val = k
        · have hlast : sumF3 [⟨k, by omega⟩] (fun x : Fin (k + 1) => f ⟨x.val, by omega⟩) = f3Zero := by
            change f3Add (f ⟨k, by omega⟩) f3Zero = f3Zero
            have heq : (⟨k, by omega⟩ : Fin r) = t0 := Fin.ext htk.symm
            rw [heq, h0, f3Add_zero_right]
          rw [hlast, f3Add_zero_right]
          have hsub : k = k + 1 - 1 := by omega
          rw [← sumF3_finRange_eq hsub]
          apply sumF3_congr; intro s _
          have hs : s.val < t0.val := by have := s.isLt; omega
          simp only [hs, ↓reduceIte]
        · have htk_lt : t0.val < k := by omega
          have ihk := ih hk
          simp only [htk_lt, ↓reduceDIte] at ihk
          rw [ihk]
          have hsub2 : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [← sumF3_finRange_eq hsub2.symm]
          have hfin2 : List.finRange ((k - 1) + 1) =
              (List.finRange (k - 1)).map (fun x : Fin (k - 1) => (⟨x.val, by omega⟩ : Fin ((k - 1) + 1))) ++ [⟨k - 1, by omega⟩] := by
            rw [List.finRange_succ_last]; rfl
          rw [hfin2, sumF3_append_p, sumF3_map_p]
          congr 1
          change f3Add (f ⟨k, by omega⟩) f3Zero =
                 f3Add (f ⟨if k - 1 < t0.val then k - 1 else (k - 1) + 1, _⟩) f3Zero
          have hge : ¬ (k - 1 < t0.val) := by omega
          simp only [hge, ↓reduceIte]
          have hkeq : (⟨k, by omega⟩ : Fin r) = ⟨(k - 1) + 1, by omega⟩ := Fin.ext (show k = k - 1 + 1 by omega)
          rw [hkeq]
      · rfl
  have htop := hgen r (Nat.le_refl r)
  simp only [t0.isLt, ↓reduceDIte] at htop
  exact htop

/-- **O(n^4) 3-step factored verification of `transformTensorF3`**:
    Proving 3 sequential mode contractions (`M1`, `M2`, `T_dst`) establishes the full 3-mode
    tensor transformation identity in O(n^4) kernel work instead of O(n^6). -/
theorem transformTensorF3_of_steps {na nb nc na' nb' nc' : Nat}
    {T_src : Fin na → Fin nb → Fin nc → F3}
    {T_dst : Fin na' → Fin nb' → Fin nc' → F3}
    {A : Fin na' → Fin na → F3} {B : Fin nb' → Fin nb → F3} {C : Fin nc' → Fin nc → F3}
    {M1 : Fin na' → Fin nb → Fin nc → F3}
    {M2 : Fin na' → Fin nb' → Fin nc → F3}
    (h1 : ∀ i' j k, sumF3 (List.finRange na) (fun i => f3Mul (A i' i) (T_src i j k)) = M1 i' j k)
    (h2 : ∀ i' j' k, sumF3 (List.finRange nb) (fun j => f3Mul (B j' j) (M1 i' j k)) = M2 i' j' k)
    (h3 : ∀ i' j' k', sumF3 (List.finRange nc) (fun k => f3Mul (C k' k) (M2 i' j' k)) = T_dst i' j' k') :
    ∀ i' j' k', transformTensorF3 T_src A B C i' j' k' = T_dst i' j' k' := by
  intro i' j' k'
  unfold transformTensorF3
  have step_inner : ∀ i j,
      sumF3 (List.finRange nc) (fun k => f3Mul (f3Mul (f3Mul (A i' i) (B j' j)) (C k' k)) (T_src i j k)) =
      sumF3 (List.finRange nc) (fun k => f3Mul (C k' k) (f3Mul (B j' j) (f3Mul (A i' i) (T_src i j k)))) := by
    intro i j
    apply sumF3_congr; intro k _
    have h4 : ∀ a b c t : F3, f3Mul (f3Mul (f3Mul a b) c) t = f3Mul c (f3Mul b (f3Mul a t)) := by decide
    exact h4 (A i' i) (B j' j) (C k' k) (T_src i j k)
  simp only [step_inner]
  have sw1 : ∀ i,
      sumF3 (List.finRange nb) (fun j => sumF3 (List.finRange nc) (fun k =>
        f3Mul (C k' k) (f3Mul (B j' j) (f3Mul (A i' i) (T_src i j k))))) =
      sumF3 (List.finRange nc) (fun k => sumF3 (List.finRange nb) (fun j =>
        f3Mul (C k' k) (f3Mul (B j' j) (f3Mul (A i' i) (T_src i j k))))) :=
    fun i => sumF3_comm (List.finRange nb) (List.finRange nc) _
  simp only [sw1]
  rw [sumF3_comm (List.finRange na) (List.finRange nc)]
  rw [← h3 i' j' k']
  apply sumF3_congr; intro k _
  rw [sumF3_comm (List.finRange na) (List.finRange nb)]
  rw [← h2 i' j' k, sumF3_mul_left]
  apply sumF3_congr; intro j _
  rw [← h1 i' j k, sumF3_mul_left, sumF3_mul_left]

/-! ### Exact Direct-Sum Rank Drop Theorems -/

/-- **`rk(T ⊕ <1>) ≥ rk(T) + 1`** for any F_3 tensor `T`. -/
theorem F3_direct_sum_unit_rank_drop {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin (na + 1) → F3}
    {v : Fin r → Fin (nb + 1) → F3}
    {w : Fin r → Fin (nc + 1) → F3}
    (h : IsScheme3F3 (DirectSumF3 T UnitTensorF3) r u v w) :
    1 ≤ r ∧ ∃ (u' : Fin (r - 1) → Fin na → F3)
              (v' : Fin (r - 1) → Fin nb → F3)
              (w' : Fin (r - 1) → Fin nc → F3),
      IsScheme3F3 T (r - 1) u' v' w' := by
  have hunit : sumF3 (List.finRange r)
      (fun t => f3Mul (f3Mul (u t ⟨na, by omega⟩) (v t ⟨nb, by omega⟩)) (w t ⟨nc, by omega⟩)) ≠ f3Zero := by
    rw [h ⟨na, by omega⟩ ⟨nb, by omega⟩ ⟨nc, by omega⟩]
    simp only [DirectSumF3, Nat.lt_irrefl, ↓reduceDIte, UnitTensorF3]
    decide
  obtain ⟨t0, _, ht0_prod⟩ := f3_exists_nonzero_of_sum_ne_zero _ _ hunit
  have hs : u t0 ⟨na, by omega⟩ ≠ f3Zero := by
    intro hz; apply ht0_prod; rw [hz, f3Mul_zero_left, f3Mul_zero_left]
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun hr0 => by subst hr0; exact Fin.elim0 t0)
  let s := u t0 ⟨na, by omega⟩
  let uFull : Fin r → Fin na → F3 :=
    fun t i => f3Add (u t ⟨i.val, by omega⟩)
      (f3Mul (f3Neg (f3Mul s (u t0 ⟨i.val, by omega⟩))) (u t ⟨na, by omega⟩))
  have hfull : ∀ (i : Fin na) (j : Fin nb) (k : Fin nc),
      sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (uFull t i) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)) = T i j k := by
    intro i j k
    have hT1 : sumF3 (List.finRange r)
        (fun t => f3Mul (f3Mul (u t ⟨i.val, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)) = T i j k := by
      have hi := h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
      simp only [DirectSumF3, i.isLt, j.isLt, k.isLt, ↓reduceDIte] at hi
      exact hi
    have hT0 : sumF3 (List.finRange r)
        (fun t => f3Mul (f3Mul (u t ⟨na, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)) = f3Zero := by
      have hi := h ⟨na, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
      simp only [DirectSumF3, Nat.lt_irrefl, j.isLt, ↓reduceDIte] at hi
      exact hi
    let coeff := f3Neg (f3Mul s (u t0 ⟨i.val, by omega⟩))
    have hsplit : sumF3 (List.finRange r)
        (fun t => f3Mul (f3Mul (uFull t i) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)) =
        f3Add (sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u t ⟨i.val, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)))
              (f3Mul coeff (sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u t ⟨na, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)))) := by
      rw [sumF3_mul_left, ← sumF3_add]
      apply sumF3_congr; intro t _
      simp only [uFull, coeff, f3Mul_add_right, f3Mul_assoc]
    rw [hsplit, hT1, hT0, f3Mul_zero_right, f3Add_zero_right]
  refine ⟨hr1,
    (fun idx i => uFull (skipIdxA t0 idx) i),
    (fun idx j => v (skipIdxA t0 idx) ⟨j.val, by omega⟩),
    (fun idx k => w (skipIdxA t0 idx) ⟨k.val, by omega⟩), ?_⟩
  intro i j k
  rw [← hfull i j k]
  symm
  apply sumF3_finRange_skip t0
  have hu0 : uFull t0 i = f3Zero := f3_elim_zero s (u t0 ⟨i.val, by omega⟩) hs
  rw [hu0, f3Mul_zero_left, f3Mul_zero_left]

/-- **`rk(T ⊕ F_9) ≥ rk(T) + 2`** for any F_3 tensor `T`. -/
theorem F3_direct_sum_f9_rank_drop2 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin (na + 2) → F3}
    {v : Fin r → Fin (nb + 2) → F3}
    {w : Fin r → Fin (nc + 2) → F3}
    (h : IsScheme3F3 (DirectSumF3 T F9Tensor) r u v w) :
    2 ≤ r ∧ ∃ (u' : Fin (r - 2) → Fin na → F3)
              (v' : Fin (r - 2) → Fin nb → F3)
              (w' : Fin (r - 2) → Fin nc → F3),
      IsScheme3F3 T (r - 2) u' v' w' := by
  have he1 : sumF3 (List.finRange r)
      (fun t => f3Mul (f3Mul (u t ⟨na + 1, by omega⟩) (v t ⟨nb, by omega⟩)) (w t ⟨nc + 1, by omega⟩)) ≠ f3Zero := by
    rw [h ⟨na + 1, by omega⟩ ⟨nb, by omega⟩ ⟨nc + 1, by omega⟩]
    have h1 : ¬ (na + 1 < na) := by omega
    have h2 : ¬ (nb < nb) := by omega
    have h3 : ¬ (nc + 1 < nc) := by omega
    simp only [DirectSumF3, h1, h2, h3, ↓reduceDIte, F9Tensor, PolyNegCycF3]
    have hsub1 : na + 1 - na = 1 := by omega
    have hsub2 : nb - nb = 0 := by omega
    have hsub3 : nc + 1 - nc = 1 := by omega
    simp only [hsub1, hsub2, hsub3, Nat.add_zero, ↓reduceIte]
    decide
  obtain ⟨t1, _, ht1p⟩ := f3_exists_nonzero_of_sum_ne_zero _ _ he1
  have hs1 : u t1 ⟨na + 1, by omega⟩ ≠ f3Zero := by
    intro hz; apply ht1p; rw [hz, f3Mul_zero_left, f3Mul_zero_left]
  let s1 := u t1 ⟨na + 1, by omega⟩
  let u1Full : Fin r → Fin (na + 1) → F3 :=
    fun t i => f3Add (u t ⟨i.val, by omega⟩)
      (f3Mul (f3Neg (f3Mul s1 (u t1 ⟨i.val, by omega⟩))) (u t ⟨na + 1, by omega⟩))
  have hmid : IsScheme3F3 (DirectSumF3 T UnitTensorF3) (r - 1)
      (fun idx i => u1Full (skipIdxA t1 idx) i)
      (fun idx j => v (skipIdxA t1 idx) ⟨j.val, by omega⟩)
      (fun idx k => w (skipIdxA t1 idx) ⟨k.val, by omega⟩) := by
    intro i j k
    have hzero_ext : DirectSumF3 T F9Tensor ⟨na + 1, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ = f3Zero := by
      unfold DirectSumF3
      have hna1 : ¬ (na + 1 < na) := by omega
      simp only [hna1, ↓reduceDIte]
      split
      · rfl
      · next hj =>
        split
        · rfl
        · next hk =>
          have hjeq : j.val = nb := by omega
          have hkeq : k.val = nc := by omega
          simp only [F9Tensor, PolyNegCycF3, hjeq, hkeq]
          have h1 : na + 1 - na = 1 := by omega
          have h2 : nb - nb = 0 := by omega
          have h3 : nc - nc = 0 := by omega
          simp only [h1, h2, h3]
          decide
    have hmain_eq : DirectSumF3 T F9Tensor ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ =
        DirectSumF3 T UnitTensorF3 i j k := by
      unfold DirectSumF3
      by_cases hi : i.val < na
      · simp only [hi, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
        by_cases hj : j.val < nb
        · simp only [hj, ↓reduceDIte]
        · simp only [hj, ↓reduceDIte]
          by_cases hk : k.val < nc
          · simp only [hk, ↓reduceDIte]
          · simp only [hk, ↓reduceDIte, UnitTensorF3, F9Tensor, PolyNegCycF3]
            have hie : i.val - na = 0 := by omega
            have hje : j.val - nb = 0 := by omega
            have hke : k.val - nc = 0 := by omega
            simp only [hie, hje, hke, Nat.add_zero, ↓reduceIte]
    have hfull : sumF3 (List.finRange r)
        (fun t => f3Mul (f3Mul (u1Full t i) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)) =
        DirectSumF3 T UnitTensorF3 i j k := by
      let coeff := f3Neg (f3Mul s1 (u t1 ⟨i.val, by omega⟩))
      have hsplit : sumF3 (List.finRange r)
          (fun t => f3Mul (f3Mul (u1Full t i) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)) =
          f3Add (sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u t ⟨i.val, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)))
                (f3Mul coeff (sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u t ⟨na + 1, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)))) := by
        rw [sumF3_mul_left, ← sumF3_add]
        apply sumF3_congr; intro t _
        simp only [u1Full, coeff, f3Mul_add_right, f3Mul_assoc]
      rw [hsplit, h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩,
          h ⟨na + 1, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩,
          hzero_ext, f3Mul_zero_right, f3Add_zero_right, hmain_eq]
    rw [← hfull]
    symm
    apply sumF3_finRange_skip t1
    have hu0 : u1Full t1 i = f3Zero := f3_elim_zero s1 (u t1 ⟨i.val, by omega⟩) hs1
    rw [hu0, f3Mul_zero_left, f3Mul_zero_left]
  obtain ⟨hr1_sub, u2, v2, w2, h2⟩ := F3_direct_sum_unit_rank_drop hmid
  have hr2 : 2 ≤ r := by omega
  have hsub2 : r - 2 = r - 1 - 1 := by omega
  refine ⟨hr2, (fun idx => u2 ⟨idx.val, by omega⟩), (fun idx => v2 ⟨idx.val, by omega⟩), (fun idx => w2 ⟨idx.val, by omega⟩), ?_⟩
  intro i j k
  rw [← h2 i j k]
  exact sumF3_finRange_eq hsub2 (fun t => f3Mul (f3Mul (u2 t i) (v2 t j)) (w2 t k))

/-! ### Exact CRT & Characteristic-3 Shift Isomorphism Matrices (O(n^4) Pure Kernel `decide`) -/

def mat_C7_A_arr : Array (Array F3) := #[
  #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two],
  #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two],
  #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two],
  #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two],
  #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two],
  #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two],
  #[f3One, f3One, f3One, f3One, f3One, f3One, f3One]
]
def mat_C7_A (i j : Fin 7) : F3 := (mat_C7_A_arr.getD i.val #[]).getD j.val f3Zero
def mat_C7_B_arr : Array (Array F3) := #[
  #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two],
  #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two],
  #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two],
  #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two],
  #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two],
  #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two],
  #[f3One, f3One, f3One, f3One, f3One, f3One, f3One]
]
def mat_C7_B (i j : Fin 7) : F3 := (mat_C7_B_arr.getD i.val #[]).getD j.val f3Zero
def mat_C7_C_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Two],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Two],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Two],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two],
  #[f3One, f3One, f3One, f3One, f3One, f3One, f3One]
]
def mat_C7_C (i j : Fin 7) : F3 := (mat_C7_C_arr.getD i.val #[]).getD j.val f3Zero
def mat_Cneg7_A_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]
]
def mat_Cneg7_A (i j : Fin 7) : F3 := (mat_Cneg7_A_arr.getD i.val #[]).getD j.val f3Zero
def mat_Cneg7_B_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]
]
def mat_Cneg7_B (i j : Fin 7) : F3 := (mat_Cneg7_B_arr.getD i.val #[]).getD j.val f3Zero
def mat_Cneg7_C_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]
]
def mat_Cneg7_C (i j : Fin 7) : F3 := (mat_Cneg7_C_arr.getD i.val #[]).getD j.val f3Zero
def mat_C9_A_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero],
  #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One]
]
def mat_C9_A (i j : Fin 9) : F3 := (mat_C9_A_arr.getD i.val #[]).getD j.val f3Zero
def mat_C9_B_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero],
  #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One]
]
def mat_C9_B (i j : Fin 9) : F3 := (mat_C9_B_arr.getD i.val #[]).getD j.val f3Zero
def mat_C9_C_arr : Array (Array F3) := #[
  #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One],
  #[f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One],
  #[f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3Two, f3One],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Two],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]
]
def mat_C9_C (i j : Fin 9) : F3 := (mat_C9_C_arr.getD i.val #[]).getD j.val f3Zero
def mat_Cneg9_A_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero],
  #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One]
]
def mat_Cneg9_A (i j : Fin 9) : F3 := (mat_Cneg9_A_arr.getD i.val #[]).getD j.val f3Zero
def mat_Cneg9_B_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero],
  #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One]
]
def mat_Cneg9_B (i j : Fin 9) : F3 := (mat_Cneg9_B_arr.getD i.val #[]).getD j.val f3Zero
def mat_Cneg9_C_arr : Array (Array F3) := #[
  #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One],
  #[f3Zero, f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3One, f3One],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3One],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]
]
def mat_Cneg9_C (i j : Fin 9) : F3 := (mat_Cneg9_C_arr.getD i.val #[]).getD j.val f3Zero
def mat_C10_A_arr : Array (Array F3) := #[
  #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero],
  #[f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero],
  #[f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3One, f3Two, f3One],
  #[f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3One],
  #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two],
  #[f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two],
  #[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One],
  #[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero],
  #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One],
  #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two]
]
def mat_C10_A (i j : Fin 10) : F3 := (mat_C10_A_arr.getD i.val #[]).getD j.val f3Zero
def mat_C10_B_arr : Array (Array F3) := #[
  #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero],
  #[f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero],
  #[f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3One, f3Two, f3One],
  #[f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3One],
  #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two],
  #[f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two],
  #[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One],
  #[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero],
  #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One],
  #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two]
]
def mat_C10_B (i j : Fin 10) : F3 := (mat_C10_B_arr.getD i.val #[]).getD j.val f3Zero
def mat_C10_C_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3Two, f3Two, f3Two, f3Zero],
  #[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One],
  #[f3Zero, f3Two, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3One],
  #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two],
  #[f3Zero, f3One, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Two],
  #[f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3One, f3Two, f3One],
  #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Two, f3Zero],
  #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One],
  #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two]
]
def mat_C10_C (i j : Fin 10) : F3 := (mat_C10_C_arr.getD i.val #[]).getD j.val f3Zero
def mat_Cneg10_A_arr : Array (Array F3) := #[
  #[f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero],
  #[f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two, f3One, f3One],
  #[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3One],
  #[f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One],
  #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two],
  #[f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Two],
  #[f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One],
  #[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two],
  #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two]
]
def mat_Cneg10_A (i j : Fin 10) : F3 := (mat_Cneg10_A_arr.getD i.val #[]).getD j.val f3Zero
def mat_Cneg10_B_arr : Array (Array F3) := #[
  #[f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero],
  #[f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two, f3One, f3One],
  #[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3One],
  #[f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One],
  #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two],
  #[f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Two],
  #[f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One],
  #[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two],
  #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two]
]
def mat_Cneg10_B (i j : Fin 10) : F3 := (mat_Cneg10_B_arr.getD i.val #[]).getD j.val f3Zero
def mat_Cneg10_C_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3One, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Two, f3Two],
  #[f3Zero, f3Two, f3One, f3Two, f3One, f3Zero, f3Two, f3Two, f3Two, f3Two],
  #[f3Zero, f3One, f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two],
  #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One],
  #[f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3One],
  #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Zero, f3One, f3Two, f3One, f3Two],
  #[f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3One],
  #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero],
  #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One]
]
def mat_Cneg10_C (i j : Fin 10) : F3 := (mat_Cneg10_C_arr.getD i.val #[]).getD j.val f3Zero


def m1_C7_arr : Array (Array (Array F3)) := #[
  #[#[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero]],
  #[#[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two]],
  #[#[f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One]]
]
def m1_C7 (i j k : Fin 7) : F3 := ((m1_C7_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

def m2_C7_arr : Array (Array (Array F3)) := #[
  #[#[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One]]
]
def m2_C7 (i j k : Fin 7) : F3 := ((m2_C7_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

private theorem step1_C7 : ∀ (i' j k : Fin 7),
    sumF3 (List.finRange 7) (fun i => f3Mul (mat_C7_A i' i) ((PolyCycF3 7) i j k)) = m1_C7 i' j k := by decide
private theorem step2_C7 : ∀ (i' j' k : Fin 7),
    sumF3 (List.finRange 7) (fun j => f3Mul (mat_C7_B j' j) (m1_C7 i' j k)) = m2_C7 i' j' k := by decide
private theorem step3_C7 : ∀ (i' j' k' : Fin 7),
    sumF3 (List.finRange 7) (fun k => f3Mul (mat_C7_C k' k) (m2_C7 i' j' k)) = (DirectSumF3 F729Tensor UnitTensorF3) i' j' k' := by decide
theorem tensor_iso_C7 : ∀ (i' j' k' : Fin 7),
    transformTensorF3 (PolyCycF3 7) mat_C7_A mat_C7_B mat_C7_C i' j' k' = (DirectSumF3 F729Tensor UnitTensorF3) i' j' k' :=
  transformTensorF3_of_steps step1_C7 step2_C7 step3_C7

def m1_Cneg7_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero]]
]
def m1_Cneg7 (i j k : Fin 7) : F3 := ((m1_Cneg7_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

def m2_Cneg7_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero]]
]
def m2_Cneg7 (i j k : Fin 7) : F3 := ((m2_Cneg7_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

private theorem step1_Cneg7 : ∀ (i' j k : Fin 7),
    sumF3 (List.finRange 7) (fun i => f3Mul (mat_Cneg7_A i' i) ((PolyNegCycF3 7) i j k)) = m1_Cneg7 i' j k := by decide
private theorem step2_Cneg7 : ∀ (i' j' k : Fin 7),
    sumF3 (List.finRange 7) (fun j => f3Mul (mat_Cneg7_B j' j) (m1_Cneg7 i' j k)) = m2_Cneg7 i' j' k := by decide
private theorem step3_Cneg7 : ∀ (i' j' k' : Fin 7),
    sumF3 (List.finRange 7) (fun k => f3Mul (mat_Cneg7_C k' k) (m2_Cneg7 i' j' k)) = (PolyCycF3 7) i' j' k' := by decide
theorem tensor_iso_Cneg7 : ∀ (i' j' k' : Fin 7),
    transformTensorF3 (PolyNegCycF3 7) mat_Cneg7_A mat_Cneg7_B mat_Cneg7_C i' j' k' = (PolyCycF3 7) i' j' k' :=
  transformTensorF3_of_steps step1_Cneg7 step2_Cneg7 step3_Cneg7

def m1_C9_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two]],
  #[#[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One], #[f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two]],
  #[#[f3One, f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3Two, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3Two, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3Two], #[f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two], #[f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Two, f3One, f3One, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Two, f3One], #[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two]],
  #[#[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One]],
  #[#[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One], #[f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two], #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One], #[f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two], #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One], #[f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two]],
  #[#[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One]]
]
def m1_C9 (i j k : Fin 9) : F3 := ((m1_C9_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

def m2_C9_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One]],
  #[#[f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3Two, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]]
]
def m2_C9 (i j k : Fin 9) : F3 := ((m2_C9_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

private theorem step1_C9 : ∀ (i' j k : Fin 9),
    sumF3 (List.finRange 9) (fun i => f3Mul (mat_C9_A i' i) ((PolyCycF3 9) i j k)) = m1_C9 i' j k := by decide
private theorem step2_C9 : ∀ (i' j' k : Fin 9),
    sumF3 (List.finRange 9) (fun j => f3Mul (mat_C9_B j' j) (m1_C9 i' j k)) = m2_C9 i' j' k := by decide
private theorem step3_C9 : ∀ (i' j' k' : Fin 9),
    sumF3 (List.finRange 9) (fun k => f3Mul (mat_C9_C k' k) (m2_C9 i' j' k)) = (PolyTruncF3 9) i' j' k' := by decide
theorem tensor_iso_C9 : ∀ (i' j' k' : Fin 9),
    transformTensorF3 (PolyCycF3 9) mat_C9_A mat_C9_B mat_C9_C i' j' k' = (PolyTruncF3 9) i' j' k' :=
  transformTensorF3_of_steps step1_C9 step2_C9 step3_C9

def m1_Cneg9_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two], #[f3One, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3One, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3One], #[f3Two, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3Two, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3One], #[f3Two, f3Zero, f3Two, f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3One, f3One, f3Two], #[f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3One, f3One], #[f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3One], #[f3Two, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3Two], #[f3One, f3Two, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Two], #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One]],
  #[#[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One], #[f3Two, f3Zero, f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One], #[f3Two, f3Two, f3Zero, f3One, f3One, f3Zero, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero, f3Two, f3Two], #[f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero, f3Two], #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One], #[f3Two, f3Zero, f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One]],
  #[#[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One]]
]
def m1_Cneg9 (i j k : Fin 9) : F3 := ((m1_Cneg9_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

def m2_Cneg9_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One]],
  #[#[f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]]
]
def m2_Cneg9 (i j k : Fin 9) : F3 := ((m2_Cneg9_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

private theorem step1_Cneg9 : ∀ (i' j k : Fin 9),
    sumF3 (List.finRange 9) (fun i => f3Mul (mat_Cneg9_A i' i) ((PolyNegCycF3 9) i j k)) = m1_Cneg9 i' j k := by decide
private theorem step2_Cneg9 : ∀ (i' j' k : Fin 9),
    sumF3 (List.finRange 9) (fun j => f3Mul (mat_Cneg9_B j' j) (m1_Cneg9 i' j k)) = m2_Cneg9 i' j' k := by decide
private theorem step3_Cneg9 : ∀ (i' j' k' : Fin 9),
    sumF3 (List.finRange 9) (fun k => f3Mul (mat_Cneg9_C k' k) (m2_Cneg9 i' j' k)) = (PolyTruncF3 9) i' j' k' := by decide
theorem tensor_iso_Cneg9 : ∀ (i' j' k' : Fin 9),
    transformTensorF3 (PolyNegCycF3 9) mat_Cneg9_A mat_Cneg9_B mat_Cneg9_C i' j' k' = (PolyTruncF3 9) i' j' k' :=
  transformTensorF3_of_steps step1_Cneg9 step2_Cneg9 step3_Cneg9

def m1_C10_arr : Array (Array (Array F3)) := #[
  #[#[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One], #[f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One], #[f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two]],
  #[#[f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero, f3One, f3Two, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero, f3One, f3Two], #[f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero, f3One], #[f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two], #[f3Two, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One], #[f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Two], #[f3Two, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3One, f3Two, f3One], #[f3One, f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3One, f3Two], #[f3Two, f3One, f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3One], #[f3One, f3Two, f3One, f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One], #[f3One, f3One, f3Two, f3One, f3Zero, f3One, f3Two, f3One, f3One, f3Two], #[f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3Two, f3One, f3One], #[f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3Two, f3One], #[f3One, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3Two], #[f3Two, f3One, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero, f3One], #[f3One, f3Two, f3One, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Zero]],
  #[#[f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3One], #[f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3One, f3Zero, f3Two, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3One, f3Zero, f3Two, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3One, f3Zero, f3Two, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3One, f3Zero, f3Two], #[f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3One, f3Zero]],
  #[#[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two, f3Zero]],
  #[#[f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two], #[f3Two, f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Two, f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two, f3Zero, f3One], #[f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two, f3Zero]],
  #[#[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One], #[f3One, f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One], #[f3One, f3One, f3One, f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two], #[f3Two, f3One, f3One, f3One, f3Zero, f3One, f3One, f3One, f3Two, f3Two], #[f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3One, f3One, f3Two], #[f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3One, f3One], #[f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero, f3One], #[f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Zero]],
  #[#[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One], #[f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One], #[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero]],
  #[#[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One]],
  #[#[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One]]
]
def m1_C10 (i j k : Fin 10) : F3 := ((m1_C10_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

def m2_C10_arr : Array (Array (Array F3)) := #[
  #[#[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3One], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two], #[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3One], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two], #[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3Two, f3One, f3One, f3Two, f3One, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3One], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two], #[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Two, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3One], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two], #[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3Two, f3One, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two], #[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3Two, f3One, f3Two], #[f3Zero, f3One, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two], #[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3Two, f3One, f3Two], #[f3Zero, f3One, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Two], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3Two, f3One, f3Two], #[f3Zero, f3One, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Two], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3Two, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3Two, f3One, f3Two], #[f3Zero, f3One, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Two], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3Two, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3One], #[f3Zero, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two]]
]
def m2_C10 (i j k : Fin 10) : F3 := ((m2_C10_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

private theorem step1_C10 : ∀ (i' j k : Fin 10),
    sumF3 (List.finRange 10) (fun i => f3Mul (mat_C10_A i' i) ((PolyCycF3 10) i j k)) = m1_C10 i' j k := by decide
private theorem step2_C10 : ∀ (i' j' k : Fin 10),
    sumF3 (List.finRange 10) (fun j => f3Mul (mat_C10_B j' j) (m1_C10 i' j k)) = m2_C10 i' j' k := by decide
private theorem step3_C10 : ∀ (i' j' k' : Fin 10),
    sumF3 (List.finRange 10) (fun k => f3Mul (mat_C10_C k' k) (m2_C10 i' j' k)) = (DirectSumF3 (DirectSumF3 (PolyNegCycF3 8) UnitTensorF3) UnitTensorF3) i' j' k' := by decide
theorem tensor_iso_C10 : ∀ (i' j' k' : Fin 10),
    transformTensorF3 (PolyCycF3 10) mat_C10_A mat_C10_B mat_C10_C i' j' k' = (DirectSumF3 (DirectSumF3 (PolyNegCycF3 8) UnitTensorF3) UnitTensorF3) i' j' k' :=
  transformTensorF3_of_steps step1_C10 step2_C10 step3_C10

def m1_Cneg10_arr : Array (Array (Array F3)) := #[
  #[#[f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two]],
  #[#[f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two, f3One, f3One], #[f3Two, f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two, f3One], #[f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two], #[f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One], #[f3Two, f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3One, f3Zero], #[f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3One], #[f3Two, f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One], #[f3Two, f3Two, f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Two, f3One], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Two], #[f3One, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero]],
  #[#[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3One], #[f3Two, f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One], #[f3Two, f3Two, f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One], #[f3Two, f3Two, f3Two, f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3One, f3Two, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Zero, f3One, f3Two, f3One, f3Two], #[f3One, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Zero, f3One, f3Two, f3One], #[f3Two, f3One, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Zero, f3One, f3Two], #[f3One, f3Two, f3One, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Zero, f3One], #[f3Two, f3One, f3Two, f3One, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Zero]],
  #[#[f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two], #[f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One], #[f3Two, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One], #[f3Two, f3Two, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero], #[f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3One], #[f3Two, f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero, f3Two, f3Two], #[f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero, f3Two], #[f3One, f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero]],
  #[#[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One], #[f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero]],
  #[#[f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3One, f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two], #[f3One, f3One, f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two], #[f3One, f3One, f3One, f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One], #[f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two, f3One, f3One, f3Zero], #[f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two, f3One, f3One], #[f3Two, f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two, f3One], #[f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two], #[f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One], #[f3Two, f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3One, f3Zero]],
  #[#[f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Two, f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two], #[f3One, f3Two, f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One], #[f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two], #[f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3One], #[f3Two, f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One], #[f3Two, f3Two, f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One], #[f3Two, f3Two, f3Two, f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3One, f3Two, f3One, f3Two, f3Zero]],
  #[#[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two], #[f3One, f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One], #[f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One], #[f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One], #[f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One, f3Zero], #[f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two], #[f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One], #[f3Two, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One], #[f3Two, f3Two, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero]],
  #[#[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two]],
  #[#[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero]]
]
def m1_Cneg10 (i j k : Fin 10) : F3 := ((m1_Cneg10_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

def m2_Cneg10_arr : Array (Array (Array F3)) := #[
  #[#[f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two, f3One, f3One], #[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3One], #[f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Two, f3One, f3One, f3One, f3Zero, f3One, f3Two, f3One, f3One], #[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3One], #[f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two], #[f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3One], #[f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two], #[f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two], #[f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Two, f3Two], #[f3Zero, f3Two, f3One, f3Two, f3One, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two], #[f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Two, f3Two], #[f3Zero, f3Two, f3One, f3Two, f3One, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3One, f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two], #[f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Two, f3Two], #[f3Zero, f3Two, f3One, f3Two, f3One, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3One, f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two], #[f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Two, f3Two], #[f3Zero, f3Two, f3One, f3Two, f3One, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3One, f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3One, f3Two, f3One, f3Zero, f3One, f3One, f3One, f3Two], #[f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Two, f3Two], #[f3Zero, f3Two, f3One, f3Two, f3One, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3One, f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3One], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Zero, f3One, f3Two, f3One, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero]]
]
def m2_Cneg10 (i j k : Fin 10) : F3 := ((m2_Cneg10_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

private theorem step1_Cneg10 : ∀ (i' j k : Fin 10),
    sumF3 (List.finRange 10) (fun i => f3Mul (mat_Cneg10_A i' i) ((PolyNegCycF3 10) i j k)) = m1_Cneg10 i' j k := by decide
private theorem step2_Cneg10 : ∀ (i' j' k : Fin 10),
    sumF3 (List.finRange 10) (fun j => f3Mul (mat_Cneg10_B j' j) (m1_Cneg10 i' j k)) = m2_Cneg10 i' j' k := by decide
private theorem step3_Cneg10 : ∀ (i' j' k' : Fin 10),
    sumF3 (List.finRange 10) (fun k => f3Mul (mat_Cneg10_C k' k) (m2_Cneg10 i' j' k)) = (DirectSumF3 (PolyNegCycF3 8) F9Tensor) i' j' k' := by decide
theorem tensor_iso_Cneg10 : ∀ (i' j' k' : Fin 10),
    transformTensorF3 (PolyNegCycF3 10) mat_Cneg10_A mat_Cneg10_B mat_Cneg10_C i' j' k' = (DirectSumF3 (PolyNegCycF3 8) F9Tensor) i' j' k' :=
  transformTensorF3_of_steps step1_Cneg10 step2_Cneg10 step3_Cneg10


/-! ### Main Algebraic Reduction Theorems -/

/-- `rk(F3: C_7) ≥ 1 + rk(F_729)`. -/
theorem F3_C7_drop1_F729 {r : Nat} {u v w : Fin r → Fin 7 → F3}
    (h : IsScheme3F3 (PolyCycF3 7) r u v w) :
    1 ≤ r ∧ ∃ (u' v' w' : Fin (r - 1) → Fin 6 → F3), IsScheme3F3 F729Tensor (r - 1) u' v' w' := by
  have htr := IsScheme3F3_transform h mat_C7_A mat_C7_B mat_C7_C
  have hiso : IsScheme3F3 (DirectSumF3 F729Tensor UnitTensorF3) r
      (fun t => matVecF3 mat_C7_A (u t)) (fun t => matVecF3 mat_C7_B (v t)) (fun t => matVecF3 mat_C7_C (w t)) := by
    intro i j k; rw [← tensor_iso_C7 i j k]; exact htr i j k
  exact F3_direct_sum_unit_rank_drop hiso

/-- `rk(F3: Cneg_7) ≥ 1 + rk(F_729)`. -/
theorem F3_Cneg7_drop1_F729 {r : Nat} {u v w : Fin r → Fin 7 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 7) r u v w) :
    1 ≤ r ∧ ∃ (u' v' w' : Fin (r - 1) → Fin 6 → F3), IsScheme3F3 F729Tensor (r - 1) u' v' w' := by
  have htr := IsScheme3F3_transform h mat_Cneg7_A mat_Cneg7_B mat_Cneg7_C
  have hc7 : IsScheme3F3 (PolyCycF3 7) r
      (fun t => matVecF3 mat_Cneg7_A (u t)) (fun t => matVecF3 mat_Cneg7_B (v t)) (fun t => matVecF3 mat_Cneg7_C (w t)) := by
    intro i j k; rw [← tensor_iso_Cneg7 i j k]; exact htr i j k
  exact F3_C7_drop1_F729 hc7

/-- `F3: C_9 ≅ F3: T_9`. -/
theorem F3_C9_to_T9 {r : Nat} {u v w : Fin r → Fin 9 → F3}
    (h : IsScheme3F3 (PolyCycF3 9) r u v w) :
    ∃ (u' v' w' : Fin r → Fin 9 → F3), IsScheme3F3 (PolyTruncF3 9) r u' v' w' := by
  refine ⟨fun t => matVecF3 mat_C9_A (u t), fun t => matVecF3 mat_C9_B (v t), fun t => matVecF3 mat_C9_C (w t), ?_⟩
  intro i j k; rw [← tensor_iso_C9 i j k]; exact IsScheme3F3_transform h mat_C9_A mat_C9_B mat_C9_C i j k

/-- `F3: Cneg_9 ≅ F3: T_9`. -/
theorem F3_Cneg9_to_T9 {r : Nat} {u v w : Fin r → Fin 9 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 9) r u v w) :
    ∃ (u' v' w' : Fin r → Fin 9 → F3), IsScheme3F3 (PolyTruncF3 9) r u' v' w' := by
  refine ⟨fun t => matVecF3 mat_Cneg9_A (u t), fun t => matVecF3 mat_Cneg9_B (v t), fun t => matVecF3 mat_Cneg9_C (w t), ?_⟩
  intro i j k; rw [← tensor_iso_Cneg9 i j k]; exact IsScheme3F3_transform h mat_Cneg9_A mat_Cneg9_B mat_Cneg9_C i j k

/-- `rk(F3: C_10) ≥ 2 + rk(F3: Cneg_8)`. -/
theorem F3_C10_drop2_Cneg8 {r : Nat} {u v w : Fin r → Fin 10 → F3}
    (h : IsScheme3F3 (PolyCycF3 10) r u v w) :
    2 ≤ r ∧ ∃ (u' v' w' : Fin (r - 2) → Fin 8 → F3), IsScheme3F3 (PolyNegCycF3 8) (r - 2) u' v' w' := by
  have htr := IsScheme3F3_transform h mat_C10_A mat_C10_B mat_C10_C
  have hiso : IsScheme3F3 (DirectSumF3 (DirectSumF3 (PolyNegCycF3 8) UnitTensorF3) UnitTensorF3) r
      (fun t => matVecF3 mat_C10_A (u t)) (fun t => matVecF3 mat_C10_B (v t)) (fun t => matVecF3 mat_C10_C (w t)) := by
    intro i j k; rw [← tensor_iso_C10 i j k]; exact htr i j k
  obtain ⟨hr1, u1, v1, w1, h1⟩ := F3_direct_sum_unit_rank_drop hiso
  obtain ⟨hr2, u2, v2, w2, h2⟩ := F3_direct_sum_unit_rank_drop h1
  have hge2 : 2 ≤ r := by omega
  have hsub : r - 2 = r - 1 - 1 := by omega
  refine ⟨hge2, (fun idx => u2 ⟨idx.val, by omega⟩), (fun idx => v2 ⟨idx.val, by omega⟩), (fun idx => w2 ⟨idx.val, by omega⟩), ?_⟩
  intro i j k
  rw [← h2 i j k]
  exact sumF3_finRange_eq hsub (fun t => f3Mul (f3Mul (u2 t i) (v2 t j)) (w2 t k))

/-- `rk(F3: Cneg_10) ≥ 2 + rk(F3: Cneg_8)`. -/
theorem F3_Cneg10_drop2_Cneg8 {r : Nat} {u v w : Fin r → Fin 10 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 10) r u v w) :
    2 ≤ r ∧ ∃ (u' v' w' : Fin (r - 2) → Fin 8 → F3), IsScheme3F3 (PolyNegCycF3 8) (r - 2) u' v' w' := by
  have htr := IsScheme3F3_transform h mat_Cneg10_A mat_Cneg10_B mat_Cneg10_C
  have hiso : IsScheme3F3 (DirectSumF3 (PolyNegCycF3 8) F9Tensor) r
      (fun t => matVecF3 mat_Cneg10_A (u t)) (fun t => matVecF3 mat_Cneg10_B (v t)) (fun t => matVecF3 mat_Cneg10_C (w t)) := by
    intro i j k; rw [← tensor_iso_Cneg10 i j k]; exact htr i j k
  exact F3_direct_sum_f9_rank_drop2 hiso

/-! ### Output-truncation monotonicity (`M(n, l') ≥ M(n, l)` and `M(n, l) ≥ T_n`) -/

theorem F3_M_truncate {n l l' r : Nat} (hl : l ≤ l')
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin l' → F3}
    (h : IsScheme3F3 (PolyPartF3 n l') r u v w) :
    IsScheme3F3 (PolyPartF3 n l) r u v (fun t k => w t ⟨k.val, by omega⟩) := by
  intro i j k; exact h i j ⟨k.val, by omega⟩

theorem F3_M_ge_T {n l r : Nat} (hl : n ≤ l)
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin l → F3}
    (h : IsScheme3F3 (PolyPartF3 n l) r u v w) :
    IsScheme3F3 (PolyTruncF3 n) r u v (fun t k => w t ⟨k.val, by omega⟩) := by
  intro i j k; exact h i j ⟨k.val, by omega⟩

end F2Schemata

#print axioms F2Schemata.F3_C7_drop1_F729
#print axioms F2Schemata.F3_Cneg7_drop1_F729
#print axioms F2Schemata.F3_C9_to_T9
#print axioms F2Schemata.F3_Cneg9_to_T9
#print axioms F2Schemata.F3_C10_drop2_Cneg8
#print axioms F2Schemata.F3_Cneg10_drop2_Cneg8
#print axioms F2Schemata.F3_M_truncate
#print axioms F2Schemata.F3_M_ge_T

