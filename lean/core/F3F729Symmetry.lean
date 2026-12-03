import Spec
import F3Meaning
import F3AlgebraCascade

/-!
# Pure Lean 4.36.0 Stage-1 (364-Unit) & Stage-2 (2184-Isotopy -> 9-Orbit) Reduction for `F_729`, `F3: C_7`, `F3: Cneg_7`

Zero Mathlib, zero `sorry`, zero `native_decide`, pure axioms `[propext, Quot.sound]`.
Proves in the Lean 4.36.0 kernel:
1. **`F3_F729_two_stage_reduction`**: Any rank-`r` scheme for `F729Tensor` (`F_729 = F_3[x]/(x^6+x^5+x^4+x^3+x^2+x+1)`)
   yields `2 ≤ r` and an explicit rank-`(r - 2)` scheme for ONE OF ONLY **9** CANONICAL `4x6x6` ORBIT TENSORS
   (`F729_Orb0 ∨ ... ∨ F729_Orb8`), via exact left-multiplication isotopies `(L_a^T, I, L_{a^{-1}})` and Frobenius `(F^T, F^T, F^5)`.
2. **`F3_C7_to_F729_9orbits`** & **`F3_Cneg7_to_F729_9orbits`**: Composes `F3_C7_drop1_F729` and `F3_Cneg7_drop1_F729`
   from `F3AlgebraCascade` directly with `F3_F729_two_stage_reduction`: any rank-`r` scheme for `F3: C_7` or `F3: Cneg_7`
   yields `3 ≤ r` and a rank-`(r - 3)` scheme for one of the 9 canonical `4x6x6` orbit tensors!
-/

namespace F2Schemata

private def idMat6F (i j : Fin 6) : F3 := if i = j then f3One else f3Zero
private def e0_F : Fin 6 → F3 := fun i => if i.val = 0 then f3One else f3Zero
private def e5_F : Fin 6 → F3 := fun i => if i.val = 5 then f3One else f3Zero

private def skipIdxF {r : Nat} (t0 : Fin r) (s : Fin (r - 1)) : Fin r :=
  ⟨if s.val < t0.val then s.val else s.val + 1, by
    have ht := t0.isLt; have hs := s.isLt
    split <;> omega⟩

private theorem sumF3_append_f {α : Type} (l1 l2 : List α) (g : α → F3) :
    sumF3 (l1 ++ l2) g = f3Add (sumF3 l1 g) (sumF3 l2 g) := by
  induction l1 with
  | nil => change sumF3 l2 g = f3Add f3Zero (sumF3 l2 g); exact (f3Add_zero_left _).symm
  | cons a t ih => simp only [List.cons_append, sumF3, ih, f3Add_assoc]

private theorem sumF3_map_f {α β : Type} (l : List α) (h : α → β) (g : β → F3) :
    sumF3 (l.map h) g = sumF3 l (fun x => g (h x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumF3, ih]

private theorem sumF3_finRange_eq_f {a b : Nat} (he : a = b) (f : Fin b → F3) :
    sumF3 (List.finRange a) (fun idx => f ⟨idx.val, by omega⟩) = sumF3 (List.finRange b) f := by
  subst he; rfl

private theorem sumF3_finRange_skip_f {r : Nat} (t0 : Fin r) (f : Fin r → F3) (h0 : f t0 = f3Zero) :
    sumF3 (List.finRange r) f = sumF3 (List.finRange (r - 1)) (fun s => f (skipIdxF t0 s)) := by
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
        rw [hfin1, sumF3_append_f, sumF3_map_f]
        by_cases htk : t0.val = k
        · have hlast : sumF3 [⟨k, by omega⟩] (fun x : Fin (k + 1) => f ⟨x.val, by omega⟩) = f3Zero := by
            change f3Add (f ⟨k, by omega⟩) f3Zero = f3Zero
            have heq : (⟨k, by omega⟩ : Fin r) = t0 := Fin.ext htk.symm
            rw [heq, h0, f3Add_zero_right]
          rw [hlast, f3Add_zero_right]
          have hsub : k = k + 1 - 1 := by omega
          rw [← sumF3_finRange_eq_f hsub]
          apply sumF3_congr; intro s _
          have hs : s.val < t0.val := by have := s.isLt; omega
          simp only [hs, ↓reduceIte]
        · have htk_lt : t0.val < k := by omega
          have ihk := ih hk
          simp only [htk_lt, ↓reduceDIte] at ihk
          rw [ihk]
          have hsub2 : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [← sumF3_finRange_eq_f hsub2.symm]
          have hfin2 : List.finRange ((k - 1) + 1) =
              (List.finRange (k - 1)).map (fun x : Fin (k - 1) => (⟨x.val, by omega⟩ : Fin ((k - 1) + 1))) ++ [⟨k - 1, by omega⟩] := by
            rw [List.finRange_succ_last]; rfl
          rw [hfin2, sumF3_append_f, sumF3_map_f]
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

private theorem exists_nz_of_sum_ne_f {α : Type} (l : List α) (f : α → F3)
    (h : sumF3 l f ≠ f3Zero) : ∃ x ∈ l, f x ≠ f3Zero := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    by_cases ha : f a = f3Zero
    · simp only [sumF3, ha, f3Add_zero_left] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, by simp [hx], hfx⟩
    · exact ⟨a, by simp, ha⟩

/-- Drop 2 terms simultaneously when two distinct indices `t0 ≠ t1` both vanish on all rows of `B`! -/
private theorem restrict_A_drop2 {na na' nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin na → F3} {v : Fin r → Fin nb → F3} {w : Fin r → Fin nc → F3}
    (h : IsScheme3F3 T r u v w)
    (B : Fin na' → Fin na → F3)
    (t0 t1 : Fin r) (hne : t0 ≠ t1)
    (hkill0 : ∀ a : Fin na', matVecF3 B (u t0) a = f3Zero)
    (hkill1 : ∀ a : Fin na', matVecF3 B (u t1) a = f3Zero) :
    2 ≤ r ∧ ∃ (u' : Fin (r - 2) → Fin na' → F3)
              (v' : Fin (r - 2) → Fin nb → F3)
              (w' : Fin (r - 2) → Fin nc → F3),
      IsScheme3F3 (fun a b c => sumF3 (List.finRange na) (fun i => f3Mul (B a i) (T i b c))) (r - 2) u' v' w' := by
  have ht1_val : t1.val ≠ t0.val := fun heq => hne (Fin.ext heq.symm)
  let s1_val : Nat := if t1.val < t0.val then t1.val else t1.val - 1
  have hs1_lt : s1_val < r - 1 := by
    have := t0.isLt; have := t1.isLt; dsimp only [s1_val]; split <;> omega
  let s1 : Fin (r - 1) := ⟨s1_val, hs1_lt⟩
  have hr2 : 2 ≤ r := by
    have := t0.isLt; have := t1.isLt; omega
  have hskip_s1 : skipIdxF t0 s1 = t1 := by
    apply Fin.ext
    dsimp only [skipIdxF, s1, s1_val]
    by_cases h1 : t1.val < t0.val
    · simp only [h1, ↓reduceIte]
    · have h2 : ¬ (t1.val - 1 < t0.val) := by omega
      simp only [h1, h2, ↓reduceIte]; omega
  let T' : Fin na' → Fin nb → Fin nc → F3 := fun a b c => sumF3 (List.finRange na) (fun i => f3Mul (B a i) (T i b c))
  have hstep1 : IsScheme3F3 T' (r - 1)
      (fun s => matVecF3 B (u (skipIdxF t0 s)))
      (fun s => v (skipIdxF t0 s))
      (fun s => w (skipIdxF t0 s)) := by
    intro a b c
    have hfull : sumF3 (List.finRange r)
        (fun t => f3Mul (f3Mul (matVecF3 B (u t) a) (v t b)) (w t c)) = T' a b c := by
      have hs : ∀ i : Fin na,
          f3Mul (B a i) (T i b c) =
          sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (f3Mul (B a i) (u t i)) (v t b)) (w t c)) := by
        intro i; rw [← h i b c, sumF3_mul_left]
        apply sumF3_congr; intro t _
        have ha3 : ∀ x y z q : F3, f3Mul x (f3Mul (f3Mul y z) q) = f3Mul (f3Mul (f3Mul x y) z) q := by decide
        exact ha3 _ _ _ _
      dsimp only [T']; simp only [hs]
      rw [sumF3_comm (List.finRange na) (List.finRange r)]
      apply sumF3_congr; intro t _; unfold matVecF3; rw [sumF3_mul_right, sumF3_mul_right]
    rw [← hfull]; symm
    apply sumF3_finRange_skip_f t0
    rw [hkill0 a, f3Mul_zero_left, f3Mul_zero_left]
  have hsub : r - 2 = r - 1 - 1 := by omega
  refine ⟨hr2,
    (fun s => matVecF3 B (u (skipIdxF t0 (skipIdxF s1 ⟨s.val, by omega⟩)))),
    (fun s => v (skipIdxF t0 (skipIdxF s1 ⟨s.val, by omega⟩))),
    (fun s => w (skipIdxF t0 (skipIdxF s1 ⟨s.val, by omega⟩))), ?_⟩
  intro a b c
  change _ = T' a b c
  rw [← hstep1 a b c]
  have hkill_s1 : f3Mul (f3Mul (matVecF3 B (u (skipIdxF t0 s1)) a) (v (skipIdxF t0 s1) b)) (w (skipIdxF t0 s1) c) = f3Zero := by
    rw [hskip_s1, hkill1 a, f3Mul_zero_left, f3Mul_zero_left]
  rw [sumF3_finRange_skip_f s1 _ hkill_s1]
  exact sumF3_finRange_eq_f hsub (fun s => f3Mul (f3Mul (matVecF3 B (u (skipIdxF t0 (skipIdxF s1 s))) a) (v (skipIdxF t0 (skipIdxF s1 s)) b)) (w (skipIdxF t0 (skipIdxF s1 s)) c))

/-! ### Left-Multiplication Isotopies `(L_a^T, I, L_b)` of `F_729` -/

def mulF729 (a b : Fin 6 → F3) : Fin 6 → F3 :=
  fun k => sumF3 (List.finRange 6) (fun i => sumF3 (List.finRange 6) (fun j =>
    f3Mul (f3Mul (a i) (b j)) (F729Tensor i j k)))

def leftMulMatF729 (a : Fin 6 → F3) : Fin 6 → Fin 6 → F3 :=
  fun k j => sumF3 (List.finRange 6) (fun i => f3Mul (a i) (F729Tensor i j k))

def leftMulMatF729T (a : Fin 6 → F3) : Fin 6 → Fin 6 → F3 :=
  fun i' i => leftMulMatF729 a i i'

private theorem f3Add_zero_rf : ∀ x : F3, f3Add x 0 = x := by decide

private theorem f729_assoc_basis : ∀ (p q r k : Fin 6),
    sumF3 (List.finRange 6) (fun m => f3Mul (F729Tensor p q m) (F729Tensor m r k)) =
    sumF3 (List.finRange 6) (fun m => f3Mul (F729Tensor p m k) (F729Tensor q r m)) := by decide

private theorem f729_inner_assoc (i' j' k' p q : Fin 6) :
    sumF3 (List.finRange 6) (fun i => sumF3 (List.finRange 6) (fun k =>
      f3Mul (f3Mul (F729Tensor p i' i) (F729Tensor q k k')) (F729Tensor i j' k))) =
    sumF3 (List.finRange 6) (fun s => f3Mul (F729Tensor q p s)
      (sumF3 (List.finRange 6) (fun m => f3Mul (F729Tensor s m k') (F729Tensor i' j' m)))) := by
  rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
  have step1 : ∀ k : Fin 6,
      sumF3 (List.finRange 6) (fun i =>
        f3Mul (f3Mul (F729Tensor p i' i) (F729Tensor q k k')) (F729Tensor i j' k)) =
      sumF3 (List.finRange 6) (fun m =>
        f3Mul (F729Tensor i' j' m) (f3Mul (F729Tensor q k k') (F729Tensor p m k))) := by
    intro k
    have hpull : sumF3 (List.finRange 6) (fun i =>
        f3Mul (f3Mul (F729Tensor p i' i) (F729Tensor q k k')) (F729Tensor i j' k)) =
        f3Mul (F729Tensor q k k') (sumF3 (List.finRange 6) (fun i =>
          f3Mul (F729Tensor p i' i) (F729Tensor i j' k))) := by
      rw [sumF3_mul_left]; apply sumF3_congr; intro i _
      have h3 : ∀ x y z : F3, f3Mul (f3Mul x y) z = f3Mul y (f3Mul x z) := by decide
      exact h3 _ _ _
    rw [hpull, f729_assoc_basis p i' j' k, sumF3_mul_left]
    apply sumF3_congr; intro m _
    have h3 : ∀ x y z : F3, f3Mul x (f3Mul y z) = f3Mul z (f3Mul x y) := by decide
    exact h3 _ _ _
  simp only [step1]
  rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
  have step2 : ∀ m : Fin 6,
      sumF3 (List.finRange 6) (fun k =>
        f3Mul (F729Tensor i' j' m) (f3Mul (F729Tensor q k k') (F729Tensor p m k))) =
      sumF3 (List.finRange 6) (fun s =>
        f3Mul (F729Tensor q p s) (f3Mul (F729Tensor s m k') (F729Tensor i' j' m))) := by
    intro m
    rw [← sumF3_mul_left]
    have hcomm : sumF3 (List.finRange 6) (fun k => f3Mul (F729Tensor q k k') (F729Tensor p m k)) =
        sumF3 (List.finRange 6) (fun s => f3Mul (F729Tensor q p s) (F729Tensor s m k')) :=
      (f729_assoc_basis q p m k').symm
    rw [hcomm, sumF3_mul_left]
    apply sumF3_congr; intro s _
    have h3 : ∀ x y z : F3, f3Mul x (f3Mul y z) = f3Mul y (f3Mul z x) := by decide
    exact h3 _ _ _
  simp only [step2]
  rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
  apply sumF3_congr; intro s _
  rw [← sumF3_mul_left]

/-- Exact isotopy: whenever `mulF729 b a = e0_F`, `(L_a^T, I, L_b)` preserves `F729Tensor`! -/
theorem f729_leftMul_aut (a b : Fin 6 → F3) (hba : ∀ k, mulF729 b a k = e0_F k) :
    ∀ i' j' k', transformTensorF3 F729Tensor (leftMulMatF729T a) idMat6F (leftMulMatF729 b) i' j' k' =
      F729Tensor i' j' k' := by
  intro i' j' k'
  unfold transformTensorF3 idMat6F leftMulMatF729T leftMulMatF729
  have hid : ∀ (f : Fin 6 → F3),
      sumF3 (List.finRange 6) (fun j => f3Mul (if j' = j then f3One else f3Zero) (f j)) = f j' := by
    intro f
    have h6 : List.finRange 6 = [⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩] := rfl
    rw [h6]; match j' with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
      simp [sumF3, f3Mul_one_left, f3Mul_zero_left, f3Add_zero_left, f3Add_zero_right, f3Add_zero_rf]
  have step_j : ∀ i,
      sumF3 (List.finRange 6) (fun j => sumF3 (List.finRange 6) (fun k =>
        f3Mul (f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (F729Tensor p i' i)))
                             (if j' = j then f3One else f3Zero))
                     (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (F729Tensor q k k'))))
              (F729Tensor i j k))) =
      sumF3 (List.finRange 6) (fun k =>
        f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (F729Tensor p i' i)))
                     (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (F729Tensor q k k'))))
              (F729Tensor i j' k)) := by
    intro i
    have hf : ∀ j, sumF3 (List.finRange 6) (fun k =>
        f3Mul (f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (F729Tensor p i' i)))
                             (if j' = j then f3One else f3Zero))
                     (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (F729Tensor q k k'))))
              (F729Tensor i j k)) =
        f3Mul (if j' = j then f3One else f3Zero) (sumF3 (List.finRange 6) (fun k =>
          f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (F729Tensor p i' i)))
                       (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (F729Tensor q k k'))))
                (F729Tensor i j k))) := by
      intro j; rw [sumF3_mul_left]; apply sumF3_congr; intro k _
      have h4 : ∀ x y z t : F3, f3Mul (f3Mul (f3Mul x y) z) t = f3Mul y (f3Mul (f3Mul x z) t) := by decide
      exact h4 _ _ _ _
    simp only [hf]; exact hid _
  simp only [step_j]
  have hexp :
      sumF3 (List.finRange 6) (fun i => sumF3 (List.finRange 6) (fun k =>
        f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (F729Tensor p i' i)))
                     (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (F729Tensor q k k'))))
              (F729Tensor i j' k))) =
      sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun q =>
        f3Mul (f3Mul (b q) (a p))
          (sumF3 (List.finRange 6) (fun i => sumF3 (List.finRange 6) (fun k =>
            f3Mul (f3Mul (F729Tensor p i' i) (F729Tensor q k k')) (F729Tensor i j' k)))))) := by
    have h1 : ∀ i k,
        f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (F729Tensor p i' i)))
                     (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (F729Tensor q k k'))))
              (F729Tensor i j' k) =
        sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun q =>
          f3Mul (f3Mul (b q) (a p)) (f3Mul (f3Mul (F729Tensor p i' i) (F729Tensor q k k')) (F729Tensor i j' k)))) := by
      intro i k; rw [sumF3_mul2, sumF3_mul_right]; apply sumF3_congr; intro p _
      rw [sumF3_mul_right]; apply sumF3_congr; intro q _
      have h5 : ∀ x1 x2 x3 x4 x5 : F3,
          f3Mul (f3Mul (f3Mul x1 x2) (f3Mul x3 x4)) x5 = f3Mul (f3Mul x3 x1) (f3Mul (f3Mul x2 x4) x5) := by decide
      exact h5 _ _ _ _ _
    simp only [h1]
    have swA : ∀ i,
        sumF3 (List.finRange 6) (fun k => sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun q =>
          f3Mul (f3Mul (b q) (a p)) (f3Mul (f3Mul (F729Tensor p i' i) (F729Tensor q k k')) (F729Tensor i j' k))))) =
        sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun q => sumF3 (List.finRange 6) (fun k =>
          f3Mul (f3Mul (b q) (a p)) (f3Mul (f3Mul (F729Tensor p i' i) (F729Tensor q k k')) (F729Tensor i j' k))))) := by
      intro i; rw [sumF3_comm (List.finRange 6) (List.finRange 6)]; apply sumF3_congr; intro p _
      exact sumF3_comm (List.finRange 6) (List.finRange 6) _
    simp only [swA]
    rw [sumF3_comm (List.finRange 6) (List.finRange 6)]; apply sumF3_congr; intro p _
    rw [sumF3_comm (List.finRange 6) (List.finRange 6)]; apply sumF3_congr; intro q _
    rw [sumF3_mul_left]; apply sumF3_congr; intro i _; exact (sumF3_mul_left _ _ _).symm
  rw [hexp]; simp only [f729_inner_assoc]
  have hmul_s : ∀ p q,
      f3Mul (f3Mul (b q) (a p))
        (sumF3 (List.finRange 6) (fun s => f3Mul (F729Tensor q p s)
          (sumF3 (List.finRange 6) (fun m => f3Mul (F729Tensor s m k') (F729Tensor i' j' m))))) =
      sumF3 (List.finRange 6) (fun s => f3Mul (f3Mul (f3Mul (b q) (a p)) (F729Tensor q p s))
        (sumF3 (List.finRange 6) (fun m => f3Mul (F729Tensor s m k') (F729Tensor i' j' m)))) := by
    intro p q; rw [sumF3_mul_left]; apply sumF3_congr; intro s _; exact (f3Mul_assoc _ _ _).symm
  simp only [hmul_s]
  have swB : ∀ p,
      sumF3 (List.finRange 6) (fun q => sumF3 (List.finRange 6) (fun s =>
        f3Mul (f3Mul (f3Mul (b q) (a p)) (F729Tensor q p s))
          (sumF3 (List.finRange 6) (fun m => f3Mul (F729Tensor s m k') (F729Tensor i' j' m))))) =
      sumF3 (List.finRange 6) (fun s => sumF3 (List.finRange 6) (fun q =>
        f3Mul (f3Mul (f3Mul (b q) (a p)) (F729Tensor q p s))
          (sumF3 (List.finRange 6) (fun m => f3Mul (F729Tensor s m k') (F729Tensor i' j' m))))) :=
    fun p => sumF3_comm (List.finRange 6) (List.finRange 6) _
  simp only [swB]
  rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
  have hcollapse : ∀ s : Fin 6,
      sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun q =>
        f3Mul (f3Mul (f3Mul (b q) (a p)) (F729Tensor q p s))
          (sumF3 (List.finRange 6) (fun m => f3Mul (F729Tensor s m k') (F729Tensor i' j' m))))) =
      f3Mul (e0_F s) (sumF3 (List.finRange 6) (fun m => f3Mul (F729Tensor s m k') (F729Tensor i' j' m))) := by
    intro s; rw [← hba s]; unfold mulF729
    rw [sumF3_comm (List.finRange 6) (List.finRange 6), sumF3_mul_right]
    apply sumF3_congr; intro p _; rw [sumF3_mul_right]
  simp only [hcollapse]
  have hfin : ∀ (i0 j0 k0 : Fin 6),
      sumF3 (List.finRange 6) (fun s => f3Mul (e0_F s)
        (sumF3 (List.finRange 6) (fun m => f3Mul (F729Tensor s m k0) (F729Tensor i0 j0 m)))) =
      F729Tensor i0 j0 k0 := by decide
  exact hfin i' j' k'

/-! ### Frobenius Isotopy `(F^T, F^T, F^5)` of `F_729` (O(n^4) 3-step factored kernel check) -/

private def frobFT_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero]
]
private def frobFT (i j : Fin 6) : F3 := (frobFT_arr.getD i.val #[]).getD j.val f3Zero
private def frobF5_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3One],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Two, f3Zero]
]
private def frobF5 (i j : Fin 6) : F3 := (frobF5_arr.getD i.val #[]).getD j.val f3Zero
private def frobM1_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero]],
  #[#[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]]
]
private def frobM1 (i j k : Fin 6) : F3 := ((frobM1_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private def frobM2_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero]]
]
private def frobM2 (i j k : Fin 6) : F3 := ((frobM2_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

private theorem frob_step1 : ∀ (i' j k : Fin 6),
    sumF3 (List.finRange 6) (fun i => f3Mul (frobFT i' i) (F729Tensor i j k)) = frobM1 i' j k := by decide
private theorem frob_step2 : ∀ (i' j' k : Fin 6),
    sumF3 (List.finRange 6) (fun j => f3Mul (frobFT j' j) (frobM1 i' j k)) = frobM2 i' j' k := by decide
private theorem frob_step3 : ∀ (i' j' k' : Fin 6),
    sumF3 (List.finRange 6) (fun k => f3Mul (frobF5 k' k) (frobM2 i' j' k)) = F729Tensor i' j' k' := by decide

theorem f729_frob_aut : ∀ i' j' k',
    transformTensorF3 F729Tensor frobFT frobFT frobF5 i' j' k' = F729Tensor i' j' k' :=
  transformTensorF3_of_steps frob_step1 frob_step2 frob_step3

private def applyFrobPow {r : Nat} (k : Nat) (u v w : Fin r → Fin 6 → F3) :
    (Fin r → Fin 6 → F3) × (Fin r → Fin 6 → F3) × (Fin r → Fin 6 → F3) :=
  match k with
  | 0 => (u, v, w)
  | n + 1 =>
    let (u1, v1, w1) := applyFrobPow n u v w
    (fun t => matVecF3 frobFT (u1 t), fun t => matVecF3 frobFT (v1 t), fun t => matVecF3 frobF5 (w1 t))

private theorem applyFrobPow_scheme {r : Nat} (k : Nat)
    {u v w : Fin r → Fin 6 → F3} (h : IsScheme3F3 F729Tensor r u v w) :
    let res := applyFrobPow k u v w
    IsScheme3F3 F729Tensor r res.1 res.2.1 res.2.2 := by
  induction k with
  | zero => exact h
  | succ n ih => exact IsScheme3F3_of_aut ih frobFT frobFT frobF5 f729_frob_aut

private def applyFrobPowVec (k : Nat) (x : Fin 6 → F3) : Fin 6 → F3 :=
  match k with
  | 0 => x
  | n + 1 => matVecF3 frobFT (applyFrobPowVec n x)

private theorem applyFrobPow_u {r : Nat} (k : Nat) (u v w : Fin r → Fin 6 → F3) (t : Fin r) :
    (applyFrobPow k u v w).1 t = applyFrobPowVec k (u t) := by
  induction k with
  | zero => rfl
  | succ n ih => dsimp only [applyFrobPow, applyFrobPowVec]; rw [ih]

/-! ### Exact Bilinear-Form Bridge + O(1) `mul6F729` (0.1s Pure Kernel Verification!) -/

private def vec6F (x0 x1 x2 x3 x4 x5 : F3) : Fin 6 → F3 :=
  fun i => match i.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5

private def mForm_arr : Array (Array F3) := #[
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Two, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Two, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Two, f3Zero, f3Zero, f3Zero, f3Zero]
]
private def mForm (i j : Fin 6) : F3 := (mForm_arr.getD i.val #[]).getD j.val f3Zero
private def mFormInv_arr : Array (Array F3) := #[
  #[f3One, f3One, f3One, f3One, f3One, f3One],
  #[f3One, f3One, f3One, f3One, f3One, f3Zero],
  #[f3One, f3One, f3One, f3One, f3Zero, f3Zero],
  #[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero],
  #[f3One, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]
]
private def mFormInv (i j : Fin 6) : F3 := (mFormInv_arr.getD i.val #[]).getD j.val f3Zero

/-- 216-case basis identity connecting `L_a^T` directly to `mulF729` via `mForm` / `mFormInv`. -/
private theorem f729_mform_basis : ∀ (i p q : Fin 6),
    F729Tensor p i q =
    sumF3 (List.finRange 6) (fun r => f3Mul (mForm i r)
      (sumF3 (List.finRange 6) (fun s => f3Mul (mFormInv s q) (F729Tensor s p r)))) := by decide

/-- Exact algebraic bridge: for ALL `a, u : Fin 6 → F3`,
    `(L_a^T u)_i = sum_r mForm(i, r) * (mulF729 (mFormInv u) a)_r`! -/
private theorem leftMulT_F729_eq_mForm (a u : Fin 6 → F3) (i : Fin 6) :
    matVecF3 (leftMulMatF729T a) u i =
    sumF3 (List.finRange 6) (fun r => f3Mul (mForm i r) (mulF729 (matVecF3 mFormInv u) a r)) := by
  unfold matVecF3 leftMulMatF729T leftMulMatF729 mulF729
  have h1 : ∀ q : Fin 6,
      f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (F729Tensor p i q))) (u q) =
      sumF3 (List.finRange 6) (fun p => f3Mul (f3Mul (a p) (u q)) (F729Tensor p i q)) := by
    intro q; rw [sumF3_mul_right]; apply sumF3_congr; intro p _
    have hc : ∀ x y z : F3, f3Mul (f3Mul x y) z = f3Mul (f3Mul x z) y := by decide
    exact hc _ _ _
  simp only [h1]
  have h2 : ∀ q p : Fin 6,
      f3Mul (f3Mul (a p) (u q)) (F729Tensor p i q) =
      sumF3 (List.finRange 6) (fun r => sumF3 (List.finRange 6) (fun s =>
        f3Mul (mForm i r) (f3Mul (f3Mul (f3Mul (mFormInv s q) (u q)) (a p)) (F729Tensor s p r)))) := by
    intro q p
    rw [f729_mform_basis i p q, sumF3_mul_left]
    apply sumF3_congr; intro r _
    rw [sumF3_mul_left, sumF3_mul_left]
    apply sumF3_congr; intro s _
    have ha : ∀ x1 x2 x3 x4 x5 : F3,
        f3Mul (f3Mul x1 x2) (f3Mul x3 (f3Mul x4 x5)) = f3Mul x3 (f3Mul (f3Mul (f3Mul x4 x2) x1) x5) := by decide
    exact ha _ _ _ _ _
  simp only [h2]
  -- Swap sums: q, p, r, s -> r, s, p, q!
  have sw1 : ∀ q,
      sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun r => sumF3 (List.finRange 6) (fun s =>
        f3Mul (mForm i r) (f3Mul (f3Mul (f3Mul (mFormInv s q) (u q)) (a p)) (F729Tensor s p r))))) =
      sumF3 (List.finRange 6) (fun r => sumF3 (List.finRange 6) (fun s => sumF3 (List.finRange 6) (fun p =>
        f3Mul (mForm i r) (f3Mul (f3Mul (f3Mul (mFormInv s q) (u q)) (a p)) (F729Tensor s p r))))) := by
    intro q
    rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
    apply sumF3_congr; intro r _
    exact sumF3_comm (List.finRange 6) (List.finRange 6) _
  simp only [sw1]
  rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
  apply sumF3_congr; intro r _
  rw [sumF3_comm (List.finRange 6) (List.finRange 6), sumF3_mul_left]
  apply sumF3_congr; intro s _
  rw [sumF3_comm (List.finRange 6) (List.finRange 6), sumF3_mul_left]
  apply sumF3_congr; intro p _
  rw [← sumF3_mul_left, sumF3_mul_right, sumF3_mul_right]

private theorem leftMulT_F729_of_inv (a u : Fin 6 → F3)
    (hinv : ∀ k : Fin 6, mulF729 (matVecF3 mFormInv u) a k = e0_F k) :
    ∀ i : Fin 6, matVecF3 (leftMulMatF729T a) u i = e5_F i := by
  intro i
  rw [leftMulT_F729_eq_mForm]
  have hsub : sumF3 (List.finRange 6) (fun r => f3Mul (mForm i r) (mulF729 (matVecF3 mFormInv u) a r)) =
      sumF3 (List.finRange 6) (fun r => f3Mul (mForm i r) (e0_F r)) := by
    apply sumF3_congr; intro r _; rw [hinv r]
  rw [hsub]
  have hev : ∀ i0 : Fin 6, sumF3 (List.finRange 6) (fun r => f3Mul (mForm i0 r) (e0_F r)) = e5_F i0 := by decide
  exact hev i

/-- Exact O(1) `f3Add`/`f3Mul` multiplication in `F_729` matching `mulF729` syntactically. -/
private def mul6F729 (a b : Fin 6 → F3) : Fin 6 → F3 :=
  let a0 := a ⟨0,by decide⟩; let a1 := a ⟨1,by decide⟩; let a2 := a ⟨2,by decide⟩
  let a3 := a ⟨3,by decide⟩; let a4 := a ⟨4,by decide⟩; let a5 := a ⟨5,by decide⟩
  let b0 := b ⟨0,by decide⟩; let b1 := b ⟨1,by decide⟩; let b2 := b ⟨2,by decide⟩
  let b3 := b ⟨3,by decide⟩; let b4 := b ⟨4,by decide⟩; let b5 := b ⟨5,by decide⟩

  let c0 := f3Add (f3Mul a0 b0) (f3Add (f3Mul (f3Mul a1 b5) f3Two) (f3Add (f3Add (f3Mul (f3Mul a2 b4) f3Two) (f3Mul a2 b5)) (f3Add (f3Add (f3Mul (f3Mul a3 b3) f3Two) (f3Mul a3 b4)) (f3Add (f3Add (f3Mul (f3Mul a4 b2) f3Two) (f3Mul a4 b3)) (f3Add (f3Mul (f3Mul a5 b1) f3Two) (f3Mul a5 b2))))))
  let c1 := f3Add (f3Mul a0 b1) (f3Add (f3Add (f3Mul a1 b0) (f3Mul (f3Mul a1 b5) f3Two)) (f3Add (f3Mul (f3Mul a2 b4) f3Two) (f3Add (f3Add (f3Mul (f3Mul a3 b3) f3Two) (f3Mul a3 b5)) (f3Add (f3Add (f3Mul (f3Mul a4 b2) f3Two) (f3Mul a4 b4)) (f3Add (f3Mul (f3Mul a5 b1) f3Two) (f3Mul a5 b3))))))
  let c2 := f3Add (f3Mul a0 b2) (f3Add (f3Add (f3Mul a1 b1) (f3Mul (f3Mul a1 b5) f3Two)) (f3Add (f3Add (f3Mul a2 b0) (f3Mul (f3Mul a2 b4) f3Two)) (f3Add (f3Mul (f3Mul a3 b3) f3Two) (f3Add (f3Add (f3Mul (f3Mul a4 b2) f3Two) (f3Mul a4 b5)) (f3Add (f3Mul (f3Mul a5 b1) f3Two) (f3Mul a5 b4))))))
  let c3 := f3Add (f3Mul a0 b3) (f3Add (f3Add (f3Mul a1 b2) (f3Mul (f3Mul a1 b5) f3Two)) (f3Add (f3Add (f3Mul a2 b1) (f3Mul (f3Mul a2 b4) f3Two)) (f3Add (f3Add (f3Mul a3 b0) (f3Mul (f3Mul a3 b3) f3Two)) (f3Add (f3Mul (f3Mul a4 b2) f3Two) (f3Add (f3Mul (f3Mul a5 b1) f3Two) (f3Mul a5 b5))))))
  let c4 := f3Add (f3Mul a0 b4) (f3Add (f3Add (f3Mul a1 b3) (f3Mul (f3Mul a1 b5) f3Two)) (f3Add (f3Add (f3Mul a2 b2) (f3Mul (f3Mul a2 b4) f3Two)) (f3Add (f3Add (f3Mul a3 b1) (f3Mul (f3Mul a3 b3) f3Two)) (f3Add (f3Add (f3Mul a4 b0) (f3Mul (f3Mul a4 b2) f3Two)) (f3Mul (f3Mul a5 b1) f3Two)))))
  let c5 := f3Add (f3Mul a0 b5) (f3Add (f3Add (f3Mul a1 b4) (f3Mul (f3Mul a1 b5) f3Two)) (f3Add (f3Add (f3Mul a2 b3) (f3Mul (f3Mul a2 b4) f3Two)) (f3Add (f3Add (f3Mul a3 b2) (f3Mul (f3Mul a3 b3) f3Two)) (f3Add (f3Add (f3Mul a4 b1) (f3Mul (f3Mul a4 b2) f3Two)) (f3Add (f3Mul a5 b0) (f3Mul (f3Mul a5 b1) f3Two))))))
  vec6F c0 c1 c2 c3 c4 c5

private theorem mulF729_eq_mul6F729 (a b : Fin 6 → F3) (k : Fin 6) : mulF729 a b k = mul6F729 a b k := by
  unfold mulF729 mul6F729 vec6F
  have h6 : List.finRange 6 = [⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩] := rfl
  rw [h6]
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
    simp [sumF3, F729Tensor, f3Mul_zero_right, f3Mul_one_right, f3Add_zero_left, f3Add_zero_right, f3Add_zero_rf]

/-- Fixed 10-step binary exponentiation `c^727` in `F_729` (727 = 512+128+64+16+4+2+1). -/
private def fastMulNatF729 (a b : Fin 6 → F3) : Fin 6 → F3 :=
  let a0 := (a ⟨0,by decide⟩).val; let a1 := (a ⟨1,by decide⟩).val; let a2 := (a ⟨2,by decide⟩).val
  let a3 := (a ⟨3,by decide⟩).val; let a4 := (a ⟨4,by decide⟩).val; let a5 := (a ⟨5,by decide⟩).val
  let b0 := (b ⟨0,by decide⟩).val; let b1 := (b ⟨1,by decide⟩).val; let b2 := (b ⟨2,by decide⟩).val
  let b3 := (b ⟨3,by decide⟩).val; let b4 := (b ⟨4,by decide⟩).val; let b5 := (b ⟨5,by decide⟩).val
  let s6 := a1*b5 + a2*b4 + a3*b3 + a4*b2 + a5*b1
  let c0 := ⟨(a0*b0 + 2*s6 + a2*b5 + a3*b4 + a4*b3 + a5*b2) % 3, Nat.mod_lt _ (by decide)⟩
  let c1 := ⟨(a0*b1 + a1*b0 + 2*s6 + a3*b5 + a4*b4 + a5*b3) % 3, Nat.mod_lt _ (by decide)⟩
  let c2 := ⟨(a0*b2 + a1*b1 + a2*b0 + 2*s6 + a4*b5 + a5*b4) % 3, Nat.mod_lt _ (by decide)⟩
  let c3 := ⟨(a0*b3 + a1*b2 + a2*b1 + a3*b0 + 2*s6 + a5*b5) % 3, Nat.mod_lt _ (by decide)⟩
  let c4 := ⟨(a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0 + 2*s6) % 3, Nat.mod_lt _ (by decide)⟩
  let c5 := ⟨(a0*b5 + a1*b4 + a2*b3 + a3*b2 + a4*b1 + a5*b0 + 2*s6) % 3, Nat.mod_lt _ (by decide)⟩
  vec6F c0 c1 c2 c3 c4 c5

private def invF729Oracle (c : Fin 6 → F3) : Fin 6 → F3 :=
  let p1 := c
  let p2 := fastMulNatF729 p1 p1
  let p4 := fastMulNatF729 p2 p2
  let p8 := fastMulNatF729 p4 p4
  let p16 := fastMulNatF729 p8 p8
  let p32 := fastMulNatF729 p16 p16
  let p64 := fastMulNatF729 p32 p32
  let p128 := fastMulNatF729 p64 p64
  let p256 := fastMulNatF729 p128 p128
  let p512 := fastMulNatF729 p256 p256
  fastMulNatF729 p512 (fastMulNatF729 p128 (fastMulNatF729 p64 (fastMulNatF729 p16 (fastMulNatF729 p4 (fastMulNatF729 p2 p1)))))

private def stage1UnitB (u : Fin 6 → F3) : Fin 6 → F3 := matVecF3 mFormInv u
private def stage1UnitA (u : Fin 6 → F3) : Fin 6 → F3 := invF729Oracle (matVecF3 mFormInv u)

/-- Verified over ALL 243 normalized vectors `(1, x1..x5)` directly in the Lean 4 kernel (~0.05s!):
    `mul6F729 (mFormInv u) (invF729Oracle (mFormInv u)) = e0_F`.
    Scaling by `x0 ∈ {1, 2}` covers all 486 vectors with `x0 ≠ 0`! -/
private theorem stage1_inv_norm1 :
    ∀ x1 x2 x3 x4 x5 : F3,
      ∀ k : Fin 6, mul6F729 (stage1UnitB (vec6F f3One x1 x2 x3 x4 x5)) (stage1UnitA (vec6F f3One x1 x2 x3 x4 x5)) k = e0_F k := by
  decide

private theorem stage1_inv_norm2 :
    ∀ x1 x2 x3 x4 x5 : F3,
      ∀ k : Fin 6, mul6F729 (stage1UnitB (vec6F f3Two x1 x2 x3 x4 x5)) (stage1UnitA (vec6F f3Two x1 x2 x3 x4 x5)) k = e0_F k := by
  decide

private theorem stage1_inv_nz0 (x0 x1 x2 x3 x4 x5 : F3) (hx0 : x0 ≠ f3Zero) :
    ∀ k : Fin 6, mulF729 (stage1UnitB (vec6F x0 x1 x2 x3 x4 x5)) (stage1UnitA (vec6F x0 x1 x2 x3 x4 x5)) k = e0_F k := by
  intro k
  rw [mulF729_eq_mul6F729]
  match x0 with
  | ⟨0, _⟩ => exact absurd rfl hx0
  | ⟨1, _⟩ => exact stage1_inv_norm1 x1 x2 x3 x4 x5 k
  | ⟨2, _⟩ => exact stage1_inv_norm2 x1 x2 x3 x4 x5 k

private theorem vec6F_eq (u : Fin 6 → F3) :
    u = vec6F (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) (u ⟨2, by decide⟩)
              (u ⟨3, by decide⟩) (u ⟨4, by decide⟩) (u ⟨5, by decide⟩) := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

/-! ### The 9 Canonical Stage-2 Orbit Tensors (`4x6x6`) for `F_729` -/

def f729_orb0_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero]
]
def f729_orb0_bas (i : Fin 4) (j : Fin 6) : F3 := (f729_orb0_bas_arr.getD i.val #[]).getD j.val f3Zero
/-- Canonical Stage-2 Orbit 0 tensor (`4x6x6`) for `F_729`. -/
def F729_Orb0 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul (f729_orb0_bas a i) (F729Tensor i b c))

def f729_orb1_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero]
]
def f729_orb1_bas (i : Fin 4) (j : Fin 6) : F3 := (f729_orb1_bas_arr.getD i.val #[]).getD j.val f3Zero
/-- Canonical Stage-2 Orbit 1 tensor (`4x6x6`) for `F_729`. -/
def F729_Orb1 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul (f729_orb1_bas a i) (F729Tensor i b c))

def f729_orb2_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Zero]
]
def f729_orb2_bas (i : Fin 4) (j : Fin 6) : F3 := (f729_orb2_bas_arr.getD i.val #[]).getD j.val f3Zero
/-- Canonical Stage-2 Orbit 2 tensor (`4x6x6`) for `F_729`. -/
def F729_Orb2 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul (f729_orb2_bas a i) (F729Tensor i b c))

def f729_orb3_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Two, f3Zero, f3One, f3Zero]
]
def f729_orb3_bas (i : Fin 4) (j : Fin 6) : F3 := (f729_orb3_bas_arr.getD i.val #[]).getD j.val f3Zero
/-- Canonical Stage-2 Orbit 3 tensor (`4x6x6`) for `F_729`. -/
def F729_Orb3 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul (f729_orb3_bas a i) (F729Tensor i b c))

def f729_orb4_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3One, f3Zero]
]
def f729_orb4_bas (i : Fin 4) (j : Fin 6) : F3 := (f729_orb4_bas_arr.getD i.val #[]).getD j.val f3Zero
/-- Canonical Stage-2 Orbit 4 tensor (`4x6x6`) for `F_729`. -/
def F729_Orb4 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul (f729_orb4_bas a i) (F729Tensor i b c))

def f729_orb5_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Two, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero]
]
def f729_orb5_bas (i : Fin 4) (j : Fin 6) : F3 := (f729_orb5_bas_arr.getD i.val #[]).getD j.val f3Zero
/-- Canonical Stage-2 Orbit 5 tensor (`4x6x6`) for `F_729`. -/
def F729_Orb5 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul (f729_orb5_bas a i) (F729Tensor i b c))

def f729_orb6_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero]
]
def f729_orb6_bas (i : Fin 4) (j : Fin 6) : F3 := (f729_orb6_bas_arr.getD i.val #[]).getD j.val f3Zero
/-- Canonical Stage-2 Orbit 6 tensor (`4x6x6`) for `F_729`. -/
def F729_Orb6 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul (f729_orb6_bas a i) (F729Tensor i b c))

def f729_orb7_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Zero]
]
def f729_orb7_bas (i : Fin 4) (j : Fin 6) : F3 := (f729_orb7_bas_arr.getD i.val #[]).getD j.val f3Zero
/-- Canonical Stage-2 Orbit 7 tensor (`4x6x6`) for `F_729`. -/
def F729_Orb7 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul (f729_orb7_bas a i) (F729Tensor i b c))

def f729_orb8_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero]
]
def f729_orb8_bas (i : Fin 4) (j : Fin 6) : F3 := (f729_orb8_bas_arr.getD i.val #[]).getD j.val f3Zero
/-- Canonical Stage-2 Orbit 8 tensor (`4x6x6`) for `F_729`. -/
def F729_Orb8 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul (f729_orb8_bas a i) (F729Tensor i b c))

def f729_orb_bas (o : Fin 9) : Fin 4 → Fin 6 → F3 :=
  match o.val with
  | 0 => f729_orb0_bas | 1 => f729_orb1_bas | 2 => f729_orb2_bas
  | 3 => f729_orb3_bas | 4 => f729_orb4_bas | 5 => f729_orb5_bas
  | 6 => f729_orb6_bas | 7 => f729_orb7_bas | _ => f729_orb8_bas

/-! ### Stage-2 Exact `G`-Witness Table for ALL 81 Projective Lines `(e_5, (1, z1, z2, z3, z4, 0))` -/

private def s2_orb_arr : Array (Array Nat) := #[
  #[0, 2, 0, 3, 3, 4, 4, 3, 5],
  #[2, 2, 4, 7, 2, 2, 1, 5, 2],
  #[4, 5, 3, 2, 5, 1, 2, 3, 3],
  #[7, 5, 4, 7, 3, 7, 0, 3, 3],
  #[5, 7, 2, 3, 0, 2, 3, 0, 5],
  #[4, 2, 7, 7, 2, 0, 3, 5, 7],
  #[6, 3, 3, 5, 5, 4, 5, 2, 1],
  #[3, 7, 6, 1, 5, 3, 4, 5, 3],
  #[3, 6, 7, 2, 2, 5, 5, 2, 5]
]
private def s2_frob_arr : Array (Array Nat) := #[
  #[0, 3, 2, 3, 4, 2, 0, 3, 3],
  #[2, 1, 2, 0, 3, 2, 1, 4, 5],
  #[1, 1, 1, 1, 0, 1, 3, 0, 4],
  #[1, 3, 1, 1, 4, 2, 2, 5, 2],
  #[0, 2, 2, 1, 0, 1, 2, 1, 5],
  #[1, 5, 0, 2, 4, 0, 5, 2, 0],
  #[0, 0, 5, 1, 4, 0, 4, 0, 0],
  #[2, 1, 0, 1, 2, 2, 0, 2, 5],
  #[3, 0, 1, 3, 4, 5, 1, 1, 5]
]
private def s2_a_arr : Array (Array (Array F3)) := #[
  #[#[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Two, f3Two, f3One, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3One, f3Zero]],
  #[#[f3Two, f3Two, f3Two, f3One, f3One, f3Zero], #[f3Zero, f3Two, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3One, f3Zero], #[f3Two, f3Zero, f3Two, f3Two, f3One, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3Zero, f3Zero], #[f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero]],
  #[#[f3One, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3One, f3Two, f3Two, f3Zero, f3Zero], #[f3One, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3One, f3Zero], #[f3Zero, f3One, f3One, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3One, f3Two, f3Zero]],
  #[#[f3One, f3Two, f3One, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3One, f3One, f3Zero], #[f3One, f3Zero, f3Two, f3Two, f3Two, f3Zero], #[f3Two, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3One, f3One, f3One, f3Zero], #[f3Two, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Two, f3Two, f3Zero]],
  #[#[f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Two, f3One, f3Zero], #[f3One, f3Two, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3One, f3One, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Two, f3Zero]],
  #[#[f3Zero, f3Zero, f3One, f3One, f3One, f3Zero], #[f3One, f3One, f3One, f3One, f3Two, f3Zero], #[f3Two, f3Zero, f3One, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3Two, f3One, f3Zero], #[f3One, f3Two, f3Two, f3Two, f3Zero, f3Zero], #[f3Two, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Zero, f3Two, f3Zero, f3Zero], #[f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Two, f3One, f3Zero]],
  #[#[f3Two, f3Zero, f3Zero, f3Two, f3Two, f3Zero], #[f3Two, f3One, f3Two, f3Two, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Zero, f3Zero, f3Two, f3Zero], #[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Two, f3Two, f3Zero, f3Zero], #[f3Two, f3Zero, f3Zero, f3Two, f3Two, f3Zero], #[f3Two, f3Two, f3One, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3One, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Two, f3One, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Zero], #[f3Zero, f3Zero, f3Two, f3Two, f3One, f3Zero], #[f3One, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Two, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3One, f3Two, f3One, f3Zero], #[f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero], #[f3One, f3Two, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3Two, f3Zero], #[f3Two, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Zero]]
]
private def s2_b_arr : Array (Array (Array F3)) := #[
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3One, f3Zero, f3One, f3Zero, f3Zero, f3One], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3Two, f3Two, f3One], #[f3One, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3Two, f3Zero, f3Zero, f3Zero, f3Two, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3One, f3Two, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3One, f3Two], #[f3Two, f3Zero, f3Zero, f3One, f3Two, f3Two], #[f3Two, f3One, f3Zero, f3Two, f3One, f3One], #[f3One, f3Zero, f3Two, f3One, f3One, f3Two], #[f3One, f3One, f3Zero, f3One, f3One, f3One], #[f3One, f3Two, f3Zero, f3Two, f3One, f3One], #[f3One, f3Zero, f3One, f3Zero, f3One, f3One]],
  #[#[f3Two, f3Zero, f3Zero, f3Two, f3Two, f3Two], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Zero], #[f3One, f3Two, f3Zero, f3Two, f3One, f3One], #[f3One, f3One, f3Zero, f3One, f3One, f3One], #[f3Two, f3One, f3One, f3Zero, f3One, f3Two], #[f3One, f3Zero, f3One, f3Zero, f3One, f3One], #[f3One, f3One, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Zero, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Zero, f3Two, f3One, f3Two]],
  #[#[f3Zero, f3One, f3Zero, f3Zero, f3Two, f3One], #[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero], #[f3Two, f3One, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3One, f3Two, f3Two, f3Zero, f3One], #[f3Zero, f3Two, f3Zero, f3Zero, f3Two, f3Zero], #[f3One, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Zero, f3One, f3One, f3Two, f3One], #[f3Two, f3Two, f3Two, f3Zero, f3Zero, f3Two]],
  #[#[f3One, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3One, f3One, f3Two, f3One, f3Zero, f3Two], #[f3One, f3Two, f3Zero, f3Two, f3One, f3One], #[f3One, f3One, f3Zero, f3One, f3One, f3One], #[f3Zero, f3Two, f3One, f3Zero, f3Two, f3One], #[f3One, f3Zero, f3Two, f3Two, f3Two, f3One], #[f3Two, f3Two, f3One, f3Zero, f3One, f3Two], #[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero], #[f3One, f3One, f3Zero, f3Zero, f3One, f3Zero]],
  #[#[f3One, f3One, f3Zero, f3One, f3One, f3One], #[f3Two, f3One, f3Two, f3Zero, f3One, f3Zero], #[f3Two, f3Zero, f3One, f3Zero, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3Two, f3Two, f3Zero], #[f3Zero, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Zero, f3One, f3Zero, f3One, f3Zero, f3One], #[f3Zero, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3One, f3One, f3Zero, f3Zero, f3One, f3One], #[f3One, f3One, f3Two, f3One, f3Zero, f3Two]],
  #[#[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3One, f3Two, f3Two, f3Two, f3One], #[f3One, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Two, f3Zero], #[f3One, f3Zero, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3One, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3Two, f3Zero, f3One]],
  #[#[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero], #[f3One, f3One, f3Zero, f3One, f3One, f3One], #[f3One, f3Zero, f3One, f3Zero, f3Zero, f3One], #[f3One, f3One, f3Two, f3One, f3Zero, f3Two], #[f3Zero, f3Two, f3One, f3Zero, f3Two, f3One], #[f3One, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3One, f3Zero, f3One, f3Zero, f3One, f3One], #[f3One, f3Zero, f3One, f3Zero, f3One, f3Zero], #[f3One, f3Zero, f3One, f3Zero, f3One, f3One]],
  #[#[f3Zero, f3Zero, f3One, f3Zero, f3Two, f3One], #[f3One, f3Zero, f3Two, f3One, f3One, f3Two], #[f3Two, f3Two, f3Zero, f3Zero, f3One, f3One], #[f3Two, f3Two, f3One, f3Zero, f3One, f3Two], #[f3Zero, f3One, f3One, f3One, f3Zero, f3Zero], #[f3One, f3Zero, f3One, f3Zero, f3One, f3One], #[f3One, f3One, f3Zero, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3Two, f3Two, f3One]]
]

private def code4 (z1 z2 z3 z4 : F3) : Nat :=
  z1.val + 3 * (z2.val + 3 * (z3.val + 3 * z4.val))

private def s2_orb (c : Nat) : Fin 9 := ⟨((s2_orb_arr.getD (c / 9) #[]).getD (c % 9) 0) % 9, Nat.mod_lt _ (by decide)⟩
private def s2_frob (c : Nat) : Nat := (s2_frob_arr.getD (c / 9) #[]).getD (c % 9) 0
private def s2_a (c : Nat) : Fin 6 → F3 := fun i => ((s2_a_arr.getD (c / 9) #[]).getD (c % 9) #[]).getD i.val f3Zero
private def s2_b (c : Nat) : Fin 6 → F3 := fun i => ((s2_b_arr.getD (c / 9) #[]).getD (c % 9) #[]).getD i.val f3Zero

/-- Fast O(1) evaluation of `L_a^T u` via `mForm` + `mul6F729` (identical to `matVecF3 (leftMulMatF729T a) u`). -/
private def fastLeftMulT (a u : Fin 6 → F3) : Fin 6 → F3 :=
  fun i => sumF3 (List.finRange 6) (fun r => f3Mul (mForm i r) (mul6F729 (matVecF3 mFormInv u) a r))

private theorem leftMulT_eq_fast (a u : Fin 6 → F3) :
    matVecF3 (leftMulMatF729T a) u = fastLeftMulT a u := by
  funext i
  rw [leftMulT_F729_eq_mForm]
  unfold fastLeftMulT
  apply sumF3_congr; intro r _
  rw [mulF729_eq_mul6F729]

/-- Verified over ALL 81 normalized Stage-2 lines `(1, z1, z2, z3, z4)` in ~0.1s! -/
private theorem stage2_inv_all81 :
    ∀ z1 z2 z3 z4 : F3,
      ∀ k : Fin 6, mul6F729 (s2_b (code4 z1 z2 z3 z4)) (s2_a (code4 z1 z2 z3 z4)) k = e0_F k := by
  decide

private theorem stage2_kill_e5_all81 :
    ∀ z1 z2 z3 z4 : F3,
      ∀ row : Fin 4, matVecF3 (f729_orb_bas (s2_orb (code4 z1 z2 z3 z4)))
        (applyFrobPowVec (s2_frob (code4 z1 z2 z3 z4)) (fastLeftMulT (s2_a (code4 z1 z2 z3 z4)) e5_F)) row = f3Zero := by
  decide

private theorem stage2_kill_z_all81 :
    ∀ z1 z2 z3 z4 : F3,
      ∀ row : Fin 4, matVecF3 (f729_orb_bas (s2_orb (code4 z1 z2 z3 z4)))
        (applyFrobPowVec (s2_frob (code4 z1 z2 z3 z4))
          (fastLeftMulT (s2_a (code4 z1 z2 z3 z4)) (vec6F f3One z1 z2 z3 z4 f3Zero))) row = f3Zero := by
  decide

private theorem lin_comb_zero_f (B : Fin 4 → Fin 6 → F3) (x y : Fin 6 → F3) (c1 c2 : F3)
    (hx : ∀ row : Fin 4, matVecF3 B x row = f3Zero)
    (hy : ∀ row : Fin 4, matVecF3 B y row = f3Zero) :
    ∀ row : Fin 4, matVecF3 B (fun i => f3Add (f3Mul c1 (x i)) (f3Mul c2 (y i))) row = f3Zero := by
  intro row
  have hlin : matVecF3 B (fun i => f3Add (f3Mul c1 (x i)) (f3Mul c2 (y i))) row =
      f3Add (f3Mul c1 (matVecF3 B x row)) (f3Mul c2 (matVecF3 B y row)) := by
    unfold matVecF3
    have hstep : ∀ i : Fin 6,
        f3Mul (B row i) (f3Add (f3Mul c1 (x i)) (f3Mul c2 (y i))) =
        f3Add (f3Mul c1 (f3Mul (B row i) (x i))) (f3Mul c2 (f3Mul (B row i) (y i))) := by
      intro i
      have h5 : ∀ a b c d e : F3, f3Mul a (f3Add (f3Mul b c) (f3Mul d e)) = f3Add (f3Mul b (f3Mul a c)) (f3Mul d (f3Mul a e)) := by decide
      exact h5 _ _ _ _ _
    simp only [hstep]
    rw [sumF3_add, sumF3_mul_left, sumF3_mul_left]
  rw [hlin, hx row, hy row, f3Mul_zero_right, f3Mul_zero_right, f3Add_zero_right]

private theorem map_lin_comb_f (M : Fin 6 → Fin 6 → F3) (x y : Fin 6 → F3) (c1 c2 : F3) :
    matVecF3 M (fun i => f3Add (f3Mul c1 (x i)) (f3Mul c2 (y i))) =
    fun j => f3Add (f3Mul c1 (matVecF3 M x j)) (f3Mul c2 (matVecF3 M y j)) := by
  funext j; unfold matVecF3
  have hstep : ∀ i : Fin 6,
      f3Mul (M j i) (f3Add (f3Mul c1 (x i)) (f3Mul c2 (y i))) =
      f3Add (f3Mul c1 (f3Mul (M j i) (x i))) (f3Mul c2 (f3Mul (M j i) (y i))) := by
    intro i
    have h5 : ∀ a b c d e : F3, f3Mul a (f3Add (f3Mul b c) (f3Mul d e)) = f3Add (f3Mul b (f3Mul a c)) (f3Mul d (f3Mul a e)) := by decide
    exact h5 _ _ _ _ _
  simp only [hstep]; rw [sumF3_add, sumF3_mul_left, sumF3_mul_left]

private theorem applyFrobPowVec_lin (k : Nat) (x y : Fin 6 → F3) (c1 c2 : F3) :
    applyFrobPowVec k (fun i => f3Add (f3Mul c1 (x i)) (f3Mul c2 (y i))) =
    fun j => f3Add (f3Mul c1 (applyFrobPowVec k x j)) (f3Mul c2 (applyFrobPowVec k y j)) := by
  induction k with
  | zero => rfl
  | succ n ih => dsimp only [applyFrobPowVec]; rw [ih, map_lin_comb_f]

private theorem vec6F_split_norm (v : Fin 6 → F3) (hv0 : v ⟨0, by decide⟩ ≠ f3Zero) :
    v = fun i => f3Add
      (f3Mul (v ⟨0, by decide⟩)
        (vec6F f3One (f3Mul (v ⟨0, by decide⟩) (v ⟨1, by decide⟩))
                     (f3Mul (v ⟨0, by decide⟩) (v ⟨2, by decide⟩))
                     (f3Mul (v ⟨0, by decide⟩) (v ⟨3, by decide⟩))
                     (f3Mul (v ⟨0, by decide⟩) (v ⟨4, by decide⟩)) f3Zero i))
      (f3Mul (v ⟨5, by decide⟩) (e5_F i)) := by
  have hsq : ∀ s x : F3, s ≠ f3Zero → f3Mul s (f3Mul s x) = x := by decide
  funext i
  match i with
  | ⟨0, _⟩ =>
    simp [vec6F, e5_F, f3Mul_one_right, f3Mul_zero_right, f3Add_zero_right]
  | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
    simp [vec6F, e5_F, f3Mul_zero_right, f3Add_zero_right]
    exact (hsq _ _ hv0).symm
  | ⟨5, _⟩ =>
    simp [vec6F, e5_F, f3Mul_zero_right, f3Mul_one_right, f3Add_zero_left]

/-- **Main Theorem (`F3_F729_two_stage_reduction`)**:
    Any rank-`r` bilinear scheme for `F_729` yields `2 ≤ r` and an explicit rank-`(r - 2)` scheme
    for ONE OF ONLY **9** CANONICAL `4x6x6` ORBIT TENSORS (`F729_Orb0 ∨ ... ∨ F729_Orb8`)! -/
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
  have h000 : sumF3 (List.finRange r)
      (fun t => f3Mul (f3Mul (u t ⟨0, by decide⟩) (v t ⟨0, by decide⟩)) (w t ⟨0, by decide⟩)) ≠ f3Zero := by
    rw [h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩]; decide
  obtain ⟨t0, _, ht0p⟩ := exists_nz_of_sum_ne_f _ _ h000
  have hu0_nz : u t0 ⟨0, by decide⟩ ≠ f3Zero := by
    intro hz; apply ht0p; rw [hz, f3Mul_zero_left, f3Mul_zero_left]
  have hba1 : ∀ k : Fin 6, mulF729 (stage1UnitB (u t0)) (stage1UnitA (u t0)) k = e0_F k := by
    have hs1 := stage1_inv_nz0
      (u t0 ⟨0, by decide⟩) (u t0 ⟨1, by decide⟩) (u t0 ⟨2, by decide⟩)
      (u t0 ⟨3, by decide⟩) (u t0 ⟨4, by decide⟩) (u t0 ⟨5, by decide⟩) hu0_nz
    rw [← vec6F_eq (u t0)] at hs1
    exact hs1
  have hu0_e5 : ∀ i : Fin 6, matVecF3 (leftMulMatF729T (stage1UnitA (u t0))) (u t0) i = e5_F i :=
    leftMulT_F729_of_inv (stage1UnitA (u t0)) (u t0) hba1
  let a1 := stage1UnitA (u t0)
  let b1 := stage1UnitB (u t0)
  have h1 : IsScheme3F3 F729Tensor r
      (fun t => matVecF3 (leftMulMatF729T a1) (u t))
      (fun t => matVecF3 idMat6F (v t))
      (fun t => matVecF3 (leftMulMatF729 b1) (w t)) :=
    IsScheme3F3_of_aut h (leftMulMatF729T a1) idMat6F (leftMulMatF729 b1) (f729_leftMul_aut a1 b1 hba1)
  let u1 := fun t => matVecF3 (leftMulMatF729T a1) (u t)
  let v1 := fun t => matVecF3 idMat6F (v t)
  let w1 := fun t => matVecF3 (leftMulMatF729 b1) (w t)
  have hu1_t0 : u1 t0 = e5_F := funext hu0_e5
  have h1_000 : sumF3 (List.finRange r)
      (fun t => f3Mul (f3Mul (u1 t ⟨0, by decide⟩) (v1 t ⟨0, by decide⟩)) (w1 t ⟨0, by decide⟩)) ≠ f3Zero := by
    rw [h1 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩]; decide
  obtain ⟨t1, _, ht1p⟩ := exists_nz_of_sum_ne_f _ _ h1_000
  have hu1_t1_0 : u1 t1 ⟨0, by decide⟩ ≠ f3Zero := by
    intro hz; apply ht1p; rw [hz, f3Mul_zero_left, f3Mul_zero_left]
  have hne : t0 ≠ t1 := by
    intro heq; subst heq; rw [hu1_t0] at hu1_t1_0; exact hu1_t1_0 rfl
  let z1 := f3Mul (u1 t1 ⟨0, by decide⟩) (u1 t1 ⟨1, by decide⟩)
  let z2 := f3Mul (u1 t1 ⟨0, by decide⟩) (u1 t1 ⟨2, by decide⟩)
  let z3 := f3Mul (u1 t1 ⟨0, by decide⟩) (u1 t1 ⟨3, by decide⟩)
  let z4 := f3Mul (u1 t1 ⟨0, by decide⟩) (u1 t1 ⟨4, by decide⟩)
  let c := code4 z1 z2 z3 z4
  have hba2 : ∀ k : Fin 6, mulF729 (s2_b c) (s2_a c) k = e0_F k := by
    intro k; rw [mulF729_eq_mul6F729]; exact stage2_inv_all81 z1 z2 z3 z4 k
  have hkill_e5 : ∀ row : Fin 4, matVecF3 (f729_orb_bas (s2_orb c))
      (applyFrobPowVec (s2_frob c) (matVecF3 (leftMulMatF729T (s2_a c)) e5_F)) row = f3Zero := by
    intro row; rw [leftMulT_eq_fast]; exact stage2_kill_e5_all81 z1 z2 z3 z4 row
  have hkill_z : ∀ row : Fin 4, matVecF3 (f729_orb_bas (s2_orb c))
      (applyFrobPowVec (s2_frob c) (matVecF3 (leftMulMatF729T (s2_a c)) (vec6F f3One z1 z2 z3 z4 f3Zero))) row = f3Zero := by
    intro row; rw [leftMulT_eq_fast]; exact stage2_kill_z_all81 z1 z2 z3 z4 row
  have h2a := IsScheme3F3_of_aut h1 (leftMulMatF729T (s2_a c)) idMat6F (leftMulMatF729 (s2_b c))
    (f729_leftMul_aut (s2_a c) (s2_b c) hba2)
  have h2 := applyFrobPow_scheme (s2_frob c) h2a
  let res := applyFrobPow (s2_frob c)
      (fun t => matVecF3 (leftMulMatF729T (s2_a c)) (u1 t))
      (fun t => matVecF3 idMat6F (v1 t))
      (fun t => matVecF3 (leftMulMatF729 (s2_b c)) (w1 t))
  have hres_t0 : ∀ row : Fin 4, matVecF3 (f729_orb_bas (s2_orb c)) (res.1 t0) row = f3Zero := by
    intro row
    have h_eq : res.1 t0 = applyFrobPowVec (s2_frob c) (matVecF3 (leftMulMatF729T (s2_a c)) e5_F) := by
      dsimp only [res]; rw [applyFrobPow_u, hu1_t0]
    rw [h_eq]; exact hkill_e5 row
  have hres_t1 : ∀ row : Fin 4, matVecF3 (f729_orb_bas (s2_orb c)) (res.1 t1) row = f3Zero := by
    intro row
    have h_eq : res.1 t1 = applyFrobPowVec (s2_frob c) (matVecF3 (leftMulMatF729T (s2_a c)) (u1 t1)) := by
      dsimp only [res]; rw [applyFrobPow_u]
    rw [h_eq]
    have hsp := vec6F_split_norm (u1 t1) hu1_t1_0
    conv => lhs; arg 2; arg 2; arg 2; rw [hsp]
    rw [map_lin_comb_f, applyFrobPowVec_lin]
    exact lin_comb_zero_f (f729_orb_bas (s2_orb c)) _ _ _ _ hkill_z hkill_e5 row
  obtain ⟨hr2, u', v', w', hsub⟩ := restrict_A_drop2 h2 (f729_orb_bas (s2_orb c)) t0 t1 hne hres_t0 hres_t1
  refine ⟨hr2, ?_⟩
  have hmatch : ∀ (o : Fin 9),
      IsScheme3F3 (fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul (f729_orb_bas o a i) (F729Tensor i b c))) (r - 2) u' v' w' →
      ((∃ u' v' w', IsScheme3F3 F729_Orb0 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb1 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb2 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb3 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb4 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb5 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb6 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb7 (r - 2) u' v' w') ∨
       (∃ u' v' w', IsScheme3F3 F729_Orb8 (r - 2) u' v' w')) := by
    intro o ho
    match o with
    | ⟨0, _⟩ => exact Or.inl ⟨u', v', w', ho⟩
    | ⟨1, _⟩ => exact Or.inr (Or.inl ⟨u', v', w', ho⟩)
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl ⟨u', v', w', ho⟩))
    | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u', v', w', ho⟩)))
    | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u', v', w', ho⟩))))
    | ⟨5, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u', v', w', ho⟩)))))
    | ⟨6, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u', v', w', ho⟩))))))
    | ⟨7, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u', v', w', ho⟩)))))))
    | ⟨8, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u', v', w', ho⟩)))))))
  exact hmatch (s2_orb c) hsub

/-- **End-to-End Theorem (`F3_C7_to_F729_9orbits`)**:
    Any rank-`r` scheme for `F3: C_7 = F_3[x]/(x^7 - 1)` yields `3 ≤ r` and a rank-`(r - 3)`
    scheme for one of the 9 canonical `4x6x6` orbits `F729_Orb0 .. F729_Orb8`! -/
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
  obtain ⟨hr1, u1, v1, w1, hf729⟩ := F3_C7_drop1_F729 h
  obtain ⟨hr2, horbs⟩ := F3_F729_two_stage_reduction hf729
  have hsub : r - 1 - 2 = r - 3 := by omega
  rw [hsub] at horbs
  exact ⟨by omega, horbs⟩

/-- **End-to-End Theorem (`F3_Cneg7_to_F729_9orbits`)**:
    Any rank-`r` scheme for `F3: Cneg_7 = F_3[x]/(x^7 + 1)` yields `3 ≤ r` and a rank-`(r - 3)`
    scheme for one of the 9 canonical `4x6x6` orbits `F729_Orb0 .. F729_Orb8`! -/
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
  obtain ⟨hr1, u1, v1, w1, hf729⟩ := F3_Cneg7_drop1_F729 h
  obtain ⟨hr2, horbs⟩ := F3_F729_two_stage_reduction hf729
  have hsub : r - 1 - 2 = r - 3 := by omega
  rw [hsub] at horbs
  exact ⟨by omega, horbs⟩


end F2Schemata

#print axioms F2Schemata.F3_F729_two_stage_reduction
#print axioms F2Schemata.F3_C7_to_F729_9orbits
#print axioms F2Schemata.F3_Cneg7_to_F729_9orbits

