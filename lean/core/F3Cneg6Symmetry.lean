import Spec
import F3Meaning
import F3AlgebraCascade

/-!
# Pure Lean 4.36.0 Stage-1 (648-Unit) & Stage-2 (288-Isotopy -> 4-Orbit) Reduction for `F3: Cneg6`

Zero Mathlib, zero `sorry`, zero `native_decide`, pure axioms `[propext, Quot.sound]`.
Proves in the Lean 4.36.0 kernel:
1. **`F3_Cneg6_stage1_collapse`**: Any rank-`r` scheme for `F3: Cneg6 = F_3[x]/(x^6+1)` (`6x6x6`)
   yields `1 ≤ r` and an explicit rank-`(r - 1)` scheme for the SINGLE canonical `5x6x6` tensor
   `Cneg6_T5` (`a_5 = 0`), using the exact closed-form unit inverse in `A^x` (`|A^x| = 648`).
2. **`F3_Cneg6_stage2_collapse`**: Any rank-`r` scheme for `Cneg6_T5` (`5x6x6`) yields `1 ≤ r`
   and an explicit rank-`(r - 1)` scheme for ONE OF ONLY **4** CANONICAL `4x6x6` ORBIT TENSORS
   (`Cneg6_Orb0 ∨ Cneg6_Orb1 ∨ Cneg6_Orb2 ∨ Cneg6_Orb3`), using `2` verified generators of the
   order-288 stabilizer `H = Stab(V_5)`.
3. **`F3_Cneg6_two_stage_reduction`**: Composes Stage 1 and Stage 2 directly:
   any rank-`r` scheme for `PolyNegCycF3 6` yields `2 ≤ r` and a rank-`(r - 2)` scheme for one of
   the 4 canonical `4x6x6` tensors `Cneg6_Orb0 .. Cneg6_Orb3`.
-/

namespace F2Schemata

/-- Canonical Stage-1 restriction `Cneg6_T5 = PolyNegCycF3 6|_{a_5 = 0}` (`5x6x6`). -/
def Cneg6_T5 : Fin 5 → Fin 6 → Fin 6 → F3 :=
  fun i j k => PolyNegCycF3 6 ⟨i.val, by omega⟩ j k

private def idMat6 (i j : Fin 6) : F3 := if i = j then f3One else f3Zero

private def incl56 (i : Fin 5) (j : Fin 6) : F3 := if i.val = j.val then f3One else f3Zero

private def skipIdxC {r : Nat} (t0 : Fin r) (s : Fin (r - 1)) : Fin r :=
  ⟨if s.val < t0.val then s.val else s.val + 1, by
    have ht := t0.isLt; have hs := s.isLt
    split <;> omega⟩

private theorem sumF3_append_c {α : Type} (l1 l2 : List α) (g : α → F3) :
    sumF3 (l1 ++ l2) g = f3Add (sumF3 l1 g) (sumF3 l2 g) := by
  induction l1 with
  | nil =>
    change sumF3 l2 g = f3Add f3Zero (sumF3 l2 g)
    exact (f3Add_zero_left _).symm
  | cons a t ih => simp only [List.cons_append, sumF3, ih, f3Add_assoc]

private theorem sumF3_map_c {α β : Type} (l : List α) (h : α → β) (g : β → F3) :
    sumF3 (l.map h) g = sumF3 l (fun x => g (h x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumF3, ih]

private theorem sumF3_finRange_eq_c {a b : Nat} (he : a = b) (f : Fin b → F3) :
    sumF3 (List.finRange a) (fun idx => f ⟨idx.val, by omega⟩) = sumF3 (List.finRange b) f := by
  subst he; rfl

private theorem sumF3_finRange_skip_c {r : Nat} (t0 : Fin r) (f : Fin r → F3) (h0 : f t0 = f3Zero) :
    sumF3 (List.finRange r) f = sumF3 (List.finRange (r - 1)) (fun s => f (skipIdxC t0 s)) := by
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
        rw [hfin1, sumF3_append_c, sumF3_map_c]
        by_cases htk : t0.val = k
        · have hlast : sumF3 [⟨k, by omega⟩] (fun x : Fin (k + 1) => f ⟨x.val, by omega⟩) = f3Zero := by
            change f3Add (f ⟨k, by omega⟩) f3Zero = f3Zero
            have heq : (⟨k, by omega⟩ : Fin r) = t0 := Fin.ext htk.symm
            rw [heq, h0, f3Add_zero_right]
          rw [hlast, f3Add_zero_right]
          have hsub : k = k + 1 - 1 := by omega
          rw [← sumF3_finRange_eq_c hsub]
          apply sumF3_congr; intro s _
          have hs : s.val < t0.val := by have := s.isLt; omega
          simp only [hs, ↓reduceIte]
        · have htk_lt : t0.val < k := by omega
          have ihk := ih hk
          simp only [htk_lt, ↓reduceDIte] at ihk
          rw [ihk]
          have hsub2 : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [← sumF3_finRange_eq_c hsub2.symm]
          have hfin2 : List.finRange ((k - 1) + 1) =
              (List.finRange (k - 1)).map (fun x : Fin (k - 1) => (⟨x.val, by omega⟩ : Fin ((k - 1) + 1))) ++ [⟨k - 1, by omega⟩] := by
            rw [List.finRange_succ_last]; rfl
          rw [hfin2, sumF3_append_c, sumF3_map_c]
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

private theorem exists_nz_of_sum_ne {α : Type} (l : List α) (f : α → F3)
    (h : sumF3 l f ≠ f3Zero) : ∃ x ∈ l, f x ≠ f3Zero := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    by_cases ha : f a = f3Zero
    · simp only [sumF3, ha, f3Add_zero_left] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, by simp [hx], hfx⟩
    · exact ⟨a, by simp, ha⟩

/-- Generic kernel restriction rank drop: if `u t0` vanishes on the rows of `B` (`matVecF3 B (u t0) = 0`),
    then transforming mode A by `B` kills term `t0` and yields a rank-`(r - 1)` scheme! -/
private theorem restrict_A_drop1 {na na' nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin na → F3} {v : Fin r → Fin nb → F3} {w : Fin r → Fin nc → F3}
    (h : IsScheme3F3 T r u v w)
    (B : Fin na' → Fin na → F3)
    (t0 : Fin r)
    (hkill : ∀ a : Fin na', matVecF3 B (u t0) a = f3Zero) :
    1 ≤ r ∧ ∃ (u' : Fin (r - 1) → Fin na' → F3)
              (v' : Fin (r - 1) → Fin nb → F3)
              (w' : Fin (r - 1) → Fin nc → F3),
      IsScheme3F3 (fun a b c => sumF3 (List.finRange na) (fun i => f3Mul (B a i) (T i b c))) (r - 1) u' v' w' := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun hr0 => by subst hr0; exact Fin.elim0 t0)
  refine ⟨hr1,
    (fun s => matVecF3 B (u (skipIdxC t0 s))),
    (fun s => v (skipIdxC t0 s)),
    (fun s => w (skipIdxC t0 s)), ?_⟩
  intro a b c
  have hfull : sumF3 (List.finRange r)
      (fun t => f3Mul (f3Mul (matVecF3 B (u t) a) (v t b)) (w t c)) =
      sumF3 (List.finRange na) (fun i => f3Mul (B a i) (T i b c)) := by
    have hstep : ∀ i : Fin na,
        f3Mul (B a i) (T i b c) =
        sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (f3Mul (B a i) (u t i)) (v t b)) (w t c)) := by
      intro i
      rw [← h i b c, sumF3_mul_left]
      apply sumF3_congr; intro t _
      have ha3 : ∀ x y z q : F3, f3Mul x (f3Mul (f3Mul y z) q) = f3Mul (f3Mul (f3Mul x y) z) q := by decide
      exact ha3 (B a i) (u t i) (v t b) (w t c)
    simp only [hstep]
    rw [sumF3_comm (List.finRange na) (List.finRange r)]
    apply sumF3_congr; intro t _
    unfold matVecF3
    rw [sumF3_mul_right, sumF3_mul_right]
  dsimp only
  rw [← hfull]
  symm
  apply sumF3_finRange_skip_c t0
  rw [hkill a, f3Mul_zero_left, f3Mul_zero_left]

/-! ### Stage 1: Exact 648-Unit Collapse of `F3: Cneg6` (`6x6x6`) to Single Canonical `Cneg6_T5` (`5x6x6`) -/

/-- Multiplication in `A = F_3[x]/(x^6 + 1)`. -/
def mulCneg6 (a b : Fin 6 → F3) : Fin 6 → F3 :=
  fun k => sumF3 (List.finRange 6) (fun i => sumF3 (List.finRange 6) (fun j =>
    f3Mul (f3Mul (a i) (b j)) (PolyNegCycF3 6 i j k)))

/-- Left-multiplication matrix `L_a`: `(L_a)_k_j = (a * x^j)_k`. -/
def leftMulMat6 (a : Fin 6 → F3) : Fin 6 → Fin 6 → F3 :=
  fun k j => sumF3 (List.finRange 6) (fun i => f3Mul (a i) (PolyNegCycF3 6 i j k))

/-- Transpose `(L_a)^T`: acts on functionals `u -> L_a^T u`. -/
def leftMulMat6T (a : Fin 6 → F3) : Fin 6 → Fin 6 → F3 :=
  fun i' i => leftMulMat6 a i i'

private def e0_6 : Fin 6 → F3 := fun i => if i.val = 0 then f3One else f3Zero

/-- Closed-form inverse in `A = F_3[x]/(x^6+1) ≅ F_9[y]/(y^3)` for every unit `c`! -/
def invCneg6 (c : Fin 6 → F3) : Fin 6 → F3 :=
  let a0 := f3Add (c ⟨0, by decide⟩) (f3Add (f3Mul f3Two (c ⟨2, by decide⟩)) (c ⟨4, by decide⟩))
  let a1 := f3Add (c ⟨1, by decide⟩) (f3Add (f3Mul f3Two (c ⟨3, by decide⟩)) (c ⟨5, by decide⟩))
  let norm := f3Add (f3Mul a0 a0) (f3Mul a1 a1)
  let ainv : Fin 6 → F3 := fun i =>
    if i.val = 0 then f3Mul norm a0
    else if i.val = 1 then f3Mul norm (f3Neg a1)
    else f3Zero
  let ac := mulCneg6 ainv c
  let r : Fin 6 → F3 := fun i =>
    if i.val = 0 then f3Add f3One (f3Neg (ac i)) else f3Neg (ac i)
  let r2 := mulCneg6 r r
  let oneRR2 : Fin 6 → F3 := fun i =>
    f3Add (if i.val = 0 then f3One else f3Zero) (f3Add (r i) (r2 i))
  mulCneg6 ainv oneRR2

/-- Reverse functional `u -> c(u)` such that `(c(u) * x^i)_5 = u_i`. -/
def rev6 (u : Fin 6 → F3) : Fin 6 → F3 :=
  fun i => u ⟨5 - i.val, by omega⟩

private def y2_6 : Fin 6 → F3 :=
  fun i => if i.val = 0 ∨ i.val = 4 then f3One else if i.val = 2 then f3Two else f3Zero

/-- Basis associativity of `PolyNegCycF3 6` (1,296 cases, instant pure kernel `decide`!). -/
private theorem cneg6_assoc_basis : ∀ (p q r k : Fin 6),
    sumF3 (List.finRange 6) (fun m => f3Mul (PolyNegCycF3 6 p q m) (PolyNegCycF3 6 m r k)) =
    sumF3 (List.finRange 6) (fun m => f3Mul (PolyNegCycF3 6 p m k) (PolyNegCycF3 6 q r m)) := by decide

/-- Basis unit law: `e0 * x^j = x^j`. -/
private theorem cneg6_unit_basis : ∀ (i k : Fin 6),
    sumF3 (List.finRange 6) (fun m => f3Mul (e0_6 m) (PolyNegCycF3 6 m i k)) =
      (if i = k then f3One else f3Zero) := by decide

private theorem cneg6_mul_id_basis : ∀ (j k : Fin 6),
    sumF3 (List.finRange 6) (fun m => f3Mul (if j = m then f3One else f3Zero) (PolyNegCycF3 6 j m k)) =
      PolyNegCycF3 6 j j k := by decide

private theorem f3Add_zero_r : ∀ x : F3, f3Add x 0 = x := by decide

private theorem cneg6_inner_assoc (i' j' k' p q : Fin 6) :
    sumF3 (List.finRange 6) (fun i => sumF3 (List.finRange 6) (fun k =>
      f3Mul (f3Mul (PolyNegCycF3 6 p i' i) (PolyNegCycF3 6 q k k')) (PolyNegCycF3 6 i j' k))) =
    sumF3 (List.finRange 6) (fun s => f3Mul (PolyNegCycF3 6 q p s)
      (sumF3 (List.finRange 6) (fun m => f3Mul (PolyNegCycF3 6 s m k') (PolyNegCycF3 6 i' j' m)))) := by
  rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
  have step1 : ∀ k : Fin 6,
      sumF3 (List.finRange 6) (fun i =>
        f3Mul (f3Mul (PolyNegCycF3 6 p i' i) (PolyNegCycF3 6 q k k')) (PolyNegCycF3 6 i j' k)) =
      sumF3 (List.finRange 6) (fun m =>
        f3Mul (PolyNegCycF3 6 i' j' m) (f3Mul (PolyNegCycF3 6 q k k') (PolyNegCycF3 6 p m k))) := by
    intro k
    have hpull : sumF3 (List.finRange 6) (fun i =>
        f3Mul (f3Mul (PolyNegCycF3 6 p i' i) (PolyNegCycF3 6 q k k')) (PolyNegCycF3 6 i j' k)) =
        f3Mul (PolyNegCycF3 6 q k k') (sumF3 (List.finRange 6) (fun i =>
          f3Mul (PolyNegCycF3 6 p i' i) (PolyNegCycF3 6 i j' k))) := by
      rw [sumF3_mul_left]
      apply sumF3_congr; intro i _
      have h3 : ∀ x y z : F3, f3Mul (f3Mul x y) z = f3Mul y (f3Mul x z) := by decide
      exact h3 _ _ _
    rw [hpull, cneg6_assoc_basis p i' j' k, sumF3_mul_left]
    apply sumF3_congr; intro m _
    have h3 : ∀ x y z : F3, f3Mul x (f3Mul y z) = f3Mul z (f3Mul x y) := by decide
    exact h3 _ _ _
  simp only [step1]
  rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
  have step2 : ∀ m : Fin 6,
      sumF3 (List.finRange 6) (fun k =>
        f3Mul (PolyNegCycF3 6 i' j' m) (f3Mul (PolyNegCycF3 6 q k k') (PolyNegCycF3 6 p m k))) =
      sumF3 (List.finRange 6) (fun s =>
        f3Mul (PolyNegCycF3 6 q p s) (f3Mul (PolyNegCycF3 6 s m k') (PolyNegCycF3 6 i' j' m))) := by
    intro m
    rw [← sumF3_mul_left]
    have hcomm : sumF3 (List.finRange 6) (fun k => f3Mul (PolyNegCycF3 6 q k k') (PolyNegCycF3 6 p m k)) =
        sumF3 (List.finRange 6) (fun s => f3Mul (PolyNegCycF3 6 q p s) (PolyNegCycF3 6 s m k')) :=
      (cneg6_assoc_basis q p m k').symm
    rw [hcomm, sumF3_mul_left]
    apply sumF3_congr; intro s _
    have h3 : ∀ x y z : F3, f3Mul x (f3Mul y z) = f3Mul y (f3Mul z x) := by decide
    exact h3 _ _ _
  simp only [step2]
  rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
  apply sumF3_congr; intro s _
  rw [← sumF3_mul_left]

/-- Exact isotopy: if `mulCneg6 b a = e0_6`, then `(L_a^T, I, L_b)` preserves `PolyNegCycF3 6`! -/
theorem cneg6_leftMul_aut (a b : Fin 6 → F3) (hba : ∀ k, mulCneg6 b a k = e0_6 k) :
    ∀ i' j' k', transformTensorF3 (PolyNegCycF3 6) (leftMulMat6T a) idMat6 (leftMulMat6 b) i' j' k' =
      PolyNegCycF3 6 i' j' k' := by
  intro i' j' k'
  unfold transformTensorF3 idMat6 leftMulMat6T leftMulMat6
  -- Simplify sum over j using idMat6 j' j
  have hid : ∀ (f : Fin 6 → F3),
      sumF3 (List.finRange 6) (fun j => f3Mul (if j' = j then f3One else f3Zero) (f j)) = f j' := by
    intro f
    have h6 : List.finRange 6 = [⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩] := rfl
    rw [h6]; match j' with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
      simp [sumF3, f3Mul_one_left, f3Mul_zero_left, f3Add_zero_left, f3Add_zero_right, f3Add_zero_r]
  have step_j : ∀ i,
      sumF3 (List.finRange 6) (fun j => sumF3 (List.finRange 6) (fun k =>
        f3Mul (f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (PolyNegCycF3 6 p i' i)))
                             (if j' = j then f3One else f3Zero))
                     (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (PolyNegCycF3 6 q k k'))))
              (PolyNegCycF3 6 i j k))) =
      sumF3 (List.finRange 6) (fun k =>
        f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (PolyNegCycF3 6 p i' i)))
                     (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (PolyNegCycF3 6 q k k'))))
              (PolyNegCycF3 6 i j' k)) := by
    intro i
    have hf : ∀ j, sumF3 (List.finRange 6) (fun k =>
        f3Mul (f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (PolyNegCycF3 6 p i' i)))
                             (if j' = j then f3One else f3Zero))
                     (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (PolyNegCycF3 6 q k k'))))
              (PolyNegCycF3 6 i j k)) =
        f3Mul (if j' = j then f3One else f3Zero) (sumF3 (List.finRange 6) (fun k =>
          f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (PolyNegCycF3 6 p i' i)))
                       (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (PolyNegCycF3 6 q k k'))))
                (PolyNegCycF3 6 i j k))) := by
      intro j
      rw [sumF3_mul_left]
      apply sumF3_congr; intro k _
      have h4 : ∀ x y z t : F3, f3Mul (f3Mul (f3Mul x y) z) t = f3Mul y (f3Mul (f3Mul x z) t) := by decide
      exact h4 _ _ _ _
    simp only [hf]
    exact hid _
  simp only [step_j]
  have hexp :
      sumF3 (List.finRange 6) (fun i => sumF3 (List.finRange 6) (fun k =>
        f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (PolyNegCycF3 6 p i' i)))
                     (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (PolyNegCycF3 6 q k k'))))
              (PolyNegCycF3 6 i j' k))) =
      sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun q =>
        f3Mul (f3Mul (b q) (a p))
          (sumF3 (List.finRange 6) (fun i => sumF3 (List.finRange 6) (fun k =>
            f3Mul (f3Mul (PolyNegCycF3 6 p i' i) (PolyNegCycF3 6 q k k')) (PolyNegCycF3 6 i j' k)))))) := by
    have h1 : ∀ i k,
        f3Mul (f3Mul (sumF3 (List.finRange 6) (fun p => f3Mul (a p) (PolyNegCycF3 6 p i' i)))
                     (sumF3 (List.finRange 6) (fun q => f3Mul (b q) (PolyNegCycF3 6 q k k'))))
              (PolyNegCycF3 6 i j' k) =
        sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun q =>
          f3Mul (f3Mul (b q) (a p)) (f3Mul (f3Mul (PolyNegCycF3 6 p i' i) (PolyNegCycF3 6 q k k')) (PolyNegCycF3 6 i j' k)))) := by
      intro i k
      rw [sumF3_mul2, sumF3_mul_right]
      apply sumF3_congr; intro p _
      rw [sumF3_mul_right]
      apply sumF3_congr; intro q _
      have h5 : ∀ x1 x2 x3 x4 x5 : F3,
          f3Mul (f3Mul (f3Mul x1 x2) (f3Mul x3 x4)) x5 = f3Mul (f3Mul x3 x1) (f3Mul (f3Mul x2 x4) x5) := by decide
      exact h5 _ _ _ _ _
    simp only [h1]
    have swA : ∀ i,
        sumF3 (List.finRange 6) (fun k => sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun q =>
          f3Mul (f3Mul (b q) (a p)) (f3Mul (f3Mul (PolyNegCycF3 6 p i' i) (PolyNegCycF3 6 q k k')) (PolyNegCycF3 6 i j' k))))) =
        sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun q => sumF3 (List.finRange 6) (fun k =>
          f3Mul (f3Mul (b q) (a p)) (f3Mul (f3Mul (PolyNegCycF3 6 p i' i) (PolyNegCycF3 6 q k k')) (PolyNegCycF3 6 i j' k))))) := by
      intro i
      rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
      apply sumF3_congr; intro p _
      exact sumF3_comm (List.finRange 6) (List.finRange 6) _
    simp only [swA]
    rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
    apply sumF3_congr; intro p _
    rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
    apply sumF3_congr; intro q _
    rw [sumF3_mul_left]
    apply sumF3_congr; intro i _
    exact (sumF3_mul_left _ _ _).symm
  rw [hexp]
  simp only [cneg6_inner_assoc]
  have hmul_s : ∀ p q,
      f3Mul (f3Mul (b q) (a p))
        (sumF3 (List.finRange 6) (fun s => f3Mul (PolyNegCycF3 6 q p s)
          (sumF3 (List.finRange 6) (fun m => f3Mul (PolyNegCycF3 6 s m k') (PolyNegCycF3 6 i' j' m))))) =
      sumF3 (List.finRange 6) (fun s => f3Mul (f3Mul (f3Mul (b q) (a p)) (PolyNegCycF3 6 q p s))
        (sumF3 (List.finRange 6) (fun m => f3Mul (PolyNegCycF3 6 s m k') (PolyNegCycF3 6 i' j' m)))) := by
    intro p q
    rw [sumF3_mul_left]
    apply sumF3_congr; intro s _
    exact (f3Mul_assoc _ _ _).symm
  simp only [hmul_s]
  have swB : ∀ p,
      sumF3 (List.finRange 6) (fun q => sumF3 (List.finRange 6) (fun s =>
        f3Mul (f3Mul (f3Mul (b q) (a p)) (PolyNegCycF3 6 q p s))
          (sumF3 (List.finRange 6) (fun m => f3Mul (PolyNegCycF3 6 s m k') (PolyNegCycF3 6 i' j' m))))) =
      sumF3 (List.finRange 6) (fun s => sumF3 (List.finRange 6) (fun q =>
        f3Mul (f3Mul (f3Mul (b q) (a p)) (PolyNegCycF3 6 q p s))
          (sumF3 (List.finRange 6) (fun m => f3Mul (PolyNegCycF3 6 s m k') (PolyNegCycF3 6 i' j' m))))) :=
    fun p => sumF3_comm (List.finRange 6) (List.finRange 6) _
  simp only [swB]
  rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
  have hcollapse : ∀ s : Fin 6,
      sumF3 (List.finRange 6) (fun p => sumF3 (List.finRange 6) (fun q =>
        f3Mul (f3Mul (f3Mul (b q) (a p)) (PolyNegCycF3 6 q p s))
          (sumF3 (List.finRange 6) (fun m => f3Mul (PolyNegCycF3 6 s m k') (PolyNegCycF3 6 i' j' m))))) =
      f3Mul (e0_6 s) (sumF3 (List.finRange 6) (fun m => f3Mul (PolyNegCycF3 6 s m k') (PolyNegCycF3 6 i' j' m))) := by
    intro s
    rw [← hba s]
    unfold mulCneg6
    rw [sumF3_comm (List.finRange 6) (List.finRange 6)]
    rw [sumF3_mul_right]
    apply sumF3_congr; intro p _
    rw [sumF3_mul_right]
  simp only [hcollapse]
  -- Evaluate sum over s with e0_6 s!
  have hfin : ∀ (i0 j0 k0 : Fin 6),
      sumF3 (List.finRange 6) (fun s => f3Mul (e0_6 s)
        (sumF3 (List.finRange 6) (fun m => f3Mul (PolyNegCycF3 6 s m k0) (PolyNegCycF3 6 i0 j0 m)))) =
      PolyNegCycF3 6 i0 j0 k0 := by decide
  exact hfin i' j' k'

/-- Closed-form inverse + dual functional annihilation verified over ALL 729 vectors in `F_3^6`
    (pure kernel `decide`, ~0.1s!): whenever `dotF3 u y2_6 ≠ 0`, `a = inv6F (rev6 u)` satisfies
    BOTH `mulCneg6 (rev6 u) a = e0_6` AND `(L_a^T u)_i = 0` for all `i < 5`! -/
private def vecOfTuple6 (x0 x1 x2 x3 x4 x5 : F3) : Fin 6 → F3 :=
  fun i => match i.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5

/-- Fast O(1) polynomial multiplication in `F_3[x]/(x^6+1)` written directly via `f3Add`/`f3Mul`. -/
private def add6F (x0 x1 x2 x3 x4 x5 : F3) : F3 :=
  f3Add x0 (f3Add x1 (f3Add x2 (f3Add x3 (f3Add x4 x5))))

private theorem add6F_rev : ∀ x0 x1 x2 x3 x4 x5 : F3,
    add6F x0 x1 x2 x3 x4 x5 = add6F x5 x4 x3 x2 x1 x0 := by decide

private theorem eq_add6F {x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : F3}
    (h0 : x0 = y0) (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) (h4 : x4 = y4) (h5 : x5 = y5) :
    f3Add x0 (f3Add x1 (f3Add x2 (f3Add x3 (f3Add x4 x5)))) =
    add6F y0 y1 y2 y3 y4 y5 := by
  subst h0 h1 h2 h3 h4 h5; rfl

private theorem f3Mul_two_swap : ∀ x y : F3, f3Mul (f3Mul x f3Two) y = f3Mul (f3Mul y x) f3Two := by decide
private theorem f3Mul_comm_c : ∀ x y : F3, f3Mul x y = f3Mul y x := by decide

private def mul6F (a b : Fin 6 → F3) : Fin 6 → F3 :=
  let a0 := a ⟨0,by decide⟩; let a1 := a ⟨1,by decide⟩; let a2 := a ⟨2,by decide⟩
  let a3 := a ⟨3,by decide⟩; let a4 := a ⟨4,by decide⟩; let a5 := a ⟨5,by decide⟩
  let b0 := b ⟨0,by decide⟩; let b1 := b ⟨1,by decide⟩; let b2 := b ⟨2,by decide⟩
  let b3 := b ⟨3,by decide⟩; let b4 := b ⟨4,by decide⟩; let b5 := b ⟨5,by decide⟩
  let c0 := add6F (f3Mul a0 b0) (f3Mul (f3Mul a1 b5) f3Two) (f3Mul (f3Mul a2 b4) f3Two)
                  (f3Mul (f3Mul a3 b3) f3Two) (f3Mul (f3Mul a4 b2) f3Two) (f3Mul (f3Mul a5 b1) f3Two)
  let c1 := add6F (f3Mul a0 b1) (f3Mul a1 b0) (f3Mul (f3Mul a2 b5) f3Two)
                  (f3Mul (f3Mul a3 b4) f3Two) (f3Mul (f3Mul a4 b3) f3Two) (f3Mul (f3Mul a5 b2) f3Two)
  let c2 := add6F (f3Mul a0 b2) (f3Mul a1 b1) (f3Mul a2 b0)
                  (f3Mul (f3Mul a3 b5) f3Two) (f3Mul (f3Mul a4 b4) f3Two) (f3Mul (f3Mul a5 b3) f3Two)
  let c3 := add6F (f3Mul a0 b3) (f3Mul a1 b2) (f3Mul a2 b1)
                  (f3Mul a3 b0) (f3Mul (f3Mul a4 b5) f3Two) (f3Mul (f3Mul a5 b4) f3Two)
  let c4 := add6F (f3Mul a0 b4) (f3Mul a1 b3) (f3Mul a2 b2)
                  (f3Mul a3 b1) (f3Mul a4 b0) (f3Mul (f3Mul a5 b5) f3Two)
  let c5 := add6F (f3Mul a0 b5) (f3Mul a1 b4) (f3Mul a2 b3)
                  (f3Mul a3 b2) (f3Mul a4 b1) (f3Mul a5 b0)
  vecOfTuple6 c0 c1 c2 c3 c4 c5

private theorem mulCneg6_eq_mul6F (a b : Fin 6 → F3) (k : Fin 6) : mulCneg6 a b k = mul6F a b k := by
  unfold mulCneg6 mul6F add6F vecOfTuple6
  have h6 : List.finRange 6 = [⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩] := rfl
  rw [h6]
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
    simp [sumF3, PolyNegCycF3, f3Mul_zero_right, f3Mul_one_right, f3Add_zero_left, f3Add_zero_right, f3Add_zero_r]

private def inv6F (c : Fin 6 → F3) : Fin 6 → F3 :=
  let a0 := f3Add (c ⟨0, by decide⟩) (f3Add (f3Mul f3Two (c ⟨2, by decide⟩)) (c ⟨4, by decide⟩))
  let a1 := f3Add (c ⟨1, by decide⟩) (f3Add (f3Mul f3Two (c ⟨3, by decide⟩)) (c ⟨5, by decide⟩))
  let norm := f3Add (f3Mul a0 a0) (f3Mul a1 a1)
  let ainv : Fin 6 → F3 := vecOfTuple6 (f3Mul norm a0) (f3Mul norm (f3Neg a1)) f3Zero f3Zero f3Zero f3Zero
  let ac := mul6F ainv c
  let r : Fin 6 → F3 := vecOfTuple6 (f3Add f3One (f3Neg (ac ⟨0,by decide⟩))) (f3Neg (ac ⟨1,by decide⟩))
      (f3Neg (ac ⟨2,by decide⟩)) (f3Neg (ac ⟨3,by decide⟩)) (f3Neg (ac ⟨4,by decide⟩)) (f3Neg (ac ⟨5,by decide⟩))
  let r2 := mul6F r r
  let oneRR2 : Fin 6 → F3 := vecOfTuple6
      (f3Add f3One (f3Add (r ⟨0,by decide⟩) (r2 ⟨0,by decide⟩)))
      (f3Add (r ⟨1,by decide⟩) (r2 ⟨1,by decide⟩))
      (f3Add (r ⟨2,by decide⟩) (r2 ⟨2,by decide⟩))
      (f3Add (r ⟨3,by decide⟩) (r2 ⟨3,by decide⟩))
      (f3Add (r ⟨4,by decide⟩) (r2 ⟨4,by decide⟩))
      (f3Add (r ⟨5,by decide⟩) (r2 ⟨5,by decide⟩))
  mul6F ainv oneRR2

private theorem leftMulT_rev_eq_mul6F (a u : Fin 6 → F3) (i : Fin 6) :
    matVecF3 (leftMulMat6T a) u i = mul6F (rev6 u) a ⟨5 - i.val, by omega⟩ := by
  unfold matVecF3 leftMulMat6T leftMulMat6 rev6 mul6F vecOfTuple6
  have h6 : List.finRange 6 = [⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩] := rfl
  rw [h6]
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
    simp [sumF3, PolyNegCycF3, f3Mul_zero_right, f3Mul_one_right, f3Add_zero_left, f3Add_zero_right, f3Add_zero_r]
    rw [add6F_rev]
    apply eq_add6F <;> first | exact f3Mul_comm_c _ _ | exact f3Mul_two_swap _ _

private theorem inv6F_correct_all :
    ∀ x0 x1 x2 x3 x4 x5 : F3,
      dotF3 (vecOfTuple6 x0 x1 x2 x3 x4 x5) y2_6 ≠ f3Zero →
      ∀ k : Fin 6, mul6F (rev6 (vecOfTuple6 x0 x1 x2 x3 x4 x5)) (inv6F (rev6 (vecOfTuple6 x0 x1 x2 x3 x4 x5))) k = e0_6 k := by
  decide

private theorem invCneg6_correct_all :
    ∀ x0 x1 x2 x3 x4 x5 : F3,
      dotF3 (vecOfTuple6 x0 x1 x2 x3 x4 x5) y2_6 ≠ f3Zero →
      (∀ k : Fin 6, mulCneg6 (rev6 (vecOfTuple6 x0 x1 x2 x3 x4 x5)) (inv6F (rev6 (vecOfTuple6 x0 x1 x2 x3 x4 x5))) k = e0_6 k) ∧
      (∀ i : Fin 5, matVecF3 (leftMulMat6T (inv6F (rev6 (vecOfTuple6 x0 x1 x2 x3 x4 x5)))) (vecOfTuple6 x0 x1 x2 x3 x4 x5) ⟨i.val, by omega⟩ = f3Zero) := by
  intro x0 x1 x2 x3 x4 x5 hu
  have h1 := inv6F_correct_all x0 x1 x2 x3 x4 x5 hu
  constructor
  · intro k; rw [mulCneg6_eq_mul6F]; exact h1 k
  · intro i
    rw [leftMulT_rev_eq_mul6F, h1 ⟨5 - i.val, by omega⟩]
    unfold e0_6
    have hne : 5 - i.val ≠ 0 := by omega
    simp [hne]

private theorem vecOfTuple6_eq (u : Fin 6 → F3) :
    u = vecOfTuple6 (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) (u ⟨2, by decide⟩)
                    (u ⟨3, by decide⟩) (u ⟨4, by decide⟩) (u ⟨5, by decide⟩) := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

/-- **Stage-1 Theorem (`F3_Cneg6_stage1_collapse`)**:
    Any rank-`r` bilinear scheme for `F3: Cneg6 = F_3[x]/(x^6 + 1)` yields `1 ≤ r` and an explicit
    rank-`(r - 1)` scheme for the SINGLE canonical `5x6x6` tensor `Cneg6_T5` (`a_5 = 0`)! -/
theorem F3_Cneg6_stage1_collapse {r : Nat}
    {u v w : Fin r → Fin 6 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 6) r u v w) :
    1 ≤ r ∧ ∃ (u' : Fin (r - 1) → Fin 5 → F3)
              (v' : Fin (r - 1) → Fin 6 → F3)
              (w' : Fin (r - 1) → Fin 6 → F3),
      IsScheme3F3 Cneg6_T5 (r - 1) u' v' w' := by
  -- Slice y2_6 has nonzero (j=0, k=0) entry (= 1), so some term t0 has dotF3 (u t0) y2_6 != 0!
  have hy2 : sumF3 (List.finRange r)
      (fun t => f3Mul (f3Mul (dotF3 (u t) y2_6) (v t ⟨0, by decide⟩)) (w t ⟨0, by decide⟩)) ≠ f3Zero := by
    have hsum : sumF3 (List.finRange r)
        (fun t => f3Mul (f3Mul (dotF3 (u t) y2_6) (v t ⟨0, by decide⟩)) (w t ⟨0, by decide⟩)) =
        sumF3 (List.finRange 6) (fun i => f3Mul (y2_6 i) (PolyNegCycF3 6 i ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
      have hstep : ∀ i : Fin 6,
          f3Mul (y2_6 i) (PolyNegCycF3 6 i ⟨0, by decide⟩ ⟨0, by decide⟩) =
          sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (f3Mul (y2_6 i) (u t i)) (v t ⟨0, by decide⟩)) (w t ⟨0, by decide⟩)) := by
        intro i; rw [← h i ⟨0, by decide⟩ ⟨0, by decide⟩, sumF3_mul_left]
        apply sumF3_congr; intro t _
        have ha3 : ∀ x y z q : F3, f3Mul x (f3Mul (f3Mul y z) q) = f3Mul (f3Mul (f3Mul x y) z) q := by decide
        exact ha3 _ _ _ _
      simp only [hstep]
      rw [sumF3_comm (List.finRange 6) (List.finRange r)]
      apply sumF3_congr; intro t _
      unfold dotF3
      rw [sumF3_mul_right, sumF3_mul_right]
      apply sumF3_congr; intro i _
      have hc : ∀ x y z q : F3, f3Mul (f3Mul (f3Mul x y) z) q = f3Mul (f3Mul (f3Mul y x) z) q := by decide
      exact hc _ _ _ _
    rw [hsum]; decide
  obtain ⟨t0, _, ht0p⟩ := exists_nz_of_sum_ne _ _ hy2
  have hu0 : dotF3 (u t0) y2_6 ≠ f3Zero := by
    intro hz; apply ht0p; rw [hz, f3Mul_zero_left, f3Mul_zero_left]
  let a := inv6F (rev6 (u t0))
  let b := rev6 (u t0)
  have hinv := invCneg6_correct_all
    (u t0 ⟨0, by decide⟩) (u t0 ⟨1, by decide⟩) (u t0 ⟨2, by decide⟩)
    (u t0 ⟨3, by decide⟩) (u t0 ⟨4, by decide⟩) (u t0 ⟨5, by decide⟩)
  rw [← vecOfTuple6_eq (u t0)] at hinv
  obtain ⟨hba, hkill5⟩ := hinv hu0
  have haut := IsScheme3F3_of_aut h (leftMulMat6T a) idMat6 (leftMulMat6 b) (cneg6_leftMul_aut a b hba)
  have hkill_incl : ∀ i : Fin 5, matVecF3 incl56 (matVecF3 (leftMulMat6T a) (u t0)) i = f3Zero := by
    intro i
    have hi_eq : matVecF3 incl56 (matVecF3 (leftMulMat6T a) (u t0)) i =
        matVecF3 (leftMulMat6T a) (u t0) ⟨i.val, by omega⟩ := by
      unfold matVecF3 incl56
      have h6 : List.finRange 6 = [⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩] := rfl
      rw [h6]; match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
        simp [sumF3, f3Mul_one_left, f3Mul_zero_left, f3Add_zero_left, f3Add_zero_right, f3Add_zero_r]
    rw [hi_eq]; exact hkill5 i
  obtain ⟨hr1, u', v', w', hsub⟩ := restrict_A_drop1 haut incl56 t0 hkill_incl
  refine ⟨hr1, u', v', w', ?_⟩
  intro i j k
  rw [hsub i j k]
  have hT5 : ∀ (i0 : Fin 5) (j0 k0 : Fin 6),
      sumF3 (List.finRange 6) (fun p => f3Mul (incl56 i0 p) (PolyNegCycF3 6 p j0 k0)) = Cneg6_T5 i0 j0 k0 := by decide
  exact hT5 i j k

/-! ### Stage 2: Exact 288-Isotopy Collapse of `Cneg6_T5` (`5x6x6`) to ONLY 4 Canonical Orbits (`4x6x6`) -/


def cneg6_orb0_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Zero]
]
def cneg6_orb0_bas (i : Fin 4) (j : Fin 5) : F3 := (cneg6_orb0_bas_arr.getD i.val #[]).getD j.val f3Zero

/-- Canonical Stage-2 Orbit 0 tensor (`4x6x6`) for `F3: Cneg6` (rep `(0, 0, 0, 0, 1)`). -/
def Cneg6_Orb0 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 5) (fun i => f3Mul (cneg6_orb0_bas a i) (Cneg6_T5 i b c))

def cneg6_orb1_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One]
]
def cneg6_orb1_bas (i : Fin 4) (j : Fin 5) : F3 := (cneg6_orb1_bas_arr.getD i.val #[]).getD j.val f3Zero

/-- Canonical Stage-2 Orbit 1 tensor (`4x6x6`) for `F3: Cneg6` (rep `(0, 0, 1, 0, 0)`). -/
def Cneg6_Orb1 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 5) (fun i => f3Mul (cneg6_orb1_bas a i) (Cneg6_T5 i b c))

def cneg6_orb2_bas_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Two, f3One, f3Zero, f3Zero],
  #[f3Zero, f3One, f3Zero, f3One, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One]
]
def cneg6_orb2_bas (i : Fin 4) (j : Fin 5) : F3 := (cneg6_orb2_bas_arr.getD i.val #[]).getD j.val f3Zero

/-- Canonical Stage-2 Orbit 2 tensor (`4x6x6`) for `F3: Cneg6` (rep `(0, 1, 1, 2, 0)`). -/
def Cneg6_Orb2 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 5) (fun i => f3Mul (cneg6_orb2_bas a i) (Cneg6_T5 i b c))

def cneg6_orb3_bas_arr : Array (Array F3) := #[
  #[f3Two, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3One, f3Zero, f3Zero, f3One, f3Zero],
  #[f3Two, f3Zero, f3Zero, f3Zero, f3One]
]
def cneg6_orb3_bas (i : Fin 4) (j : Fin 5) : F3 := (cneg6_orb3_bas_arr.getD i.val #[]).getD j.val f3Zero

/-- Canonical Stage-2 Orbit 3 tensor (`4x6x6`) for `F3: Cneg6` (rep `(1, 1, 0, 2, 1)`). -/
def Cneg6_Orb3 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 5) (fun i => f3Mul (cneg6_orb3_bas a i) (Cneg6_T5 i b c))


def hgen0_A_arr : Array (Array F3) := #[
  #[f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Two, f3One, f3Zero, f3One, f3Zero],
  #[f3One, f3One, f3One, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One],
  #[f3Two, f3Zero, f3Zero, f3Two, f3One]
]
def hgen0_A (i : Fin 5) (j : Fin 5) : F3 := (hgen0_A_arr.getD i.val #[]).getD j.val f3Zero

def hgen0_B_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3One, f3Zero, f3One, f3Zero, f3Zero, f3One],
  #[f3One, f3One, f3Two, f3Zero, f3Zero, f3Two],
  #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Two, f3One, f3Zero, f3One],
  #[f3Zero, f3Zero, f3One, f3One, f3One, f3Two]
]
def hgen0_B (i : Fin 6) (j : Fin 6) : F3 := (hgen0_B_arr.getD i.val #[]).getD j.val f3Zero

def hgen0_C_arr : Array (Array F3) := #[
  #[f3Two, f3One, f3One, f3One, f3Zero, f3Zero],
  #[f3One, f3Zero, f3One, f3Two, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Two, f3Zero, f3Zero, f3Two, f3One, f3One],
  #[f3One, f3Zero, f3Zero, f3One, f3Zero, f3One],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]
]
def hgen0_C (i : Fin 6) (j : Fin 6) : F3 := (hgen0_C_arr.getD i.val #[]).getD j.val f3Zero

def hgen0_M1_arr : Array (Array (Array F3)) := #[
  #[#[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3One, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Two, f3One, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3Two, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Two, f3One], #[f3Two, f3Zero, f3Two, f3Zero, f3Zero, f3Two]],
  #[#[f3One, f3One, f3One, f3Two, f3Zero, f3Zero], #[f3Zero, f3One, f3One, f3One, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3One, f3Two], #[f3One, f3Zero, f3Zero, f3One, f3One, f3One], #[f3Two, f3One, f3Zero, f3Zero, f3One, f3One], #[f3Two, f3Two, f3One, f3Zero, f3Zero, f3One]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero]],
  #[#[f3Two, f3Zero, f3Zero, f3Two, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Two, f3One], #[f3Two, f3Zero, f3Two, f3Zero, f3Zero, f3Two], #[f3One, f3Two, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3One, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3Zero, f3Two]]
]
def hgen0_M1 (i : Fin 5) (j : Fin 6) (k : Fin 6) : F3 := ((hgen0_M1_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

def hgen0_M2_arr : Array (Array (Array F3)) := #[
  #[#[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Zero, f3One, f3Zero, f3Zero], #[f3One, f3One, f3One, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Two, f3Zero, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3One, f3One]],
  #[#[f3Two, f3One, f3Zero, f3One, f3Zero, f3Zero], #[f3One, f3One, f3One, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Two, f3Zero, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3One, f3One], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3One, f3One, f3One, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Two, f3Zero, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3One, f3One], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3Zero, f3Two, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Two, f3Zero, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3One, f3One], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3Zero, f3Two, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero]],
  #[#[f3Two, f3Zero, f3Zero, f3Two, f3One, f3Zero], #[f3One, f3Zero, f3Zero, f3One, f3One, f3One], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3Zero, f3Two, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero]]
]
def hgen0_M2 (i : Fin 5) (j : Fin 6) (k : Fin 6) : F3 := ((hgen0_M2_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

private theorem hgen0_s1 : ∀ (i' : Fin 5) (j k : Fin 6),
    sumF3 (List.finRange 5) (fun i => f3Mul (hgen0_A i' i) (Cneg6_T5 i j k)) = hgen0_M1 i' j k := by decide
private theorem hgen0_s2 : ∀ (i' : Fin 5) (j' k : Fin 6),
    sumF3 (List.finRange 6) (fun j => f3Mul (hgen0_B j' j) (hgen0_M1 i' j k)) = hgen0_M2 i' j' k := by decide
private theorem hgen0_s3 : ∀ (i' : Fin 5) (j' k' : Fin 6),
    sumF3 (List.finRange 6) (fun k => f3Mul (hgen0_C k' k) (hgen0_M2 i' j' k)) = Cneg6_T5 i' j' k' := by decide
theorem hgen0_aut : ∀ (i' : Fin 5) (j' k' : Fin 6),
    transformTensorF3 Cneg6_T5 hgen0_A hgen0_B hgen0_C i' j' k' = Cneg6_T5 i' j' k' :=
  transformTensorF3_of_steps hgen0_s1 hgen0_s2 hgen0_s3

def hgen1_A_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One]
]
def hgen1_A (i : Fin 5) (j : Fin 5) : F3 := (hgen1_A_arr.getD i.val #[]).getD j.val f3Zero

def hgen1_B_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two]
]
def hgen1_B (i : Fin 6) (j : Fin 6) : F3 := (hgen1_B_arr.getD i.val #[]).getD j.val f3Zero

def hgen1_C_arr : Array (Array F3) := #[
  #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero],
  #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two]
]
def hgen1_C (i : Fin 6) (j : Fin 6) : F3 := (hgen1_C_arr.getD i.val #[]).getD j.val f3Zero

def hgen1_M1_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One]],
  #[#[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero]]
]
def hgen1_M1 (i : Fin 5) (j : Fin 6) (k : Fin 6) : F3 := ((hgen1_M1_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

def hgen1_M2_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two]],
  #[#[f3Zero, f3Two, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Two], #[f3Two, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3Zero]]
]
def hgen1_M2 (i : Fin 5) (j : Fin 6) (k : Fin 6) : F3 := ((hgen1_M2_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero

private theorem hgen1_s1 : ∀ (i' : Fin 5) (j k : Fin 6),
    sumF3 (List.finRange 5) (fun i => f3Mul (hgen1_A i' i) (Cneg6_T5 i j k)) = hgen1_M1 i' j k := by decide
private theorem hgen1_s2 : ∀ (i' : Fin 5) (j' k : Fin 6),
    sumF3 (List.finRange 6) (fun j => f3Mul (hgen1_B j' j) (hgen1_M1 i' j k)) = hgen1_M2 i' j' k := by decide
private theorem hgen1_s3 : ∀ (i' : Fin 5) (j' k' : Fin 6),
    sumF3 (List.finRange 6) (fun k => f3Mul (hgen1_C k' k) (hgen1_M2 i' j' k)) = Cneg6_T5 i' j' k' := by decide
theorem hgen1_aut : ∀ (i' : Fin 5) (j' k' : Fin 6),
    transformTensorF3 Cneg6_T5 hgen1_A hgen1_B hgen1_C i' j' k' = Cneg6_T5 i' j' k' :=
  transformTensorF3_of_steps hgen1_s1 hgen1_s2 hgen1_s3


/-- Apply a word of `H`-generators to a scheme for `Cneg6_T5`, preserving rank `r`. -/
def applyGenA (g : Fin 2) (x : Fin 5 → F3) : Fin 5 → F3 :=
  match g.val with
  | 0 => matVecF3 hgen0_A x
  | _ => matVecF3 hgen1_A x

def applyWordA : List (Fin 2) → (Fin 5 → F3) → (Fin 5 → F3)
  | [], x => x
  | g :: gs, x => applyWordA gs (applyGenA g x)

private theorem applyWord_scheme {r : Nat} (word : List (Fin 2))
    {u : Fin r → Fin 5 → F3} {v w : Fin r → Fin 6 → F3}
    (h : IsScheme3F3 Cneg6_T5 r u v w) :
    ∃ (v' w' : Fin r → Fin 6 → F3), IsScheme3F3 Cneg6_T5 r (fun t => applyWordA word (u t)) v' w' := by
  induction word generalizing u v w with
  | nil => exact ⟨v, w, h⟩
  | cons g gs ih =>
    have hstep : ∃ (v1 w1 : Fin r → Fin 6 → F3),
        IsScheme3F3 Cneg6_T5 r (fun t => applyGenA g (u t)) v1 w1 := by
      match g with
      | ⟨0, _⟩ => exact ⟨_, _, IsScheme3F3_of_aut h hgen0_A hgen0_B hgen0_C hgen0_aut⟩
      | ⟨1, _⟩ => exact ⟨_, _, IsScheme3F3_of_aut h hgen1_A hgen1_B hgen1_C hgen1_aut⟩
    obtain ⟨v1, w1, h1⟩ := hstep
    exact ih h1

def stage2_words : Array (Array (List (Fin 2))) := #[
  #[[], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], []],
  #[[], [⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], []],
  #[[], [⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], []],
  #[[], [⟨0, by decide⟩, ⟨1, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], []],
  #[[], [⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩], []],
  #[[], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], []],
  #[[], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[], [], [⟨0, by decide⟩, ⟨1, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], []],
  #[[], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], []],
  #[[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], []],
  #[[], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩], []],
  #[[], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩], [], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]]
]


private def y2_5 : Fin 5 → F3 :=
  fun i => if i.val = 0 ∨ i.val = 4 then f3One else if i.val = 2 then f3Two else f3Zero

private def idxOf5 (u : Fin 5 → F3) : Nat :=
  (u ⟨0, by decide⟩).val + 3 * (u ⟨1, by decide⟩).val + 9 * (u ⟨2, by decide⟩).val +
  27 * (u ⟨3, by decide⟩).val + 81 * (u ⟨4, by decide⟩).val

private def lookupWord5 (u : Fin 5 → F3) : List (Fin 2) :=
  let idx := idxOf5 u
  (stage2_words.getD (idx / 9) #[]).getD (idx % 9) []

private def vecOfTuple5 (x0 x1 x2 x3 x4 : F3) : Fin 5 → F3 :=
  fun i => match i.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | _ => x4

private theorem vecOfTuple5_eq (u : Fin 5 → F3) :
    u = vecOfTuple5 (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) (u ⟨2, by decide⟩)
                    (u ⟨3, by decide⟩) (u ⟨4, by decide⟩) := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem stage2_words_hit_4orbits :
    ∀ x0 x1 x2 x3 x4 : F3,
      let u := vecOfTuple5 x0 x1 x2 x3 x4
      dotF3 u y2_5 ≠ f3Zero →
      let u' := applyWordA (lookupWord5 u) u
      (∀ a : Fin 4, matVecF3 cneg6_orb0_bas u' a = f3Zero) ∨
      (∀ a : Fin 4, matVecF3 cneg6_orb1_bas u' a = f3Zero) ∨
      (∀ a : Fin 4, matVecF3 cneg6_orb2_bas u' a = f3Zero) ∨
      (∀ a : Fin 4, matVecF3 cneg6_orb3_bas u' a = f3Zero) := by
  decide

/-- **Stage-2 Theorem (`F3_Cneg6_stage2_collapse`)**:
    Any rank-`r` bilinear scheme for `Cneg6_T5` (`5x6x6`) yields `1 ≤ r` and an explicit rank-`(r - 1)`
    scheme for ONE of the ONLY 4 canonical `4x6x6` orbit tensors `Cneg6_Orb0 .. Cneg6_Orb3`! -/
theorem F3_Cneg6_stage2_collapse {r : Nat}
    {u : Fin r → Fin 5 → F3} {v w : Fin r → Fin 6 → F3}
    (h : IsScheme3F3 Cneg6_T5 r u v w) :
    1 ≤ r ∧ (
      (∃ (u' : Fin (r - 1) → Fin 4 → F3) (v' w' : Fin (r - 1) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb0 (r - 1) u' v' w') ∨
      (∃ (u' : Fin (r - 1) → Fin 4 → F3) (v' w' : Fin (r - 1) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb1 (r - 1) u' v' w') ∨
      (∃ (u' : Fin (r - 1) → Fin 4 → F3) (v' w' : Fin (r - 1) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb2 (r - 1) u' v' w') ∨
      (∃ (u' : Fin (r - 1) → Fin 4 → F3) (v' w' : Fin (r - 1) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb3 (r - 1) u' v' w')) := by
  have hy2 : sumF3 (List.finRange r)
      (fun t => f3Mul (f3Mul (dotF3 (u t) y2_5) (v t ⟨0, by decide⟩)) (w t ⟨0, by decide⟩)) ≠ f3Zero := by
    have hsum : sumF3 (List.finRange r)
        (fun t => f3Mul (f3Mul (dotF3 (u t) y2_5) (v t ⟨0, by decide⟩)) (w t ⟨0, by decide⟩)) =
        sumF3 (List.finRange 5) (fun i => f3Mul (y2_5 i) (Cneg6_T5 i ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
      have hstep : ∀ i : Fin 5,
          f3Mul (y2_5 i) (Cneg6_T5 i ⟨0, by decide⟩ ⟨0, by decide⟩) =
          sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (f3Mul (y2_5 i) (u t i)) (v t ⟨0, by decide⟩)) (w t ⟨0, by decide⟩)) := by
        intro i; rw [← h i ⟨0, by decide⟩ ⟨0, by decide⟩, sumF3_mul_left]
        apply sumF3_congr; intro t _
        have ha3 : ∀ x y z q : F3, f3Mul x (f3Mul (f3Mul y z) q) = f3Mul (f3Mul (f3Mul x y) z) q := by decide
        exact ha3 _ _ _ _
      simp only [hstep]
      rw [sumF3_comm (List.finRange 5) (List.finRange r)]
      apply sumF3_congr; intro t _
      unfold dotF3
      rw [sumF3_mul_right, sumF3_mul_right]
      apply sumF3_congr; intro i _
      have hc : ∀ x y z q : F3, f3Mul (f3Mul (f3Mul x y) z) q = f3Mul (f3Mul (f3Mul y x) z) q := by decide
      exact hc _ _ _ _
    rw [hsum]; decide
  obtain ⟨t0, _, ht0p⟩ := exists_nz_of_sum_ne _ _ hy2
  have hu0 : dotF3 (u t0) y2_5 ≠ f3Zero := by
    intro hz; apply ht0p; rw [hz, f3Mul_zero_left, f3Mul_zero_left]
  let word := lookupWord5 (u t0)
  obtain ⟨v1, w1, h1⟩ := applyWord_scheme word h
  have hhit := stage2_words_hit_4orbits
    (u t0 ⟨0, by decide⟩) (u t0 ⟨1, by decide⟩) (u t0 ⟨2, by decide⟩)
    (u t0 ⟨3, by decide⟩) (u t0 ⟨4, by decide⟩)
  rw [← vecOfTuple5_eq (u t0)] at hhit
  rcases hhit hu0 with hk0 | hk1 | hk2 | hk3
  · obtain ⟨hr1, u', v', w', hs⟩ := restrict_A_drop1 h1 cneg6_orb0_bas t0 hk0
    exact ⟨hr1, Or.inl ⟨u', v', w', hs⟩⟩
  · obtain ⟨hr1, u', v', w', hs⟩ := restrict_A_drop1 h1 cneg6_orb1_bas t0 hk1
    exact ⟨hr1, Or.inr (Or.inl ⟨u', v', w', hs⟩)⟩
  · obtain ⟨hr1, u', v', w', hs⟩ := restrict_A_drop1 h1 cneg6_orb2_bas t0 hk2
    exact ⟨hr1, Or.inr (Or.inr (Or.inl ⟨u', v', w', hs⟩))⟩
  · obtain ⟨hr1, u', v', w', hs⟩ := restrict_A_drop1 h1 cneg6_orb3_bas t0 hk3
    exact ⟨hr1, Or.inr (Or.inr (Or.inr ⟨u', v', w', hs⟩))⟩

/-- **Combined Two-Stage Reduction (`F3_Cneg6_two_stage_reduction`)**:
    Any rank-`r` bilinear scheme for `F3: Cneg6` (`6x6x6`) yields `2 ≤ r` and a rank-`(r - 2)`
    scheme for ONE of the ONLY 4 canonical `4x6x6` tensors `Cneg6_Orb0 .. Cneg6_Orb3`! -/
theorem F3_Cneg6_two_stage_reduction {r : Nat}
    {u v w : Fin r → Fin 6 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 6) r u v w) :
    2 ≤ r ∧ (
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb0 (r - 2) u' v' w') ∨
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb1 (r - 2) u' v' w') ∨
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb2 (r - 2) u' v' w') ∨
      (∃ (u' : Fin (r - 2) → Fin 4 → F3) (v' w' : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 Cneg6_Orb3 (r - 2) u' v' w')) := by
  obtain ⟨hr1, u1, v1, w1, h1⟩ := F3_Cneg6_stage1_collapse h
  obtain ⟨hr2_sub, h2⟩ := F3_Cneg6_stage2_collapse h1
  have hr2 : 2 ≤ r := by omega
  have hsub : r - 2 = r - 1 - 1 := by omega
  have lift : ∀ (T : Fin 4 → Fin 6 → Fin 6 → F3),
      (∃ (ua : Fin (r - 1 - 1) → Fin 4 → F3) (vb wc : Fin (r - 1 - 1) → Fin 6 → F3), IsScheme3F3 T (r - 1 - 1) ua vb wc) →
      (∃ (ua : Fin (r - 2) → Fin 4 → F3) (vb wc : Fin (r - 2) → Fin 6 → F3), IsScheme3F3 T (r - 2) ua vb wc) := by
    intro T ⟨ua, vb, wc, hT⟩
    refine ⟨fun t => ua ⟨t.val, by omega⟩, fun t => vb ⟨t.val, by omega⟩, fun t => wc ⟨t.val, by omega⟩, ?_⟩
    intro i j k; rw [← hT i j k]
    exact sumF3_finRange_eq_c hsub (fun t => f3Mul (f3Mul (ua t i) (vb t j)) (wc t k))
  refine ⟨hr2, ?_⟩
  rcases h2 with h0 | h1' | h2' | h3'
  · exact Or.inl (lift _ h0)
  · exact Or.inr (Or.inl (lift _ h1'))
  · exact Or.inr (Or.inr (Or.inl (lift _ h2')))
  · exact Or.inr (Or.inr (Or.inr (lift _ h3')))

end F2Schemata

#print axioms F2Schemata.F3_Cneg6_stage1_collapse
#print axioms F2Schemata.F3_Cneg6_stage2_collapse
#print axioms F2Schemata.F3_Cneg6_two_stage_reduction

