import Spec
import F3Meaning

/-!
# Pure Lean-4-Kernel Proof of Lemma 2.3 over F_3 (`core/F3Lemma23.lean`)

Proves universally for ALL `n >= 2` over F_3 (zero Mathlib, zero `native_decide`):
  - `unit_aut_left_F3`: left-multiplication by any unit `p` (`p 0 ≠ 0`) in `F_3[x]/(x^n)`
    paired with `p⁻¹` on the output mode preserves `PolyTruncF3 n`.
  - `unit_aut_right_F3`: right-multiplication by any unit `q` (`q 0 ≠ 0`) paired with `q⁻¹`
    on the output mode preserves `PolyTruncF3 n`.
  - `F3_T_rank_ge_M_add_two`: for all `n >= 2`, any rank-`r` bilinear scheme of `T_n = PolyTruncF3 n`
    satisfies `2 <= r` and yields a rank-`(r - 2)` bilinear scheme of `M(n - 1, n) = PolyPartF3 (n - 1) n`.
    Hence `rk_{F_3}(T_n) >= rk_{F_3}(M(n - 1, n)) + 2` for every `n >= 2`.
  - `F3_T_rank_le_M_add_two`: converse `rk_{F_3}(T_n) <= rk_{F_3}(M(n - 1, n)) + 2` for every `n >= 2`.
  - `F3_T_rank_ge_T_pred_add_two`: monotonicity `rk_{F_3}(T_n) >= rk_{F_3}(T_{n-1}) + 2` for every `n >= 2`.
  - `F3_T_no_scheme_of_M`: impossibility lifting from `M(n - 1, n)` at rank `r - 2` to `T_n` at rank `r`.
-/

namespace F2Schemata

/-! ### Small `F3` inversion & non-zero helpers -/

def f3Inv (a : F3) : F3 := a

theorem f3Mul_inv_self : ∀ a : F3, a ≠ f3Zero → f3Mul a (f3Inv a) = f3One := by decide

theorem f3Mul_neg_inv_cancel :
    ∀ a b : F3, a ≠ f3Zero → f3Mul a (f3Mul (f3Neg (f3Inv a)) b) = f3Neg b := by decide

theorem f3Inv_ne_zero : ∀ a : F3, a ≠ f3Zero → f3Inv a ≠ f3Zero := by decide

theorem f3Mul_ne_zero_left : ∀ a b : F3, f3Mul a b ≠ f3Zero → a ≠ f3Zero := by decide

theorem f3Mul_ne_zero_right : ∀ a b : F3, f3Mul a b ≠ f3Zero → b ≠ f3Zero := by decide

theorem f3One_ne_zero : f3One ≠ f3Zero := by decide

/-! ### `sumF3` list helpers -/

theorem sumF3_append {α : Type} (l1 l2 : List α) (f : α → F3) :
    sumF3 (l1 ++ l2) f = f3Add (sumF3 l1 f) (sumF3 l2 f) := by
  induction l1 with
  | nil => exact (f3Add_zero_left _).symm
  | cons a l ih => simp only [List.cons_append, sumF3, ih, f3Add_assoc]

theorem sumF3_map {α β : Type} (l : List α) (f : α → β) (g : β → F3) :
    sumF3 (l.map f) g = sumF3 l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumF3, ih]

theorem sumF3_perm {α : Type} {l l' : List α} (h : l.Perm l') (f : α → F3) :
    sumF3 l f = sumF3 l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [sumF3, ih]
  | swap a b l =>
    simp only [sumF3, ← f3Add_assoc]
    rw [f3Add_comm (f b) (f a)]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

private theorem finRange_map_val_F3 (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem sumF3_range_eq (a b : Nat) (h : a = b) (f : Nat → F3) :
    sumF3 (List.range a) f = sumF3 (List.range b) f := by
  subst h; rfl

private theorem sumF3_range_cut (a b : Nat) (f : Nat → F3) :
    sumF3 (List.range (a + b)) (fun j => if j < a then f j else f3Zero) =
    sumF3 (List.range a) f := by
  induction b with
  | zero =>
    simp only [Nat.add_zero]
    apply sumF3_congr; intro j hj
    have := List.mem_range.mp hj
    simp [this]
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, sumF3_append, ih]
    have hlt : ¬ (a + b < a) := by omega
    simp only [sumF3, hlt, ↓reduceIte]
    change f3Add (sumF3 (List.range a) f) (f3Add f3Zero f3Zero) = sumF3 (List.range a) f
    rw [f3Add_zero_right, f3Add_zero_right]

private theorem sumF3_finRange_eq_range (k : Nat) (f : Nat → F3) :
    sumF3 (List.finRange k) (fun j => f j.val) = sumF3 (List.range k) f := by
  rw [← finRange_map_val_F3, sumF3_map]

private theorem range_reverse_eq_F3 (m : Nat) :
    (List.range (m + 1)).reverse = (List.range (m + 1)).map (fun t => m - t) := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_reverse, List.length_range, List.getElem_range, List.getElem_map]
    omega

private theorem sumF3_singleton_fin {n : Nat} (j0 : Fin n) (f : Fin n → F3)
    (hz : ∀ j : Fin n, j ≠ j0 → f j = f3Zero) :
    sumF3 (List.finRange n) f = f j0 := by
  have hp : (List.finRange n).Perm (j0 :: (List.finRange n).erase j0) :=
    List.perm_cons_erase (List.mem_finRange j0)
  rw [sumF3_perm hp, sumF3]
  have hrest : sumF3 ((List.finRange n).erase j0) f = f3Zero := by
    rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro j hj
    exact hz j (fun e => List.Nodup.not_mem_erase (List.nodup_finRange n) (e ▸ hj))
  rw [hrest, f3Add_zero_right]

private theorem exists_nz_of_sumF3_nz {α : Type} {l : List α} {f : α → F3}
    (h : sumF3 l f ≠ f3Zero) : ∃ a ∈ l, f a ≠ f3Zero := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    simp only [sumF3] at h
    by_cases hfa : f a = f3Zero
    · rw [hfa, f3Add_zero_left] at h
      obtain ⟨b, hb, hfb⟩ := ih h
      exact ⟨b, by simp [hb], hfb⟩
    · exact ⟨a, by simp, hfa⟩

/-! ### Polynomial multiplication & explicit inversion in `F_3[x]/(x^n)` -/

def idMatF3 (n : Nat) : Fin n → Fin n → F3 :=
  fun a b => if a = b then f3One else f3Zero

def mulMatF3 (n : Nat) (p : Fin n → F3) : Fin n → Fin n → F3 :=
  fun k i => if h : i.val ≤ k.val then p ⟨k.val - i.val, by omega⟩ else f3Zero

def mulMatTF3 (n : Nat) (p : Fin n → F3) : Fin n → Fin n → F3 :=
  fun i k => mulMatF3 n p k i

def unitInvAuxF3 (n : Nat) (hn : 0 < n) (p : Fin n → F3) : Nat → F3
  | 0 => f3Inv (p ⟨0, hn⟩)
  | k + 1 =>
    f3Mul (f3Neg (f3Inv (p ⟨0, hn⟩)))
      (sumF3 (List.finRange (k + 1)) (fun j =>
        let d := k + 1 - j.val
        f3Mul (if hd : d < n then p ⟨d, hd⟩ else f3Zero) (unitInvAuxF3 n hn p j.val)))

def unitInvF3 (n : Nat) (hn : 0 < n) (p : Fin n → F3) : Fin n → F3 :=
  fun k => unitInvAuxF3 n hn p k.val

theorem unitInvF3_mul (n : Nat) (hn : 0 < n) (p : Fin n → F3) (hp0 : p ⟨0, hn⟩ ≠ f3Zero)
    (k : Fin n) :
    sumF3 (List.finRange n) (fun j => f3Mul (mulMatF3 n p k j) (unitInvF3 n hn p j)) =
    if k.val = 0 then f3One else f3Zero := by
  rcases k with ⟨m, hm⟩
  have hsplit :
      sumF3 (List.finRange n) (fun j => f3Mul (mulMatF3 n p ⟨m, hm⟩ j) (unitInvF3 n hn p j)) =
      sumF3 (List.range (m + 1)) (fun j =>
        f3Mul (if hd : m - j < n then p ⟨m - j, hd⟩ else f3Zero) (unitInvAuxF3 n hn p j)) := by
    have h1 :
        sumF3 (List.finRange n) (fun j => f3Mul (mulMatF3 n p ⟨m, hm⟩ j) (unitInvF3 n hn p j)) =
        sumF3 (List.range n) (fun j =>
          if j < m + 1 then
            f3Mul (if hd : m - j < n then p ⟨m - j, hd⟩ else f3Zero) (unitInvAuxF3 n hn p j)
          else f3Zero) := by
      rw [← finRange_map_val_F3, sumF3_map]
      apply sumF3_congr; intro a _
      unfold mulMatF3 unitInvF3
      by_cases hle : a.val ≤ m
      · have hlt : a.val < m + 1 := by omega
        have hd : m - a.val < n := by omega
        simp [hle, hlt, hd]
      · have hlt : ¬ (a.val < m + 1) := by omega
        simp [hle, hlt, f3Mul_zero_left]
    rw [h1, sumF3_range_eq n ((m + 1) + (n - (m + 1))) (by omega)]
    exact sumF3_range_cut (m + 1) (n - (m + 1)) _
  rw [hsplit]
  cases m with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, sumF3, Nat.sub_self, hn, ↓reduceDIte,
      unitInvAuxF3, ↓reduceIte]
    change f3Add (f3Mul (p ⟨0, hn⟩) (f3Inv (p ⟨0, hn⟩))) f3Zero = f3One
    rw [f3Add_zero_right]
    exact f3Mul_inv_self _ hp0
  | succ m' =>
    rw [List.range_succ, sumF3_append]
    let S := sumF3 (List.range (m' + 1)) (fun j =>
      f3Mul (if hd : m' + 1 - j < n then p ⟨m' + 1 - j, hd⟩ else f3Zero)
        (unitInvAuxF3 n hn p j))
    have hfirst :
        sumF3 (List.range (m' + 1)) (fun j =>
          f3Mul (if hd : m' + 1 - j < n then p ⟨m' + 1 - j, hd⟩ else f3Zero)
            (unitInvAuxF3 n hn p j)) = S := rfl
    have hlast :
        sumF3 [m' + 1] (fun j =>
          f3Mul (if hd : m' + 1 - j < n then p ⟨m' + 1 - j, hd⟩ else f3Zero)
            (unitInvAuxF3 n hn p j)) = f3Neg S := by
      simp only [sumF3, Nat.sub_self, hn, ↓reduceDIte]
      change f3Add (f3Mul (p ⟨0, hn⟩) (unitInvAuxF3 n hn p (m' + 1))) f3Zero = f3Neg S
      rw [f3Add_zero_right]
      have hunf : unitInvAuxF3 n hn p (m' + 1) = f3Mul (f3Neg (f3Inv (p ⟨0, hn⟩))) S := by
        unfold unitInvAuxF3
        dsimp only
        rw [sumF3_finRange_eq_range (m' + 1) (fun j =>
          f3Mul (if hd : m' + 1 - j < n then p ⟨m' + 1 - j, hd⟩ else f3Zero)
            (unitInvAuxF3 n hn p j))]
      rw [hunf]
      exact f3Mul_neg_inv_cancel (p ⟨0, hn⟩) S hp0
    rw [hfirst, hlast, f3Add_neg_self]
    simp

theorem mul_unitInvF3 (n : Nat) (hn : 0 < n) (p : Fin n → F3) (hp0 : p ⟨0, hn⟩ ≠ f3Zero)
    (k : Fin n) :
    sumF3 (List.finRange n) (fun j => f3Mul (mulMatF3 n (unitInvF3 n hn p) k j) (p j)) =
    if k.val = 0 then f3One else f3Zero := by
  rw [← unitInvF3_mul n hn p hp0 k]
  have hL :
      sumF3 (List.finRange n) (fun j => f3Mul (mulMatF3 n (unitInvF3 n hn p) k j) (p j)) =
      sumF3 (List.range (k.val + 1)) (fun j =>
        f3Mul (unitInvAuxF3 n hn p (k.val - j)) (if hj : j < n then p ⟨j, hj⟩ else f3Zero)) := by
    have h1 :
        sumF3 (List.finRange n) (fun j => f3Mul (mulMatF3 n (unitInvF3 n hn p) k j) (p j)) =
        sumF3 (List.range n) (fun j =>
          if j < k.val + 1 then
            f3Mul (unitInvAuxF3 n hn p (k.val - j)) (if hj : j < n then p ⟨j, hj⟩ else f3Zero)
          else f3Zero) := by
      rw [← finRange_map_val_F3, sumF3_map]
      apply sumF3_congr; intro a _
      unfold mulMatF3 unitInvF3
      by_cases hle : a.val ≤ k.val
      · have hlt : a.val < k.val + 1 := by omega
        simp [hle, hlt, a.isLt]
      · have hlt : ¬ (a.val < k.val + 1) := by omega
        simp [hle, hlt, f3Mul_zero_left]
    rw [h1, sumF3_range_eq n ((k.val + 1) + (n - (k.val + 1))) (by omega)]
    exact sumF3_range_cut (k.val + 1) (n - (k.val + 1)) _
  have hR :
      sumF3 (List.finRange n) (fun j => f3Mul (mulMatF3 n p k j) (unitInvF3 n hn p j)) =
      sumF3 (List.range (k.val + 1)) (fun j =>
        f3Mul (if hd : k.val - j < n then p ⟨k.val - j, hd⟩ else f3Zero)
          (unitInvAuxF3 n hn p j)) := by
    have h1 :
        sumF3 (List.finRange n) (fun j => f3Mul (mulMatF3 n p k j) (unitInvF3 n hn p j)) =
        sumF3 (List.range n) (fun j =>
          if j < k.val + 1 then
            f3Mul (if hd : k.val - j < n then p ⟨k.val - j, hd⟩ else f3Zero)
              (unitInvAuxF3 n hn p j)
          else f3Zero) := by
      rw [← finRange_map_val_F3, sumF3_map]
      apply sumF3_congr; intro a _
      unfold mulMatF3 unitInvF3
      by_cases hle : a.val ≤ k.val
      · have hlt : a.val < k.val + 1 := by omega
        have hd : k.val - a.val < n := by omega
        simp [hle, hlt, hd]
      · have hlt : ¬ (a.val < k.val + 1) := by omega
        simp [hle, hlt, f3Mul_zero_left]
    rw [h1, sumF3_range_eq n ((k.val + 1) + (n - (k.val + 1))) (by omega)]
    exact sumF3_range_cut (k.val + 1) (n - (k.val + 1)) _
  rw [hL, hR, sumF3_perm (List.reverse_perm _).symm, range_reverse_eq_F3, sumF3_map]
  apply sumF3_congr; intro t ht
  have ht' := List.mem_range.mp ht
  have hsub : k.val - (k.val - t) = t := by omega
  rw [hsub, f3Mul_comm]

theorem unit_aut_left_F3 (n : Nat) (hn : 0 < n) (p : Fin n → F3) (hp0 : p ⟨0, hn⟩ ≠ f3Zero) :
    ∀ i' j' k' : Fin n,
      transformTensorF3 (PolyTruncF3 n) (mulMatTF3 n p) (idMatF3 n) (mulMatF3 n (unitInvF3 n hn p)) i' j' k' =
      PolyTruncF3 n i' j' k' := by
  intro i' j' k'
  unfold transformTensorF3
  have hcol_j : ∀ i : Fin n,
      sumF3 (List.finRange n) (fun j =>
        sumF3 (List.finRange n) (fun k =>
          f3Mul (f3Mul (f3Mul (mulMatTF3 n p i' i) (idMatF3 n j' j))
            (mulMatF3 n (unitInvF3 n hn p) k' k))
            (PolyTruncF3 n i j k))) =
      sumF3 (List.finRange n) (fun k =>
        f3Mul (f3Mul (mulMatTF3 n p i' i) (mulMatF3 n (unitInvF3 n hn p) k' k))
          (PolyTruncF3 n i j' k)) := by
    intro i
    rw [sumF3_singleton_fin j']
    · apply sumF3_congr; intro k _
      simp [idMatF3, f3Mul_one_right]
    · intro j hj
      have hne : j' ≠ j := fun e => hj e.symm
      rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro k _
      simp [idMatF3, hne, f3Mul_zero_right, f3Mul_zero_left]
  simp only [hcol_j]
  by_cases hkj : i'.val + j'.val ≤ k'.val
  · have hdiff_lt : k'.val - (i'.val + j'.val) < n := by omega
    let kd : Fin n := ⟨k'.val - (i'.val + j'.val), hdiff_lt⟩
    have hinv := unitInvF3_mul n hn p hp0 kd
    have hcol_k : ∀ i : Fin n,
        sumF3 (List.finRange n) (fun k =>
          f3Mul (f3Mul (mulMatTF3 n p i' i) (mulMatF3 n (unitInvF3 n hn p) k' k))
            (PolyTruncF3 n i j' k)) =
        if hk : i.val + j'.val < n then
          f3Mul (mulMatTF3 n p i' i) (mulMatF3 n (unitInvF3 n hn p) k' ⟨i.val + j'.val, hk⟩)
        else f3Zero := by
      intro i
      by_cases hk : i.val + j'.val < n
      · simp only [hk, ↓reduceDIte]
        let k0 : Fin n := ⟨i.val + j'.val, hk⟩
        rw [sumF3_singleton_fin k0]
        · simp only [PolyTruncF3, k0, ↓reduceIte]
          exact f3Mul_one_right _
        · intro k hne
          have hne' : i.val + j'.val ≠ k.val := fun e => hne (Fin.ext e.symm)
          simp only [PolyTruncF3, hne', ↓reduceIte]
          exact f3Mul_zero_right _
      · simp only [hk, ↓reduceDIte]
        rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
        intro k _
        have hne : i.val + j'.val ≠ k.val := by omega
        simp only [PolyTruncF3, hne, ↓reduceIte]
        exact f3Mul_zero_right _
    simp only [hcol_k]
    have h_rhs :
        sumF3 (List.finRange n) (fun s => f3Mul (mulMatF3 n p kd s) (unitInvF3 n hn p s)) =
        sumF3 (List.range (kd.val + 1)) (fun t =>
          f3Mul (if h1 : kd.val - t < n then p ⟨kd.val - t, h1⟩ else f3Zero)
            (unitInvAuxF3 n hn p t)) := by
      have h1 :
          sumF3 (List.finRange n) (fun s => f3Mul (mulMatF3 n p kd s) (unitInvF3 n hn p s)) =
          sumF3 (List.range n) (fun t =>
            if t < kd.val + 1 then
              f3Mul (if h1 : kd.val - t < n then p ⟨kd.val - t, h1⟩ else f3Zero)
                (unitInvAuxF3 n hn p t)
            else f3Zero) := by
        rw [← finRange_map_val_F3, sumF3_map]
        apply sumF3_congr; intro a _
        unfold mulMatF3 unitInvF3
        by_cases hle : a.val ≤ kd.val
        · have hlt : a.val < kd.val + 1 := by omega
          have h2 : kd.val - a.val < n := by omega
          simp [hle, hlt, h2]
        · have hlt : ¬ (a.val < kd.val + 1) := by omega
          simp [hle, hlt, f3Mul_zero_left]
      rw [h1, sumF3_range_eq n ((kd.val + 1) + (n - (kd.val + 1))) (by omega)]
      exact sumF3_range_cut (kd.val + 1) (n - (kd.val + 1)) _
    have h_lhs :
        sumF3 (List.finRange n) (fun i =>
          if hk : i.val + j'.val < n then
            f3Mul (mulMatTF3 n p i' i) (mulMatF3 n (unitInvF3 n hn p) k' ⟨i.val + j'.val, hk⟩)
          else f3Zero) =
        sumF3 (List.range (kd.val + 1)) (fun u =>
          f3Mul (if h1 : u < n then p ⟨u, h1⟩ else f3Zero)
            (unitInvAuxF3 n hn p (kd.val - u))) := by
      have h1 :
          sumF3 (List.finRange n) (fun i =>
            if hk : i.val + j'.val < n then
              f3Mul (mulMatTF3 n p i' i) (mulMatF3 n (unitInvF3 n hn p) k' ⟨i.val + j'.val, hk⟩)
            else f3Zero) =
          sumF3 (List.range n) (fun iv =>
            if i'.val ≤ iv ∧ iv ≤ i'.val + kd.val then
              f3Mul (if h2 : iv - i'.val < n then p ⟨iv - i'.val, h2⟩ else f3Zero)
                (unitInvAuxF3 n hn p (i'.val + kd.val - iv))
            else f3Zero) := by
        rw [← finRange_map_val_F3, sumF3_map]
        apply sumF3_congr; intro a _
        by_cases hc : i'.val ≤ a.val ∧ a.val ≤ i'.val + kd.val
        · have hk : a.val + j'.val < n := by have := k'.isLt; simp only [kd] at hc; omega
          have hle2 : a.val + j'.val ≤ k'.val := by simp only [kd] at hc; omega
          have hsub : k'.val - (a.val + j'.val) = i'.val + kd.val - a.val := by
            simp only [kd]; omega
          have h2 : a.val - i'.val < n := by omega
          simp only [hk, ↓reduceDIte, hc.1, hc.2, and_self, ↓reduceIte, h2,
            mulMatTF3, mulMatF3, unitInvF3, hle2, hsub]
        · simp only [hc, ↓reduceIte]
          by_cases hk : a.val + j'.val < n
          · simp only [hk, ↓reduceDIte, mulMatTF3, mulMatF3]
            by_cases hle1 : i'.val ≤ a.val
            · have hgt : ¬ (a.val + j'.val ≤ k'.val) := by simp only [kd] at hc; omega
              simp [hle1, hgt, f3Mul_zero_right]
            · simp [hle1, f3Mul_zero_left]
          · simp [hk]
      rw [h1]
      have hrange_split : ∀ (a b : Nat),
          List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
        intro a b; induction b with
        | zero => simp
        | succ b ih =>
          rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
            List.append_assoc]
          simp
      let fn : Nat → F3 := fun iv =>
        if i'.val ≤ iv ∧ iv ≤ i'.val + kd.val then
          f3Mul (if h2 : iv - i'.val < n then p ⟨iv - i'.val, h2⟩ else f3Zero)
            (unitInvAuxF3 n hn p (i'.val + kd.val - iv))
        else f3Zero
      have hn1 : n = (i'.val + (kd.val + 1)) + (n - (i'.val + kd.val + 1)) := by
        have := k'.isLt; simp only [kd]; omega
      change sumF3 (List.range n) fn = _
      rw [sumF3_range_eq n _ hn1, hrange_split, hrange_split, sumF3_append, sumF3_append]
      have hz1 : sumF3 (List.range i'.val) fn = f3Zero := by
        rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
        intro iv hiv
        have hiv' : iv < i'.val := List.mem_range.mp hiv
        have hnot : ¬ (i'.val ≤ iv ∧ iv ≤ i'.val + kd.val) := by omega
        simp only [fn, hnot, ↓reduceIte]
      have hz2 :
          sumF3 ((List.range (n - (i'.val + kd.val + 1))).map (i'.val + (kd.val + 1) + ·)) fn =
          f3Zero := by
        rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
        intro iv hiv; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hiv
        have hnot :
            ¬ (i'.val ≤ i'.val + (kd.val + 1) + x ∧
               i'.val + (kd.val + 1) + x ≤ i'.val + kd.val) := by omega
        simp only [fn, hnot, ↓reduceIte]
      rw [hz1, hz2, f3Add_zero_left, f3Add_zero_right, sumF3_map]
      apply sumF3_congr; intro u hu
      have hu' := List.mem_range.mp hu
      have hc : i'.val ≤ i'.val + u ∧ i'.val + u ≤ i'.val + kd.val := by omega
      have hsub1 : i'.val + u - i'.val = u := by omega
      have hsub2 : i'.val + kd.val - (i'.val + u) = kd.val - u := by omega
      simp [fn, hc, hsub1, hsub2]
    have hgoal :
        sumF3 (List.finRange n) (fun i =>
          if hk : i.val + j'.val < n then
            f3Mul (mulMatTF3 n p i' i) (mulMatF3 n (unitInvF3 n hn p) k' ⟨i.val + j'.val, hk⟩)
          else f3Zero) =
        sumF3 (List.finRange n) (fun s => f3Mul (mulMatF3 n p kd s) (unitInvF3 n hn p s)) := by
      rw [h_lhs, h_rhs, sumF3_perm (List.reverse_perm _).symm, range_reverse_eq_F3, sumF3_map]
      apply sumF3_congr; intro t ht
      have ht' := List.mem_range.mp ht
      have hsub : kd.val - (kd.val - t) = t := by omega
      simp [hsub]
    rw [hgoal, hinv]
    by_cases heq : i'.val + j'.val = k'.val
    · have : kd.val = 0 := by simp [kd]; omega
      simp [PolyTruncF3, heq, this]; rfl
    · have : kd.val ≠ 0 := by simp [kd]; omega
      simp [PolyTruncF3, heq, this]; rfl
  · have hne : i'.val + j'.val ≠ k'.val := by omega
    simp only [PolyTruncF3, hne, ↓reduceIte]
    have hzero :
        sumF3 (List.finRange n) (fun i =>
          sumF3 (List.finRange n) (fun k =>
            f3Mul (f3Mul (mulMatTF3 n p i' i) (mulMatF3 n (unitInvF3 n hn p) k' k))
              (PolyTruncF3 n i j' k))) = f3Zero := by
      rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro i _
      rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro k _
      unfold mulMatTF3 mulMatF3
      by_cases h1 : i'.val ≤ i.val
      · by_cases h2 : k.val ≤ k'.val
        · have h3 : i.val + j'.val ≠ k.val := by omega
          simp only [PolyTruncF3, h1, ↓reduceDIte, h2, h3, ↓reduceIte]
          exact f3Mul_zero_right _
        · simp [h1, h2, f3Mul_zero_right, f3Mul_zero_left]
      · simp [h1, f3Mul_zero_left]
    exact hzero

/-- Symmetric right-multiplication automorphism `(id, mulMatTF3 n q, mulMatF3 n q⁻¹)` of `PolyTruncF3 n`. -/
theorem unit_aut_right_F3 (n : Nat) (hn : 0 < n) (q : Fin n → F3) (hq0 : q ⟨0, hn⟩ ≠ f3Zero) :
    ∀ i' j' k' : Fin n,
      transformTensorF3 (PolyTruncF3 n) (idMatF3 n) (mulMatTF3 n q) (mulMatF3 n (unitInvF3 n hn q)) i' j' k' =
      PolyTruncF3 n i' j' k' := by
  intro i' j' k'
  have hL := unit_aut_left_F3 n hn q hq0 j' i' k'
  unfold transformTensorF3 at hL ⊢
  rw [sumF3_comm (List.finRange n) (List.finRange n)]
  have hswap :
      (sumF3 (List.finRange n) fun j => sumF3 (List.finRange n) fun i =>
        sumF3 (List.finRange n) fun k =>
          f3Mul (f3Mul (f3Mul (idMatF3 n i' i) (mulMatTF3 n q j' j))
            (mulMatF3 n (unitInvF3 n hn q) k' k))
            (PolyTruncF3 n i j k)) =
      (sumF3 (List.finRange n) fun j => sumF3 (List.finRange n) fun i =>
        sumF3 (List.finRange n) fun k =>
          f3Mul (f3Mul (f3Mul (mulMatTF3 n q j' j) (idMatF3 n i' i))
            (mulMatF3 n (unitInvF3 n hn q) k' k))
            (PolyTruncF3 n j i k)) := by
    apply sumF3_congr; intro j _
    apply sumF3_congr; intro i _
    apply sumF3_congr; intro k _
    have hP : PolyTruncF3 n i j k = PolyTruncF3 n j i k := by
      simp [PolyTruncF3, Nat.add_comm]
    rw [hP, f3Mul_comm (idMatF3 n i' i) (mulMatTF3 n q j' j)]
  have hPT : PolyTruncF3 n j' i' k' = PolyTruncF3 n i' j' k' := by
    simp [PolyTruncF3, Nat.add_comm]
  rw [hswap, hL, hPT]

/-- Reversed polynomial `rev_x(k) = x(n - 1 - k)` turns `x` with `x(n-1) ≠ 0` into a unit
    whose inverse `mulMatTF3 n (unitInvF3 n hn rev_x)` sends `x` to `e_{n-1}`. -/
theorem mulMatTF3_inv_kills_below (n : Nat) (hn : 0 < n) (x : Fin n → F3)
    (hx : x ⟨n - 1, by omega⟩ ≠ f3Zero) :
    let revx : Fin n → F3 := fun k => x ⟨n - 1 - k.val, by omega⟩
    ∀ i' : Fin n,
      matVecF3 (mulMatTF3 n (unitInvF3 n hn revx)) x i' =
      if i'.val = n - 1 then f3One else f3Zero := by
  intro revx i'
  have hrev0 : revx ⟨0, hn⟩ ≠ f3Zero := by
    change x ⟨n - 1 - 0, by omega⟩ ≠ f3Zero
    simpa using hx
  let k : Fin n := ⟨n - 1 - i'.val, by omega⟩
  have hinv := mul_unitInvF3 n hn revx hrev0 k
  have heq :
      matVecF3 (mulMatTF3 n (unitInvF3 n hn revx)) x i' =
      sumF3 (List.finRange n) (fun j => f3Mul (mulMatF3 n (unitInvF3 n hn revx) k j) (revx j)) := by
    unfold matVecF3
    have h1 :
        sumF3 (List.finRange n) (fun p => f3Mul (mulMatTF3 n (unitInvF3 n hn revx) i' p) (x p)) =
        sumF3 (List.range n) (fun pv =>
          if hp : pv < n then
            f3Mul (mulMatTF3 n (unitInvF3 n hn revx) i' ⟨pv, hp⟩) (x ⟨pv, hp⟩)
          else f3Zero) := by
      rw [← finRange_map_val_F3, sumF3_map]
      apply sumF3_congr; intro p _
      simp [p.isLt]
    have h2 :
        sumF3 (List.finRange n) (fun j => f3Mul (mulMatF3 n (unitInvF3 n hn revx) k j) (revx j)) =
        sumF3 (List.range n) (fun jv =>
          if hj : jv < n then
            f3Mul (mulMatF3 n (unitInvF3 n hn revx) k ⟨jv, hj⟩) (revx ⟨jv, hj⟩)
          else f3Zero) := by
      rw [← finRange_map_val_F3, sumF3_map]
      apply sumF3_congr; intro j _
      simp [j.isLt]
    rw [h1, h2]
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [sumF3_range_eq n ((n - 1) + 1) hn_eq, sumF3_perm (List.reverse_perm _).symm,
      range_reverse_eq_F3, sumF3_map]
    rw [sumF3_range_eq n ((n - 1) + 1) hn_eq]
    apply sumF3_congr; intro jv hjv
    have hjlt : jv < n := by have := List.mem_range.mp hjv; omega
    have hplt : n - 1 - jv < n := by omega
    simp only [hjlt, hplt, ↓reduceDIte, mulMatTF3, mulMatF3, revx]
    have hle_iff : (i'.val ≤ n - 1 - jv) ↔ (jv ≤ k.val) := by simp only [k]; omega
    by_cases hle : jv ≤ k.val
    · have hle' : i'.val ≤ n - 1 - jv := hle_iff.mpr hle
      have hsub : (n - 1 - jv) - i'.val = k.val - jv := by simp only [k]; omega
      simp [hle, hle', hsub]
    · have hle' : ¬ (i'.val ≤ n - 1 - jv) := fun h => hle (hle_iff.mp h)
      simp [hle, hle']
  rw [heq, hinv]
  have hk_iff : (k.val = 0) ↔ (i'.val = n - 1) := by
    simp only [k]; have := i'.isLt; omega
  by_cases h0 : i'.val = n - 1
  · have : k.val = 0 := hk_iff.mpr h0; simp [h0, this]
  · have : k.val ≠ 0 := fun e => h0 (hk_iff.mp e); simp [h0, this]

theorem matVecF3_id {n : Nat} (x : Fin n → F3) :
    matVecF3 (idMatF3 n) x = x := by
  funext i
  unfold matVecF3
  rw [sumF3_singleton_fin i]
  · simp [idMatF3, f3Mul_one_left]
  · intro j hj; have : i ≠ j := fun e => hj e.symm; simp [idMatF3, this, f3Mul_zero_left]

/-! ### Main Theorems: Lemma 2.3 over F_3 (`F3_T_rank_ge_M_add_two`, converse, `T_n` monotonicity) -/

/-- **Lemma 2.3 over F_3 (Lower Bound)**:
    For every `n >= 2`, any rank-`r` bilinear scheme of `T_n = PolyTruncF3 n` over F_3
    has `2 <= r` and induces a rank-`(r - 2)` bilinear scheme of `M(n - 1, n) = PolyPartF3 (n - 1) n`.
    Equivalently: `rk_{F_3}(T_n) >= rk_{F_3}(M(n - 1, n)) + 2`. -/
theorem F3_T_rank_ge_M_add_two (n r : Nat) (hn : 2 ≤ n)
    (u v w : Fin r → Fin n → F3)
    (h : IsScheme3F3 (PolyTruncF3 n) r u v w) :
    2 ≤ r ∧ ∃ (u' v' : Fin (r - 2) → Fin (n - 1) → F3) (w' : Fin (r - 2) → Fin n → F3),
      IsScheme3F3 (PolyPartF3 (n - 1) n) (r - 2) u' v' w' := by
  have hn0 : 0 < n := by omega
  let eTop : Fin n := ⟨n - 1, by omega⟩
  let eBot : Fin n := ⟨0, hn0⟩
  -- Step 1: Find t1 with u t1 (n - 1) ≠ 0 (from T_n(n-1, 0, n-1) = 1).
  have ht1_sum :
      sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u t eTop) (v t eBot)) (w t eTop)) ≠ f3Zero := by
    rw [h eTop eBot eTop]
    simp [PolyTruncF3, eTop, eBot]
    exact f3One_ne_zero
  obtain ⟨t1, _, ht1_all⟩ := exists_nz_of_sumF3_nz ht1_sum
  have hu_t1 : u t1 eTop ≠ f3Zero :=
    f3Mul_ne_zero_left _ _ (f3Mul_ne_zero_left _ _ ht1_all)
  -- Apply unit_aut_left_F3 with p = unitInvF3(rev(u t1)) so u1 t1 = e_{n-1}.
  let revU : Fin n → F3 := fun k => u t1 ⟨n - 1 - k.val, by omega⟩
  let p : Fin n → F3 := unitInvF3 n hn0 revU
  have hp0 : p eBot ≠ f3Zero := by
    change unitInvAuxF3 n hn0 revU 0 ≠ f3Zero
    simp only [unitInvAuxF3]
    exact f3Inv_ne_zero _ (by simpa [revU, eTop] using hu_t1)
  let u1 := fun t => matVecF3 (mulMatTF3 n p) (u t)
  let v1 := fun t => matVecF3 (idMatF3 n) (v t)
  let w1 := fun t => matVecF3 (mulMatF3 n (unitInvF3 n hn0 p)) (w t)
  have h1 : IsScheme3F3 (PolyTruncF3 n) r u1 v1 w1 :=
    IsScheme3F3_of_aut h (mulMatTF3 n p) (idMatF3 n) (mulMatF3 n (unitInvF3 n hn0 p))
      (unit_aut_left_F3 n hn0 p hp0)
  have hu1_t1 : ∀ i : Fin n, u1 t1 i = if i.val = n - 1 then f3One else f3Zero :=
    mulMatTF3_inv_kills_below n hn0 (u t1) hu_t1
  -- Step 2: Find t2 with u1 t2 0 ≠ 0 and v1 t2 (n - 1) ≠ 0 (from T_n(0, n-1, n-1) = 1).
  have ht2_sum :
      sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u1 t eBot) (v1 t eTop)) (w1 t eTop)) ≠ f3Zero := by
    rw [h1 eBot eTop eTop]
    simp [PolyTruncF3, eTop, eBot]
    exact f3One_ne_zero
  obtain ⟨t2, _, ht2_all⟩ := exists_nz_of_sumF3_nz ht2_sum
  have huv1_t2 : f3Mul (u1 t2 eBot) (v1 t2 eTop) ≠ f3Zero :=
    f3Mul_ne_zero_left _ _ ht2_all
  have hu1_t2_0 : u1 t2 eBot ≠ f3Zero := f3Mul_ne_zero_left _ _ huv1_t2
  have hv1_t2 : v1 t2 eTop ≠ f3Zero := f3Mul_ne_zero_right _ _ huv1_t2
  have ht1_ne_t2 : t1 ≠ t2 := by
    intro heq
    rw [← heq, hu1_t1 eBot] at hu1_t2_0
    have : ¬ ((0 : Nat) = n - 1) := by omega
    simp [eBot, this] at hu1_t2_0
  have hr2 : 2 ≤ r := by
    have hlt1 := t1.isLt; have hlt2 := t2.isLt
    have hval : t1.val ≠ t2.val := fun e => ht1_ne_t2 (Fin.ext e)
    omega
  -- Apply unit_aut_right_F3 with q = unitInvF3(rev(v1 t2)) so v2 t2 = e_{n-1} while u2 = u1.
  let revV : Fin n → F3 := fun k => v1 t2 ⟨n - 1 - k.val, by omega⟩
  let q : Fin n → F3 := unitInvF3 n hn0 revV
  have hq0 : q eBot ≠ f3Zero := by
    change unitInvAuxF3 n hn0 revV 0 ≠ f3Zero
    simp only [unitInvAuxF3]
    exact f3Inv_ne_zero _ (by simpa [revV, eTop] using hv1_t2)
  let u2 := fun t => matVecF3 (idMatF3 n) (u1 t)
  let v2 := fun t => matVecF3 (mulMatTF3 n q) (v1 t)
  let w2 := fun t => matVecF3 (mulMatF3 n (unitInvF3 n hn0 q)) (w1 t)
  have h2 : IsScheme3F3 (PolyTruncF3 n) r u2 v2 w2 :=
    IsScheme3F3_of_aut h1 (idMatF3 n) (mulMatTF3 n q) (mulMatF3 n (unitInvF3 n hn0 q))
      (unit_aut_right_F3 n hn0 q hq0)
  have hu2_t1 : ∀ i : Fin n, u2 t1 i = if i.val = n - 1 then f3One else f3Zero := by
    intro i; simp only [u2, matVecF3_id]; exact hu1_t1 i
  have hv2_t2 : ∀ j : Fin n, v2 t2 j = if j.val = n - 1 then f3One else f3Zero :=
    mulMatTF3_inv_kills_below n hn0 (v1 t2) hv1_t2
  -- Step 3: Drop t1 and t2 from List.finRange r and restrict i, j to Fin (n - 1).
  let rem : List (Fin r) := ((List.finRange r).erase t1).erase t2
  have ht2_mem_er : t2 ∈ (List.finRange r).erase t1 := by
    have hp := List.perm_cons_erase (List.mem_finRange t1)
    have hmem : t2 ∈ t1 :: (List.finRange r).erase t1 := hp.mem_iff.mp (List.mem_finRange t2)
    rcases List.mem_cons.mp hmem with hEq | hIn
    · exact absurd hEq.symm ht1_ne_t2
    · exact hIn
  have hrem_len : rem.length = r - 2 := by
    have hlen1 := List.length_erase_of_mem (List.mem_finRange t1)
    have hlen2 := List.length_erase_of_mem ht2_mem_er
    simp only [List.length_finRange] at hlen1
    simp only [rem, hlen2, hlen1]
    omega
  let idx : Fin (r - 2) → Fin r := fun s => rem[s.val]'(by omega)
  let u' : Fin (r - 2) → Fin (n - 1) → F3 := fun s i => u2 (idx s) ⟨i.val, by omega⟩
  let v' : Fin (r - 2) → Fin (n - 1) → F3 := fun s j => v2 (idx s) ⟨j.val, by omega⟩
  let w' : Fin (r - 2) → Fin n → F3 := fun s k => w2 (idx s) k
  refine ⟨hr2, u', v', w', ?_⟩
  intro i j k
  let iN : Fin n := ⟨i.val, by omega⟩
  let jN : Fin n := ⟨j.val, by omega⟩
  have hfull := h2 iN jN k
  have h_eq_rem :
      sumF3 rem (fun t => f3Mul (f3Mul (u2 t iN) (v2 t jN)) (w2 t k)) =
      sumF3 (List.finRange (r - 2)) (fun s => f3Mul (f3Mul (u' s i) (v' s j)) (w' s k)) := by
    have hrem_map : rem = (List.finRange (r - 2)).map idx := by
      apply List.ext_getElem
      · simp [hrem_len]
      · intro a ha1 ha2; simp [idx]
    rw [hrem_map, sumF3_map]
  rw [← h_eq_rem]
  have hp1 : (List.finRange r).Perm (t1 :: (List.finRange r).erase t1) :=
    List.perm_cons_erase (List.mem_finRange t1)
  have hp2 : ((List.finRange r).erase t1).Perm (t2 :: rem) :=
    List.perm_cons_erase ht2_mem_er
  rw [sumF3_perm hp1, sumF3, sumF3_perm hp2, sumF3] at hfull
  have hu_t1_z : u2 t1 iN = f3Zero := by
    rw [hu2_t1 iN]
    have : iN.val ≠ n - 1 := by simp only [iN]; have := i.isLt; omega
    simp [this]
  have hv_t2_z : v2 t2 jN = f3Zero := by
    rw [hv2_t2 jN]
    have : jN.val ≠ n - 1 := by simp only [jN]; have := j.isLt; omega
    simp [this]
  rw [hu_t1_z, hv_t2_z] at hfull
  simp only [f3Mul_zero_left, f3Mul_zero_right, f3Add_zero_left] at hfull
  exact hfull

/-- **Lemma 2.3 over F_3 (Upper Bound / Converse)**:
    For every `n >= 2`, any rank-`r` bilinear scheme of `M(n - 1, n) = PolyPartF3 (n - 1) n`
    extends by two rank-1 terms `(e_{n-1}, e_0, e_{n-1})` and `(e_0, e_{n-1}, e_{n-1})`
    to a rank-`(r + 2)` bilinear scheme of `T_n = PolyTruncF3 n`. -/
theorem F3_T_rank_le_M_add_two (n r : Nat) (hn : 2 ≤ n)
    (u' v' : Fin r → Fin (n - 1) → F3) (w' : Fin r → Fin n → F3)
    (h : IsScheme3F3 (PolyPartF3 (n - 1) n) r u' v' w') :
    ∃ (u v w : Fin (r + 2) → Fin n → F3),
      IsScheme3F3 (PolyTruncF3 n) (r + 2) u v w := by
  let u : Fin (r + 2) → Fin n → F3 := fun t i =>
    if ht : t.val < r then
      if hi : i.val < n - 1 then u' ⟨t.val, ht⟩ ⟨i.val, hi⟩ else f3Zero
    else if t.val = r then
      if i.val = n - 1 then f3One else f3Zero
    else
      if i.val = 0 then f3One else f3Zero
  let v : Fin (r + 2) → Fin n → F3 := fun t j =>
    if ht : t.val < r then
      if hj : j.val < n - 1 then v' ⟨t.val, ht⟩ ⟨j.val, hj⟩ else f3Zero
    else if t.val = r then
      if j.val = 0 then f3One else f3Zero
    else
      if j.val = n - 1 then f3One else f3Zero
  let w : Fin (r + 2) → Fin n → F3 := fun t k =>
    if ht : t.val < r then w' ⟨t.val, ht⟩ k
    else if k.val = n - 1 then f3One else f3Zero
  refine ⟨u, v, w, ?_⟩
  intro i j k
  let F : Fin (r + 2) → F3 := fun t => f3Mul (f3Mul (u t i) (v t j)) (w t k)
  change sumF3 (List.finRange (r + 2)) F = PolyTruncF3 n i j k
  have hsum_split :
      sumF3 (List.finRange (r + 2)) F =
      f3Add (sumF3 (List.finRange r) (fun s => F ⟨s.val, by omega⟩))
        (f3Add (F ⟨r, by omega⟩) (F ⟨r + 1, by omega⟩)) := by
    let Fnat : Nat → F3 := fun t => if ht : t < r + 2 then F ⟨t, ht⟩ else f3Zero
    have h1 : sumF3 (List.finRange (r + 2)) F = sumF3 (List.range (r + 2)) Fnat := by
      rw [← sumF3_finRange_eq_range]
      apply sumF3_congr; intro t _
      simp [Fnat, t.isLt]
    have hsplit : List.range (r + 2) = List.range r ++ [r, r + 1] := by
      simp [List.range_succ, List.append_assoc]
    rw [h1, hsplit, sumF3_append]
    have hleft :
        sumF3 (List.range r) Fnat =
        sumF3 (List.finRange r) (fun s => F ⟨s.val, by omega⟩) := by
      rw [← sumF3_finRange_eq_range]
      apply sumF3_congr; intro s _
      have hlt : s.val < r + 2 := by omega
      simp [Fnat, hlt]
    have hright : sumF3 [r, r + 1] Fnat = f3Add (F ⟨r, by omega⟩) (F ⟨r + 1, by omega⟩) := by
      simp only [sumF3, Fnat, Nat.lt_add_one, ↓reduceDIte, show r < r + 2 by omega]
      change f3Add (F ⟨r, by omega⟩) (f3Add (F ⟨r + 1, by omega⟩) f3Zero) =
        f3Add (F ⟨r, by omega⟩) (F ⟨r + 1, by omega⟩)
      rw [f3Add_zero_right]
    rw [hleft, hright]
  rw [hsum_split]
  have hFr : F ⟨r, by omega⟩ =
      f3Mul (f3Mul (if i.val = n - 1 then f3One else f3Zero) (if j.val = 0 then f3One else f3Zero))
        (if k.val = n - 1 then f3One else f3Zero) := by
    simp [F, u, v, w]
  have hFr1 : F ⟨r + 1, by omega⟩ =
      f3Mul (f3Mul (if i.val = 0 then f3One else f3Zero) (if j.val = n - 1 then f3One else f3Zero))
        (if k.val = n - 1 then f3One else f3Zero) := by
    have hne : r + 1 ≠ r := by omega
    have hlt : ¬ (r + 1 < r) := by omega
    simp [F, u, v, w, hlt]
  by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
  · have hmain :
        sumF3 (List.finRange r) (fun s => F ⟨s.val, by omega⟩) =
        PolyPartF3 (n - 1) n ⟨i.val, hi⟩ ⟨j.val, hj⟩ k := by
      rw [← h ⟨i.val, hi⟩ ⟨j.val, hj⟩ k]
      apply sumF3_congr; intro s _
      simp [F, u, v, w, s.isLt, hi, hj]
    have hz1 : F ⟨r, by omega⟩ = f3Zero := by
      rw [hFr]; have : i.val ≠ n - 1 := by omega
      simp [this, f3Mul_zero_left]
    have hz2 : F ⟨r + 1, by omega⟩ = f3Zero := by
      rw [hFr1]; have : j.val ≠ n - 1 := by omega
      simp [this, f3Mul_zero_right, f3Mul_zero_left]
    rw [hmain, hz1, hz2, f3Add_zero_right, f3Add_zero_right]
    rfl
  · have hi_eq : i.val < n - 1 := hi
    have hj_eq : j.val = n - 1 := by have := j.isLt; omega
    have hmain : sumF3 (List.finRange r) (fun s => F ⟨s.val, by omega⟩) = f3Zero := by
      rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro s _
      simp [F, v, s.isLt, hj, f3Mul_zero_right, f3Mul_zero_left]
    have hz1 : F ⟨r, by omega⟩ = f3Zero := by
      rw [hFr]; have : i.val ≠ n - 1 := by omega
      simp [this, f3Mul_zero_left]
    rw [hmain, hz1, f3Add_zero_left, f3Add_zero_left, hFr1]
    simp only [hj_eq, ↓reduceIte]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, f3Mul_one_left, PolyTruncF3, Nat.zero_add]
      by_cases hk : k.val = n - 1
      · simp [hk, hj_eq]; rfl
      · have hk' : n - 1 ≠ k.val := fun e => hk e.symm
        simp [hk, hj_eq, hk']; rfl
    · simp only [hi0, ↓reduceIte, f3Mul_zero_left]
      have hne : i.val + (n - 1) ≠ k.val := by have := k.isLt; omega
      simp [PolyTruncF3, hj_eq, hne]; rfl
  · have hi_eq : i.val = n - 1 := by have := i.isLt; omega
    have hmain : sumF3 (List.finRange r) (fun s => F ⟨s.val, by omega⟩) = f3Zero := by
      rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro s _
      simp [F, u, s.isLt, hi, f3Mul_zero_left]
    have hz2 : F ⟨r + 1, by omega⟩ = f3Zero := by
      rw [hFr1]; have : j.val ≠ n - 1 := by omega
      simp [this, f3Mul_zero_right, f3Mul_zero_left]
    rw [hmain, hz2, f3Add_zero_left, f3Add_zero_right, hFr]
    simp only [hi_eq, ↓reduceIte]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, f3Mul_one_left, PolyTruncF3, Nat.add_zero]
      by_cases hk : k.val = n - 1
      · simp [hk, hi_eq]; rfl
      · have hk' : n - 1 ≠ k.val := fun e => hk e.symm
        simp [hk, hi_eq, hk']; rfl
    · simp only [hj0, ↓reduceIte, f3Mul_zero_right, f3Mul_zero_left]
      have hne : (n - 1) + j.val ≠ k.val := by have := k.isLt; omega
      simp [PolyTruncF3, hi_eq, hne]; rfl
  · have hi_eq : i.val = n - 1 := by have := i.isLt; omega
    have hj_eq : j.val = n - 1 := by have := j.isLt; omega
    have hmain : sumF3 (List.finRange r) (fun s => F ⟨s.val, by omega⟩) = f3Zero := by
      rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro s _
      simp [F, u, s.isLt, hi, f3Mul_zero_left]
    have hz1 : F ⟨r, by omega⟩ = f3Zero := by
      rw [hFr]; have : j.val ≠ 0 := by omega
      simp [this, f3Mul_zero_right, f3Mul_zero_left]
    have hz2 : F ⟨r + 1, by omega⟩ = f3Zero := by
      rw [hFr1]; have : i.val ≠ 0 := by omega
      simp [this, f3Mul_zero_left]
    rw [hmain, hz1, hz2, f3Add_zero_right, f3Add_zero_right]
    have hne : i.val + j.val ≠ k.val := by have := k.isLt; omega
    simp [PolyTruncF3, hne]; rfl

/-- **Monotonicity of `T_n` over F_3**:
    For every `n >= 2`, `rk_{F_3}(T_n) >= rk_{F_3}(T_{n-1}) + 2`. -/
theorem F3_T_rank_ge_T_pred_add_two (n r : Nat) (hn : 2 ≤ n)
    (u v w : Fin r → Fin n → F3)
    (h : IsScheme3F3 (PolyTruncF3 n) r u v w) :
    2 ≤ r ∧ ∃ (u' v' w' : Fin (r - 2) → Fin (n - 1) → F3),
      IsScheme3F3 (PolyTruncF3 (n - 1)) (r - 2) u' v' w' := by
  obtain ⟨hr2, u', v', w', hM⟩ := F3_T_rank_ge_M_add_two n r hn u v w h
  refine ⟨hr2, u', v', (fun s k => w' s ⟨k.val, by omega⟩), ?_⟩
  intro i j k
  exact hM i j ⟨k.val, by omega⟩

/-- Direct impossibility lifting over F_3:
    any impossibility proof for `M(n - 1, n)` at rank `r - 2` lifts to `T_n` at rank `r`. -/
theorem F3_T_no_scheme_of_M (n r : Nat) (hn : 2 ≤ n)
    (hM : ∀ (u' v' : Fin (r - 2) → Fin (n - 1) → F3) (w' : Fin (r - 2) → Fin n → F3),
      ¬ IsScheme3F3 (PolyPartF3 (n - 1) n) (r - 2) u' v' w')
    (u v w : Fin r → Fin n → F3) :
    ¬ IsScheme3F3 (PolyTruncF3 n) r u v w := by
  intro h
  have ⟨_, u', v', w', hsub⟩ := F3_T_rank_ge_M_add_two n r hn u v w h
  exact hM u' v' w' hsub

end F2Schemata

#print axioms F2Schemata.F3_T_rank_ge_M_add_two
#print axioms F2Schemata.F3_T_rank_ge_T_pred_add_two
#print axioms F2Schemata.F3_T_no_scheme_of_M
