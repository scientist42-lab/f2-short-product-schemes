import Meaning
import Spec
import CoreLemmas

/-!
# Pure Lean-4-Kernel Proof of Lemma 2.3 (`core/Lemma23.lean`)

Proves universally for ALL `n >= 2` over F_2 (zero Mathlib, zero `native_decide`):
  - `unit_aut_left`: left-multiplication by any unit `p` (`p 0 = true`) in `F_2[x]/(x^n)`
    paired with `p⁻¹` on the output mode preserves `PolyTruncF2 n`.
  - `unit_aut_right`: right-multiplication by any unit `q` (`q 0 = true`) paired with `q⁻¹`
    on the output mode preserves `PolyTruncF2 n`.
  - `T_rank_ge_M_add_two`: for all `n >= 2`, any rank-`r` bilinear scheme of `T_n = PolyTruncF2 n`
    satisfies `2 <= r` and yields a rank-`(r - 2)` bilinear scheme of `M(n - 1, n) = PolyPartF2 (n - 1) n`.
    Hence `rk_{F_2}(T_n) >= rk_{F_2}(M(n - 1, n)) + 2` for every `n >= 2`!
-/

open Meaning

namespace F2Schemata

/-! ### Polynomial multiplication & explicit inversion in `F_2[x]/(x^n)` -/

def mulMat (n : Nat) (p : Fin n → Bool) : Fin n → Fin n → Bool :=
  fun k i => if h : i.val ≤ k.val then p ⟨k.val - i.val, by omega⟩ else false

def mulMatT (n : Nat) (p : Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i k => mulMat n p k i

def unitInvAux (n : Nat) (p : Fin n → Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
    lx (List.finRange (k + 1)) (fun j =>
      let d := k + 1 - j.val
      (if hd : d < n then p ⟨d, hd⟩ else false) && unitInvAux n p j.val)

def unitInv (n : Nat) (p : Fin n → Bool) : Fin n → Bool :=
  fun k => unitInvAux n p k.val

private theorem lx_append_bool {α : Type} (l1 l2 : List α) (f : α → Bool) :
    lx (l1 ++ l2) f = (lx l1 f ^^ lx l2 f) := by
  induction l1 with
  | nil => simp [lx]
  | cons a l ih => simp only [List.cons_append, lx, ih, Bool.xor_assoc]

private theorem lx_map_bool {α β : Type} (l : List α) (f : α → β) (g : β → Bool) :
    lx (l.map f) g = lx l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lx, ih]

private theorem finRange_map_val (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem lx_range_eq (a b : Nat) (h : a = b) (f : Nat → Bool) :
    lx (List.range a) f = lx (List.range b) f := by
  subst h; rfl

private theorem lx_range_cut (a b : Nat) (f : Nat → Bool) :
    lx (List.range (a + b)) (fun j => if j < a then f j else false) = lx (List.range a) f := by
  induction b with
  | zero =>
    simp only [Nat.add_zero]
    apply lx_congr; intro j hj
    have := List.mem_range.mp hj
    simp [this]
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, lx_append_bool, ih]
    have hlt : ¬ (a + b < a) := by omega
    simp [lx, hlt]

private theorem lx_finRange_eq_range (k : Nat) (f : Nat → Bool) :
    lx (List.finRange k) (fun j => f j.val) = lx (List.range k) f := by
  rw [← finRange_map_val, lx_map_bool]

private theorem range_reverse_eq (m : Nat) :
    (List.range (m + 1)).reverse = (List.range (m + 1)).map (fun t => m - t) := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_reverse, List.length_range, List.getElem_range, List.getElem_map]
    omega

private theorem lx_singleton_fin {n : Nat} (j0 : Fin n) (f : Fin n → Bool)
    (hz : ∀ j : Fin n, j ≠ j0 → f j = false) :
    lx (List.finRange n) f = f j0 := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → j0 ∈ l → (∀ j ∈ l, j ≠ j0 → f j = false) → lx l f = f j0 := by
    intro l hnd hmem hzl
    induction l with
    | nil => cases hmem
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [lx]
      by_cases ha : a = j0
      · subst ha
        have hrest : lx l f = false := by
          rw [lx_congr (g := fun _ => false), lx_false]
          intro j hj; exact hzl j (by simp [hj]) (fun e => hnd.1 (e ▸ hj))
        rw [hrest, Bool.xor_false]
      · have hfa : f a = false := hzl a (by simp) ha
        have hmem' : j0 ∈ l := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl ha
          · exact h
        rw [hfa, Bool.false_xor, ih hnd.2 hmem' (fun j hj => hzl j (by simp [hj]))]
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j0) (fun j _ => hz j)

private theorem exists_true_of_lx_true {α : Type} {l : List α} {f : α → Bool}
    (h : lx l f = true) : ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp [lx] at h
  | cons a l ih =>
    simp only [lx] at h
    cases hfa : f a with
    | true => exact ⟨a, by simp, hfa⟩
    | false =>
      rw [hfa, Bool.false_xor] at h
      obtain ⟨b, hb, hfb⟩ := ih h
      exact ⟨b, by simp [hb], hfb⟩

theorem unitInv_mul (n : Nat) (hn : 0 < n) (p : Fin n → Bool) (hp0 : p ⟨0, hn⟩ = true) (k : Fin n) :
    lx (List.finRange n) (fun j => mulMat n p k j && unitInv n p j) = decide (k.val = 0) := by
  rcases k with ⟨m, hm⟩
  have hsplit : lx (List.finRange n) (fun j => mulMat n p ⟨m, hm⟩ j && unitInv n p j) =
      lx (List.range (m + 1)) (fun j =>
        (if hd : m - j < n then p ⟨m - j, hd⟩ else false) && unitInvAux n p j) := by
    have h1 : lx (List.finRange n) (fun j => mulMat n p ⟨m, hm⟩ j && unitInv n p j) =
        lx (List.range n) (fun j =>
          if j < m + 1 then (if hd : m - j < n then p ⟨m - j, hd⟩ else false) && unitInvAux n p j else false) := by
      rw [← finRange_map_val, lx_map_bool]
      apply lx_congr; intro a _
      unfold mulMat unitInv
      by_cases hle : a.val ≤ m
      · have hlt : a.val < m + 1 := by omega
        have hd : m - a.val < n := by omega
        simp [hle, hlt, hd]
      · have hlt : ¬ (a.val < m + 1) := by omega
        simp [hle, hlt]
    rw [h1, lx_range_eq n ((m + 1) + (n - (m + 1))) (by omega)]
    exact lx_range_cut (m + 1) (n - (m + 1)) _
  rw [hsplit]
  cases m with
  | zero =>
    simp [List.range_succ, lx, unitInvAux, hn, hp0]
  | succ m' =>
    rw [List.range_succ, lx_append_bool]
    have hlast : lx [m' + 1] (fun j =>
        (if hd : m' + 1 - j < n then p ⟨m' + 1 - j, hd⟩ else false) && unitInvAux n p j) =
        unitInvAux n p (m' + 1) := by
      simp [lx, Nat.sub_self, hn, hp0]
    rw [hlast]
    have hfirst : lx (List.range (m' + 1)) (fun j =>
        (if hd : m' + 1 - j < n then p ⟨m' + 1 - j, hd⟩ else false) && unitInvAux n p j) =
        unitInvAux n p (m' + 1) := by
      rw [← lx_finRange_eq_range, unitInvAux]
    rw [hfirst, Bool.xor_self]
    rfl

theorem mul_unitInv (n : Nat) (hn : 0 < n) (p : Fin n → Bool) (hp0 : p ⟨0, hn⟩ = true) (k : Fin n) :
    lx (List.finRange n) (fun j => mulMat n (unitInv n p) k j && p j) = decide (k.val = 0) := by
  rw [← unitInv_mul n hn p hp0 k]
  have hL : lx (List.finRange n) (fun j => mulMat n (unitInv n p) k j && p j) =
      lx (List.range (k.val + 1)) (fun j =>
        unitInvAux n p (k.val - j) && (if hj : j < n then p ⟨j, hj⟩ else false)) := by
    have h1 : lx (List.finRange n) (fun j => mulMat n (unitInv n p) k j && p j) =
        lx (List.range n) (fun j =>
          if j < k.val + 1 then unitInvAux n p (k.val - j) && (if hj : j < n then p ⟨j, hj⟩ else false) else false) := by
      rw [← finRange_map_val, lx_map_bool]
      apply lx_congr; intro a _
      unfold mulMat unitInv
      by_cases hle : a.val ≤ k.val
      · have hlt : a.val < k.val + 1 := by omega
        simp [hle, hlt, a.isLt]
      · have hlt : ¬ (a.val < k.val + 1) := by omega
        simp [hle, hlt]
    rw [h1, lx_range_eq n ((k.val + 1) + (n - (k.val + 1))) (by omega)]
    exact lx_range_cut (k.val + 1) (n - (k.val + 1)) _
  have hR : lx (List.finRange n) (fun j => mulMat n p k j && unitInv n p j) =
      lx (List.range (k.val + 1)) (fun j =>
        (if hd : k.val - j < n then p ⟨k.val - j, hd⟩ else false) && unitInvAux n p j) := by
    have h1 : lx (List.finRange n) (fun j => mulMat n p k j && unitInv n p j) =
        lx (List.range n) (fun j =>
          if j < k.val + 1 then (if hd : k.val - j < n then p ⟨k.val - j, hd⟩ else false) && unitInvAux n p j else false) := by
      rw [← finRange_map_val, lx_map_bool]
      apply lx_congr; intro a _
      unfold mulMat unitInv
      by_cases hle : a.val ≤ k.val
      · have hlt : a.val < k.val + 1 := by omega
        have hd : k.val - a.val < n := by omega
        simp [hle, hlt, hd]
      · have hlt : ¬ (a.val < k.val + 1) := by omega
        simp [hle, hlt]
    rw [h1, lx_range_eq n ((k.val + 1) + (n - (k.val + 1))) (by omega)]
    exact lx_range_cut (k.val + 1) (n - (k.val + 1)) _
  rw [hL, hR, lx_perm (List.reverse_perm _).symm, range_reverse_eq, lx_map_bool]
  apply lx_congr; intro t ht
  have ht' := List.mem_range.mp ht
  have hsub : k.val - (k.val - t) = t := by omega
  rw [hsub, Bool.and_comm]

theorem unit_aut_left (n : Nat) (hn : 0 < n) (p : Fin n → Bool) (hp0 : p ⟨0, hn⟩ = true) :
    ∀ i' j' k' : Fin n,
      transformTensor (PolyTruncF2 n) (mulMatT n p) (fun a b => decide (a = b)) (mulMat n (unitInv n p)) i' j' k' =
      PolyTruncF2 n i' j' k' := by
  intro i' j' k'
  unfold transformTensor PolyTruncF2
  have hcol_j : ∀ i : Fin n,
      lx (List.finRange n) (fun j =>
        lx (List.finRange n) (fun k =>
          mulMatT n p i' i && decide (j' = j) && mulMat n (unitInv n p) k' k && decide (i.val + j.val = k.val))) =
      lx (List.finRange n) (fun k =>
        mulMatT n p i' i && mulMat n (unitInv n p) k' k && decide (i.val + j'.val = k.val)) := by
    intro i
    rw [lx_singleton_fin j']
    · apply lx_congr; intro k _; simp
    · intro j hj
      have hne : j' ≠ j := fun e => hj e.symm
      rw [lx_congr (g := fun _ => false), lx_false]
      intro k _; simp [hne]
  simp only [hcol_j]
  by_cases hkj : i'.val + j'.val ≤ k'.val
  · have hdiff_lt : k'.val - (i'.val + j'.val) < n := by omega
    let kd : Fin n := ⟨k'.val - (i'.val + j'.val), hdiff_lt⟩
    have hinv := unitInv_mul n hn p hp0 kd
    have hcol_k : ∀ i : Fin n,
        lx (List.finRange n) (fun k =>
          mulMatT n p i' i && mulMat n (unitInv n p) k' k && decide (i.val + j'.val = k.val)) =
        if hk : i.val + j'.val < n then
          mulMatT n p i' i && mulMat n (unitInv n p) k' ⟨i.val + j'.val, hk⟩
        else false := by
      intro i
      by_cases hk : i.val + j'.val < n
      · simp only [hk, ↓reduceDIte]
        let k0 : Fin n := ⟨i.val + j'.val, hk⟩
        rw [lx_singleton_fin k0]
        · simp [k0]
        · intro k hne
          have hne' : i.val + j'.val ≠ k.val := fun e => hne (Fin.ext e.symm)
          simp [hne']
      · simp only [hk, ↓reduceDIte]
        rw [lx_congr (g := fun _ => false), lx_false]
        intro k _; have : i.val + j'.val ≠ k.val := by omega
        simp [this]
    simp only [hcol_k]
    have h_rhs : lx (List.finRange n) (fun s => mulMat n p kd s && unitInv n p s) =
        lx (List.range (kd.val + 1)) (fun t =>
          (if h1 : kd.val - t < n then p ⟨kd.val - t, h1⟩ else false) && unitInvAux n p t) := by
      have h1 : lx (List.finRange n) (fun s => mulMat n p kd s && unitInv n p s) =
          lx (List.range n) (fun t =>
            if t < kd.val + 1 then (if h1 : kd.val - t < n then p ⟨kd.val - t, h1⟩ else false) && unitInvAux n p t else false) := by
        rw [← finRange_map_val, lx_map_bool]
        apply lx_congr; intro a _
        unfold mulMat unitInv
        by_cases hle : a.val ≤ kd.val
        · have hlt : a.val < kd.val + 1 := by omega
          have h2 : kd.val - a.val < n := by omega
          simp [hle, hlt, h2]
        · have hlt : ¬ (a.val < kd.val + 1) := by omega
          simp [hle, hlt]
      rw [h1, lx_range_eq n ((kd.val + 1) + (n - (kd.val + 1))) (by omega)]
      exact lx_range_cut (kd.val + 1) (n - (kd.val + 1)) _
    have h_lhs : lx (List.finRange n) (fun i =>
          if hk : i.val + j'.val < n then mulMatT n p i' i && mulMat n (unitInv n p) k' ⟨i.val + j'.val, hk⟩ else false) =
        lx (List.range (kd.val + 1)) (fun u =>
          (if h1 : u < n then p ⟨u, h1⟩ else false) && unitInvAux n p (kd.val - u)) := by
      have h1 : lx (List.finRange n) (fun i =>
            if hk : i.val + j'.val < n then mulMatT n p i' i && mulMat n (unitInv n p) k' ⟨i.val + j'.val, hk⟩ else false) =
          lx (List.range n) (fun iv =>
            if i'.val ≤ iv ∧ iv ≤ i'.val + kd.val then
              (if h2 : iv - i'.val < n then p ⟨iv - i'.val, h2⟩ else false) && unitInvAux n p (i'.val + kd.val - iv)
            else false) := by
        rw [← finRange_map_val, lx_map_bool]
        apply lx_congr; intro a _
        by_cases hc : i'.val ≤ a.val ∧ a.val ≤ i'.val + kd.val
        · have hk : a.val + j'.val < n := by have := k'.isLt; simp only [kd] at hc; omega
          have hle2 : a.val + j'.val ≤ k'.val := by simp only [kd] at hc; omega
          have hsub : k'.val - (a.val + j'.val) = i'.val + kd.val - a.val := by simp only [kd]; omega
          have h2 : a.val - i'.val < n := by omega
          simp only [hk, ↓reduceDIte, hc.1, hc.2, and_self, ↓reduceIte, h2, mulMatT, mulMat, unitInv, hle2, hsub]
        · simp only [hc, ↓reduceIte]
          by_cases hk : a.val + j'.val < n
          · simp only [hk, ↓reduceDIte, mulMatT, mulMat]
            by_cases hle1 : i'.val ≤ a.val
            · have hgt : ¬ (a.val + j'.val ≤ k'.val) := by simp only [kd] at hc; omega
              simp [hle1, hgt]
            · simp [hle1]
          · simp [hk]
      rw [h1]
      have hrange_split : ∀ (a b : Nat), List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
        intro a b; induction b with
        | zero => simp
        | succ b ih => rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.append_assoc]; simp
      let fn : Nat → Bool := fun iv =>
        if i'.val ≤ iv ∧ iv ≤ i'.val + kd.val then
          (if h2 : iv - i'.val < n then p ⟨iv - i'.val, h2⟩ else false) && unitInvAux n p (i'.val + kd.val - iv)
        else false
      have hn1 : n = (i'.val + (kd.val + 1)) + (n - (i'.val + kd.val + 1)) := by have := k'.isLt; simp only [kd]; omega
      change lx (List.range n) fn = _
      rw [lx_range_eq n _ hn1, hrange_split, hrange_split, lx_append_bool, lx_append_bool]
      have hz1 : lx (List.range i'.val) fn = false := by
        rw [lx_congr (g := fun _ => false), lx_false]
        intro iv hiv
        have hiv' : iv < i'.val := List.mem_range.mp hiv
        have hnot : ¬ (i'.val ≤ iv ∧ iv ≤ i'.val + kd.val) := by omega
        simp only [fn, hnot, ↓reduceIte]
      have hz2 : lx ((List.range (n - (i'.val + kd.val + 1))).map (i'.val + (kd.val + 1) + ·)) fn = false := by
        rw [lx_congr (g := fun _ => false), lx_false]
        intro iv hiv; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hiv
        have hnot : ¬ (i'.val ≤ i'.val + (kd.val + 1) + x ∧ i'.val + (kd.val + 1) + x ≤ i'.val + kd.val) := by omega
        simp only [fn, hnot, ↓reduceIte]
      rw [hz1, hz2, Bool.false_xor, Bool.xor_false, lx_map_bool]
      apply lx_congr; intro u hu
      have hu' := List.mem_range.mp hu
      have hc : i'.val ≤ i'.val + u ∧ i'.val + u ≤ i'.val + kd.val := by omega
      have hsub1 : i'.val + u - i'.val = u := by omega
      have hsub2 : i'.val + kd.val - (i'.val + u) = kd.val - u := by omega
      simp [fn, hc, hsub1, hsub2]
    have hgoal : lx (List.finRange n) (fun i =>
          if hk : i.val + j'.val < n then mulMatT n p i' i && mulMat n (unitInv n p) k' ⟨i.val + j'.val, hk⟩ else false) =
        lx (List.finRange n) (fun s => mulMat n p kd s && unitInv n p s) := by
      rw [h_lhs, h_rhs, lx_perm (List.reverse_perm _).symm, range_reverse_eq, lx_map_bool]
      apply lx_congr; intro t ht
      have ht' := List.mem_range.mp ht
      have hsub : kd.val - (kd.val - t) = t := by omega
      simp [hsub]
    rw [hgoal, hinv]
    by_cases heq : i'.val + j'.val = k'.val
    · have : kd.val = 0 := by simp [kd]; omega
      simp [heq, this]
    · have : kd.val ≠ 0 := by simp [kd]; omega
      simp [heq, this]
  · have hne : i'.val + j'.val ≠ k'.val := by omega
    simp only [hne, decide_false]
    rw [lx_congr (g := fun _ => false), lx_false]
    intro i _
    rw [lx_congr (g := fun _ => false), lx_false]
    intro k _
    unfold mulMatT mulMat
    by_cases h1 : i'.val ≤ i.val
    · by_cases h2 : k.val ≤ k'.val
      · have h3 : i.val + j'.val ≠ k.val := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]

/-- Symmetric right-multiplication automorphism `(id, mulMatT n q, mulMat n q⁻¹)` of `PolyTruncF2 n`. -/
theorem unit_aut_right (n : Nat) (hn : 0 < n) (q : Fin n → Bool) (hq0 : q ⟨0, hn⟩ = true) :
    ∀ i' j' k' : Fin n,
      transformTensor (PolyTruncF2 n) (fun a b => decide (a = b)) (mulMatT n q) (mulMat n (unitInv n q)) i' j' k' =
      PolyTruncF2 n i' j' k' := by
  intro i' j' k'
  have hL := unit_aut_left n hn q hq0 j' i' k'
  unfold transformTensor PolyTruncF2 at hL ⊢
  rw [lx_comm (List.finRange n) (List.finRange n)]
  have hswap : (lx (List.finRange n) fun j => lx (List.finRange n) fun i => lx (List.finRange n) fun k =>
      decide (i' = i) && mulMatT n q j' j && mulMat n (unitInv n q) k' k && decide (i.val + j.val = k.val)) =
      (lx (List.finRange n) fun j => lx (List.finRange n) fun i => lx (List.finRange n) fun k =>
      mulMatT n q j' j && decide (i' = i) && mulMat n (unitInv n q) k' k && decide (j.val + i.val = k.val)) := by
    apply lx_congr; intro j _
    apply lx_congr; intro i _
    apply lx_congr; intro k _
    rw [Nat.add_comm i.val j.val, Bool.and_comm (decide (i' = i)) (mulMatT n q j' j)]
  rw [hswap, hL, Nat.add_comm]

/-- Reversed polynomial `rev_x(k) = x(n - 1 - k)` turns `x` with `x(n-1) = true` into a unit
    whose inverse `mulMatT n (unitInv n rev_x)` sends `x` to the single basis vector `e_{n-1}`. -/
theorem mulMatT_inv_kills_below (n : Nat) (hn : 0 < n) (x : Fin n → Bool) (hx : x ⟨n - 1, by omega⟩ = true) :
    let revx : Fin n → Bool := fun k => x ⟨n - 1 - k.val, by omega⟩
    ∀ i' : Fin n, matVec (mulMatT n (unitInv n revx)) x i' = decide (i'.val = n - 1) := by
  intro revx i'
  have hrev0 : revx ⟨0, hn⟩ = true := by
    change x ⟨n - 1 - 0, by omega⟩ = true
    simpa using hx
  let k : Fin n := ⟨n - 1 - i'.val, by omega⟩
  have hinv := mul_unitInv n hn revx hrev0 k
  have heq : matVec (mulMatT n (unitInv n revx)) x i' =
      lx (List.finRange n) (fun j => mulMat n (unitInv n revx) k j && revx j) := by
    unfold matVec
    have h1 : lx (List.finRange n) (fun p => mulMatT n (unitInv n revx) i' p && x p) =
        lx (List.range n) (fun pv =>
          if hp : pv < n then mulMatT n (unitInv n revx) i' ⟨pv, hp⟩ && x ⟨pv, hp⟩ else false) := by
      rw [← finRange_map_val, lx_map_bool]
      apply lx_congr; intro p _
      simp [p.isLt]
    have h2 : lx (List.finRange n) (fun j => mulMat n (unitInv n revx) k j && revx j) =
        lx (List.range n) (fun jv =>
          if hj : jv < n then mulMat n (unitInv n revx) k ⟨jv, hj⟩ && revx ⟨jv, hj⟩ else false) := by
      rw [← finRange_map_val, lx_map_bool]
      apply lx_congr; intro j _
      simp [j.isLt]
    rw [h1, h2]
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [lx_range_eq n ((n - 1) + 1) hn_eq, lx_perm (List.reverse_perm _).symm, range_reverse_eq, lx_map_bool]
    rw [lx_range_eq n ((n - 1) + 1) hn_eq]
    apply lx_congr; intro jv hjv
    have hjlt : jv < n := by have := List.mem_range.mp hjv; omega
    have hplt : n - 1 - jv < n := by omega
    simp only [hjlt, hplt, ↓reduceDIte, mulMatT, mulMat, revx]
    have hle_iff : (i'.val ≤ n - 1 - jv) ↔ (jv ≤ k.val) := by simp only [k]; omega
    by_cases hle : jv ≤ k.val
    · have hle' : i'.val ≤ n - 1 - jv := hle_iff.mpr hle
      have hsub : (n - 1 - jv) - i'.val = k.val - jv := by simp only [k]; omega
      simp [hle, hle', hsub]
    · have hle' : ¬ (i'.val ≤ n - 1 - jv) := fun h => hle (hle_iff.mp h)
      simp [hle, hle']
  rw [heq, hinv]
  have hk_iff : (k.val = 0) ↔ (i'.val = n - 1) := by simp only [k]; have := i'.isLt; omega
  by_cases h0 : i'.val = n - 1
  · have : k.val = 0 := hk_iff.mpr h0; simp [h0, this]
  · have : k.val ≠ 0 := fun e => h0 (hk_iff.mp e); simp [h0, this]

private theorem matVec_id {n : Nat} (x : Fin n → Bool) :
    matVec (fun a b : Fin n => decide (a = b)) x = x := by
  funext i
  unfold matVec
  rw [lx_singleton_fin i]
  · simp
  · intro j hj; have : i ≠ j := fun e => hj e.symm; simp [this]

/-- **Lemma 2.3 (Universal Pure-Kernel Theorem)**:
    For every `n >= 2`, any rank-`r` bilinear scheme of `T_n = PolyTruncF2 n` over F_2
    has `2 <= r` and induces a rank-`(r - 2)` bilinear scheme of `M(n - 1, n) = PolyPartF2 (n - 1) n`.
    Equivalently: `rk_{F_2}(T_n) >= rk_{F_2}(M(n - 1, n)) + 2`. -/
theorem T_rank_ge_M_add_two (n r : Nat) (hn : 2 ≤ n)
    (u v w : Fin r → Fin n → Bool)
    (h : IsScheme3 (PolyTruncF2 n) r u v w) :
    2 ≤ r ∧ ∃ (u' v' : Fin (r - 2) → Fin (n - 1) → Bool) (w' : Fin (r - 2) → Fin n → Bool),
      IsScheme3 (PolyPartF2 (n - 1) n) (r - 2) u' v' w' := by
  have hn0 : 0 < n := by omega
  let eTop : Fin n := ⟨n - 1, by omega⟩
  let eBot : Fin n := ⟨0, hn0⟩
  -- Step 1: Find t1 with u t1 (n - 1) = true (from T_n(n-1, 0, n-1) = true).
  have ht1_sum : lx (List.finRange r) (fun t => u t eTop && v t eBot && w t eTop) = true := by
    rw [h eTop eBot eTop]; simp [PolyTruncF2, eTop, eBot]
  obtain ⟨t1, _, ht1_all⟩ := exists_true_of_lx_true ht1_sum
  have hu_t1 : u t1 eTop = true := by
    simp only [Bool.and_eq_true] at ht1_all; exact ht1_all.1.1
  -- Apply unit_aut_left with p = unitInv(rev(u t1)) so u1 t1 = e_{n-1}.
  let revU : Fin n → Bool := fun k => u t1 ⟨n - 1 - k.val, by omega⟩
  let p : Fin n → Bool := unitInv n revU
  have hp0 : p eBot = true := by simp [p, eBot, unitInv, unitInvAux]
  let u1 := fun t => matVec (mulMatT n p) (u t)
  let v1 := fun t => matVec (fun a b : Fin n => decide (a = b)) (v t)
  let w1 := fun t => matVec (mulMat n (unitInv n p)) (w t)
  have h1 : IsScheme3 (PolyTruncF2 n) r u1 v1 w1 :=
    IsScheme3_of_aut h (mulMatT n p) (fun a b => decide (a = b)) (mulMat n (unitInv n p))
      (unit_aut_left n hn0 p hp0)
  have hu1_t1 : ∀ i : Fin n, u1 t1 i = decide (i.val = n - 1) :=
    mulMatT_inv_kills_below n hn0 (u t1) hu_t1
  -- Step 2: Find t2 with u1 t2 0 = true and v1 t2 (n - 1) = true (from T_n(0, n-1, n-1) = true).
  have ht2_sum : lx (List.finRange r) (fun t => u1 t eBot && v1 t eTop && w1 t eTop) = true := by
    rw [h1 eBot eTop eTop]; simp [PolyTruncF2, eTop, eBot]
  obtain ⟨t2, _, ht2_all⟩ := exists_true_of_lx_true ht2_sum
  have hu1_t2_0 : u1 t2 eBot = true := by
    simp only [Bool.and_eq_true] at ht2_all; exact ht2_all.1.1
  have hv1_t2 : v1 t2 eTop = true := by
    simp only [Bool.and_eq_true] at ht2_all; exact ht2_all.1.2
  have ht1_ne_t2 : t1 ≠ t2 := by
    intro heq
    rw [← heq, hu1_t1 eBot] at hu1_t2_0
    have : ¬ ((0 : Nat) = n - 1) := by omega
    simp [eBot, this] at hu1_t2_0
  have hr2 : 2 ≤ r := by
    have hlt1 := t1.isLt; have hlt2 := t2.isLt
    have hval : t1.val ≠ t2.val := fun e => ht1_ne_t2 (Fin.ext e)
    omega
  -- Apply unit_aut_right with q = unitInv(rev(v1 t2)) so v2 t2 = e_{n-1} while u2 = u1!
  let revV : Fin n → Bool := fun k => v1 t2 ⟨n - 1 - k.val, by omega⟩
  let q : Fin n → Bool := unitInv n revV
  have hq0 : q eBot = true := by simp [q, eBot, unitInv, unitInvAux]
  let u2 := fun t => matVec (fun a b : Fin n => decide (a = b)) (u1 t)
  let v2 := fun t => matVec (mulMatT n q) (v1 t)
  let w2 := fun t => matVec (mulMat n (unitInv n q)) (w1 t)
  have h2 : IsScheme3 (PolyTruncF2 n) r u2 v2 w2 :=
    IsScheme3_of_aut h1 (fun a b => decide (a = b)) (mulMatT n q) (mulMat n (unitInv n q))
      (unit_aut_right n hn0 q hq0)
  have hu2_t1 : ∀ i : Fin n, u2 t1 i = decide (i.val = n - 1) := by
    intro i; simp only [u2, matVec_id]; exact hu1_t1 i
  have hv2_t2 : ∀ j : Fin n, v2 t2 j = decide (j.val = n - 1) :=
    mulMatT_inv_kills_below n hn0 (v1 t2) hv1_t2
  -- Step 3: Drop t1 and t2 from List.finRange r and restrict i, j to Fin (n - 1).
  let rem : List (Fin r) := ((List.finRange r).erase t1).erase t2
  have ht2_mem_er : t2 ∈ (List.finRange r).erase t1 := by
    have hnd := List.nodup_finRange r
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
  let u' : Fin (r - 2) → Fin (n - 1) → Bool := fun s i => u2 (idx s) ⟨i.val, by omega⟩
  let v' : Fin (r - 2) → Fin (n - 1) → Bool := fun s j => v2 (idx s) ⟨j.val, by omega⟩
  let w' : Fin (r - 2) → Fin n → Bool := fun s k => w2 (idx s) k
  refine ⟨hr2, u', v', w', ?_⟩
  intro i j k
  let iN : Fin n := ⟨i.val, by omega⟩
  let jN : Fin n := ⟨j.val, by omega⟩
  have hfull := h2 iN jN k
  have h_eq_rem : lx rem (fun t => u2 t iN && v2 t jN && w2 t k) =
      lx (List.finRange (r - 2)) (fun s => u' s i && v' s j && w' s k) := by
    have hrem_map : rem = (List.finRange (r - 2)).map idx := by
      apply List.ext_getElem
      · simp [hrem_len]
      · intro a ha1 ha2; simp [idx]
    rw [hrem_map, lx_map_bool]
  rw [← h_eq_rem]
  have hp1 : (List.finRange r).Perm (t1 :: (List.finRange r).erase t1) :=
    List.perm_cons_erase (List.mem_finRange t1)
  have hp2 : ((List.finRange r).erase t1).Perm (t2 :: rem) :=
    List.perm_cons_erase ht2_mem_er
  rw [lx_perm hp1, lx, lx_perm hp2, lx] at hfull
  have hu_t1_z : u2 t1 iN = false := by
    rw [hu2_t1 iN]; have : iN.val ≠ n - 1 := by simp only [iN]; have := i.isLt; omega
    simp [this]
  have hv_t2_z : v2 t2 jN = false := by
    rw [hv2_t2 jN]; have : jN.val ≠ n - 1 := by simp only [jN]; have := j.isLt; omega
    simp [this]
  rw [hu_t1_z, hv_t2_z] at hfull
  simp only [Bool.false_and, Bool.and_false, Bool.false_xor] at hfull
  exact hfull

/-- Direct corollary for `IsScheme` (the frozen `Meaning.IsScheme` interface):
    any impossibility proof for `M(n - 1, n)` at rank `r - 2` lifts to `T_n` at rank `r`. -/
theorem T_no_scheme_of_M (n r : Nat) (hn : 2 ≤ n)
    (hM : ∀ (u' v' : Fin (r - 2) → Fin (n - 1) → Bool) (w' : Fin (r - 2) → Fin n → Bool),
      ¬ IsScheme3 (PolyPartF2 (n - 1) n) (r - 2) u' v' w')
    (u v w : Fin r → Fin n → Bool) :
    ¬ IsScheme (PolyTruncF2 n) r u v w := by
  intro h
  have ⟨_, u', v', w', hsub⟩ := T_rank_ge_M_add_two n r hn u v w ((isScheme_iff _ _ _ _ _).mp h)
  exact hM u' v' w' hsub

end F2Schemata

#print axioms F2Schemata.unit_aut_left
#print axioms F2Schemata.unit_aut_right
#print axioms F2Schemata.T_rank_ge_M_add_two
#print axioms F2Schemata.T_no_scheme_of_M
