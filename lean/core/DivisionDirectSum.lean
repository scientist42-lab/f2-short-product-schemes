import Meaning
import Spec
import CoreLemmas
import F3Meaning
import F3Lemma23
import BilinearGeneralizations
import F3AlgebraCascade
import DirectSumMatroid
import MatMulKernel
import GroupAlgebraLadder

/-!
# Universal Division-Algebra Matroid-Union Theorem & Small Group-Algebra Classification (`DivisionDirectSum.lean`)

Zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`.
Proves in the pure Lean 4.36.0 kernel (axioms strictly subset of `[propext, Classical.choice, Quot.sound]`):

1. **Universal Division-Algebra Matroid-Union Theorem over `F_3` (arbitrary dimension `d`, no commutativity required)**:
   - `IsDivAlgF3 d D`: bilinear tensor without zero divisors (`∀ a ≠ 0, ∀ b ≠ 0, D(a, b) ≠ 0`).
   - `F3_divAlg_subspace_min_terms`: any `k`-dimensional subspace `W` of a `d`-dimensional division
     algebra `D` requires at least `k + d - 1` bilinear products.
   - `F3_direct_sum_divAlg_add`: for ANY `F_3` tensor `T`, ANY `d`-dimensional division algebra `D`,
     and ANY `m ≤ 2d` with `rk_{F_3}(D) ≥ m`, `rk_{F_3}(T ⊕ D) ≥ rk_{F_3}(T) + m`.
   - `F3_divAlg_rank_ge_2d`: for **ALL `d ≥ 3`** and **EVERY** `d`-dimensional division algebra
     `D / F_3`, `rk_{F_3}(D) ≥ 2d` (elementary kernel/pigeonhole proof for `d ≥ 4` and 729-case
     combinatorial elimination for `d = 3`).
   - `F3_direct_sum_divAlg_add2d_uncond`: **UNCONDITIONAL** `+2d` direct-sum additivity
     `rk_{F_3}(T ⊕ D) ≥ rk_{F_3}(T) + 2d` for all `d ≥ 3` and every division algebra `D / F_3`!

2. **Unconditional Pure-Lean Finite-Field & Polynomial Lower Bounds over `F_3`**:
   - `F3_F27_exact_6` (`F_{27} = 6` + `+6` additivity `F3_direct_sum_F27_add6`).
   - `F3_F81_ge_8` & `F3_direct_sum_F81_add8_uncond` (unconditional `+8` additivity, removing the Tier-3 premise)
     & `F3_Cneg8_ge_16`.
   - `F3_F243_ge_10` & `F3_direct_sum_F243_add10_uncond` (unconditional `+10` additivity).
   - `F3_C11_ge_21` & `F3_Cneg11_ge_21` (upgraded from Tier-2 Rank-Profile LP to pure Lean Tier 1 via
     `C_{11} ≅ Cneg_{11} ≅ F_{243} ⊕ F_{243} ⊕ F_3`).
   - `F3_C8_exact_11` (upgraded from published/unverified to pure Lean Tier 1 exact via
     `C_8 ≅ F_9^3 ⊕ F_3^2` + verified rank-11 witness).

3. **Complete Pure-Lean Exact Classification of Missing Small Group Algebras (Order ≤ 8)**:
   - Over `F_3`: `F3_Group_V4_exact_4` (`= 4`), `F3_Group_C2_3_exact_8` (`= 8`),
     `F3_Group_C4xC2_exact_10` (`= 10`), `F3_Group_D4_exact_11` (`= 11`), `F3_Group_Q8_exact_11` (`= 11`).
   - Over `F_2`: `F2_Group_S3_exact_10` (`= 10`, upgraded to pure Lean Tier 1 via `M_2(F_2) ⊕ T_2`),
     `F2_Group_V4_exact_8` (`= 8`, 1-step `I^2` peel + `jordanPencil2_rank_ge 2` on all 6 unit-planes +
     integer Farkas `12 * (r - 1) ≥ 78`, zero `v/w` search!).
-/

open Meaning

namespace F2Schemata

/-! ### 1. Compact Vector Encodings & Reusable `F_3` Linear-Algebra Helpers -/

private def f3OfNat (n : Nat) : F3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩

private def pow3N : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * pow3N n

private def tritVec {n : Nat} (codes : List Nat) (t : Nat) (i : Fin n) : F3 :=
  f3OfNat ((codes.getD t 0) / pow3N i.val)

private def bitVec {n : Nat} (masks : List Nat) (t : Nat) (i : Fin n) : Bool :=
  ((masks.getD t 0) / (1 <<< i.val)) % 2 == 1

private theorem sumF3_nil' {α : Type} (f : α → F3) : sumF3 [] f = f3Zero := rfl

private theorem sumF3_singleton' {α : Type} (x : α) (f : α → F3) : sumF3 [x] f = f x := by
  change f3Add (f x) f3Zero = f x; exact f3Add_zero_right _

private theorem sumF3_finRange_eq' {a b : Nat} (he : a = b) (f : Fin b → F3) :
    sumF3 (List.finRange a) (fun idx => f ⟨idx.val, by omega⟩) = sumF3 (List.finRange b) f := by
  subst he; rfl

private theorem f3_bne_zero_of_ne' (x : F3) (h : x ≠ f3Zero) : (x != f3Zero) = true := by
  have hk : ∀ y : F3, y ≠ f3Zero → (y != f3Zero) = true := by decide
  exact hk x h

private theorem f3_inv_mul' (x : F3) (h : x ≠ f3Zero) : f3Mul x x = f3One := by
  have hk : ∀ y : F3, y ≠ f3Zero → f3Mul y y = f3One := by decide
  exact hk x h

private theorem nodup_map_of_inj' {α β : Type} {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hf _ _ heq)) h

private theorem nodup_length_le_of_subset' {α : Type} [DecidableEq α] :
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

private theorem nodup_iff_inj_getElem' {α : Type} :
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

private theorem list_idxOf_getElem' {α : Type} [BEq α] [LawfulBEq α] :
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

private theorem sumF3_filter_split' {α : Type} (l : List α) (p : α → Bool) (f : α → F3) :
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

private theorem sumF3_zero_of_all' {α : Type} (l : List α) (f : α → F3)
    (hz : ∀ x ∈ l, f x = f3Zero) : sumF3 l f = f3Zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumF3, hz a (by simp), f3Add_zero_left]
    exact ih (fun x hx => hz x (by simp [hx]))

private theorem sumF3_of_list_fin' {α : Type} (L : List α) (g : α → F3) :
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

private theorem filter_split_length' {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hpa : p a <;> simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem linIndep_perm' {s d : Nat} (f : Fin s → Fin d → F3)
    {I1 I2 : List (Fin s)} (hp : I1.Perm I2) (h1 : LinIndepF3 f I1) : LinIndepF3 f I2 := by
  refine ⟨hp.nodup_iff.mp h1.1, fun c hc t ht => ?_⟩
  have hc1 : ∀ i, sumF3 I1 (fun x => f3Mul (c x) (f x i)) = f3Zero := fun i => by
    rw [sumF3_perm hp]; exact hc i
  exact h1.2 c hc1 t (hp.mem_iff.mpr ht)

private theorem directSumF3_scheme_on_list' {na nb nc ka kb kc r : Nat}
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
      by_cases hjb : j'.val < nb <;> (simp only [hjb, ↓reduceDIte] at hi; exact hi)
    have h0b : ∀ (i' : Fin (na + ka)) (q : Fin kb),
        sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u t i') (v t ⟨nb + q.val, by omega⟩)) (w t ⟨k.val, by omega⟩)) = f3Zero := by
      intro i' q
      have hi := h i' ⟨nb + q.val, by omega⟩ ⟨k.val, by omega⟩
      have hnb : ¬ (nb + q.val < nb) := by omega
      simp only [DirectSumF3, hnb, k.isLt, ↓reduceDIte] at hi
      by_cases hia : i'.val < na <;> (simp only [hia, ↓reduceDIte] at hi; exact hi)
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
      intro t; dsimp only [uFull, vFull]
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
    simp only [hexp, sumF3_add]; rw [hTij]
    have hs1 : sumF3 (List.finRange r) (fun t => sumF3 (List.finRange kb) (fun q =>
        f3Mul (B j q) (f3Mul (f3Mul (u t ⟨i.val, by omega⟩) (v t ⟨nb + q.val, by omega⟩)) (w t ⟨k.val, by omega⟩)))) = f3Zero := by
      rw [sumF3_comm]; apply sumF3_zero_of_all'; intro q _
      rw [← sumF3_mul_left, h0b ⟨i.val, by omega⟩ q, f3Mul_zero_right]
    have hs2 : sumF3 (List.finRange r) (fun t => sumF3 (List.finRange ka) (fun p =>
        f3Mul (A i p) (f3Mul (f3Mul (u t ⟨na + p.val, by omega⟩) (v t ⟨j.val, by omega⟩)) (w t ⟨k.val, by omega⟩)))) = f3Zero := by
      rw [sumF3_comm]; apply sumF3_zero_of_all'; intro p _
      rw [← sumF3_mul_left, h0a p ⟨j.val, by omega⟩, f3Mul_zero_right]
    have hs3 : sumF3 (List.finRange r) (fun t => sumF3 (List.finRange ka) (fun p => sumF3 (List.finRange kb) (fun q =>
        f3Mul (f3Mul (A i p) (B j q)) (f3Mul (f3Mul (u t ⟨na + p.val, by omega⟩) (v t ⟨nb + q.val, by omega⟩)) (w t ⟨k.val, by omega⟩))))) = f3Zero := by
      rw [sumF3_comm]; apply sumF3_zero_of_all'; intro p _
      rw [sumF3_comm]; apply sumF3_zero_of_all'; intro q _
      rw [← sumF3_mul_left, h0a p ⟨nb + q.val, by omega⟩, f3Mul_zero_right]
    rw [hs1, hs2, hs3, f3Add_zero_right, f3Add_zero_right, f3Add_zero_right]
  refine ⟨fun idx => uFull (L.get idx), fun idx => vFull (L.get idx),
          fun idx k => w (L.get idx) ⟨k.val, by omega⟩, ?_⟩
  intro i j k
  rw [sumF3_of_list_fin' L (fun t => f3Mul (f3Mul (uFull t i) (vFull t j)) (w t ⟨k.val, by omega⟩)), ← hfull i j k]
  let p : Fin r → Bool := fun t => L.contains t
  rw [sumF3_filter_split' (List.finRange r) p]
  have hzero : sumF3 ((List.finRange r).filter (fun t => !p t))
      (fun t => f3Mul (f3Mul (uFull t i) (vFull t j)) (w t ⟨k.val, by omega⟩)) = f3Zero := by
    apply sumF3_zero_of_all'; intro t ht
    have hnot : t ∉ L := by
      have hp := (List.mem_filter.mp ht).2; simp only [p, Bool.not_eq_true'] at hp
      intro hmem; rw [List.contains_iff_mem.mpr hmem] at hp; exact Bool.noConfusion hp
    exact hvanish t hnot i j k
  rw [hzero, f3Add_zero_right]
  have hperm : L.Perm ((List.finRange r).filter p) := by
    apply (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange r).filter p)).mpr
    intro t; simp only [List.mem_filter, List.mem_finRange, true_and, p, List.contains_iff_mem]
  exact sumF3_perm hperm _

private theorem directSumF3_restrict_K' {na nb nc ka kb kc r : Nat}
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
  rw [sumF3_of_list_fin' L (fun t => f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩))]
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
  rw [sumF3_filter_split' (List.finRange r) p]
  have hzero : sumF3 ((List.finRange r).filter (fun t => !p t))
      (fun t => f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩)) = f3Zero := by
    apply sumF3_zero_of_all'; intro t ht
    have hnot : t ∉ L := by
      have hp := (List.mem_filter.mp ht).2; simp only [p, Bool.not_eq_true'] at hp
      intro hmem; rw [List.contains_iff_mem.mpr hmem] at hp; exact Bool.noConfusion hp
    exact hvanish t hnot i j k
  rw [hzero, f3Add_zero_right]
  have hperm : L.Perm ((List.finRange r).filter p) := by
    apply (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange r).filter p)).mpr
    intro t; simp only [List.mem_filter, List.mem_finRange, true_and, p, List.contains_iff_mem]
  exact sumF3_perm hperm _

private theorem solve_linIndep_F3' {s d : Nat} (f : Fin s → Fin d → F3) :
    ∀ (I : List (Fin s)), LinIndepF3 f I →
      I.length ≤ d ∧
      ∀ rhs : Fin s → F3, ∃ c : Fin d → F3,
        ∀ t ∈ I, sumF3 (List.finRange d) (fun p => f3Mul (c p) (f t p)) = rhs t := by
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
          intro p; simp only [sumF3, c, ↓reduceIte, f3Mul_one_left]
          have hneg : sumF3 L (fun x => f3Mul (if x = a then f3One else f3Neg (dot_b x)) (f x p)) =
              f3Neg (sumF3 L (fun x => f3Mul (dot_b x) (f x p))) := by
            have hmul2 : ∀ (xs : List (Fin s)) (g : Fin s → F3),
                f3Neg (sumF3 xs g) = sumF3 xs (fun x => f3Neg (g x)) := by
              intro xs g; induction xs with
              | nil => simp only [sumF3_nil']; decide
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
            | nil => simp only [sumF3_nil']; decide
            | cons x ts iht =>
              simp only [sumF3, iht]
              have h : ∀ a1 a2 g0 s1 s2 : F3,
                  f3Add (f3Mul (f3Add a1 (f3Neg a2)) g0) (f3Add s1 (f3Neg s2)) =
                  f3Add (f3Add (f3Mul a1 g0) s1) (f3Neg (f3Add (f3Mul a2 g0) s2)) := by decide
              exact h _ _ _ _ _
          exact hneg _ _ _
        rw [hsp]; congr 1
        · have hp : (List.finRange d).Perm (p0 :: (List.finRange d).erase p0) := List.perm_cons_erase (List.mem_finRange p0)
          rw [sumF3_perm hp]; simp only [sumF3, ↓reduceIte, f3Mul_one_left]
          have h0 : sumF3 ((List.finRange d).erase p0) (fun p => f3Mul (if p = p0 then f3One else f3Zero) (g p)) = f3Zero := by
            apply sumF3_zero_of_all'; intro p hp'
            have hne : p ≠ p0 := fun h => by subst h; exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange d))).1 hp'
            simp [hne, f3Mul_zero_left]
          rw [h0, f3Add_zero_right]
        · congr 1
          have hinner : ∀ p : Fin d,
              f3Mul (sumF3 L (fun t => f3Mul (f t p0) (b t p))) (g p) =
              sumF3 L (fun t => f3Mul (f t p0) (f3Mul (b t p) (g p))) := by
            intro p; rw [sumF3_mul_right]; apply sumF3_congr; intro t _; exact f3Mul_assoc _ _ _
          simp only [hinner]; rw [sumF3_comm]; apply sumF3_congr; intro t _; rw [sumF3_mul_left]
      have hba_a : sumF3 (List.finRange d) (fun p => f3Mul (ba p) (f a p)) = f3One := by
        have hfac : sumF3 (List.finRange d) (fun p => f3Mul (ba p) (f a p)) =
            f3Mul (va p0) (sumF3 (List.finRange d) (fun p => f3Mul (ba_raw p) (f a p))) := by
          rw [sumF3_mul_left]; apply sumF3_congr; intro p _; exact f3Mul_assoc _ _ _
        rw [hfac, hba_dot (f a)]
        have heq : f3Add (f a p0) (f3Neg (sumF3 L (fun t => f3Mul (f t p0) (dot_b t)))) = va p0 := by
          dsimp only [va]; congr 1; congr 1; apply sumF3_congr; intro t _; exact f3Mul_comm _ _
        rw [heq]; exact f3_inv_mul' (va p0) hp0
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
            apply sumF3_zero_of_all'; intro t ht
            have hne : t ≠ t' := fun h => by subst h; exact (List.nodup_cons.mp (hp.nodup_iff.mp hL.1)).1 ht
            rw [hb t (List.mem_of_mem_erase ht) t' ht']; simp [hne, f3Mul_zero_right]
          rw [h0, f3Add_zero_right]
        rw [hsum]; have h0 : ∀ x y : F3, f3Mul x (f3Add y (f3Neg y)) = f3Zero := by decide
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
            | nil => simp only [sumF3_nil', f3Mul_zero_right]; decide
            | cons x ts iht =>
              simp only [sumF3, iht]
              have h : ∀ a1 a2 c g0 s1 s2 : F3,
                  f3Add (f3Mul (f3Add a1 (f3Neg (f3Mul c a2))) g0) (f3Add s1 (f3Neg (f3Mul c s2))) =
                  f3Add (f3Add (f3Mul a1 g0) s1) (f3Neg (f3Mul c (f3Add (f3Mul a2 g0) s2))) := by decide
              exact h _ _ _ _ _ _
          exact h1 _ _ _
        rw [hsp]
        rcases List.mem_cons.mp ht' with rfl | ht'L
        · rw [hba_a, f3Mul_one_right]; simp only [hnta, ↓reduceIte]
          have h0 : ∀ x : F3, f3Add x (f3Neg x) = f3Zero := by decide
          exact h0 (dot_b t)
        · rw [hb t htL t' ht'L, hba_L t' ht'L, f3Mul_zero_right]
          have h0 : ∀ x : F3, f3Add x (f3Neg f3Zero) = x := by decide
          exact h0 _
  intro I hI
  obtain ⟨b, hb⟩ := hdual I hI
  constructor
  · have hdim_le : ∀ (m : Nat) (g : Fin s → Fin m → F3) (L : List (Fin s)), LinIndepF3 g L → L.length ≤ m := by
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
        · let g' : Fin s → Fin m → F3 := fun t i => g t ⟨i.val, by omega⟩
          have hL' : LinIndepF3 g' L := by
            refine ⟨hL.1, fun c hc t ht => hL.2 c (fun i => ?_) t ht⟩
            by_cases him : i.val < m
            · exact hc ⟨i.val, him⟩
            · have hie : i = last := Fin.ext (by dsimp only [last]; omega)
              rw [hie]; exact sumF3_zero_of_all' L _ (fun x hx => by rw [hall0 x hx, f3Mul_zero_right])
          exact Nat.le_trans (ih g' L hL') (Nat.le_succ m)
        · have hex : ∃ t0 ∈ L, g t0 last ≠ f3Zero := by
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
              intro i; simp only [sumF3, cFull, ↓reduceIte]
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
                    f3Add (sumF3 (L.erase t0) (fun x => f3Mul (c x) (g x i))) (f3Mul c0 (g t0 i)) := by
                  dsimp only [g', c0]; rw [hie]
                  have h1 : f3Mul (f3Neg (f3Mul (g t0 last) (sumF3 (L.erase t0) (fun x => f3Mul (c x) (g x last))))) (g t0 i) =
                      sumF3 (L.erase t0) (fun x => f3Mul (c x) (f3Neg (f3Mul (f3Mul (g x last) (g t0 last)) (g t0 i)))) := by
                    have hmul_out : ∀ (xs : List (Fin s)) (s0 a0 : F3),
                        f3Mul (f3Neg (f3Mul s0 (sumF3 xs (fun x => f3Mul (c x) (g x last))))) a0 =
                        sumF3 xs (fun x => f3Mul (c x) (f3Neg (f3Mul (f3Mul (g x last) s0) a0))) := by
                      intro xs s0 a0; induction xs with
                      | nil => simp only [sumF3_nil', f3Mul_zero_right, show f3Neg f3Zero = f3Zero by decide, f3Mul_zero_left]
                      | cons u vs ihv =>
                        simp only [sumF3, ← ihv]
                        have h : ∀ s0 a0 cx gx rest : F3,
                            f3Mul (f3Neg (f3Mul s0 (f3Add (f3Mul cx gx) rest))) a0 =
                            f3Add (f3Mul cx (f3Neg (f3Mul (f3Mul gx s0) a0))) (f3Mul (f3Neg (f3Mul s0 rest)) a0) := by decide
                        exact h _ _ _ _ _
                    exact hmul_out _ _ _
                  rw [h1, ← sumF3_add]; apply sumF3_congr; intro x _; exact f3Mul_add_left _ _ _
                rw [hsp] at hi'; rw [f3Add_comm]; exact hi'
              · have hie : i = last := Fin.ext (by dsimp only [last]; omega)
                rw [hie]; dsimp only [c0]
                have h0 : ∀ s0 tsum : F3, s0 ≠ f3Zero → f3Add (f3Mul (f3Neg (f3Mul s0 tsum)) s0) tsum = f3Zero := by decide
                exact h0 (g t0 last) _ ht0nz
            have hres := (linIndep_perm' g hperm hL).2 cFull hcFull t (by simp [ht])
            have hne : t ≠ t0 := fun h => by subst h; exact (List.nodup_cons.mp (hperm.nodup_iff.mp hL.1)).1 ht
            simpa [cFull, hne] using hres
          have hle := ih g' (L.erase t0) hL'
          have hpos := List.length_pos_of_mem ht0L
          rw [List.length_erase_of_mem ht0L] at hle; omega
    exact hdim_le d f I hI
  · intro rhs
    refine ⟨fun p => sumF3 I (fun t => f3Mul (rhs t) (b t p)), fun t0 ht0 => ?_⟩
    have hinner : ∀ p : Fin d,
        f3Mul (sumF3 I (fun t => f3Mul (rhs t) (b t p))) (f t0 p) =
        sumF3 I (fun t => f3Mul (rhs t) (f3Mul (b t p) (f t0 p))) := by
      intro p; rw [sumF3_mul_right]; apply sumF3_congr; intro t _; exact f3Mul_assoc _ _ _
    simp only [hinner]; rw [sumF3_comm]
    have hperm : I.Perm (t0 :: I.erase t0) := List.perm_cons_erase ht0
    rw [sumF3_perm hperm]; simp only [sumF3]
    have hterm : sumF3 (List.finRange d) (fun p => f3Mul (rhs t0) (f3Mul (b t0 p) (f t0 p))) = rhs t0 := by
      rw [← sumF3_mul_left, hb t0 ht0 t0 ht0]; simp only [↓reduceIte, f3Mul_one_right]
    have hrest : sumF3 (I.erase t0) (fun t => sumF3 (List.finRange d) (fun p => f3Mul (rhs t) (f3Mul (b t p) (f t0 p)))) = f3Zero := by
      apply sumF3_zero_of_all'; intro t ht
      have hne : t ≠ t0 := fun h => by subst h; exact (List.nodup_cons.mp (hperm.nodup_iff.mp hI.1)).1 ht
      rw [← sumF3_mul_left, hb t (List.mem_of_mem_erase ht) t0 ht0]; simp [hne, f3Mul_zero_right]
    rw [hterm, hrest, f3Add_zero_right]

private theorem exists_orth_basis_F3' {s d : Nat} (f : Fin s → Fin d → F3) :
    ∀ (K : List (Fin s)), K.length ≤ d →
      ∃ (W : List (Fin d → F3)), W.length = d - K.length ∧
        (∀ c : Nat → F3, (∀ i : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = f3Zero) →
          ∀ idx : Fin W.length, c idx.val = f3Zero) ∧
        (∀ w ∈ W, ∀ t ∈ K, sumF3 (List.finRange d) (fun p => f3Mul (w p) (f t p)) = f3Zero) := by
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
      apply sumF3_zero_of_all'; intro j hj
      have hne : j ≠ idx := fun h => by subst h; exact (List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_finRange _))).1 hj
      have hne_val : j.val ≠ idx.val := fun h => hne (Fin.ext h)
      have hw0 : W[j.val] ⟨idx.val, by omega⟩ = f3Zero := by simp [W, Fin.ext_iff, Ne.symm hne_val]
      rw [hw0, f3Mul_zero_right]
    rw [hself, f3Mul_one_right, hrest, f3Add_zero_right] at hval; exact hval
  | cons a rest ih =>
    intro hle
    obtain ⟨W, hW_len, hW_ind, hW_orth⟩ := ih (by simp at hle; omega)
    let evalA : Fin W.length → F3 := fun idx => sumF3 (List.finRange d) (fun p => f3Mul (W[idx.val] p) (f a p))
    have hW_pos : 1 ≤ W.length := by simp at hle; omega
    by_cases hall0 : ∀ idx : Fin W.length, evalA idx = f3Zero
    · let W' := W.tail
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
        have hidx_lt : idx.val + 1 < W.length := by have h1 := idx.isLt; simp only [W', List.length_tail] at h1; omega
        simpa [cFull] using hW_ind cFull hcFull ⟨idx.val + 1, hidx_lt⟩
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
            else c (kept.idxOf jf)
          else f3Zero
        have hkept_idx : ∀ (m : Fin kept.length), kept.idxOf kept[m.val] = m.val := fun m =>
          list_idxOf_getElem' kept hkept_nd m.val m.isLt
        have hcW : ∀ i : Fin d, sumF3 (List.finRange W.length) (fun j => f3Mul (cW j.val) (W[j.val] i)) = f3Zero := by
          intro i
          have hperm : (List.finRange W.length).Perm (idx0 :: kept) := List.perm_cons_erase (List.mem_finRange idx0)
          rw [sumF3_perm hperm, sumF3]
          have h0 : cW idx0.val = f3Neg (sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (f3Mul (evalA kept[m.val]) (evalA idx0)))) := by
            simp [cW, idx0.isLt]
          rw [h0]
          have hrest : sumF3 kept (fun j => f3Mul (cW j.val) (W[j.val] i)) =
              sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (W[(kept[m.val]).val] i)) := by
            rw [← sumF3_of_list_fin' kept (fun j => f3Mul (cW j.val) (W[j.val] i))]
            apply sumF3_congr; intro m _
            have hne : kept[m.val] ≠ idx0 := fun h =>
              (List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_finRange _))).1 (h ▸ List.getElem_mem m.isLt)
            have hcm : cW (kept[m.val]).val = c m.val := by
              simp only [cW, (kept[m.val]).isLt, ↓reduceDIte, Fin.eta, hne, ↓reduceIte, hkept_idx m]
            simp [List.get_eq_getElem, hcm]
          rw [hrest]
          have hci := hc i
          have hlen_eq : W'.length = kept.length := by simp [W']
          have hci2 : sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (mkW kept[m.val] i)) = f3Zero := by
            rw [← hci, ← sumF3_finRange_eq' hlen_eq]; apply sumF3_congr; intro m _; simp [W']
          rw [← hci2]
          have hneg_in : f3Mul (f3Neg (sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (f3Mul (evalA kept[m.val]) (evalA idx0))))) (W[idx0.val] i) =
              sumF3 (List.finRange kept.length) (fun m => f3Mul (c m.val) (f3Neg (f3Mul (f3Mul (evalA kept[m.val]) (evalA idx0)) (W[idx0.val] i)))) := by
            have hgen : ∀ (xs : List (Fin kept.length)) (w0 : F3),
                f3Mul (f3Neg (sumF3 xs (fun m => f3Mul (c m.val) (f3Mul (evalA kept[m.val]) (evalA idx0))))) w0 =
                sumF3 xs (fun m => f3Mul (c m.val) (f3Neg (f3Mul (f3Mul (evalA kept[m.val]) (evalA idx0)) w0))) := by
              intro xs w0; induction xs with
              | nil => simp only [sumF3_nil', show f3Neg f3Zero = f3Zero by decide, f3Mul_zero_left]
              | cons u vs ihv =>
                simp only [sumF3, ← ihv]
                have h : ∀ w0 cm e1 rest : F3,
                    f3Mul (f3Neg (f3Add (f3Mul cm e1) rest)) w0 =
                    f3Add (f3Mul cm (f3Neg (f3Mul e1 w0))) (f3Mul (f3Neg rest) w0) := by decide
                exact h _ _ _ _
            exact hgen _ _
          rw [hneg_in, f3Add_comm, ← sumF3_add]; apply sumF3_congr; intro m _; dsimp only [mkW]; rw [f3Mul_add_left]
        have hlen_eq : W'.length = kept.length := by simp [W']
        let m0 : Fin kept.length := ⟨idx.val, by omega⟩
        let j0 : Fin W.length := kept[m0.val]
        have hres := hW_ind cW hcW j0
        have hne : j0 ≠ idx0 := fun h => by
          have hperm := List.perm_cons_erase (List.mem_finRange idx0)
          have hmem : j0 ∈ kept := List.getElem_mem m0.isLt
          rw [h] at hmem; exact (List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_finRange _))).1 hmem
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
            | nil => simp only [sumF3_nil', f3Mul_zero_right]; decide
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

/-! ### 2. Universal Division-Algebra Matroid-Union Theorem over `F_3` -/

/-- A `d`-dimensional bilinear algebra `D` over `F_3` is a **division algebra** (no zero divisors)
    iff `D(a, b) ≠ 0` for every nonzero `a, b ∈ F_3^d`. Commutativity and associativity are NOT required. -/
def IsDivAlgF3 (d : Nat) (D : Fin d → Fin d → Fin d → F3) : Prop :=
  ∀ (a b : Fin d → F3), (∃ i : Fin d, a i ≠ f3Zero) → (∃ j : Fin d, b j ≠ f3Zero) →
    ∃ k : Fin d,
      sumF3 (List.finRange d) (fun j =>
        f3Mul (b j) (sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j k)))) ≠ f3Zero

/-- Transposed bilinear tensor `D^T(i, j, k) = D(j, i, k)`. -/
def TransposeF3 {d : Nat} (D : Fin d → Fin d → Fin d → F3) : Fin d → Fin d → Fin d → F3 :=
  fun i j k => D j i k

/-- The transpose of a division algebra is a division algebra (enabling the symmetric Matroid-Union
    argument with zero commutativity hypothesis). -/
theorem isDivAlgF3_transpose {d : Nat} {D : Fin d → Fin d → Fin d → F3}
    (hD : IsDivAlgF3 d D) : IsDivAlgF3 d (TransposeF3 D) := by
  intro a b ha hb
  obtain ⟨k, hk⟩ := hD b a hb ha
  refine ⟨k, fun hz => hk ?_⟩
  rw [← hz]
  have h1 : ∀ j : Fin d, f3Mul (a j) (sumF3 (List.finRange d) (fun i => f3Mul (b i) (D i j k))) =
      sumF3 (List.finRange d) (fun i => f3Mul (b i) (f3Mul (a j) (D i j k))) := by
    intro j; rw [sumF3_mul_left]; apply sumF3_congr; intro i _
    have hm : ∀ x y z : F3, f3Mul x (f3Mul y z) = f3Mul y (f3Mul x z) := by decide
    exact hm _ _ _
  have h2 : ∀ i : Fin d, f3Mul (b i) (sumF3 (List.finRange d) (fun j => f3Mul (a j) (TransposeF3 D j i k))) =
      sumF3 (List.finRange d) (fun j => f3Mul (b i) (f3Mul (a j) (D i j k))) := by
    intro i; rw [sumF3_mul_left]; rfl
  simp only [h1, h2]; exact sumF3_comm (List.finRange d) (List.finRange d) _

/-- Any list `L` of terms computing a nonzero left slice `a` of a `d`-dimensional division algebra `D`
    must have length `|L| ≥ d`. -/
theorem F3_divAlg_slice_min_terms {d r : Nat} {D : Fin d → Fin d → Fin d → F3}
    (hD : IsDivAlgF3 d D)
    {u v w : Fin r → Fin d → F3}
    (L : List (Fin r)) (a : Fin d → F3) (ha : ∃ i : Fin d, a i ≠ f3Zero)
    (hL : ∀ j k : Fin d,
      sumF3 L (fun t => f3Mul (sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t i))) (f3Mul (v t j) (w t k))) =
      sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j k))) :
    d ≤ L.length := by
  apply Classical.byContradiction; intro hlt
  obtain ⟨W, hW_len, hW_ind, hW_orth⟩ := exists_orth_basis_F3' v L (by omega)
  have hW_pos : 0 < W.length := by omega
  let b : Fin d → F3 := W[0]
  have hb_nz : ∃ j : Fin d, b j ≠ f3Zero := by
    apply Classical.byContradiction; intro hall0
    have h0 : ∀ j : Fin d, b j = f3Zero := fun j => Classical.byContradiction (fun h => hall0 ⟨j, h⟩)
    have hcontra := hW_ind (fun idx => if idx = 0 then f3One else f3Zero) (fun i => by
      let z0 : Fin W.length := ⟨0, hW_pos⟩
      have hp := List.perm_cons_erase (List.mem_finRange z0)
      rw [sumF3_perm hp, sumF3]; simp only [z0, ↓reduceIte, f3Mul_one_left]
      rw [show W[0] i = f3Zero from h0 i, f3Add_zero_left]
      apply sumF3_zero_of_all'; intro x hx
      have hne : x ≠ z0 := fun h => by subst h; exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange _))).1 hx
      have hnv : x.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [hnv, f3Mul_zero_left]) ⟨0, hW_pos⟩
    simp at hcontra; revert hcontra; decide
  obtain ⟨k0, hk0⟩ := hD a b ha hb_nz
  apply hk0
  have h1 : sumF3 (List.finRange d) (fun j => f3Mul (b j) (sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j k0)))) =
      sumF3 (List.finRange d) (fun j => f3Mul (b j) (sumF3 L (fun t =>
        f3Mul (sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t i))) (f3Mul (v t j) (w t k0))))) := by
    apply sumF3_congr; intro j _; rw [hL j k0]
  rw [h1]
  have h2 : ∀ j : Fin d,
      f3Mul (b j) (sumF3 L (fun t => f3Mul (sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t i))) (f3Mul (v t j) (w t k0)))) =
      sumF3 L (fun t => f3Mul (f3Mul (b j) (v t j)) (f3Mul (sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t i))) (w t k0))) := by
    intro j; rw [sumF3_mul_left]; apply sumF3_congr; intro t _
    have hm : ∀ b0 c0 v0 w0 : F3, f3Mul b0 (f3Mul c0 (f3Mul v0 w0)) = f3Mul (f3Mul b0 v0) (f3Mul c0 w0) := by decide
    exact hm _ _ _ _
  simp only [h2]; rw [sumF3_comm]
  apply sumF3_zero_of_all'; intro t ht
  rw [← sumF3_mul_right, hW_orth b (List.getElem_mem hW_pos) t ht, f3Mul_zero_left]

/-- Multi-step substitution in a `k`-dimensional subspace `W` of a `d`-dimensional division algebra `D`
    (`k ≥ 1`): any list `L` computing `W × F_3^d → F_3^d` satisfies `|L| ≥ k + d - 1`. -/
theorem F3_divAlg_subspace_min_terms {d r : Nat} {D : Fin d → Fin d → Fin d → F3}
    (hd : 1 ≤ d) (hD : IsDivAlgF3 d D)
    {u v w : Fin r → Fin d → F3} :
    ∀ (k : Nat) (W : List (Fin d → F3)), 1 ≤ k → W.length = k →
      (∀ c : Nat → F3, (∀ i : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = f3Zero) →
        ∀ idx : Fin W.length, c idx.val = f3Zero) →
      ∀ (L : List (Fin r)), L.Nodup →
        (∀ (a : Fin d → F3),
          (∃ c : Nat → F3, ∀ i : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = a i) →
          ∀ j k' : Fin d,
            sumF3 L (fun t => f3Mul (sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t i))) (f3Mul (v t j) (w t k'))) =
            sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j k'))) →
        k + d - 1 ≤ L.length := by
  intro k
  induction k with
  | zero => intro _ h1; omega
  | succ k' ih =>
    intro W _ hW_len hW_ind L hL_nd hL_comp
    by_cases hk0 : k' = 0
    · subst hk0
      have hpos : 0 < W.length := by omega
      let a := W[0]
      have ha_nz : ∃ i : Fin d, a i ≠ f3Zero := by
        apply Classical.byContradiction; intro hall0
        have h0 : ∀ i : Fin d, a i = f3Zero := fun i => Classical.byContradiction (fun h => hall0 ⟨i, h⟩)
        have hc := hW_ind (fun _ => f3One) (fun i => by
          rw [← sumF3_finRange_eq' hW_len.symm]
          have hfr1 : List.finRange 1 = [⟨0, by decide⟩] := by decide
          rw [hfr1, sumF3_singleton', f3Mul_one_left]; exact h0 i) ⟨0, hpos⟩
        exact False.elim ((by decide : f3One ≠ f3Zero) hc)
      have ha_in : ∃ c : Nat → F3, ∀ i : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = a i := by
        refine ⟨fun idx => if idx = 0 then f3One else f3Zero, fun i => ?_⟩
        rw [← sumF3_finRange_eq' hW_len.symm]
        have hfr1 : List.finRange 1 = [⟨0, by decide⟩] := by decide
        rw [hfr1, sumF3_singleton']; simp [a, f3Mul_one_left]
      have hmin := F3_divAlg_slice_min_terms hD L a ha_nz (hL_comp a ha_in)
      omega
    · have hpos : 0 < W.length := by omega
      have ha0_in : ∃ c : Nat → F3, ∀ i : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = W[0] i := by
        refine ⟨fun idx => if idx = 0 then f3One else f3Zero, fun i => ?_⟩
        let z0 : Fin W.length := ⟨0, hpos⟩
        have hp := List.perm_cons_erase (List.mem_finRange z0)
        rw [sumF3_perm hp, sumF3]; simp only [z0, ↓reduceIte, f3Mul_one_left]
        have h0 : sumF3 ((List.finRange W.length).erase z0) (fun x => f3Mul (if x.val = 0 then f3One else f3Zero) (W[x.val] i)) = f3Zero := by
          apply sumF3_zero_of_all'; intro x hx
          have hne : x.val ≠ 0 := fun h => by
            have hx0 : x = z0 := Fin.ext h
            subst hx0; exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange _))).1 hx
          simp [hne, f3Mul_zero_left]
        rw [h0, f3Add_zero_right]
      have ha0_nz : ∃ i : Fin d, W[0] i ≠ f3Zero := by
        apply Classical.byContradiction; intro hall0
        have h0 : ∀ i : Fin d, W[0] i = f3Zero := fun i => Classical.byContradiction (fun h => hall0 ⟨i, h⟩)
        have hc := hW_ind (fun idx => if idx = 0 then f3One else f3Zero) (fun i => by
          let z0 : Fin W.length := ⟨0, hpos⟩
          have hp := List.perm_cons_erase (List.mem_finRange z0)
          rw [sumF3_perm hp, sumF3]; simp only [z0, ↓reduceIte, f3Mul_one_left, h0 i, f3Add_zero_left]
          apply sumF3_zero_of_all'; intro x hx
          have hne : x.val ≠ 0 := fun h => by
            have hx0 : x = z0 := Fin.ext h
            subst hx0; exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange _))).1 hx
          simp [hne, f3Mul_zero_left]) ⟨0, hpos⟩
        simp at hc; revert hc; decide
      have hex_t0 : ∃ t0 ∈ L, sumF3 (List.finRange d) (fun i => f3Mul (W[0] i) (u t0 i)) ≠ f3Zero := by
        apply Classical.byContradiction; intro hnone
        have hall0 : ∀ t ∈ L, sumF3 (List.finRange d) (fun i => f3Mul (W[0] i) (u t i)) = f3Zero :=
          fun t ht => Classical.byContradiction (fun h => hnone ⟨t, ht, h⟩)
        have hmin := F3_divAlg_slice_min_terms hD (u := u) (v := v) (w := w) ([] : List (Fin r)) W[0] ha0_nz (fun j m => by
          rw [← hL_comp W[0] ha0_in j m]
          symm; apply sumF3_zero_of_all'; intro t ht; rw [hall0 t ht, f3Mul_zero_left])
        simp at hmin; omega
      obtain ⟨t0, ht0L, ht0nz⟩ := hex_t0
      let d0 := sumF3 (List.finRange d) (fun i => f3Mul (W[0] i) (u t0 i))
      let mkV : Fin k' → Fin d → F3 := fun m i =>
        let dm := sumF3 (List.finRange d) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))
        f3Add ((W[m.val + 1]'(by omega)) i) (f3Neg (f3Mul (f3Mul dm d0) (W[0] i)))
      let W' : List (Fin d → F3) := (List.finRange k').map mkV
      have hW'_len : W'.length = k' := by simp [W']
      have hW'_ind : ∀ c : Nat → F3,
          (∀ i : Fin d, sumF3 (List.finRange W'.length) (fun idx => f3Mul (c idx.val) (W'[idx.val] i)) = f3Zero) →
          ∀ idx : Fin W'.length, c idx.val = f3Zero := by
        intro c hc idx
        let c0 := f3Neg (sumF3 (List.finRange k') (fun m =>
          f3Mul (c m.val) (f3Mul (sumF3 (List.finRange d) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))) d0)))
        let cFull : Nat → F3 := fun q => if q = 0 then c0 else c (q - 1)
        have hcFull : ∀ i : Fin d, sumF3 (List.finRange W.length) (fun j => f3Mul (cFull j.val) (W[j.val] i)) = f3Zero := by
          intro i
          rw [← sumF3_finRange_eq' hW_len.symm, List.finRange_succ, sumF3]
          simp only [Fin.val_zero, cFull, ↓reduceIte]
          have hmap : ∀ (xs : List (Fin k')),
              sumF3 (xs.map Fin.succ) (fun j => f3Mul (if j.val = 0 then c0 else c (j.val - 1)) ((W[j.val]'(by omega)) i)) =
              sumF3 xs (fun m => f3Mul (c m.val) ((W[m.val + 1]'(by omega)) i)) := by
            intro xs; induction xs with
            | nil => rfl
            | cons u vs ihv => simp only [List.map_cons, sumF3, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ihv]
          rw [hmap]
          have hci2 : sumF3 (List.finRange k') (fun m => f3Mul (c m.val) (mkV m i)) = f3Zero := by
            rw [← hc i, ← sumF3_finRange_eq' hW'_len]; apply sumF3_congr; intro m _; simp [W']
          rw [← hci2]
          have hneg_in : f3Mul c0 (W[0] i) =
              sumF3 (List.finRange k') (fun m => f3Mul (c m.val) (f3Neg (f3Mul (f3Mul (sumF3 (List.finRange d) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))) d0) (W[0] i)))) := by
            dsimp only [c0]
            have hgen : ∀ (xs : List (Fin k')) (w0 : F3),
                f3Mul (f3Neg (sumF3 xs (fun m => f3Mul (c m.val) (f3Mul (sumF3 (List.finRange d) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))) d0)))) w0 =
                sumF3 xs (fun m => f3Mul (c m.val) (f3Neg (f3Mul (f3Mul (sumF3 (List.finRange d) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))) d0) w0))) := by
              intro xs w0; induction xs with
              | nil => simp only [sumF3_nil', show f3Neg f3Zero = f3Zero by decide, f3Mul_zero_left]
              | cons u vs ihv =>
                simp only [sumF3, ← ihv]
                have h : ∀ w0 cm e1 rest : F3,
                    f3Mul (f3Neg (f3Add (f3Mul cm e1) rest)) w0 =
                    f3Add (f3Mul cm (f3Neg (f3Mul e1 w0))) (f3Mul (f3Neg rest) w0) := by decide
                exact h _ _ _ _
            exact hgen _ _
          change f3Add (f3Mul c0 (W[0] i)) (sumF3 (List.finRange k') (fun m => f3Mul (c m.val) ((W[m.val + 1]'(by omega)) i))) =
            sumF3 (List.finRange k') (fun m => f3Mul (c m.val) (mkV m i))
          rw [hneg_in, f3Add_comm, ← sumF3_add]; apply sumF3_congr; intro m _; dsimp only [mkV]; rw [f3Mul_add_left]
        simpa [cFull] using hW_ind cFull hcFull ⟨idx.val + 1, by omega⟩
      have hW'_orth : ∀ m : Fin k', sumF3 (List.finRange d) (fun i => f3Mul (mkV m i) (u t0 i)) = f3Zero := by
        intro m
        let dm := sumF3 (List.finRange d) (fun p => f3Mul ((W[m.val + 1]'(by omega)) p) (u t0 p))
        have hgen : ∀ (xs : List (Fin d)) (sc : F3),
            sumF3 xs (fun i => f3Mul (f3Add ((W[m.val + 1]'(by omega)) i) (f3Neg (f3Mul sc (W[0] i)))) (u t0 i)) =
            f3Add (sumF3 xs (fun i => f3Mul ((W[m.val + 1]'(by omega)) i) (u t0 i)))
                  (f3Neg (f3Mul sc (sumF3 xs (fun i => f3Mul (W[0] i) (u t0 i))))) := by
          intro xs sc; induction xs with
          | nil => simp only [sumF3_nil', f3Mul_zero_right]; decide
          | cons x ts iht =>
            simp only [sumF3, iht]
            have h : ∀ a1 a2 sc u0 s1 s2 : F3,
                f3Add (f3Mul (f3Add a1 (f3Neg (f3Mul sc a2))) u0) (f3Add s1 (f3Neg (f3Mul sc s2))) =
                f3Add (f3Add (f3Mul a1 u0) s1) (f3Neg (f3Mul sc (f3Add (f3Mul a2 u0) s2))) := by decide
            exact h _ _ _ _ _ _
        change sumF3 (List.finRange d) (fun i => f3Mul (f3Add ((W[m.val + 1]'(by omega)) i) (f3Neg (f3Mul (f3Mul dm d0) (W[0] i)))) (u t0 i)) = f3Zero
        rw [hgen]
        change f3Add dm (f3Neg (f3Mul (f3Mul dm d0) d0)) = f3Zero
        have h0 : ∀ x y : F3, y ≠ f3Zero → f3Add x (f3Neg (f3Mul (f3Mul x y) y)) = f3Zero := by decide
        exact h0 dm d0 ht0nz
      have hsub_comp : ∀ (a : Fin d → F3),
          (∃ c : Nat → F3, ∀ i : Fin d, sumF3 (List.finRange W'.length) (fun idx => f3Mul (c idx.val) (W'[idx.val] i)) = a i) →
          ∀ j m : Fin d,
            sumF3 (L.erase t0) (fun t => f3Mul (sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t i))) (f3Mul (v t j) (w t m))) =
            sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j m)) := by
        intro a hex j m; obtain ⟨c, hc⟩ := hex
        have haW : ∃ cW : Nat → F3, ∀ i : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (cW idx.val) (W[idx.val] i)) = a i := by
          let c0 := f3Neg (sumF3 (List.finRange k') (fun idx =>
            f3Mul (c idx.val) (f3Mul (sumF3 (List.finRange d) (fun p => f3Mul ((W[idx.val + 1]'(by omega)) p) (u t0 p))) d0)))
          refine ⟨fun q => if q = 0 then c0 else c (q - 1), fun i => ?_⟩
          rw [← sumF3_finRange_eq' hW_len.symm, List.finRange_succ, sumF3]; simp only [Fin.val_zero, ↓reduceIte]
          have hmap : ∀ (xs : List (Fin k')),
              sumF3 (xs.map Fin.succ) (fun q => f3Mul (if q.val = 0 then c0 else c (q.val - 1)) ((W[q.val]'(by omega)) i)) =
              sumF3 xs (fun idx => f3Mul (c idx.val) ((W[idx.val + 1]'(by omega)) i)) := by
            intro xs; induction xs with
            | nil => rfl
            | cons x ts iht => simp only [List.map_cons, sumF3, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, iht]
          have hci2 : sumF3 (List.finRange k') (fun idx => f3Mul (c idx.val) (mkV idx i)) = a i := by
            rw [← hc i, ← sumF3_finRange_eq' hW'_len.symm]
            apply sumF3_congr; intro idx _; simp only [W', List.getElem_map, List.getElem_finRange]
            exact congrArg (f3Mul (c idx.val)) (congrArg (fun x => mkV x i) (Fin.ext rfl))
          rw [hmap, ← hci2]
          have hneg_in : f3Mul c0 (W[0] i) =
              sumF3 (List.finRange k') (fun idx => f3Mul (c idx.val) (f3Neg (f3Mul (f3Mul (sumF3 (List.finRange d) (fun p => f3Mul ((W[idx.val + 1]'(by omega)) p) (u t0 p))) d0) (W[0] i)))) := by
            dsimp only [c0]
            have hgen : ∀ (xs : List (Fin k')) (w0 : F3),
                f3Mul (f3Neg (sumF3 xs (fun idx => f3Mul (c idx.val) (f3Mul (sumF3 (List.finRange d) (fun p => f3Mul ((W[idx.val + 1]'(by omega)) p) (u t0 p))) d0)))) w0 =
                sumF3 xs (fun idx => f3Mul (c idx.val) (f3Neg (f3Mul (f3Mul (sumF3 (List.finRange d) (fun p => f3Mul ((W[idx.val + 1]'(by omega)) p) (u t0 p))) d0) w0))) := by
              intro xs w0; induction xs with
              | nil => simp only [sumF3_nil', show f3Neg f3Zero = f3Zero by decide, f3Mul_zero_left]
              | cons x ts iht =>
                simp only [sumF3, ← iht]
                have h : ∀ w0 cm e1 rest : F3,
                    f3Mul (f3Neg (f3Add (f3Mul cm e1) rest)) w0 =
                    f3Add (f3Mul cm (f3Neg (f3Mul e1 w0))) (f3Mul (f3Neg rest) w0) := by decide
                exact h _ _ _ _
            exact hgen _ _
          change f3Add (f3Mul c0 (W[0] i)) (sumF3 (List.finRange k') (fun idx => f3Mul (c idx.val) ((W[idx.val + 1]'(by omega)) i))) =
            sumF3 (List.finRange k') (fun idx => f3Mul (c idx.val) (mkV idx i))
          rw [hneg_in, f3Add_comm, ← sumF3_add]; apply sumF3_congr; intro idx _; dsimp only [mkV]; rw [f3Mul_add_left]
        have ha_t0 : sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t0 i)) = f3Zero := by
          have h1 : ∀ i : Fin d, f3Mul (a i) (u t0 i) =
              sumF3 (List.finRange k') (fun idx => f3Mul (c idx.val) (f3Mul (mkV idx i) (u t0 i))) := by
            intro i; rw [← hc i, ← sumF3_finRange_eq' hW'_len.symm, sumF3_mul_right]
            apply sumF3_congr; intro idx _; simp only [W', List.getElem_map, List.getElem_finRange]; exact f3Mul_assoc _ _ _
          simp only [h1]; rw [sumF3_comm]
          apply sumF3_zero_of_all'; intro idx _
          rw [← sumF3_mul_left, hW'_orth idx, f3Mul_zero_right]
        have hfull := hL_comp a haW j m
        have hperm := List.perm_cons_erase ht0L
        rw [sumF3_perm hperm, sumF3, ha_t0, f3Mul_zero_left, f3Add_zero_left] at hfull
        exact hfull
      have hih := ih W' (by omega) hW'_len hW'_ind (L.erase t0) (hL_nd.erase t0) hsub_comp
      have hposL := List.length_pos_of_mem ht0L
      rw [List.length_erase_of_mem ht0L] at hih; omega

/-- **UNIVERSAL DIVISION-ALGEBRA MATROID-UNION DIRECT-SUM THEOREM (`F3_direct_sum_divAlg_add`)**:
    For ANY `d ≥ 1`, ANY `d`-dimensional division algebra `D / F_3` (not necessarily commutative or
    associative!), ANY `m ≤ 2d` with `rk_{F_3}(D) ≥ m`, and ANY `F_3` tensor `T`,
    `rk_{F_3}(T ⊕ D) ≥ rk_{F_3}(T) + m`! -/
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
  let hasWT : Fin r → Bool := fun t => (List.finRange nc).any (fun k => w t ⟨k.val, by omega⟩ != f3Zero)
  let S := (List.finRange r).filter hasWT
  let A := (List.finRange r).filter (fun t => !hasWT t)
  have hS_nd : S.Nodup := (List.nodup_finRange r).filter _
  have hA_nd : A.Nodup := (List.nodup_finRange r).filter _
  have hSA_len : S.length + A.length = r := by
    have hs := filter_split_length' (List.finRange r) hasWT
    rw [List.length_finRange] at hs; exact hs
  have hA_wzero : ∀ t : Fin r, t ∉ S → ∀ k : Fin nc, w t ⟨k.val, by omega⟩ = f3Zero := by
    intro t ht k; apply Classical.byContradiction; intro hnz; apply ht; apply List.mem_filter.mpr
    exact ⟨List.mem_finRange t, List.any_eq_true.mpr ⟨k, List.mem_finRange k, f3_bne_zero_of_ne' _ hnz⟩⟩
  let U_S : Fin S.length → Fin d → F3 := fun idx p => u (S.get idx) ⟨na + p.val, by omega⟩
  let V_S : Fin S.length → Fin d → F3 := fun idx p => v (S.get idx) ⟨nb + p.val, by omega⟩
  obtain ⟨I, J, Y, hI, hJ, hdisj, hY_nd, hY_spanU, hY_spanV, hMU_eq⟩ := matroid_union_F3 U_S V_S
  have hm_le_sum : m ≤ A.length + I.length + J.length := by
    apply Classical.byContradiction; intro hltm
    let IY := I.filter (fun t => Y.contains t)
    let JY := J.filter (fun t => Y.contains t)
    have hMU' : I.length + J.length = IY.length + JY.length + (S.length - Y.length) := hMU_eq
    have hIY_ind : LinIndepF3 U_S IY := by
      refine ⟨hI.1.filter _, fun c hc t ht => ?_⟩
      let c' : Fin S.length → F3 := fun x => if Y.contains x then c x else f3Zero
      have hc' : ∀ i, sumF3 I (fun x => f3Mul (c' x) (U_S x i)) = f3Zero := by
        intro i; rw [sumF3_filter_split' I (fun x => Y.contains x)]
        have h1 : sumF3 IY (fun x => f3Mul (c' x) (U_S x i)) = f3Zero := by
          rw [← hc i]; apply sumF3_congr; intro x hx; dsimp only [c']; rw [(List.mem_filter.mp hx).2]; rfl
        have h2 : sumF3 (I.filter (fun x => !Y.contains x)) (fun x => f3Mul (c' x) (U_S x i)) = f3Zero := by
          apply sumF3_zero_of_all'; intro x hx
          have hp := (List.mem_filter.mp hx).2
          have hf : Y.contains x = false := by cases hc2 : Y.contains x; rfl; rw [hc2] at hp; exact Bool.noConfusion hp
          dsimp only [c']; rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, f3Mul_zero_left]
        rw [h1, h2, f3Add_zero_right]
      have hres := hI.2 c' hc' t (List.mem_filter.mp ht).1
      dsimp only [c'] at hres; rw [(List.mem_filter.mp ht).2] at hres; simpa using hres
    have hJY_ind : LinIndepF3 V_S JY := by
      refine ⟨hJ.1.filter _, fun c hc t ht => ?_⟩
      let c' : Fin S.length → F3 := fun x => if Y.contains x then c x else f3Zero
      have hc' : ∀ i, sumF3 J (fun x => f3Mul (c' x) (V_S x i)) = f3Zero := by
        intro i; rw [sumF3_filter_split' J (fun x => Y.contains x)]
        have h1 : sumF3 JY (fun x => f3Mul (c' x) (V_S x i)) = f3Zero := by
          rw [← hc i]; apply sumF3_congr; intro x hx; dsimp only [c']; rw [(List.mem_filter.mp hx).2]; rfl
        have h2 : sumF3 (J.filter (fun x => !Y.contains x)) (fun x => f3Mul (c' x) (V_S x i)) = f3Zero := by
          apply sumF3_zero_of_all'; intro x hx
          have hp := (List.mem_filter.mp hx).2
          have hf : Y.contains x = false := by cases hc2 : Y.contains x; rfl; rw [hc2] at hp; exact Bool.noConfusion hp
          dsimp only [c']; rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, f3Mul_zero_left]
        rw [h1, h2, f3Add_zero_right]
      have hres := hJ.2 c' hc' t (List.mem_filter.mp ht).1
      dsimp only [c'] at hres; rw [(List.mem_filter.mp ht).2] at hres; simpa using hres
    have hp_led : IY.length ≤ d := (solve_linIndep_F3' U_S IY hIY_ind).1
    have hq_led : JY.length ≤ d := (solve_linIndep_F3' V_S JY hJY_ind).1
    let X_idx := (List.finRange S.length).filter (fun idx => !Y.contains idx)
    have hX_idx_len : X_idx.length = S.length - Y.length := by
      have hsp := filter_split_length' (List.finRange S.length) (fun idx => Y.contains idx)
      have hYp : ((List.finRange S.length).filter (fun idx => Y.contains idx)).Perm Y := by
        apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) hY_nd).mpr; intro idx; simp
      rw [hYp.length_eq, List.length_finRange] at hsp; dsimp only [X_idx]; omega
    let X_orig : List (Fin r) := X_idx.map S.get
    have hS_inj : ∀ a b : Fin S.length, S.get a = S.get b → a = b := fun a b hab =>
      Fin.ext ((nodup_iff_inj_getElem' S).mp hS_nd a.val b.val a.isLt b.isLt hab)
    have hX_orig_nd : X_orig.Nodup := nodup_map_of_inj' hS_inj ((List.nodup_finRange S.length).filter _)
    have hXA_disj : ∀ x ∈ X_orig, x ∉ A := by
      intro x hx hxA; obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
      have h1 := (List.mem_filter.mp (List.get_mem S idx)).2
      have h2 := (List.mem_filter.mp hxA).2
      simp only [List.get_eq_getElem] at h1; simp only [List.get_eq_getElem, h1] at h2; exact Bool.noConfusion h2
    let XA : List (Fin r) := X_orig ++ A
    have hXA_nd : XA.Nodup := List.nodup_append.mpr ⟨hX_orig_nd, hA_nd, fun a ha b hb he => hXA_disj a ha (he ▸ hb)⟩
    have hXA_len : XA.length = (S.length - Y.length) + A.length := by simp [XA, X_orig, hX_idx_len]
    have hnotXA_inY : ∀ t : Fin r, t ∉ XA → ∃ idx : Fin S.length, S.get idx = t ∧ idx ∈ Y := by
      intro t htXA
      have htS : t ∈ S := by
        apply Classical.byContradiction; intro hnotS
        have htA : t ∈ A := by
          apply List.mem_filter.mpr; refine ⟨List.mem_finRange t, ?_⟩
          cases hwt : hasWT t; rfl; exact absurd (List.mem_filter.mpr ⟨List.mem_finRange t, hwt⟩) hnotS
        exact htXA (List.mem_append_right _ htA)
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem htS
      let idx : Fin S.length := ⟨k, hk⟩
      refine ⟨idx, hget, ?_⟩
      apply Classical.byContradiction; intro hnotY
      have hct : Y.contains idx = false := by cases hc : Y.contains idx; rfl; exact absurd (List.contains_iff_mem.mp hc) hnotY
      exact htXA (List.mem_append_left _ (List.mem_map.mpr ⟨idx, List.mem_filter.mpr ⟨List.mem_finRange idx, by rw [hct]; rfl⟩, hget⟩))
    by_cases hpq0 : IY.length = 0 ∧ JY.length = 0
    · obtain ⟨uK, vK, wK, hK⟩ := directSumF3_restrict_K' h XA hXA_nd
        (fun t htXA i j k => by
          obtain ⟨idx, hget, hidxY⟩ := hnotXA_inY t htXA
          obtain ⟨c, hc⟩ := hY_spanU idx hidxY
          have hnil : IY = [] := List.eq_nil_of_length_eq_zero hpq0.1
          dsimp only [IY] at hnil
          have hu0 : U_S idx i = f3Zero := by rw [← hc i, hnil]; rfl
          dsimp only [U_S] at hu0; rw [hget] at hu0
          rw [hu0, f3Mul_zero_left, f3Mul_zero_left])
      exact hD_lb XA.length (by omega) ⟨uK, vK, wK, hK⟩
    · by_cases hcaseU : IY.length < d ∧ IY.length ≤ JY.length
      · have hq1 : 1 ≤ JY.length := by omega
        obtain ⟨W, hW_len, hW_ind, hW_orth⟩ := exists_orth_basis_F3' U_S IY hp_led
        have hcomp : ∀ (a : Fin d → F3),
            (∃ c : Nat → F3, ∀ i : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = a i) →
            ∀ j k : Fin d,
              sumF3 XA (fun t => f3Mul (sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t ⟨na + i.val, by omega⟩)))
                                       (f3Mul (v t ⟨nb + j.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) =
              sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j k)) := by
          intro a hex j k; obtain ⟨ca, hca⟩ := hex
          have hfull : sumF3 (List.finRange r) (fun t =>
              f3Mul (sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t ⟨na + i.val, by omega⟩)))
                    (f3Mul (v t ⟨nb + j.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) =
              sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j k)) := by
            have hK : ∀ i : Fin d, sumF3 (List.finRange r) (fun t =>
                f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩)) = D i j k := by
              intro i; have hi := h ⟨na + i.val, by omega⟩ ⟨nb + j.val, by omega⟩ ⟨nc + k.val, by omega⟩
              have h1 : ¬ (na + i.val < na) := by omega
              have h2 : ¬ (nb + j.val < nb) := by omega
              have h3 : ¬ (nc + k.val < nc) := by omega
              simp only [DirectSumF3, h1, h2, h3, ↓reduceDIte] at hi
              have e1 : (⟨na + i.val - na, by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
              have e2 : (⟨nb + j.val - nb, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
              have e3 : (⟨nc + k.val - nc, by omega⟩ : Fin d) = k := Fin.ext (by dsimp only; omega)
              rw [e1, e2, e3] at hi; exact hi
            have hinner : ∀ t : Fin r,
                f3Mul (sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t ⟨na + i.val, by omega⟩)))
                      (f3Mul (v t ⟨nb + j.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩)) =
                sumF3 (List.finRange d) (fun i => f3Mul (a i) (f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩))) := by
              intro t; rw [sumF3_mul_right]; apply sumF3_congr; intro i _
              have hm : ∀ a0 u0 v0 w0 : F3, f3Mul (f3Mul a0 u0) (f3Mul v0 w0) = f3Mul a0 (f3Mul (f3Mul u0 v0) w0) := by decide
              exact hm _ _ _ _
            simp only [hinner]; rw [sumF3_comm]; apply sumF3_congr; intro i _; rw [← sumF3_mul_left, hK i]
          rw [← hfull]
          let pXA : Fin r → Bool := fun t => XA.contains t
          rw [sumF3_filter_split' (List.finRange r) pXA]
          have hrest0 : sumF3 ((List.finRange r).filter (fun t => !pXA t)) (fun t =>
              f3Mul (sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t ⟨na + i.val, by omega⟩)))
                    (f3Mul (v t ⟨nb + j.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) = f3Zero := by
            apply sumF3_zero_of_all'; intro t ht
            have htnot : t ∉ XA := by
              have hb := (List.mem_filter.mp ht).2; simp only [pXA, Bool.not_eq_true'] at hb
              intro hm; rw [List.contains_iff_mem.mpr hm] at hb; exact Bool.noConfusion hb
            obtain ⟨idx, hget, hidxY⟩ := hnotXA_inY t htnot
            obtain ⟨cu, hcu⟩ := hY_spanU idx hidxY
            have hdot0 : sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t ⟨na + i.val, by omega⟩)) = f3Zero := by
              have hu_eq : ∀ i : Fin d, u t ⟨na + i.val, by omega⟩ = sumF3 IY (fun x => f3Mul (cu x) (U_S x i)) := by
                intro i; rw [hcu i]; dsimp only [U_S]; rw [hget]
              have h1 : ∀ i : Fin d, f3Mul (a i) (u t ⟨na + i.val, by omega⟩) =
                  sumF3 IY (fun x => f3Mul (cu x) (f3Mul (a i) (U_S x i))) := by
                intro i; rw [hu_eq i, sumF3_mul_left]; apply sumF3_congr; intro x _
                have hm : ∀ a0 c0 u0 : F3, f3Mul a0 (f3Mul c0 u0) = f3Mul c0 (f3Mul a0 u0) := by decide
                exact hm _ _ _
              simp only [h1]; rw [sumF3_comm]; apply sumF3_zero_of_all'; intro x hx
              rw [← sumF3_mul_left]
              have hax0 : sumF3 (List.finRange d) (fun i => f3Mul (a i) (U_S x i)) = f3Zero := by
                have h2 : ∀ i : Fin d, f3Mul (a i) (U_S x i) =
                    sumF3 (List.finRange W.length) (fun m => f3Mul (ca m.val) (f3Mul (W[m.val] i) (U_S x i))) := by
                  intro i; rw [← hca i, sumF3_mul_right]; apply sumF3_congr; intro m _; exact f3Mul_assoc _ _ _
                simp only [h2]; rw [sumF3_comm]; apply sumF3_zero_of_all'; intro m _
                rw [← sumF3_mul_left, hW_orth W[m.val] (List.getElem_mem m.isLt) x hx, f3Mul_zero_right]
              rw [hax0, f3Mul_zero_right]
            rw [hdot0, f3Mul_zero_left]
          rw [hrest0, f3Add_zero_right]
          have hperm : XA.Perm ((List.finRange r).filter pXA) := by
            apply (List.perm_ext_iff_of_nodup hXA_nd ((List.nodup_finRange r).filter pXA)).mpr; intro t; simp [pXA]
          exact sumF3_perm hperm _
        have hmin := F3_divAlg_subspace_min_terms hd hD
          (u := fun t p => u t ⟨na + p.val, by omega⟩)
          (v := fun t p => v t ⟨nb + p.val, by omega⟩)
          (w := fun t p => w t ⟨nc + p.val, by omega⟩)
          (d - IY.length) W (by omega) hW_len hW_ind XA hXA_nd hcomp
        omega
      · have hq_ltd : JY.length < d := by omega
        have hp1 : 1 ≤ IY.length := by omega
        obtain ⟨W, hW_len, hW_ind, hW_orth⟩ := exists_orth_basis_F3' V_S JY hq_led
        have hcomp : ∀ (b : Fin d → F3),
            (∃ c : Nat → F3, ∀ j : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] j)) = b j) →
            ∀ i k : Fin d,
              sumF3 XA (fun t => f3Mul (sumF3 (List.finRange d) (fun j => f3Mul (b j) (v t ⟨nb + j.val, by omega⟩)))
                                       (f3Mul (u t ⟨na + i.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) =
              sumF3 (List.finRange d) (fun j => f3Mul (b j) (TransposeF3 D j i k)) := by
          intro b hex i k; obtain ⟨cb, hcb⟩ := hex
          have hfull : sumF3 (List.finRange r) (fun t =>
              f3Mul (sumF3 (List.finRange d) (fun j => f3Mul (b j) (v t ⟨nb + j.val, by omega⟩)))
                    (f3Mul (u t ⟨na + i.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) =
              sumF3 (List.finRange d) (fun j => f3Mul (b j) (TransposeF3 D j i k)) := by
            have hK : ∀ j : Fin d, sumF3 (List.finRange r) (fun t =>
                f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩)) = TransposeF3 D j i k := by
              intro j; unfold TransposeF3
              have hi := h ⟨na + i.val, by omega⟩ ⟨nb + j.val, by omega⟩ ⟨nc + k.val, by omega⟩
              have h1 : ¬ (na + i.val < na) := by omega
              have h2 : ¬ (nb + j.val < nb) := by omega
              have h3 : ¬ (nc + k.val < nc) := by omega
              simp only [DirectSumF3, h1, h2, h3, ↓reduceDIte] at hi
              have e1 : (⟨na + i.val - na, by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
              have e2 : (⟨nb + j.val - nb, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
              have e3 : (⟨nc + k.val - nc, by omega⟩ : Fin d) = k := Fin.ext (by dsimp only; omega)
              rw [e1, e2, e3] at hi; exact hi
            have hinner : ∀ t : Fin r,
                f3Mul (sumF3 (List.finRange d) (fun j => f3Mul (b j) (v t ⟨nb + j.val, by omega⟩)))
                      (f3Mul (u t ⟨na + i.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩)) =
                sumF3 (List.finRange d) (fun j => f3Mul (b j) (f3Mul (f3Mul (u t ⟨na + i.val, by omega⟩) (v t ⟨nb + j.val, by omega⟩)) (w t ⟨nc + k.val, by omega⟩))) := by
              intro t; rw [sumF3_mul_right]; apply sumF3_congr; intro j _
              have hm : ∀ b0 v0 u0 w0 : F3, f3Mul (f3Mul b0 v0) (f3Mul u0 w0) = f3Mul b0 (f3Mul (f3Mul u0 v0) w0) := by decide
              exact hm _ _ _ _
            simp only [hinner]; rw [sumF3_comm]; apply sumF3_congr; intro j _; rw [← sumF3_mul_left, hK j]
          rw [← hfull]
          let pXA : Fin r → Bool := fun t => XA.contains t
          rw [sumF3_filter_split' (List.finRange r) pXA]
          have hrest0 : sumF3 ((List.finRange r).filter (fun t => !pXA t)) (fun t =>
              f3Mul (sumF3 (List.finRange d) (fun j => f3Mul (b j) (v t ⟨nb + j.val, by omega⟩)))
                    (f3Mul (u t ⟨na + i.val, by omega⟩) (w t ⟨nc + k.val, by omega⟩))) = f3Zero := by
            apply sumF3_zero_of_all'; intro t ht
            have htnot : t ∉ XA := by
              have hb := (List.mem_filter.mp ht).2; simp only [pXA, Bool.not_eq_true'] at hb
              intro hm; rw [List.contains_iff_mem.mpr hm] at hb; exact Bool.noConfusion hb
            obtain ⟨idx, hget, hidxY⟩ := hnotXA_inY t htnot
            obtain ⟨cv, hcv⟩ := hY_spanV idx hidxY
            have hdot0 : sumF3 (List.finRange d) (fun j => f3Mul (b j) (v t ⟨nb + j.val, by omega⟩)) = f3Zero := by
              have hv_eq : ∀ j : Fin d, v t ⟨nb + j.val, by omega⟩ = sumF3 JY (fun x => f3Mul (cv x) (V_S x j)) := by
                intro j; rw [hcv j]; dsimp only [V_S]; rw [hget]
              have h1 : ∀ j : Fin d, f3Mul (b j) (v t ⟨nb + j.val, by omega⟩) =
                  sumF3 JY (fun x => f3Mul (cv x) (f3Mul (b j) (V_S x j))) := by
                intro j; rw [hv_eq j, sumF3_mul_left]; apply sumF3_congr; intro x _
                have hm : ∀ b0 c0 v0 : F3, f3Mul b0 (f3Mul c0 v0) = f3Mul c0 (f3Mul b0 v0) := by decide
                exact hm _ _ _
              simp only [h1]; rw [sumF3_comm]; apply sumF3_zero_of_all'; intro x hx
              rw [← sumF3_mul_left]
              have hbx0 : sumF3 (List.finRange d) (fun j => f3Mul (b j) (V_S x j)) = f3Zero := by
                have h2 : ∀ j : Fin d, f3Mul (b j) (V_S x j) =
                    sumF3 (List.finRange W.length) (fun m => f3Mul (cb m.val) (f3Mul (W[m.val] j) (V_S x j))) := by
                  intro j; rw [← hcb j, sumF3_mul_right]; apply sumF3_congr; intro m _; exact f3Mul_assoc _ _ _
                simp only [h2]; rw [sumF3_comm]; apply sumF3_zero_of_all'; intro m _
                rw [← sumF3_mul_left, hW_orth W[m.val] (List.getElem_mem m.isLt) x hx, f3Mul_zero_right]
              rw [hbx0, f3Mul_zero_right]
            rw [hdot0, f3Mul_zero_left]
          rw [hrest0, f3Add_zero_right]
          have hperm : XA.Perm ((List.finRange r).filter pXA) := by
            apply (List.perm_ext_iff_of_nodup hXA_nd ((List.nodup_finRange r).filter pXA)).mpr; intro t; simp [pXA]
          exact sumF3_perm hperm _
        have hmin := F3_divAlg_subspace_min_terms hd (isDivAlgF3_transpose hD)
          (u := fun t p => v t ⟨nb + p.val, by omega⟩)
          (v := fun t p => u t ⟨na + p.val, by omega⟩)
          (w := fun t p => w t ⟨nc + p.val, by omega⟩)
          (d - JY.length) W (by omega) hW_len hW_ind XA hXA_nd hcomp
        omega
  have hA_sol : ∀ i : Fin na, ∃ c : Fin d → F3,
      ∀ idx ∈ I, sumF3 (List.finRange d) (fun p => f3Mul (c p) (U_S idx p)) = f3Neg (u (S.get idx) ⟨i.val, by omega⟩) :=
    fun i => (solve_linIndep_F3' U_S I hI).2 (fun idx => f3Neg (u (S.get idx) ⟨i.val, by omega⟩))
  have hB_sol : ∀ j : Fin nb, ∃ c : Fin d → F3,
      ∀ idx ∈ J, sumF3 (List.finRange d) (fun q => f3Mul (c q) (V_S idx q)) = f3Neg (v (S.get idx) ⟨j.val, by omega⟩) :=
    fun j => (solve_linIndep_F3' V_S J hJ).2 (fun idx => f3Neg (v (S.get idx) ⟨j.val, by omega⟩))
  let Amat : Fin na → Fin d → F3 := fun i => Classical.choose (hA_sol i)
  let Bmat : Fin nb → Fin d → F3 := fun j => Classical.choose (hB_sol j)
  let keep_idx := (List.finRange S.length).filter (fun idx => !I.contains idx && !J.contains idx)
  let L : List (Fin r) := keep_idx.map S.get
  have hS_inj : ∀ a b : Fin S.length, S.get a = S.get b → a = b := fun a b hab =>
    Fin.ext ((nodup_iff_inj_getElem' S).mp hS_nd a.val b.val a.isLt b.isLt hab)
  have hL_nd : L.Nodup := nodup_map_of_inj' hS_inj ((List.nodup_finRange S.length).filter _)
  have hIJ_perm : ((List.finRange S.length).filter (fun idx => I.contains idx || J.contains idx)).Perm (I ++ J) := by
    have hndR : (I ++ J).Nodup := List.nodup_append.mpr ⟨hI.1, hJ.1, fun a ha b hb he => hdisj a ha (he ▸ hb)⟩
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) hndR).mpr; intro idx; simp
  have hsp_keep := filter_split_length' (List.finRange S.length) (fun idx => I.contains idx || J.contains idx)
  have hkeep_eq : keep_idx = (List.finRange S.length).filter (fun idx => !(I.contains idx || J.contains idx)) := by
    apply List.filter_congr; intro idx _; cases I.contains idx <;> cases J.contains idx <;> rfl
  have hL_len : L.length + I.length + J.length = S.length := by
    have h1 := hIJ_perm.length_eq; rw [List.length_append] at h1
    rw [h1, ← hkeep_eq, List.length_finRange] at hsp_keep; simp only [L, List.length_map]; omega
  obtain ⟨u', v', w', hT⟩ := directSumF3_scheme_on_list' h L hL_nd Amat Bmat
    (fun t htL i j k => by
      by_cases htS : t ∈ S
      · obtain ⟨n0, hn0, hget⟩ := List.getElem_of_mem htS
        let idx : Fin S.length := ⟨n0, hn0⟩
        have hnot_keep : idx ∉ keep_idx := fun hk => htL (List.mem_map.mpr ⟨idx, hk, hget⟩)
        have hinIJ : idx ∈ I ∨ idx ∈ J := by
          apply Classical.byContradiction; intro hno
          have h1 : I.contains idx = false := by
            cases hc : I.contains idx
            · rfl
            · exact absurd (Or.inl (List.contains_iff_mem.mp hc)) hno
          have h2 : J.contains idx = false := by
            cases hc : J.contains idx
            · rfl
            · exact absurd (Or.inr (List.contains_iff_mem.mp hc)) hno
          exact hnot_keep (List.mem_filter.mpr ⟨List.mem_finRange idx, by rw [h1, h2]; rfl⟩)
        rcases hinIJ with hidxI | hidxJ
        · have hu0 : f3Add (u t ⟨i.val, by omega⟩)
              (sumF3 (List.finRange d) (fun p => f3Mul (Amat i p) (u t ⟨na + p.val, by omega⟩))) = f3Zero := by
            have hs := Classical.choose_spec (hA_sol i) idx hidxI
            dsimp only [Amat, U_S] at hs ⊢
            change f3Add (u t ⟨i.val, by omega⟩) (sumF3 (List.finRange d) (fun p => f3Mul (Classical.choose (hA_sol i) p) (u t ⟨na + p.val, by omega⟩))) = f3Zero
            have hge : S.get idx = t := hget
            rw [hge] at hs; rw [hs]
            have h0 : ∀ x : F3, f3Add x (f3Neg x) = f3Zero := by decide
            exact h0 _
          rw [hu0, f3Mul_zero_left, f3Mul_zero_left]
        · have hv0 : f3Add (v t ⟨j.val, by omega⟩)
              (sumF3 (List.finRange d) (fun q => f3Mul (Bmat j q) (v t ⟨nb + q.val, by omega⟩))) = f3Zero := by
            have hs := Classical.choose_spec (hB_sol j) idx hidxJ
            dsimp only [Bmat, V_S] at hs ⊢
            change f3Add (v t ⟨j.val, by omega⟩) (sumF3 (List.finRange d) (fun q => f3Mul (Classical.choose (hB_sol j) q) (v t ⟨nb + q.val, by omega⟩))) = f3Zero
            have hge : S.get idx = t := hget
            rw [hge] at hs; rw [hs]
            have h0 : ∀ x : F3, f3Add x (f3Neg x) = f3Zero := by decide
            exact h0 _
          rw [hv0, f3Mul_zero_right, f3Mul_zero_left]
      · rw [hA_wzero t htS k, f3Mul_zero_right])
  exact ⟨by omega, L.length, by omega, u', v', w', hT⟩

/-! ### 3. Elementary Proof of `rk_{F_3}(D) ≥ 2d` for ALL `d ≥ 3` and Unconditional `+2d` Additivity -/

private def nz1 (x : F3) : Nat := if x == f3Zero then 0 else 1

/-- 729-case combinatorial lemma for `d = 3`: no `[5, 3, ≥ 3]_3` linear code exists!
    Specifically, for ANY `x2, x3, x4, y2, y3, y4 : F3`, some nonzero `(c0, c1, c2) ∈ F_3^3`
    makes `(c2, c1, c0 + c1*x2 + c2*y2, c0 + c1*x3 + c2*y3, c0 + c1*x4 + c2*y4)` have weight ≤ 2! -/
private theorem no_code_5_3_3_F3 :
    ∀ x2 x3 x4 y2 y3 y4 : F3,
      ∃ c0 c1 c2 : F3, (c0 ≠ f3Zero ∨ c1 ≠ f3Zero ∨ c2 ≠ f3Zero) ∧
        nz1 c2 + nz1 c1 +
        nz1 (f3Add c0 (f3Add (f3Mul c1 x2) (f3Mul c2 y2))) +
        nz1 (f3Add c0 (f3Add (f3Mul c1 x3) (f3Mul c2 y3))) +
        nz1 (f3Add c0 (f3Add (f3Mul c1 x4) (f3Mul c2 y4))) ≤ 2 := by
  decide

/-- Elementary universal lower bound: **every** `d`-dimensional division algebra `D / F_3` with `d ≥ 3`
    has bilinear rank `rk_{F_3}(D) ≥ 2d`! -/
theorem F3_divAlg_rank_ge_2d {d r : Nat} {D : Fin d → Fin d → Fin d → F3}
    (hd : 3 ≤ d) (hD : IsDivAlgF3 d D)
    {u v w : Fin r → Fin d → F3}
    (h : IsScheme3F3 D r u v w) : 2 * d ≤ r := by
  let dotA (a : Fin d → F3) (t : Fin r) : F3 :=
    sumF3 (List.finRange d) (fun i => f3Mul (a i) (u t i))
  let act (a : Fin d → F3) : List (Fin r) :=
    (List.finRange r).filter (fun t => dotA a t != f3Zero)
  -- Every nonzero `a ∈ F_3^d` has `d ≤ (act a).length`!
  have hact_ge : ∀ a : Fin d → F3, (∃ i : Fin d, a i ≠ f3Zero) → d ≤ (act a).length := by
    intro a ha
    apply F3_divAlg_slice_min_terms hD (act a) a ha
    intro j k
    have hfull : sumF3 (List.finRange r) (fun t => f3Mul (dotA a t) (f3Mul (v t j) (w t k))) =
        sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j k)) := by
      have hinner : ∀ t : Fin r, f3Mul (dotA a t) (f3Mul (v t j) (w t k)) =
          sumF3 (List.finRange d) (fun i => f3Mul (a i) (f3Mul (f3Mul (u t i) (v t j)) (w t k))) := by
        intro t; dsimp only [dotA]; rw [sumF3_mul_right]; apply sumF3_congr; intro i _
        have hm : ∀ a0 u0 v0 w0 : F3, f3Mul (f3Mul a0 u0) (f3Mul v0 w0) = f3Mul a0 (f3Mul (f3Mul u0 v0) w0) := by decide
        exact hm _ _ _ _
      simp only [hinner]; rw [sumF3_comm]; apply sumF3_congr; intro i _; rw [← sumF3_mul_left, h i j k]
    rw [← hfull, sumF3_filter_split' (List.finRange r) (fun t => dotA a t != f3Zero)]
    have hz : sumF3 ((List.finRange r).filter (fun t => !(dotA a t != f3Zero)))
        (fun t => f3Mul (dotA a t) (f3Mul (v t j) (w t k))) = f3Zero := by
      apply sumF3_zero_of_all'; intro t ht
      have hb := (List.mem_filter.mp ht).2
      have hd0 : dotA a t = f3Zero := by
        apply Classical.byContradiction; intro hne
        rw [f3_bne_zero_of_ne' _ hne] at hb; exact Bool.noConfusion hb
      rw [hd0, f3Mul_zero_left]
    rw [hz, f3Add_zero_right]
  -- Helper: linear combination of dotA (2-term and 3-term)
  have hdot_lin : ∀ (a b : Fin d → F3) (c1 c2 : F3) (t : Fin r),
      dotA (fun i => f3Add (f3Mul c1 (a i)) (f3Mul c2 (b i))) t =
      f3Add (f3Mul c1 (dotA a t)) (f3Mul c2 (dotA b t)) := by
    intro a b c1 c2 t; dsimp only [dotA]
    have h1 : ∀ i : Fin d, f3Mul (f3Add (f3Mul c1 (a i)) (f3Mul c2 (b i))) (u t i) =
        f3Add (f3Mul c1 (f3Mul (a i) (u t i))) (f3Mul c2 (f3Mul (b i) (u t i))) := by
      intro i; rw [f3Mul_add_right, f3Mul_assoc, f3Mul_assoc]
    simp only [h1, sumF3_add, sumF3_mul_left]
  have hdot_lin3 : ∀ (a b e : Fin d → F3) (c0 c1 c2 : F3) (t : Fin r),
      dotA (fun i => f3Add (f3Mul c0 (a i)) (f3Add (f3Mul c1 (b i)) (f3Mul c2 (e i)))) t =
      f3Add (f3Mul c0 (dotA a t)) (f3Add (f3Mul c1 (dotA b t)) (f3Mul c2 (dotA e t))) := by
    intro a b e c0 c1 c2 t; dsimp only [dotA]
    have h1 : ∀ i : Fin d, f3Mul (f3Add (f3Mul c0 (a i)) (f3Add (f3Mul c1 (b i)) (f3Mul c2 (e i)))) (u t i) =
        f3Add (f3Mul c0 (f3Mul (a i) (u t i))) (f3Add (f3Mul c1 (f3Mul (b i) (u t i))) (f3Mul c2 (f3Mul (e i) (u t i)))) := by
      intro i; rw [f3Mul_add_right, f3Mul_add_right, f3Mul_assoc, f3Mul_assoc, f3Mul_assoc]
    simp only [h1, sumF3_add, sumF3_mul_left]
  -- Helper: from a 2-element independent list W, find a vector NOT a scalar multiple of `a0`!
  have hpick_indep : ∀ (a0 : Fin d → F3) (W : List (Fin d → F3)), W.length = 2 →
      (∀ c : Nat → F3, (∀ i : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = f3Zero) →
        ∀ idx : Fin W.length, c idx.val = f3Zero) →
      ∃ a1 ∈ W, ∀ lam : F3, ∃ i : Fin d, f3Add (a1 i) (f3Neg (f3Mul lam (a0 i))) ≠ f3Zero := by
    intro a0 W hW_len hW_ind
    have h0lt : 0 < W.length := by omega
    have h1lt : 1 < W.length := by omega
    by_cases h0 : ∀ lam : F3, ∃ i : Fin d, f3Add (W[0] i) (f3Neg (f3Mul lam (a0 i))) ≠ f3Zero
    · exact ⟨W[0], List.getElem_mem h0lt, h0⟩
    · by_cases h1 : ∀ lam : F3, ∃ i : Fin d, f3Add (W[1] i) (f3Neg (f3Mul lam (a0 i))) ≠ f3Zero
      · exact ⟨W[1], List.getElem_mem h1lt, h1⟩
      · exfalso
        have hex0 : ∃ lam0 : F3, ∀ i : Fin d, W[0] i = f3Mul lam0 (a0 i) := by
          apply Classical.byContradiction; intro hno; apply h0; intro lam
          apply Classical.byContradiction; intro hall; apply hno; refine ⟨lam, fun i => ?_⟩
          have hz : f3Add (W[0] i) (f3Neg (f3Mul lam (a0 i))) = f3Zero := Classical.byContradiction (fun hne => hall ⟨i, hne⟩)
          have heq : ∀ x y : F3, f3Add x (f3Neg y) = f3Zero → x = y := by decide
          exact heq _ _ hz
        have hex1 : ∃ lam1 : F3, ∀ i : Fin d, W[1] i = f3Mul lam1 (a0 i) := by
          apply Classical.byContradiction; intro hno; apply h1; intro lam
          apply Classical.byContradiction; intro hall; apply hno; refine ⟨lam, fun i => ?_⟩
          have hz : f3Add (W[1] i) (f3Neg (f3Mul lam (a0 i))) = f3Zero := Classical.byContradiction (fun hne => hall ⟨i, hne⟩)
          have heq : ∀ x y : F3, f3Add x (f3Neg y) = f3Zero → x = y := by decide
          exact heq _ _ hz
        obtain ⟨lam0, hlam0⟩ := hex0; obtain ⟨lam1, hlam1⟩ := hex1
        have hfr2 : ∀ f : Fin 2 → F3, sumF3 (List.finRange 2) f = f3Add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := by
          intro f; change f3Add (f ⟨0, by decide⟩) (f3Add (f ⟨1, by decide⟩) f3Zero) = _; rw [f3Add_zero_right]
        by_cases hl0 : lam0 = f3Zero
        · have hc0 := hW_ind (fun idx => if idx = 0 then f3One else f3Zero) (fun i => by
            rw [← sumF3_finRange_eq' hW_len.symm, hfr2]
            simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, f3Mul_one_left, f3Mul_zero_left, f3Add_zero_right]
            rw [hlam0 i, hl0, f3Mul_zero_left]) ⟨0, h0lt⟩
          simp at hc0; revert hc0; decide
        · have hc1 := hW_ind (fun idx => if idx = 0 then f3Neg (f3Mul lam1 lam0) else f3One) (fun i => by
            rw [← sumF3_finRange_eq' hW_len.symm, hfr2]
            simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, f3Mul_one_left]
            rw [hlam0 i, hlam1 i]
            have h0 : ∀ l0 l1 x : F3, l0 ≠ f3Zero → f3Add (f3Mul (f3Neg (f3Mul l1 l0)) (f3Mul l0 x)) (f3Mul l1 x) = f3Zero := by decide
            exact h0 lam0 lam1 (a0 i) hl0) ⟨1, h1lt⟩
          simp at hc1; revert hc1; decide
  -- Helper: any vector in a length-1 independent list W is nonzero!
  have hnz_head : ∀ (W : List (Fin d → F3)) (hW_len : W.length = 1),
      (∀ c : Nat → F3, (∀ i : Fin d, sumF3 (List.finRange W.length) (fun idx => f3Mul (c idx.val) (W[idx.val] i)) = f3Zero) →
        ∀ idx : Fin W.length, c idx.val = f3Zero) →
      ∃ i : Fin d, (W[0]'(by omega)) i ≠ f3Zero := by
    intro W hW_len hW_ind
    apply Classical.byContradiction; intro hall0
    have h0 : ∀ i : Fin d, (W[0]'(by omega)) i = f3Zero := fun i => Classical.byContradiction (fun h => hall0 ⟨i, h⟩)
    have hc := hW_ind (fun _ => f3One) (fun i => by
      rw [← sumF3_finRange_eq' hW_len.symm]
      have hfr1 : List.finRange 1 = [⟨0, by decide⟩] := by decide
      rw [hfr1, sumF3_singleton', f3Mul_one_left]; exact h0 i) ⟨0, by omega⟩
    exact False.elim ((by decide : f3One ≠ f3Zero) hc)
  -- Helper: if `dotA a t = 0` for all `t ∈ Z` (`Z.Nodup`), then `(act a).length + Z.length ≤ r`!
  have hact_le_of_zeros : ∀ (a : Fin d → F3) (Z : List (Fin r)), Z.Nodup →
      (∀ t ∈ Z, dotA a t = f3Zero) → (act a).length + Z.length ≤ r := by
    intro a Z hZ_nd hZ0
    have hdisj : ∀ x ∈ act a, x ∉ Z := by
      intro x hx hxZ
      have hb := (List.mem_filter.mp hx).2
      rw [hZ0 x hxZ] at hb; exact Bool.noConfusion hb
    have hnd : (act a ++ Z).Nodup := List.nodup_append.mpr ⟨(List.nodup_finRange r).filter _, hZ_nd, fun x hx y hy he => hdisj x hx (he ▸ hy)⟩
    have hle := nodup_length_le_of_subset' (act a ++ Z) (List.finRange r) hnd (fun x _ => List.mem_finRange x)
    rw [List.length_append, List.length_finRange] at hle; exact hle
  -- Now assume `r < 2 * d` for contradiction!
  apply Classical.byContradiction; intro hlt2d
  -- First note `d ≤ r` (from `a = e_0`)!
  have hd_le_r : d ≤ r := by
    have h1 := hact_ge (fun i => if i.val = 0 then f3One else f3Zero) ⟨⟨0, by omega⟩, by simp; decide⟩
    have h2 : (act (fun i => if i.val = 0 then f3One else f3Zero)).length ≤ r := by
      have := List.length_filter_le (fun t => dotA (fun i => if i.val = 0 then f3One else f3Zero) t != f3Zero) (List.finRange r)
      rw [List.length_finRange] at this; exact this
    omega
  -- Take `K0` = first `d - 1` coordinates of `Fin r`, find nonzero `a0` orthogonal to `K0`!
  let K0 : List (Fin r) := (List.finRange (d - 1)).map (fun p => ⟨p.val, by omega⟩)
  have hK0_len : K0.length = d - 1 := by simp [K0]
  have hK0_nd : K0.Nodup := nodup_map_of_inj' (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) (List.nodup_finRange _)
  obtain ⟨W0, hW0_len, hW0_ind, hW0_orth⟩ := exists_orth_basis_F3' u K0 (by omega)
  have hW0_len1 : W0.length = 1 := by omega
  let a0 : Fin d → F3 := W0[0]'(by omega)
  have ha0_nz : ∃ i : Fin d, a0 i ≠ f3Zero := hnz_head W0 hW0_len1 hW0_ind
  have ha0_K0 : ∀ t ∈ K0, dotA a0 t = f3Zero := fun t ht => hW0_orth a0 (List.getElem_mem _) t ht
  have ha0_ge := hact_ge a0 ha0_nz
  have ha0_le := hact_le_of_zeros a0 K0 hK0_nd ha0_K0
  -- Hence `r = 2 * d - 1` and `(act a0).length = d`!
  have hr_eq : r = 2 * d - 1 := by omega
  have hsupp_len : (act a0).length = d := by omega
  by_cases hd4 : 4 ≤ d
  · -- Case `d ≥ 4`: pigeonhole on `supp0 = act a0` (size `d ≥ 4`) over 3 ratios in `F_3`!
    let supp0 := act a0
    have hsupp0_len : supp0.length = d := hsupp_len
    let comp0 := (List.finRange r).filter (fun t => !supp0.contains t)
    have hcomp0_nd : comp0.Nodup := (List.nodup_finRange r).filter _
    have hcomp0_len : comp0.length = d - 1 := by
      have hsp := filter_split_length' (List.finRange r) (fun t => supp0.contains t)
      have hperm : ((List.finRange r).filter (fun t => supp0.contains t)).Perm supp0 := by
        apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange r).filter _) ((List.nodup_finRange r).filter _)).mpr
        intro t; simp only [List.mem_filter, List.mem_finRange, true_and, List.contains_iff_mem, supp0, act]
      rw [hperm.length_eq, List.length_finRange] at hsp; dsimp only [comp0]; omega
    let K1 := comp0.tail
    have hK1_nd : K1.Nodup := by
      dsimp only [K1]; cases hc0 : comp0 with
      | nil => exact List.nodup_nil
      | cons _ ts => rw [hc0] at hcomp0_nd; exact (List.nodup_cons.mp hcomp0_nd).2
    have hK1_len : K1.length = d - 2 := by
      have : comp0.length - 1 = d - 2 := by omega
      simp [K1, List.length_tail, hcomp0_len]; omega
    obtain ⟨W1, hW1_len, hW1_ind, hW1_orth⟩ := exists_orth_basis_F3' u K1 (by omega)
    have hW1_len2 : W1.length = 2 := by omega
    obtain ⟨a1, ha1W, ha1_indep⟩ := hpick_indep a0 W1 hW1_len2 hW1_ind
    -- Partition `supp0` into 3 buckets by ratio `rat t = dotA a1 t * dotA a0 t`!
    let rat : Fin r → F3 := fun t => f3Mul (dotA a1 t) (dotA a0 t)
    let b0 := supp0.filter (fun t => rat t == f3Zero)
    let b1 := supp0.filter (fun t => rat t == f3One)
    let b2 := supp0.filter (fun t => rat t == f3Two)
    have hb_sum : b0.length + b1.length + b2.length = d := by
      have hgen : ∀ (xs : List (Fin r)),
          (xs.filter (fun t => rat t == f3Zero)).length +
          (xs.filter (fun t => rat t == f3One)).length +
          (xs.filter (fun t => rat t == f3Two)).length = xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons x ts iht =>
          have h3 : ∀ y : F3,
              ((y == f3Zero) = true ∧ (y == f3One) = false ∧ (y == f3Two) = false) ∨
              ((y == f3Zero) = false ∧ (y == f3One) = true ∧ (y == f3Two) = false) ∨
              ((y == f3Zero) = false ∧ (y == f3One) = false ∧ (y == f3Two) = true) := by decide
          rcases h3 (rat x) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
            simp only [List.filter_cons, h0, h1, h2, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      rw [← hsupp0_len]; exact hgen supp0
    have hex_lam : ∃ lam : F3, 2 ≤ (supp0.filter (fun t => rat t == lam)).length := by
      by_cases h0 : 2 ≤ b0.length
      · exact ⟨f3Zero, h0⟩
      · by_cases h1 : 2 ≤ b1.length
        · exact ⟨f3One, h1⟩
        · exact ⟨f3Two, by dsimp only [b0, b1, b2] at h0 h1 hb_sum; omega⟩
    obtain ⟨lam, hlam_ge2⟩ := hex_lam
    let blam := supp0.filter (fun t => rat t == lam)
    let a2 : Fin d → F3 := fun i => f3Add (a1 i) (f3Neg (f3Mul lam (a0 i)))
    have ha2_nz : ∃ i : Fin d, a2 i ≠ f3Zero := ha1_indep lam
    have hZ_disj : ∀ x ∈ K1, x ∉ blam := by
      intro x hxK hxb
      have hxC : x ∈ comp0 := List.mem_of_mem_tail hxK
      have hxS : x ∈ supp0 := (List.mem_filter.mp hxb).1
      have hnb := (List.mem_filter.mp hxC).2
      simp only [Bool.not_eq_true'] at hnb; rw [List.contains_iff_mem.mpr hxS] at hnb; exact Bool.noConfusion hnb
    have hZ_nd : (K1 ++ blam).Nodup :=
      List.nodup_append.mpr ⟨hK1_nd, ((List.nodup_finRange r).filter _).filter _, fun x hx y hy he => hZ_disj x hx (he ▸ hy)⟩
    have hZ0 : ∀ t ∈ K1 ++ blam, dotA a2 t = f3Zero := by
      intro t ht
      have hlin : dotA a2 t = f3Add (dotA a1 t) (f3Neg (f3Mul lam (dotA a0 t))) := by
        have h1 : a2 = (fun i => f3Add (f3Mul f3One (a1 i)) (f3Mul (f3Neg lam) (a0 i))) := by
          funext i; dsimp only [a2]
          have hm : ∀ x l y : F3, f3Add x (f3Neg (f3Mul l y)) = f3Add (f3Mul f3One x) (f3Mul (f3Neg l) y) := by decide
          exact hm _ _ _
        rw [h1, hdot_lin]
        have hm : ∀ x l y : F3, f3Add (f3Mul f3One x) (f3Mul (f3Neg l) y) = f3Add x (f3Neg (f3Mul l y)) := by decide
        exact hm _ _ _
      rw [hlin]
      rcases List.mem_append.mp ht with htK | htb
      · have h10 : dotA a1 t = f3Zero := hW1_orth a1 ha1W t htK
        have htC : t ∈ comp0 := List.mem_of_mem_tail htK
        have h00 : dotA a0 t = f3Zero := by
          apply Classical.byContradiction; intro hnz
          have htS : t ∈ supp0 := List.mem_filter.mpr ⟨List.mem_finRange t, f3_bne_zero_of_ne' _ hnz⟩
          have hnb := (List.mem_filter.mp htC).2
          simp only [Bool.not_eq_true'] at hnb; rw [List.contains_iff_mem.mpr htS] at hnb; exact Bool.noConfusion hnb
        rw [h10, h00]
        have h0 : ∀ l : F3, f3Add f3Zero (f3Neg (f3Mul l f3Zero)) = f3Zero := by decide
        exact h0 lam
      · have htS : t ∈ supp0 := (List.mem_filter.mp htb).1
        have hrat : rat t = lam := beq_iff_eq.mp (List.mem_filter.mp htb).2
        have ha0t_nz : dotA a0 t ≠ f3Zero := by
          intro hz; have hb := (List.mem_filter.mp htS).2; rw [hz] at hb; exact Bool.noConfusion hb
        rw [← hrat]; dsimp only [rat]
        have h0 : ∀ x y : F3, y ≠ f3Zero → f3Add x (f3Neg (f3Mul (f3Mul x y) y)) = f3Zero := by decide
        exact h0 _ _ ha0t_nz
    have hle := hact_le_of_zeros a2 (K1 ++ blam) hZ_nd hZ0
    have hge := hact_ge a2 ha2_nz
    have hblam_ge : 2 ≤ blam.length := hlam_ge2
    rw [List.length_append] at hle; omega
  · -- Case `d = 3`, `r = 5`!
    have hd3 : d = 3 := by omega
    subst hd3
    have hr5 : r = 5 := by omega
    subst hr5
    -- `a0` vanishes on `0, 1`, so `dotA a0` is nonzero on `2, 3, 4`!
    have ha0_0 : dotA a0 ⟨0, by decide⟩ = f3Zero := ha0_K0 ⟨0, by decide⟩ (by simp [K0])
    have ha0_1 : dotA a0 ⟨1, by decide⟩ = f3Zero := ha0_K0 ⟨1, by decide⟩ (by simp [K0])
    have ha0_nz_idx : ∀ t : Fin 5, 2 ≤ t.val → dotA a0 t ≠ f3Zero := by
      intro t ht hz
      have hnd3 : ([⟨0, by decide⟩, ⟨1, by decide⟩, t] : List (Fin 5)).Nodup := by
        have ht0 : t ≠ ⟨0, by decide⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have ht1 : t ≠ ⟨1, by decide⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h01 : (⟨0, by decide⟩ : Fin 5) ≠ ⟨1, by decide⟩ := by decide
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
        exact ⟨⟨h01, ht0.symm⟩, ht1.symm⟩
      have hle := hact_le_of_zeros a0 [⟨0, by decide⟩, ⟨1, by decide⟩, t] hnd3 (by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact ha0_0
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ha0_1
          · rcases List.mem_singleton.mp hx with rfl; exact hz)
      simp at hle; omega
    obtain ⟨W1, hW1_len, hW1_ind, hW1_orth⟩ := exists_orth_basis_F3' u [⟨0, by decide⟩] (by decide)
    obtain ⟨a1, ha1W, ha1_indep⟩ := hpick_indep a0 W1 (by omega) hW1_ind
    have ha1_0 : dotA a1 ⟨0, by decide⟩ = f3Zero := hW1_orth a1 ha1W ⟨0, by decide⟩ (by simp)
    obtain ⟨W2, hW2_len, hW2_ind, hW2_orth⟩ := exists_orth_basis_F3' u [⟨1, by decide⟩] (by decide)
    obtain ⟨a2, ha2W, ha2_indep⟩ := hpick_indep a0 W2 (by omega) hW2_ind
    have ha2_1 : dotA a2 ⟨1, by decide⟩ = f3Zero := hW2_orth a2 ha2W ⟨1, by decide⟩ (by simp)
    -- `a2` cannot also vanish at `0`, else `a2 - (dotA a2 2 * dotA a0 2) * a0` vanishes at `0, 1, 2`!
    have ha2_0_nz : dotA a2 ⟨0, by decide⟩ ≠ f3Zero := by
      intro hz0
      let lam := f3Mul (dotA a2 ⟨2, by decide⟩) (dotA a0 ⟨2, by decide⟩)
      let b : Fin 3 → F3 := fun i => f3Add (a2 i) (f3Neg (f3Mul lam (a0 i)))
      have hb_nz : ∃ i : Fin 3, b i ≠ f3Zero := ha2_indep lam
      have hlin : ∀ t : Fin 5, dotA b t = f3Add (dotA a2 t) (f3Neg (f3Mul lam (dotA a0 t))) := by
        intro t
        have h1 : b = fun i => f3Add (f3Mul f3One (a2 i)) (f3Mul (f3Neg lam) (a0 i)) := by
          funext i; dsimp only [b]
          have hm : ∀ x l y : F3, f3Add x (f3Neg (f3Mul l y)) = f3Add (f3Mul f3One x) (f3Mul (f3Neg l) y) := by decide
          exact hm _ _ _
        rw [h1, hdot_lin]
        have hm : ∀ x l y : F3, f3Add (f3Mul f3One x) (f3Mul (f3Neg l) y) = f3Add x (f3Neg (f3Mul l y)) := by decide
        exact hm _ _ _
      have hnd3 : ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 5)).Nodup := by decide
      have hle := hact_le_of_zeros b [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] hnd3 (by
        intro t ht; rw [hlin]
        rcases List.mem_cons.mp ht with rfl | ht
        · rw [hz0, ha0_0]
          have h0 : ∀ l : F3, f3Add f3Zero (f3Neg (f3Mul l f3Zero)) = f3Zero := by decide
          exact h0 lam
        · rcases List.mem_cons.mp ht with rfl | ht
          · rw [ha2_1, ha0_1]
            have h0 : ∀ l : F3, f3Add f3Zero (f3Neg (f3Mul l f3Zero)) = f3Zero := by decide
            exact h0 lam
          · rcases List.mem_singleton.mp ht with rfl; dsimp only [lam]
            have h0 : ∀ x y : F3, y ≠ f3Zero → f3Add x (f3Neg (f3Mul (f3Mul x y) y)) = f3Zero := by decide
            exact h0 _ _ (ha0_nz_idx ⟨2, by decide⟩ (by decide)))
      have hge := hact_ge b hb_nz; simp at hle; omega
    -- Hence `a0, a1, a2` are linearly independent!
    have ha_linind : ∀ c0 c1 c2 : F3, (c0 ≠ f3Zero ∨ c1 ≠ f3Zero ∨ c2 ≠ f3Zero) →
        ∃ i : Fin 3, f3Add (f3Mul c0 (a0 i)) (f3Add (f3Mul c1 (a1 i)) (f3Mul c2 (a2 i))) ≠ f3Zero := by
      intro c0 c1 c2 hcnz
      apply Classical.byContradiction; intro hall0
      have h0 : ∀ i : Fin 3, f3Add (f3Mul c0 (a0 i)) (f3Add (f3Mul c1 (a1 i)) (f3Mul c2 (a2 i))) = f3Zero :=
        fun i => Classical.byContradiction (fun h => hall0 ⟨i, h⟩)
      have hc2_0 : c2 = f3Zero := by
        have hdot0 : dotA (fun i => f3Add (f3Mul c0 (a0 i)) (f3Add (f3Mul c1 (a1 i)) (f3Mul c2 (a2 i)))) ⟨0, by decide⟩ = f3Zero := by
          dsimp only [dotA]; apply sumF3_zero_of_all'; intro i _; rw [h0 i, f3Mul_zero_left]
        rw [hdot_lin3, ha0_0, ha1_0] at hdot0
        have hmul0 : f3Mul c2 (dotA a2 ⟨0, by decide⟩) = f3Zero := by
          have hk : ∀ x y z : F3, f3Add (f3Mul x f3Zero) (f3Add (f3Mul y f3Zero) z) = z := by decide
          rw [hk] at hdot0; exact hdot0
        have hnz : ∀ x y : F3, f3Mul x y = f3Zero → y ≠ f3Zero → x = f3Zero := by decide
        exact hnz _ _ hmul0 ha2_0_nz
      subst hc2_0
      by_cases hc1_0 : c1 = f3Zero
      · subst hc1_0
        have hc0_nz : c0 ≠ f3Zero := by rcases hcnz with h | h | h; exact h; exact absurd rfl h; exact absurd rfl h
        obtain ⟨i, hi⟩ := ha0_nz
        have hi0 := h0 i
        have hk : ∀ x y z1 z2 : F3, x ≠ f3Zero → y ≠ f3Zero → f3Add (f3Mul x y) (f3Add (f3Mul f3Zero z1) (f3Mul f3Zero z2)) ≠ f3Zero := by decide
        exact hk c0 (a0 i) (a1 i) (a2 i) hc0_nz hi hi0
      · obtain ⟨i, hi⟩ := ha1_indep (f3Neg (f3Mul c0 c1))
        apply hi; have hi0 := h0 i
        have hk : ∀ c0 c1 x0 x1 x2 : F3, c1 ≠ f3Zero →
            f3Add (f3Mul c0 x0) (f3Add (f3Mul c1 x1) (f3Mul f3Zero x2)) = f3Zero →
            f3Add x1 (f3Neg (f3Mul (f3Neg (f3Mul c0 c1)) x0)) = f3Zero := by decide
        exact hk c0 c1 (a0 i) (a1 i) (a2 i) hc1_0 hi0
    let s2 := dotA a0 ⟨2, by decide⟩
    let s3 := dotA a0 ⟨3, by decide⟩
    let s4 := dotA a0 ⟨4, by decide⟩
    have hs2 := ha0_nz_idx ⟨2, by decide⟩ (by decide)
    have hs3 := ha0_nz_idx ⟨3, by decide⟩ (by decide)
    have hs4 := ha0_nz_idx ⟨4, by decide⟩ (by decide)
    obtain ⟨c0, c1, c2, hcnz, hwt_le2⟩ := no_code_5_3_3_F3
      (f3Mul s2 (dotA a1 ⟨2, by decide⟩)) (f3Mul s3 (dotA a1 ⟨3, by decide⟩)) (f3Mul s4 (dotA a1 ⟨4, by decide⟩))
      (f3Mul s2 (dotA a2 ⟨2, by decide⟩)) (f3Mul s3 (dotA a2 ⟨3, by decide⟩)) (f3Mul s4 (dotA a2 ⟨4, by decide⟩))
    let comb : Fin 3 → F3 := fun i => f3Add (f3Mul c0 (a0 i)) (f3Add (f3Mul c1 (a1 i)) (f3Mul c2 (a2 i)))
    have hcomb_nz := ha_linind c0 c1 c2 hcnz
    have hcomb_ge := hact_ge comb hcomb_nz
    have hact_eq : (act comb).length =
        nz1 (dotA comb ⟨0, by decide⟩) + nz1 (dotA comb ⟨1, by decide⟩) +
        nz1 (dotA comb ⟨2, by decide⟩) + nz1 (dotA comb ⟨3, by decide⟩) +
        nz1 (dotA comb ⟨4, by decide⟩) := by
      have hfr5 : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
      dsimp only [act]; rw [hfr5]
      have hstep : ∀ x : F3, (if (x != f3Zero) then 1 else 0) = nz1 x := by decide
      have hlen : ∀ (xs : List (Fin 5)), (xs.filter (fun t => dotA comb t != f3Zero)).length =
          (xs.map (fun t => nz1 (dotA comb t))).sum := by
        intro xs; induction xs with
        | nil => rfl
        | cons x ts iht =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases h : (dotA comb x != f3Zero)
          · have h0 : nz1 (dotA comb x) = 0 := by rw [← hstep]; simp [h]
            simp [h0, iht]
          · have h1 : nz1 (dotA comb x) = 1 := by rw [← hstep]; simp [h]
            simp [h1, iht]; omega
      rw [hlen]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    have hnz_le_mul : ∀ x y : F3, nz1 (f3Mul x y) ≤ nz1 x := by decide
    have hnz_scale : ∀ s x y c0 c1 c2 : F3, s ≠ f3Zero →
        nz1 (f3Add (f3Mul c0 s) (f3Add (f3Mul c1 x) (f3Mul c2 y))) =
        nz1 (f3Add c0 (f3Add (f3Mul c1 (f3Mul s x)) (f3Mul c2 (f3Mul s y)))) := by decide
    have h0_le : nz1 (dotA comb ⟨0, by decide⟩) ≤ nz1 c2 := by
      dsimp only [comb]; rw [hdot_lin3, ha0_0, ha1_0]
      have hk : ∀ a b c : F3, f3Add (f3Mul a f3Zero) (f3Add (f3Mul b f3Zero) c) = c := by decide
      rw [hk]; exact hnz_le_mul c2 _
    have h1_le : nz1 (dotA comb ⟨1, by decide⟩) ≤ nz1 c1 := by
      dsimp only [comb]; rw [hdot_lin3, ha0_1, ha2_1]
      have hk : ∀ a b c : F3, f3Add (f3Mul a f3Zero) (f3Add b (f3Mul c f3Zero)) = b := by decide
      rw [hk]; exact hnz_le_mul c1 _
    have h2_eq : nz1 (dotA comb ⟨2, by decide⟩) = nz1 (f3Add c0 (f3Add (f3Mul c1 (f3Mul s2 (dotA a1 ⟨2, by decide⟩))) (f3Mul c2 (f3Mul s2 (dotA a2 ⟨2, by decide⟩))))) := by
      dsimp only [comb]; rw [hdot_lin3]; exact hnz_scale s2 _ _ c0 c1 c2 hs2
    have h3_eq : nz1 (dotA comb ⟨3, by decide⟩) = nz1 (f3Add c0 (f3Add (f3Mul c1 (f3Mul s3 (dotA a1 ⟨3, by decide⟩))) (f3Mul c2 (f3Mul s3 (dotA a2 ⟨3, by decide⟩))))) := by
      dsimp only [comb]; rw [hdot_lin3]; exact hnz_scale s3 _ _ c0 c1 c2 hs3
    have h4_eq : nz1 (dotA comb ⟨4, by decide⟩) = nz1 (f3Add c0 (f3Add (f3Mul c1 (f3Mul s4 (dotA a1 ⟨4, by decide⟩))) (f3Mul c2 (f3Mul s4 (dotA a2 ⟨4, by decide⟩))))) := by
      dsimp only [comb]; rw [hdot_lin3]; exact hnz_scale s4 _ _ c0 c1 c2 hs4
    omega

/-- **UNCONDITIONAL `+2d` DIRECT-SUM ADDITIVITY FOR ALL DIVISION ALGEBRAS OF DIMENSION `d ≥ 3` OVER `F_3`**:
    Zero external premises, zero commutativity/associativity assumptions! -/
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
        IsScheme3F3 T r' u' v' w' :=
  F3_direct_sum_divAlg_add (by omega) hD (Nat.le_refl _)
    (fun r' hr' ⟨u', v', w', hD'⟩ => by have := F3_divAlg_rank_ge_2d hd hD hD'; omega) h

/-! ### 4. Fast `IsDivAlgF3` Verification via Associativity + Left-Inverse Table -/

/-- Bilinear product `(a * b)_k = ∑_{i, j} a_i b_j D(i, j, k)`. -/
private def algMulF3 {d : Nat} (D : Fin d → Fin d → Fin d → F3) (a b : Fin d → F3) (k : Fin d) : F3 :=
  sumF3 (List.finRange d) (fun j => f3Mul (b j) (sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j k))))

/-- Proves `IsDivAlgF3 d D` from basis associativity, left identity `e_0`, and an explicit left-inverse
    function on nonzero vectors (requiring only `3^d - 1` single-vector checks instead of `(3^d)^2`). -/
private theorem isDivAlgF3_of_assoc_inv {d : Nat} {D : Fin d → Fin d → Fin d → F3}
    (hd : 0 < d)
    (hassoc : ∀ i j k m : Fin d,
      sumF3 (List.finRange d) (fun p => f3Mul (D i j p) (D p k m)) =
      sumF3 (List.finRange d) (fun p => f3Mul (D j k p) (D i p m)))
    (hlid : ∀ j k : Fin d, D ⟨0, hd⟩ j k = if j = k then f3One else f3Zero)
    (hinv : ∀ a : Fin d → F3, (∃ i : Fin d, a i ≠ f3Zero) →
      ∃ ai : Fin d → F3, ∀ k : Fin d, algMulF3 D ai a k = if k.val = 0 then f3One else f3Zero) :
    IsDivAlgF3 d D := by
  -- Bilinear associativity: `(a * b) * c = a * (b * c)`
  have hmul_assoc : ∀ (a b c : Fin d → F3) (m : Fin d),
      algMulF3 D (algMulF3 D a b) c m = algMulF3 D a (algMulF3 D b c) m := by
    intro a b c m
    have hL : algMulF3 D (algMulF3 D a b) c m =
        sumF3 (List.finRange d) (fun i => sumF3 (List.finRange d) (fun j => sumF3 (List.finRange d) (fun k =>
          f3Mul (f3Mul (f3Mul (a i) (b j)) (c k)) (sumF3 (List.finRange d) (fun p => f3Mul (D i j p) (D p k m)))))) := by
      unfold algMulF3
      have h1 : ∀ k : Fin d, f3Mul (c k) (sumF3 (List.finRange d) (fun p =>
          f3Mul (sumF3 (List.finRange d) (fun j => f3Mul (b j) (sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j p))))) (D p k m))) =
          sumF3 (List.finRange d) (fun i => sumF3 (List.finRange d) (fun j => sumF3 (List.finRange d) (fun p =>
            f3Mul (f3Mul (f3Mul (a i) (b j)) (c k)) (f3Mul (D i j p) (D p k m))))) := by
        intro k
        have hi1 : ∀ p : Fin d,
            f3Mul (c k) (f3Mul (sumF3 (List.finRange d) (fun j => f3Mul (b j) (sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j p))))) (D p k m)) =
            sumF3 (List.finRange d) (fun j => sumF3 (List.finRange d) (fun i =>
              f3Mul (f3Mul (f3Mul (a i) (b j)) (c k)) (f3Mul (D i j p) (D p k m)))) := by
          intro p; rw [sumF3_mul_right, sumF3_mul_left]; apply sumF3_congr; intro j _
          rw [sumF3_mul_left, sumF3_mul_right, sumF3_mul_left]; apply sumF3_congr; intro i _
          have hm : ∀ ck bj ai d1 d2 : F3, f3Mul ck (f3Mul (f3Mul bj (f3Mul ai d1)) d2) =
              f3Mul (f3Mul (f3Mul ai bj) ck) (f3Mul d1 d2) := by decide
          exact hm _ _ _ _ _
        rw [sumF3_mul_left]; simp only [hi1]
        rw [sumF3_comm]
        have s1 : ∀ j : Fin d, sumF3 (List.finRange d) (fun p => sumF3 (List.finRange d) (fun i =>
            f3Mul (f3Mul (f3Mul (a i) (b j)) (c k)) (f3Mul (D i j p) (D p k m)))) =
          sumF3 (List.finRange d) (fun i => sumF3 (List.finRange d) (fun p =>
            f3Mul (f3Mul (f3Mul (a i) (b j)) (c k)) (f3Mul (D i j p) (D p k m)))) := fun j => sumF3_comm _ _ _
        simp only [s1]; exact sumF3_comm _ _ _
      simp only [h1]
      rw [sumF3_comm]; apply sumF3_congr; intro i _
      rw [sumF3_comm]; apply sumF3_congr; intro j _
      apply sumF3_congr; intro k _; rw [sumF3_mul_left]
    have hR : algMulF3 D a (algMulF3 D b c) m =
        sumF3 (List.finRange d) (fun i => sumF3 (List.finRange d) (fun j => sumF3 (List.finRange d) (fun k =>
          f3Mul (f3Mul (f3Mul (a i) (b j)) (c k)) (sumF3 (List.finRange d) (fun p => f3Mul (D j k p) (D i p m)))))) := by
      unfold algMulF3
      have h1 : ∀ p : Fin d,
          f3Mul (sumF3 (List.finRange d) (fun k => f3Mul (c k) (sumF3 (List.finRange d) (fun j => f3Mul (b j) (D j k p)))))
                (sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i p m))) =
          sumF3 (List.finRange d) (fun i => sumF3 (List.finRange d) (fun j => sumF3 (List.finRange d) (fun k =>
            f3Mul (f3Mul (f3Mul (a i) (b j)) (c k)) (f3Mul (D j k p) (D i p m))))) := by
        intro p
        rw [sumF3_mul_right]
        have s1' : ∀ k : Fin d,
            f3Mul (f3Mul (c k) (sumF3 (List.finRange d) (fun j => f3Mul (b j) (D j k p))))
                  (sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i p m))) =
            sumF3 (List.finRange d) (fun i => sumF3 (List.finRange d) (fun j =>
              f3Mul (f3Mul (f3Mul (a i) (b j)) (c k)) (f3Mul (D j k p) (D i p m)))) := by
          intro k
          rw [sumF3_mul_left]; apply sumF3_congr; intro i _
          rw [sumF3_mul_left, sumF3_mul_right]; apply sumF3_congr; intro j _
          have hm : ∀ ck bj d1 ai d2 : F3, f3Mul (f3Mul ck (f3Mul bj d1)) (f3Mul ai d2) =
              f3Mul (f3Mul (f3Mul ai bj) ck) (f3Mul d1 d2) := by decide
          exact hm _ _ _ _ _
        simp only [s1']; rw [sumF3_comm]
        apply sumF3_congr; intro i _; exact sumF3_comm _ _ _
      simp only [h1]; rw [sumF3_comm]
      apply sumF3_congr; intro i _; rw [sumF3_comm]
      apply sumF3_congr; intro j _; rw [sumF3_comm]
      apply sumF3_congr; intro k _; rw [sumF3_mul_left]
    rw [hL, hR]
    apply sumF3_congr; intro i _; apply sumF3_congr; intro j _; apply sumF3_congr; intro k _
    rw [hassoc i j k m]
  -- Left identity: `e_0 * b = b`
  have hmul_lid : ∀ (b : Fin d → F3) (k : Fin d),
      algMulF3 D (fun i => if i.val = 0 then f3One else f3Zero) b k = b k := by
    intro b k; unfold algMulF3
    have hinner : ∀ j : Fin d, sumF3 (List.finRange d) (fun i => f3Mul (if i.val = 0 then f3One else f3Zero) (D i j k)) =
        if j = k then f3One else f3Zero := by
      intro j
      let z0 : Fin d := ⟨0, hd⟩
      have hp := List.perm_cons_erase (List.mem_finRange z0)
      rw [sumF3_perm hp, sumF3]; simp only [z0, ↓reduceIte, f3Mul_one_left, hlid j k]
      have h0 : sumF3 ((List.finRange d).erase z0) (fun i => f3Mul (if i.val = 0 then f3One else f3Zero) (D i j k)) = f3Zero := by
        apply sumF3_zero_of_all'; intro i hi
        have hne : i.val ≠ 0 := fun h => by
          have : i = z0 := Fin.ext h; subst this
          exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange d))).1 hi
        simp [hne, f3Mul_zero_left]
      rw [h0, f3Add_zero_right]
    simp only [hinner]
    have hp := List.perm_cons_erase (List.mem_finRange k)
    rw [sumF3_perm hp, sumF3]; simp only [↓reduceIte, f3Mul_one_right]
    have h0 : sumF3 ((List.finRange d).erase k) (fun j => f3Mul (b j) (if j = k then f3One else f3Zero)) = f3Zero := by
      apply sumF3_zero_of_all'; intro j hj
      have hne : j ≠ k := fun h => by subst h; exact (List.nodup_cons.mp (hp.nodup_iff.mp (List.nodup_finRange d))).1 hj
      simp [hne, f3Mul_zero_right]
    rw [h0, f3Add_zero_right]
  intro a b ha hb
  apply Classical.byContradiction; intro hnone
  have hab0 : ∀ k : Fin d, algMulF3 D a b k = f3Zero := fun k => Classical.byContradiction (fun hne => hnone ⟨k, hne⟩)
  obtain ⟨ai, hai⟩ := hinv a ha
  obtain ⟨j0, hj0⟩ := hb
  have hzero : algMulF3 D ai (algMulF3 D a b) j0 = f3Zero := by
    change sumF3 (List.finRange d) (fun k => f3Mul (algMulF3 D a b k) (sumF3 (List.finRange d) (fun i => f3Mul (ai i) (D i k j0)))) = f3Zero
    apply sumF3_zero_of_all'; intro k _; rw [hab0 k, f3Mul_zero_left]
  rw [← hmul_assoc] at hzero
  have heq_e0 : algMulF3 D ai a = (fun i => if i.val = 0 then f3One else f3Zero) := funext hai
  rw [heq_e0, hmul_lid] at hzero
  exact hj0 hzero

/-! ### 5. Finite Fields `F_{27}`, `F_{81}`, `F_{243}` & Unconditional Tier-1 Bounds on `C_8, C_{11}, Cneg_{11}` -/

/-- `F_{27} = F_3[z]/(z^3 + 2z + 1)` multiplication tensor (`z^3 = z + 2`, `z^4 = z^2 + 2z`). -/
def F27Tensor : Fin 3 → Fin 3 → Fin 3 → F3 :=
  fun i j k =>
    match i.val + j.val, k.val with
    | 0, 0 => f3One
    | 1, 1 => f3One
    | 2, 2 => f3One
    | 3, 0 => f3Two
    | 3, 1 => f3One
    | 4, 1 => f3Two
    | 4, 2 => f3One
    | _, _ => f3Zero

/-- `F_{243} = F_3[z]/(z^5 + 2z + 1)` multiplication tensor (`z^5 = z + 2`). -/
def F243Tensor : Fin 5 → Fin 5 → Fin 5 → F3 :=
  fun i j k =>
    match i.val + j.val, k.val with
    | 0, 0 => f3One
    | 1, 1 => f3One
    | 2, 2 => f3One
    | 3, 3 => f3One
    | 4, 4 => f3One
    | 5, 0 => f3Two
    | 5, 1 => f3One
    | 6, 1 => f3Two
    | 6, 2 => f3One
    | 7, 2 => f3Two
    | 7, 3 => f3One
    | 8, 3 => f3Two
    | 8, 4 => f3One
    | _, _ => f3Zero

private def F27_inv_tbl : List Nat := [1, 2, 19, 21, 24, 11, 12, 15, 25, 23, 6, 7, 22, 18, 8, 20, 26, 14, 3, 16, 4, 13, 10, 5, 9, 17]
private def F81_inv_0 : List Nat := [1, 2, 30, 68, 76, 60, 44, 52, 10, 9, 19, 73, 23, 47, 46, 26, 74, 20, 11, 18, 65, 37, 13, 38, 64, 16, 33, 49, 41, 3, 53, 43, 27, 69, 78, 45, 22, 24, 58, 70]
private def F81_inv_1 : List Nat := [29, 66, 32, 7, 36, 15, 14, 59, 28, 80, 75, 8, 31, 57, 79, 71, 54, 39, 48, 6, 77, 67, 72, 25, 21, 42, 62, 4, 34, 40, 56, 63, 12, 17, 51, 5, 61, 35, 55, 50]
private def F243_inv_0 : List Nat := [1, 2, 163, 210, 240, 83, 120, 150, 217, 57, 60, 70, 104, 200, 80, 115, 142, 110, 30, 33, 40, 194, 221, 50, 154, 178, 235, 98, 37, 19, 58, 216, 20, 218, 62, 183, 29, 117, 114, 21, 143, 149, 140, 136, 106, 88, 172, 198, 103, 24, 207, 229, 202, 119, 74, 184, 10, 31, 109, 11, 108]
private def F243_inv_1 : List Nat := [35, 176, 101, 167, 144, 161, 134, 153, 12, 179, 96, 234, 55, 214, 191, 196, 219, 193, 15, 241, 212, 6, 112, 188, 180, 175, 46, 99, 169, 186, 111, 182, 170, 113, 72, 118, 28, 89, 105, 64, 155, 49, 13, 100, 45, 165, 61, 59, 18, 92, 84, 95, 39, 16, 192, 38, 97, 54, 7, 211, 162]
private def F243_inv_2 : List Nat := [127, 204, 233, 129, 123, 157, 126, 238, 205, 208, 201, 68, 195, 44, 215, 189, 213, 43, 220, 17, 41, 66, 203, 228, 197, 190, 42, 8, 164, 242, 69, 25, 102, 239, 128, 232, 230, 209, 67, 122, 3, 151, 107, 171, 65, 224, 90, 94, 166, 47, 174, 173, 87, 63, 199, 26, 71, 86, 222, 93, 36]
private def F243_inv_3 : List Nat := [56, 236, 91, 223, 85, 138, 148, 76, 116, 79, 22, 135, 77, 147, 48, 177, 14, 133, 53, 145, 124, 131, 226, 51, 132, 160, 4, 121, 82, 139, 75, 137, 32, 9, 34, 78, 141, 23, 181, 187, 168, 231, 206, 237, 146, 52, 159, 225, 158, 125, 73, 27, 185, 227, 130, 156, 5, 81, 152]

private def toVecF3 (d : Nat) (n : Nat) (i : Fin d) : F3 := f3OfNat (n / pow3N i.val)

private def checkInvOne (d : Nat) (D : Fin d → Fin d → Fin d → F3) (invN n : Nat) : Bool :=
  (List.finRange d).all (fun k =>
    algMulF3 D (toVecF3 d invN) (toVecF3 d n) k == (if k.val = 0 then f3One else f3Zero))

/-- Chunked list check (`length ≤ 61`, zero recursion-depth issues in pure Lean kernel!). -/
private def checkInvList (d : Nat) (D : Fin d → Fin d → Fin d → F3) (idx : Nat) : List Nat → Bool
  | [] => true
  | invN :: rest => checkInvOne d D invN idx && checkInvList d D (idx + 1) rest

private theorem checkInvList_sound {d : Nat} {D : Fin d → Fin d → Fin d → F3} :
    ∀ (L : List Nat) (idx : Nat), checkInvList d D idx L = true →
      ∀ (j : Nat) (hj : j < L.length) (k : Fin d),
        algMulF3 D (toVecF3 d L[j]) (toVecF3 d (idx + j)) k = if k.val = 0 then f3One else f3Zero := by
  intro L
  induction L with
  | nil => intro _ _ _ hj; simp at hj
  | cons a rest ih =>
    intro idx hchk j hj k
    simp only [checkInvList, Bool.and_eq_true] at hchk
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      exact beq_iff_eq.mp (List.all_eq_true.mp hchk.1 k (List.mem_finRange k))
    | succ j' =>
      have hj' : j' < rest.length := by simp at hj; omega
      have hrec := ih (idx + 1) hchk.2 j' hj' k
      have hadd : idx + 1 + j' = idx + (j' + 1) := by omega
      rw [hadd] at hrec; exact hrec

private theorem f27_inv_check : checkInvList 3 F27Tensor 1 F27_inv_tbl = true := by decide
private theorem f81_inv_check_0 : checkInvList 4 F81Tensor 1 F81_inv_0 = true := by decide
private theorem f81_inv_check_1 : checkInvList 4 F81Tensor 41 F81_inv_1 = true := by decide
private theorem f243_inv_check_0 : checkInvList 5 F243Tensor 1 F243_inv_0 = true := by decide
private theorem f243_inv_check_1 : checkInvList 5 F243Tensor 62 F243_inv_1 = true := by decide
private theorem f243_inv_check_2 : checkInvList 5 F243Tensor 123 F243_inv_2 = true := by decide
private theorem f243_inv_check_3 : checkInvList 5 F243Tensor 184 F243_inv_3 = true := by decide

theorem F27_isDivAlg : IsDivAlgF3 3 F27Tensor := by
  apply isDivAlgF3_of_assoc_inv (by decide) (by decide) (by decide)
  intro a ha
  let n := (a ⟨0, by decide⟩).val + 3 * (a ⟨1, by decide⟩).val + 9 * (a ⟨2, by decide⟩).val
  have hlt : n < 27 := by
    have := (a ⟨0, by decide⟩).isLt; have := (a ⟨1, by decide⟩).isLt; have := (a ⟨2, by decide⟩).isLt; omega
  have heq : toVecF3 3 n = a := by
    funext i; rcases i with ⟨iv, hiv⟩
    have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · have h0 := (a ⟨0, by decide⟩).isLt
      exact Fin.ext (show n / 1 % 3 = (a ⟨0, by decide⟩).val by omega)
    · have h1 := (a ⟨1, by decide⟩).isLt
      exact Fin.ext (show n / 3 % 3 = (a ⟨1, by decide⟩).val by omega)
    · have h2 := (a ⟨2, by decide⟩).isLt
      exact Fin.ext (show n / 9 % 3 = (a ⟨2, by decide⟩).val by omega)
  have hpos : 0 < n := by
    apply Classical.byContradiction; intro h0
    have hn0 : n = 0 := by omega
    obtain ⟨i, hi⟩ := ha; rw [← heq, hn0] at hi; revert hi; revert i; decide
  have hj : n - 1 < F27_inv_tbl.length := by
    have hlen : F27_inv_tbl.length = 26 := by decide
    omega
  refine ⟨toVecF3 3 (F27_inv_tbl[n - 1]'hj), fun k => ?_⟩
  rw [← heq]
  have hres := checkInvList_sound F27_inv_tbl 1 f27_inv_check (n - 1) hj k
  have hadd : 1 + (n - 1) = n := by omega
  rw [hadd] at hres; exact hres

private theorem inv_of_check {d : Nat} {D : Fin d → Fin d → Fin d → F3}
    (L : List Nat) (idx len n : Nat)
    (hchk : checkInvList d D idx L = true) (hlen : L.length = len)
    (hlo : idx ≤ n) (hhi : n < idx + len) :
    ∃ b : Fin d → F3, ∀ k : Fin d, algMulF3 D b (toVecF3 d n) k = if k.val = 0 then f3One else f3Zero := by
  have hj : n - idx < L.length := by omega
  refine ⟨toVecF3 d (L[n - idx]'hj), fun k => ?_⟩
  have hres := checkInvList_sound L idx hchk (n - idx) hj k
  have hadd : idx + (n - idx) = n := by omega
  rw [hadd] at hres; exact hres

theorem F81_isDivAlg : IsDivAlgF3 4 F81Tensor := by
  apply isDivAlgF3_of_assoc_inv (by decide) (by decide) (by decide)
  intro a ha
  let n := (a ⟨0, by decide⟩).val + 3 * (a ⟨1, by decide⟩).val + 9 * (a ⟨2, by decide⟩).val + 27 * (a ⟨3, by decide⟩).val
  have hlt : n < 81 := by
    have := (a ⟨0, by decide⟩).isLt; have := (a ⟨1, by decide⟩).isLt
    have := (a ⟨2, by decide⟩).isLt; have := (a ⟨3, by decide⟩).isLt; omega
  have heq : toVecF3 4 n = a := by
    funext i; rcases i with ⟨iv, hiv⟩
    have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · have h0 := (a ⟨0, by decide⟩).isLt; exact Fin.ext (show n / 1 % 3 = (a ⟨0, by decide⟩).val by omega)
    · have h1 := (a ⟨1, by decide⟩).isLt; exact Fin.ext (show n / 3 % 3 = (a ⟨1, by decide⟩).val by omega)
    · have h2 := (a ⟨2, by decide⟩).isLt; exact Fin.ext (show n / 9 % 3 = (a ⟨2, by decide⟩).val by omega)
    · have h3 := (a ⟨3, by decide⟩).isLt; exact Fin.ext (show n / 27 % 3 = (a ⟨3, by decide⟩).val by omega)
  have hpos : 0 < n := by
    apply Classical.byContradiction; intro h0
    have hn0 : n = 0 := by omega
    obtain ⟨i, hi⟩ := ha; rw [← heq, hn0] at hi; revert hi; revert i; decide
  rw [← heq]
  by_cases hc0 : n < 41
  · exact inv_of_check F81_inv_0 1 40 n f81_inv_check_0 (by decide) (by omega) (by omega)
  · exact inv_of_check F81_inv_1 41 40 n f81_inv_check_1 (by decide) (by omega) (by omega)

theorem F243_isDivAlg : IsDivAlgF3 5 F243Tensor := by
  apply isDivAlgF3_of_assoc_inv (by decide) (by decide) (by decide)
  intro a ha
  let n := (a ⟨0, by decide⟩).val + 3 * (a ⟨1, by decide⟩).val + 9 * (a ⟨2, by decide⟩).val +
           27 * (a ⟨3, by decide⟩).val + 81 * (a ⟨4, by decide⟩).val
  have hlt : n < 243 := by
    have := (a ⟨0, by decide⟩).isLt; have := (a ⟨1, by decide⟩).isLt
    have := (a ⟨2, by decide⟩).isLt; have := (a ⟨3, by decide⟩).isLt
    have := (a ⟨4, by decide⟩).isLt; omega
  have heq : toVecF3 5 n = a := by
    funext i; rcases i with ⟨iv, hiv⟩
    have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · have h0 := (a ⟨0, by decide⟩).isLt; exact Fin.ext (show n / 1 % 3 = (a ⟨0, by decide⟩).val by omega)
    · have h1 := (a ⟨1, by decide⟩).isLt; exact Fin.ext (show n / 3 % 3 = (a ⟨1, by decide⟩).val by omega)
    · have h2 := (a ⟨2, by decide⟩).isLt; exact Fin.ext (show n / 9 % 3 = (a ⟨2, by decide⟩).val by omega)
    · have h3 := (a ⟨3, by decide⟩).isLt; exact Fin.ext (show n / 27 % 3 = (a ⟨3, by decide⟩).val by omega)
    · have h4 := (a ⟨4, by decide⟩).isLt; exact Fin.ext (show n / 81 % 3 = (a ⟨4, by decide⟩).val by omega)
  have hpos : 0 < n := by
    apply Classical.byContradiction; intro h0
    have hn0 : n = 0 := by omega
    obtain ⟨i, hi⟩ := ha; rw [← heq, hn0] at hi; revert hi; revert i; decide
  rw [← heq]
  by_cases hc0 : n < 62
  · exact inv_of_check F243_inv_0 1 61 n f243_inv_check_0 (by decide) (by omega) (by omega)
  · by_cases hc1 : n < 123
    · exact inv_of_check F243_inv_1 62 61 n f243_inv_check_1 (by decide) (by omega) (by omega)
    · by_cases hc2 : n < 184
      · exact inv_of_check F243_inv_2 123 61 n f243_inv_check_2 (by decide) (by omega) (by omega)
      · exact inv_of_check F243_inv_3 184 59 n f243_inv_check_3 (by decide) (by omega) (by omega)

/-- Unconditional pure-Lean lower bound: `rk_{F_3}(F_{27}) ≥ 6`. -/
theorem F3_F27_ge_6 {r : Nat} {u v w : Fin r → Fin 3 → F3}
    (h : IsScheme3F3 F27Tensor r u v w) : 6 ≤ r :=
  F3_divAlg_rank_ge_2d (by decide) F27_isDivAlg h

/-- Unconditional `+6` direct-sum additivity for `F_{27}` over `F_3`. -/
theorem F3_direct_sum_F27_add6 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin (na + 3) → F3} {v : Fin r → Fin (nb + 3) → F3} {w : Fin r → Fin (nc + 3) → F3}
    (h : IsScheme3F3 (DirectSumF3 T F27Tensor) r u v w) :
    6 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 6 ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' :=
  F3_direct_sum_divAlg_add2d_uncond (by decide) F27_isDivAlg h

private def u_F3_F27_codes : List Nat := [1, 3, 9, 4, 10, 12]
private def v_F3_F27_codes : List Nat := [1, 3, 9, 4, 10, 12]
private def w_F3_F27_codes : List Nat := [25, 13, 4, 3, 9, 5]
def u_F3_F27 (t : Fin 6) (i : Fin 3) : F3 := tritVec u_F3_F27_codes t.val i
def v_F3_F27 (t : Fin 6) (j : Fin 3) : F3 := tritVec v_F3_F27_codes t.val j
def w_F3_F27 (t : Fin 6) (k : Fin 3) : F3 := tritVec w_F3_F27_codes t.val k
theorem F3_F27_r6_valid : IsScheme3F3 (F27Tensor) 6 u_F3_F27 v_F3_F27 w_F3_F27 := by
  intro i j k; revert i j k; decide
def w_F3_F27_bad (t : Fin 6) (k : Fin 3) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (w_F3_F27 t k) f3One else w_F3_F27 t k
theorem F3_F27_r6_corrupted_fails : ¬ IsScheme3F3 (F27Tensor) 6 u_F3_F27 v_F3_F27 w_F3_F27_bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  revert hce; decide

/-- Exact pure-Lean rank: `rk_{F_3}(F_{27}) = 6`. -/
theorem F3_F27_exact_6 :
    (∀ r < 6, ¬ ∃ u v w, IsScheme3F3 F27Tensor r u v w) ∧
    (∃ u v w, IsScheme3F3 F27Tensor 6 u v w) :=
  ⟨fun _ hr ⟨_, _, _, h⟩ => by have := F3_F27_ge_6 h; omega, ⟨u_F3_F27, v_F3_F27, w_F3_F27, F3_F27_r6_valid⟩⟩

/-- Unconditional pure-Lean lower bound: `rk_{F_3}(F_{81}) ≥ 8`. -/
theorem F3_F81_ge_8 {r : Nat} {u v w : Fin r → Fin 4 → F3}
    (h : IsScheme3F3 F81Tensor r u v w) : 8 ≤ r :=
  F3_divAlg_rank_ge_2d (by decide) F81_isDivAlg h

/-- Unconditional `+8` direct-sum additivity for `F_{81}` over `F_3` (no Tier-3 premise!). -/
theorem F3_direct_sum_F81_add8_uncond {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin (na + 4) → F3} {v : Fin r → Fin (nb + 4) → F3} {w : Fin r → Fin (nc + 4) → F3}
    (h : IsScheme3F3 (DirectSumF3 T F81Tensor) r u v w) :
    8 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 8 ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' :=
  F3_direct_sum_divAlg_add2d_uncond (by decide) F81_isDivAlg h

/-- Unconditional pure-Lean Tier-1 bound: `F_3: Cneg_8 ≥ 16`. -/
theorem F3_Cneg8_ge_16 {r : Nat} {u v w : Fin r → Fin 8 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 8) r u v w) : 16 ≤ r := by
  have htr := IsScheme3F3_transform h A_F3_Cneg8 A_F3_Cneg8 C_F3_Cneg8
  have hds : IsScheme3F3 (DirectSumF3 F81Tensor F81Tensor) r
      (fun t => matVecF3 A_F3_Cneg8 (u t)) (fun t => matVecF3 A_F3_Cneg8 (v t)) (fun t => matVecF3 C_F3_Cneg8 (w t)) := by
    intro i j k; rw [← tensor_iso_Cneg8_F81 i j k]; exact htr i j k
  obtain ⟨_, r', hr', u', v', w', hT⟩ := F3_direct_sum_F81_add8_uncond hds
  have h8 := F3_F81_ge_8 hT; omega

/-- Unconditional pure-Lean lower bound: `rk_{F_3}(F_{243}) ≥ 10`. -/
theorem F3_F243_ge_10 {r : Nat} {u v w : Fin r → Fin 5 → F3}
    (h : IsScheme3F3 F243Tensor r u v w) : 10 ≤ r :=
  F3_divAlg_rank_ge_2d (by decide) F243_isDivAlg h

/-- Unconditional `+10` direct-sum additivity for `F_{243}` over `F_3`. -/
theorem F3_direct_sum_F243_add10_uncond {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin (na + 5) → F3} {v : Fin r → Fin (nb + 5) → F3} {w : Fin r → Fin (nc + 5) → F3}
    (h : IsScheme3F3 (DirectSumF3 T F243Tensor) r u v w) :
    10 ≤ r ∧ ∃ r' : Nat, r' ≤ r - 10 ∧
      ∃ (u' : Fin r' → Fin na → F3) (v' : Fin r' → Fin nb → F3) (w' : Fin r' → Fin nc → F3),
        IsScheme3F3 T r' u' v' w' :=
  F3_direct_sum_divAlg_add2d_uncond (by decide) F243_isDivAlg h

private def mat_F3_C11_A_arr : Array (Array F3) := #[#[f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3One], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3Zero, f3One, f3Two], #[f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One], #[f3One, f3One, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3Zero], #[f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]]
def mat_F3_C11_A (i j : Fin 11) : F3 := (mat_F3_C11_A_arr.getD i.val #[]).getD j.val f3Zero

private def mat_F3_C11_C_arr : Array (Array F3) := #[#[f3One, f3One, f3Two, f3Two, f3One, f3Zero, f3Zero, f3One, f3One, f3One, f3Two], #[f3Zero, f3One, f3Zero, f3Zero, f3Two, f3One, f3Two, f3Zero, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3Zero], #[f3Zero, f3Two, f3Two, f3One, f3Zero, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3Zero, f3Zero, f3Two, f3One, f3Zero, f3Two, f3Zero, f3One, f3One, f3Zero, f3Two], #[f3One, f3Two, f3One, f3One, f3One, f3Zero, f3Zero, f3One, f3Two, f3Two, f3One], #[f3Zero, f3Zero, f3Two, f3One, f3Zero, f3Two, f3One, f3Two, f3Zero, f3Zero, f3One], #[f3Zero, f3Zero, f3Zero, f3Two, f3Two, f3Two, f3Zero, f3Two, f3Two, f3Zero, f3Two], #[f3Zero, f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3Zero, f3One, f3Two, f3Two], #[f3Zero, f3Two, f3Zero, f3One, f3One, f3Zero, f3Two, f3Zero, f3One, f3Two, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One]]
def mat_F3_C11_C (i j : Fin 11) : F3 := (mat_F3_C11_C_arr.getD i.val #[]).getD j.val f3Zero

private def m1_F3_C11_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3One], #[f3One, f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Zero], #[f3Zero, f3One, f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One], #[f3One, f3Zero, f3One, f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3One], #[f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3One, f3One, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3One, f3One]],
  #[#[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3One], #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two], #[f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3One], #[f3One, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two], #[f3Two, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One], #[f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero], #[f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero, f3Two], #[f3Two, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3One, f3Zero]],
  #[#[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3Zero, f3One, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3Zero, f3One], #[f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3One, f3Zero, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3One], #[f3One, f3One, f3Zero, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Zero, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Zero]],
  #[#[f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two, f3Two, f3Two, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two, f3Two], #[f3Two, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two], #[f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One], #[f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One], #[f3One, f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two], #[f3Two, f3One, f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Zero, f3One, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Zero, f3One], #[f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero, f3Zero], #[f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two, f3Two], #[f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One, f3Two]],
  #[#[f3One, f3One, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3One, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3Zero, f3One, f3One, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3One, f3One, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Zero, f3One, f3One, f3Zero, f3One, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One, f3One, f3Zero, f3One, f3One, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One, f3One, f3Zero, f3One, f3One], #[f3One, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One, f3One, f3Zero, f3One], #[f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One, f3One], #[f3One, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero, f3One]],
  #[#[f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Two], #[f3Two, f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Zero], #[f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One], #[f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero, f3Two], #[f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3One, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3One], #[f3One, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two], #[f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One], #[f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero, f3Zero]],
  #[#[f3Zero, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Zero, f3One, f3One, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Zero, f3One, f3One], #[f3One, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Zero, f3One], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One, f3Zero], #[f3Zero, f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two, f3One], #[f3One, f3Zero, f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3Two, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3One], #[f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two, f3One], #[f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two], #[f3Two, f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two], #[f3Two, f3Two, f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One, f3Two], #[f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3Zero, f3Zero]],
  #[#[f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two], #[f3Two, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero], #[f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero], #[f3Zero, f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One], #[f3One, f3Zero, f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One], #[f3One, f3One, f3Zero, f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two, f3Two, f3One, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two, f3Two, f3One, f3Two], #[f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two, f3Two, f3One], #[f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two, f3Two]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]]
]
private def m1_F3_C11 (i j k : Fin 11) : F3 := ((m1_F3_C11_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private def m2_F3_C11_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3One, f3Zero, f3Zero, f3Zero, f3One, f3One, f3One, f3Zero, f3One], #[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3Zero, f3One, f3Two], #[f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Two, f3Zero, f3Zero, f3One, f3Two, f3Zero, f3One, f3Two, f3One], #[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3Zero, f3One, f3Two], #[f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3Zero, f3One, f3One, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Two, f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3Zero, f3One, f3Two], #[f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3Zero, f3One, f3One, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two, f3One, f3Two, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3One, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3Zero], #[f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3Zero, f3One, f3One, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two, f3One, f3Two, f3Two, f3One], #[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Two, f3Two, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Zero, f3Two, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3Zero, f3One, f3One, f3Two, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3Two, f3Two, f3One, f3Two, f3One, f3Two, f3Two, f3One], #[f3Zero, f3One, f3Two, f3One, f3Two, f3Zero, f3One, f3One, f3One, f3Two, f3One], #[f3Two, f3Two, f3Two, f3Zero, f3Zero, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3One, f3One, f3One, f3Zero, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3Zero], #[f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Two, f3One, f3Zero, f3Two, f3One, f3Zero, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3Zero], #[f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two], #[f3Two, f3Zero, f3Two, f3Zero, f3Two, f3One, f3One, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3Zero], #[f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two], #[f3Two, f3Zero, f3Two, f3Zero, f3Two, f3One, f3One, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3One, f3Two, f3One, f3Two, f3Two, f3Zero, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3One, f3Two, f3Two, f3Two, f3One, f3Zero, f3One, f3Zero], #[f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two], #[f3Two, f3Zero, f3Two, f3Zero, f3Two, f3One, f3One, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3One, f3Two, f3One, f3Two, f3Two, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3Zero, f3Zero, f3Zero, f3One, f3One, f3Zero, f3Zero, f3Two], #[f3Two, f3Zero, f3Two, f3Zero, f3Two, f3One, f3One, f3Zero, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3One, f3Two, f3One, f3Two, f3Two, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3One, f3One, f3One, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Zero, f3Zero, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]]
]
private def m2_F3_C11 (i j k : Fin 11) : F3 := ((m2_F3_C11_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private theorem step1_F3_C11 : ∀ (i' j k : Fin 11), sumF3 (List.finRange 11) (fun i => f3Mul (mat_F3_C11_A i' i) (PolyCycF3 11 i j k)) = m1_F3_C11 i' j k := by decide
private theorem step2_F3_C11 : ∀ (i' j' k : Fin 11), sumF3 (List.finRange 11) (fun j => f3Mul (mat_F3_C11_A j' j) (m1_F3_C11 i' j k)) = m2_F3_C11 i' j' k := by decide
private theorem step3_F3_C11 : ∀ (i' j' k' : Fin 11), sumF3 (List.finRange 11) (fun k => f3Mul (mat_F3_C11_C k' k) (m2_F3_C11 i' j' k)) = (DirectSumF3 (DirectSumF3 F243Tensor F243Tensor) UnitTensorF3) i' j' k' := by decide
theorem tensor_iso_F3_C11 : ∀ (i' j' k' : Fin 11), transformTensorF3 (PolyCycF3 11) mat_F3_C11_A mat_F3_C11_A mat_F3_C11_C i' j' k' = (DirectSumF3 (DirectSumF3 F243Tensor F243Tensor) UnitTensorF3) i' j' k' :=
  transformTensorF3_of_steps step1_F3_C11 step2_F3_C11 step3_F3_C11
private def mat_F3_C8_A_arr : Array (Array F3) := #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Zero, f3One], #[f3Zero, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two], #[f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Zero, f3Two], #[f3Zero, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One]]
def mat_F3_C8_A (i j : Fin 8) : F3 := (mat_F3_C8_A_arr.getD i.val #[]).getD j.val f3Zero

private def mat_F3_C8_C_arr : Array (Array F3) := #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Zero, f3Two], #[f3Zero, f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One], #[f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Zero, f3One], #[f3Zero, f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two]]
def mat_F3_C8_C (i j : Fin 8) : F3 := (mat_F3_C8_C_arr.getD i.val #[]).getD j.val f3Zero

private def m1_F3_C8_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One]],
  #[#[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero]],
  #[#[f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Zero, f3One], #[f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Zero], #[f3Zero, f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One], #[f3One, f3Zero, f3One, f3One, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Zero], #[f3Zero, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3One, f3Zero, f3One, f3One]],
  #[#[f3Zero, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two], #[f3Two, f3Zero, f3Two, f3Two, f3One, f3Zero, f3One, f3One], #[f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Zero, f3One], #[f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Zero], #[f3Zero, f3One, f3One, f3Two, f3Zero, f3Two, f3Two, f3One], #[f3One, f3Zero, f3One, f3One, f3Two, f3Zero, f3Two, f3Two], #[f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Zero, f3Two], #[f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Zero]],
  #[#[f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Zero], #[f3Zero, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3One, f3One, f3Zero, f3One, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3Zero, f3One], #[f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One], #[f3One, f3Zero, f3One, f3Two, f3Two, f3Zero, f3Two, f3One]],
  #[#[f3Zero, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two], #[f3Two, f3Zero, f3Two, f3One, f3One, f3Zero, f3One, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3Zero, f3One], #[f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3Zero], #[f3Zero, f3One, f3Two, f3Two, f3Zero, f3Two, f3One, f3One], #[f3One, f3Zero, f3One, f3Two, f3Two, f3Zero, f3Two, f3One], #[f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Zero, f3Two], #[f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Zero]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two]]
]
private def m1_F3_C8 (i j k : Fin 8) : F3 := ((m1_F3_C8_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private def m2_F3_C8_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3Zero, f3Two, f3Two, f3One, f3Zero, f3One], #[f3Zero, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3Two, f3One, f3Zero, f3One, f3One, f3Two], #[f3Two, f3One, f3Zero, f3One, f3One, f3Two, f3Zero, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3Zero, f3One, f3Two, f3Two, f3Zero, f3Two], #[f3Zero, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Two, f3One, f3One, f3Zero, f3One, f3Two, f3Two], #[f3Two, f3Two, f3Zero, f3Two, f3One, f3One, f3Zero, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One]]
]
private def m2_F3_C8 (i j k : Fin 8) : F3 := ((m2_F3_C8_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private theorem step1_F3_C8 : ∀ (i' j k : Fin 8), sumF3 (List.finRange 8) (fun i => f3Mul (mat_F3_C8_A i' i) (PolyCycF3 8 i j k)) = m1_F3_C8 i' j k := by decide
private theorem step2_F3_C8 : ∀ (i' j' k : Fin 8), sumF3 (List.finRange 8) (fun j => f3Mul (mat_F3_C8_A j' j) (m1_F3_C8 i' j k)) = m2_F3_C8 i' j' k := by decide
private theorem step3_F3_C8 : ∀ (i' j' k' : Fin 8), sumF3 (List.finRange 8) (fun k => f3Mul (mat_F3_C8_C k' k) (m2_F3_C8 i' j' k)) = (DirectSumF3 (DirectSumF3 (DirectSumF3 (DirectSumF3 F9Tensor F9Tensor) F9Tensor) UnitTensorF3) UnitTensorF3) i' j' k' := by decide
theorem tensor_iso_F3_C8 : ∀ (i' j' k' : Fin 8), transformTensorF3 (PolyCycF3 8) mat_F3_C8_A mat_F3_C8_A mat_F3_C8_C i' j' k' = (DirectSumF3 (DirectSumF3 (DirectSumF3 (DirectSumF3 F9Tensor F9Tensor) F9Tensor) UnitTensorF3) UnitTensorF3) i' j' k' :=
  transformTensorF3_of_steps step1_F3_C8 step2_F3_C8 step3_F3_C8
/-- Unconditional pure-Lean Tier-1 bound: `F_3: C_{11} ≥ 21` (upgrading Rank-Profile LP). -/
theorem F3_C11_ge_21 {r : Nat} {u v w : Fin r → Fin 11 → F3}
    (h : IsScheme3F3 (PolyCycF3 11) r u v w) : 21 ≤ r := by
  have htr := IsScheme3F3_transform h mat_F3_C11_A mat_F3_C11_A mat_F3_C11_C
  have hds : IsScheme3F3 (DirectSumF3 (DirectSumF3 F243Tensor F243Tensor) UnitTensorF3) r
      (fun t => matVecF3 mat_F3_C11_A (u t)) (fun t => matVecF3 mat_F3_C11_A (v t)) (fun t => matVecF3 mat_F3_C11_C (w t)) := by
    intro i j k; rw [← tensor_iso_F3_C11 i j k]; exact htr i j k
  obtain ⟨hr1, u1, v1, w1, h1⟩ := F3_direct_sum_unit_rank_drop hds
  obtain ⟨h10, r2, hr2, u2, v2, w2, h2⟩ := F3_direct_sum_F243_add10_uncond h1
  have hbase := F3_F243_ge_10 h2
  omega

/-- Unconditional pure-Lean Tier-1 bound: `F_3: Cneg_{11} ≥ 21` (via `x ↦ 2x` isomorphism to `C_{11}`). -/
theorem F3_Cneg11_ge_21 {r : Nat} {u v w : Fin r → Fin 11 → F3}
    (h : IsScheme3F3 (PolyNegCycF3 11) r u v w) : 21 ≤ r := by
  let sgn : Fin 11 → F3 := fun i => if i.val % 2 = 0 then f3One else f3Two
  let u' : Fin r → Fin 11 → F3 := fun t i => f3Mul (sgn i) (u t i)
  let v' : Fin r → Fin 11 → F3 := fun t j => f3Mul (sgn j) (v t j)
  let w' : Fin r → Fin 11 → F3 := fun t k => f3Mul (sgn k) (w t k)
  have hc11 : IsScheme3F3 (PolyCycF3 11) r u' v' w' := by
    intro i j k
    have hfac : sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u' t i) (v' t j)) (w' t k)) =
        f3Mul (f3Mul (f3Mul (sgn i) (sgn j)) (sgn k))
          (sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u t i) (v t j)) (w t k))) := by
      rw [sumF3_mul_left]; apply sumF3_congr; intro t _; dsimp only [u', v', w']
      have hm : ∀ si sj sk a b c : F3, f3Mul (f3Mul (f3Mul si a) (f3Mul sj b)) (f3Mul sk c) =
          f3Mul (f3Mul (f3Mul si sj) sk) (f3Mul (f3Mul a b) c) := by decide
      exact hm _ _ _ _ _ _
    rw [hfac, h i j k]
    have hchk : ∀ i j k : Fin 11,
        f3Mul (f3Mul (f3Mul (if i.val % 2 = 0 then f3One else f3Two) (if j.val % 2 = 0 then f3One else f3Two))
                     (if k.val % 2 = 0 then f3One else f3Two)) (PolyNegCycF3 11 i j k) = PolyCycF3 11 i j k := by decide
    exact hchk i j k
  exact F3_C11_ge_21 hc11

/-- Unconditional pure-Lean Tier-1 lower bound: `F_3: C_8 ≥ 11` (`C_8 ≅ F_9^3 ⊕ F_3^2`). -/
theorem F3_C8_ge_11 {r : Nat} {u v w : Fin r → Fin 8 → F3}
    (h : IsScheme3F3 (PolyCycF3 8) r u v w) : 11 ≤ r := by
  have htr := IsScheme3F3_transform h mat_F3_C8_A mat_F3_C8_A mat_F3_C8_C
  have hds : IsScheme3F3 (DirectSumF3 (DirectSumF3 (DirectSumF3 (DirectSumF3 F9Tensor F9Tensor) F9Tensor) UnitTensorF3) UnitTensorF3) r
      (fun t => matVecF3 mat_F3_C8_A (u t)) (fun t => matVecF3 mat_F3_C8_A (v t)) (fun t => matVecF3 mat_F3_C8_C (w t)) := by
    intro i j k; rw [← tensor_iso_F3_C8 i j k]; exact htr i j k
  obtain ⟨h1, u1, v1, w1, hs1⟩ := F3_direct_sum_unit_rank_drop hds
  obtain ⟨h2, u2, v2, w2, hs2⟩ := F3_direct_sum_unit_rank_drop hs1
  obtain ⟨h3, r3, hr3, u3, v3, w3, hs3⟩ := F3_direct_sum_F9_add3 hs2
  obtain ⟨h4, r4, hr4, u4, v4, w4, hs4⟩ := F3_direct_sum_F9_add3 hs3
  have h5 : 3 ≤ r4 := by
    apply Classical.byContradiction; intro hlt; exact F9_no_scheme_le2 (by omega) hs4
  omega

private def u_F3_C8_codes : List Nat := [1558, 4674, 6232, 5053, 3477, 1159, 2653, 4197, 6031, 3280, 5740]
private def v_F3_C8_codes : List Nat := [1558, 4674, 6232, 5053, 3477, 1159, 2653, 4197, 6031, 3280, 5740]
private def w_F3_C8_codes : List Nat := [4264, 3608, 4674, 6031, 1799, 5397, 1159, 5231, 6117, 6560, 4100]
def u_F3_C8 (t : Fin 11) (i : Fin 8) : F3 := tritVec u_F3_C8_codes t.val i
def v_F3_C8 (t : Fin 11) (j : Fin 8) : F3 := tritVec v_F3_C8_codes t.val j
def w_F3_C8 (t : Fin 11) (k : Fin 8) : F3 := tritVec w_F3_C8_codes t.val k
theorem F3_C8_r11_valid : IsScheme3F3 (PolyCycF3 8) 11 u_F3_C8 v_F3_C8 w_F3_C8 := by
  intro i j k; revert i j k; decide
def w_F3_C8_bad (t : Fin 11) (k : Fin 8) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (w_F3_C8 t k) f3One else w_F3_C8 t k
theorem F3_C8_r11_corrupted_fails : ¬ IsScheme3F3 (PolyCycF3 8) 11 u_F3_C8 v_F3_C8 w_F3_C8_bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  revert hce; decide

/-- Exact pure-Lean Tier-1 theorem: `rk_{F_3}(C_8) = 11`. -/
theorem F3_C8_exact_11 :
    (∀ r < 11, ¬ ∃ u v w, IsScheme3F3 (PolyCycF3 8) r u v w) ∧
    (∃ u v w, IsScheme3F3 (PolyCycF3 8) 11 u v w) :=
  ⟨fun _ hr ⟨_, _, _, h⟩ => by have := F3_C8_ge_11 h; omega, ⟨u_F3_C8, v_F3_C8, w_F3_C8, F3_C8_r11_valid⟩⟩

/-! ### 6. Complete Pure-Lean Classification of Small Finite Group Algebras (Order ≤ 8) -/

/-- Exact group-algebra multiplication tensor over `F_3`. -/
def groupTensorF3 {n : Nat} (mul : Fin n → Fin n → Fin n) : Fin n → Fin n → Fin n → F3 :=
  fun i j k => if mul i j = k then f3One else f3Zero

/-- Exact group-algebra multiplication tensor over `F_2` for arbitrary order `n`. -/
def groupTensorF2 {n : Nat} (mul : Fin n → Fin n → Fin n) : Fin n → Fin n → Fin n → Bool :=
  fun i j k => decide (mul i j = k)

def v4Mul (i j : Fin 4) : Fin 4 := ⟨i.val ^^^ j.val, by
  have hi := i.isLt; have hj := j.isLt
  revert i j; decide⟩

def c23Mul (i j : Fin 8) : Fin 8 := ⟨i.val ^^^ j.val, by
  revert i j; decide⟩

def c4c2Mul (i j : Fin 8) : Fin 8 :=
  ⟨((i.val % 4) + (j.val % 4)) % 4 + 4 * ((i.val / 4) ^^^ (j.val / 4)), by
    revert i j; decide⟩

def s3Mul : Fin 6 → Fin 6 → Fin 6
  | 0, j => j
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 3 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 4 | 2, 4 => 5 | 2, 5 => 3
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 3 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 1
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0

def GroupV4F3 : Fin 4 → Fin 4 → Fin 4 → F3 := groupTensorF3 v4Mul
def GroupV4F2 : Fin 4 → Fin 4 → Fin 4 → Bool := groupTensorF2 v4Mul
def GroupC2_3F3 : Fin 8 → Fin 8 → Fin 8 → F3 := groupTensorF3 c23Mul
def GroupC4xC2F3 : Fin 8 → Fin 8 → Fin 8 → F3 := groupTensorF3 c4c2Mul
def GroupD4F3 : Fin 8 → Fin 8 → Fin 8 → F3 := groupTensorF3 GroupAlgebraLadder.d4Mul
def GroupQ8F3 : Fin 8 → Fin 8 → Fin 8 → F3 := groupTensorF3 GroupAlgebraLadder.q8Mul
def GroupS3F2 : Fin 6 → Fin 6 → Fin 6 → Bool := groupTensorF2 s3Mul

/-- Helper: peeling 4 `<1>` summands drops `4` from `rk_{F_3}(T ⊕ <1>^4)`. -/
abbrev Unit4F3 : Fin 4 → Fin 4 → Fin 4 → F3 :=
  DirectSumF3 (DirectSumF3 (DirectSumF3 UnitTensorF3 UnitTensorF3) UnitTensorF3) UnitTensorF3

private theorem F3_direct_sum_assoc {a1 b1 c1 a2 b2 c2 a3 b3 c3 : Nat}
    (T1 : Fin a1 → Fin b1 → Fin c1 → F3)
    (T2 : Fin a2 → Fin b2 → Fin c2 → F3)
    (T3 : Fin a3 → Fin b3 → Fin c3 → F3)
    (i : Fin (a1 + (a2 + a3))) (j : Fin (b1 + (b2 + b3))) (k : Fin (c1 + (c2 + c3))) :
    DirectSumF3 T1 (DirectSumF3 T2 T3) i j k =
    DirectSumF3 (DirectSumF3 T1 T2) T3 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ := by
  unfold DirectSumF3
  by_cases hi1 : i.val < a1
  · have hi12 : i.val < a1 + a2 := by omega
    by_cases hj1 : j.val < b1
    · have hj12 : j.val < b1 + b2 := by omega
      by_cases hk1 : k.val < c1
      · have hk12 : k.val < c1 + c2 := by omega
        simp [hi1, hi12, hj1, hj12, hk1, hk12]
      · by_cases hk12 : k.val < c1 + c2 <;> simp [hi1, hi12, hj1, hj12, hk1, hk12]
    · by_cases hj12 : j.val < b1 + b2 <;> simp [hi1, hi12, hj1, hj12]
  · by_cases hj1 : j.val < b1
    · have hj12 : j.val < b1 + b2 := by omega
      by_cases hi12 : i.val < a1 + a2
      · by_cases hk12 : k.val < c1 + c2 <;> simp [hi1, hi12, hj1, hj12, hk12]
      · simp [hi1, hi12, hj1, hj12]
    · by_cases hk1 : k.val < c1
      · have hk12 : k.val < c1 + c2 := by omega
        by_cases hi12 : i.val < a1 + a2
        · by_cases hj12 : j.val < b1 + b2 <;> simp [hi1, hi12, hj1, hj12, hk1, hk12]
        · by_cases hj12 : j.val < b1 + b2 <;> simp [hi1, hi12, hj1, hj12, hk1, hk12]
      · by_cases hi2 : i.val - a1 < a2
        · have hi12 : i.val < a1 + a2 := by omega
          by_cases hj2 : j.val - b1 < b2
          · have hj12 : j.val < b1 + b2 := by omega
            by_cases hk2 : k.val - c1 < c2
            · have hk12 : k.val < c1 + c2 := by omega
              simp [hi1, hj1, hk1, hi2, hj2, hk2, hi12, hj12, hk12]
            · have hk12 : ¬ (k.val < c1 + c2) := by omega
              simp [hi1, hj1, hk1, hi2, hj2, hk2, hi12, hj12, hk12]
          · have hj12 : ¬ (j.val < b1 + b2) := by omega
            simp [hi1, hj1, hk1, hi2, hj2, hi12, hj12]
        · have hi12 : ¬ (i.val < a1 + a2) := by omega
          by_cases hj2 : j.val - b1 < b2
          · have hj12 : j.val < b1 + b2 := by omega
            simp [hi1, hj1, hk1, hi2, hj2, hi12, hj12]
          · have hj12 : ¬ (j.val < b1 + b2) := by omega
            by_cases hk2 : k.val - c1 < c2
            · have hk12 : k.val < c1 + c2 := by omega
              simp [hi1, hj1, hk1, hi2, hj2, hk2, hi12, hj12, hk12]
            · have hk12 : ¬ (k.val < c1 + c2) := by omega
              simp only [hi1, hj1, hk1, hi2, hj2, hk2, hi12, hj12, hk12, ↓reduceDIte]
              have ei : (⟨i.val - a1 - a2, by omega⟩ : Fin a3) = ⟨i.val - (a1 + a2), by omega⟩ := Fin.ext (by dsimp only; omega)
              have ej : (⟨j.val - b1 - b2, by omega⟩ : Fin b3) = ⟨j.val - (b1 + b2), by omega⟩ := Fin.ext (by dsimp only; omega)
              have ek : (⟨k.val - c1 - c2, by omega⟩ : Fin c3) = ⟨k.val - (c1 + c2), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [ei, ej, ek]

private theorem F3_direct_sum_unit4_drop {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin (na + 4) → F3} {v : Fin r → Fin (nb + 4) → F3} {w : Fin r → Fin (nc + 4) → F3}
    (h : IsScheme3F3 (DirectSumF3 T Unit4F3) r u v w) :
    4 ≤ r ∧ ∃ (u' : Fin (r - 4) → Fin na → F3) (v' : Fin (r - 4) → Fin nb → F3) (w' : Fin (r - 4) → Fin nc → F3),
      IsScheme3F3 T (r - 4) u' v' w' := by
  have h1s : IsScheme3F3 (DirectSumF3 (DirectSumF3 T (DirectSumF3 (DirectSumF3 UnitTensorF3 UnitTensorF3) UnitTensorF3)) UnitTensorF3) r
      (fun t i => u t ⟨i.val, by omega⟩) (fun t j => v t ⟨j.val, by omega⟩) (fun t k => w t ⟨k.val, by omega⟩) := by
    intro i j k; rw [← F3_direct_sum_assoc T _ UnitTensorF3 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩]; exact h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
  obtain ⟨hr1, u1, v1, w1, hs1⟩ := F3_direct_sum_unit_rank_drop h1s
  have h2s : IsScheme3F3 (DirectSumF3 (DirectSumF3 T (DirectSumF3 UnitTensorF3 UnitTensorF3)) UnitTensorF3) (r - 1)
      (fun t i => u1 t ⟨i.val, by omega⟩) (fun t j => v1 t ⟨j.val, by omega⟩) (fun t k => w1 t ⟨k.val, by omega⟩) := by
    intro i j k; rw [← F3_direct_sum_assoc T _ UnitTensorF3 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩]; exact hs1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
  obtain ⟨hr2, u2, v2, w2, hs2⟩ := F3_direct_sum_unit_rank_drop h2s
  have h3s : IsScheme3F3 (DirectSumF3 (DirectSumF3 T UnitTensorF3) UnitTensorF3) (r - 1 - 1)
      (fun t i => u2 t ⟨i.val, by omega⟩) (fun t j => v2 t ⟨j.val, by omega⟩) (fun t k => w2 t ⟨k.val, by omega⟩) := by
    intro i j k; rw [← F3_direct_sum_assoc T _ UnitTensorF3 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩]; exact hs2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
  obtain ⟨hr3, u3, v3, w3, hs3⟩ := F3_direct_sum_unit_rank_drop h3s
  obtain ⟨hr4, u4, v4, w4, hs4⟩ := F3_direct_sum_unit_rank_drop hs3
  have heq : r - 1 - 1 - 1 - 1 = r - 4 := by omega
  refine ⟨by omega, fun t => u4 ⟨t.val, by omega⟩, fun t => v4 ⟨t.val, by omega⟩, fun t => w4 ⟨t.val, by omega⟩, ?_⟩
  intro i j k; rw [← hs4 i j k]
  exact sumF3_finRange_eq' heq.symm (fun t => f3Mul (f3Mul (u4 t i) (v4 t j)) (w4 t k))

private theorem F3_unit_ge_1 {r : Nat} {u v w : Fin r → Fin 1 → F3}
    (h : IsScheme3F3 UnitTensorF3 r u v w) : 1 ≤ r := by
  cases r with
  | zero =>
    have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    simp only [List.finRange_zero, sumF3, UnitTensorF3] at h0
    exact False.elim ((by decide : f3Zero ≠ f3One) h0)
  | succ _ => omega
private def mat_F3_V4_A_arr : Array (Array F3) := #[#[f3One, f3One, f3One, f3One], #[f3One, f3Two, f3One, f3Two], #[f3One, f3One, f3Two, f3Two], #[f3One, f3Two, f3Two, f3One]]
def mat_F3_V4_A (i j : Fin 4) : F3 := (mat_F3_V4_A_arr.getD i.val #[]).getD j.val f3Zero

private def mat_F3_V4_C_arr : Array (Array F3) := #[#[f3One, f3One, f3One, f3One], #[f3One, f3Two, f3One, f3Two], #[f3One, f3One, f3Two, f3Two], #[f3One, f3Two, f3Two, f3One]]
def mat_F3_V4_C (i j : Fin 4) : F3 := (mat_F3_V4_C_arr.getD i.val #[]).getD j.val f3Zero

private def m1_F3_V4_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One]],
  #[#[f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One]],
  #[#[f3One, f3One, f3Two, f3Two], #[f3One, f3One, f3Two, f3Two], #[f3Two, f3Two, f3One, f3One], #[f3Two, f3Two, f3One, f3One]],
  #[#[f3One, f3Two, f3Two, f3One], #[f3Two, f3One, f3One, f3Two], #[f3Two, f3One, f3One, f3Two], #[f3One, f3Two, f3Two, f3One]]
]
private def m1_F3_V4 (i j k : Fin 4) : F3 := ((m1_F3_V4_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private def m2_F3_V4_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3One, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3One, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3Two, f3One]]
]
private def m2_F3_V4 (i j k : Fin 4) : F3 := ((m2_F3_V4_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private theorem step1_F3_V4 : ∀ (i' j k : Fin 4), sumF3 (List.finRange 4) (fun i => f3Mul (mat_F3_V4_A i' i) (GroupV4F3 i j k)) = m1_F3_V4 i' j k := by decide
private theorem step2_F3_V4 : ∀ (i' j' k : Fin 4), sumF3 (List.finRange 4) (fun j => f3Mul (mat_F3_V4_A j' j) (m1_F3_V4 i' j k)) = m2_F3_V4 i' j' k := by decide
private theorem step3_F3_V4 : ∀ (i' j' k' : Fin 4), sumF3 (List.finRange 4) (fun k => f3Mul (mat_F3_V4_C k' k) (m2_F3_V4 i' j' k)) = (Unit4F3) i' j' k' := by decide
theorem tensor_iso_F3_V4 : ∀ (i' j' k' : Fin 4), transformTensorF3 (GroupV4F3) mat_F3_V4_A mat_F3_V4_A mat_F3_V4_C i' j' k' = (Unit4F3) i' j' k' :=
  transformTensorF3_of_steps step1_F3_V4 step2_F3_V4 step3_F3_V4
private def mat_F3_C23_A_arr : Array (Array F3) := #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two], #[f3Two, f3One, f3One, f3Two, f3One, f3Two, f3Two, f3One]]
def mat_F3_C23_A (i j : Fin 8) : F3 := (mat_F3_C23_A_arr.getD i.val #[]).getD j.val f3Zero

private def mat_F3_C23_C_arr : Array (Array F3) := #[#[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two], #[f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3One, f3Two, f3Two, f3One, f3Two, f3One, f3One, f3Two]]
def mat_F3_C23_C (i j : Fin 8) : F3 := (mat_F3_C23_C_arr.getD i.val #[]).getD j.val f3Zero

private def m1_F3_C23_arr : Array (Array (Array F3)) := #[
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two]],
  #[#[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two], #[f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two], #[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two], #[f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two]],
  #[#[f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two], #[f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two], #[f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two], #[f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two]],
  #[#[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two], #[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two], #[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two]],
  #[#[f3Two, f3One, f3One, f3Two, f3One, f3Two, f3Two, f3One], #[f3One, f3Two, f3Two, f3One, f3Two, f3One, f3One, f3Two], #[f3One, f3Two, f3Two, f3One, f3Two, f3One, f3One, f3Two], #[f3Two, f3One, f3One, f3Two, f3One, f3Two, f3Two, f3One], #[f3One, f3Two, f3Two, f3One, f3Two, f3One, f3One, f3Two], #[f3Two, f3One, f3One, f3Two, f3One, f3Two, f3Two, f3One], #[f3Two, f3One, f3One, f3Two, f3One, f3Two, f3Two, f3One], #[f3One, f3Two, f3Two, f3One, f3Two, f3One, f3One, f3Two]]
]
private def m1_F3_C23 (i j k : Fin 8) : F3 := ((m1_F3_C23_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private def m2_F3_C23_arr : Array (Array (Array F3)) := #[
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3One, f3Two, f3One, f3Two, f3Two, f3One]]
]
private def m2_F3_C23 (i j k : Fin 8) : F3 := ((m2_F3_C23_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private theorem step1_F3_C23 : ∀ (i' j k : Fin 8), sumF3 (List.finRange 8) (fun i => f3Mul (mat_F3_C23_A i' i) (GroupC2_3F3 i j k)) = m1_F3_C23 i' j k := by decide
private theorem step2_F3_C23 : ∀ (i' j' k : Fin 8), sumF3 (List.finRange 8) (fun j => f3Mul (mat_F3_C23_A j' j) (m1_F3_C23 i' j k)) = m2_F3_C23 i' j' k := by decide
private theorem step3_F3_C23 : ∀ (i' j' k' : Fin 8), sumF3 (List.finRange 8) (fun k => f3Mul (mat_F3_C23_C k' k) (m2_F3_C23 i' j' k)) = (DirectSumF3 Unit4F3 Unit4F3) i' j' k' := by decide
theorem tensor_iso_F3_C23 : ∀ (i' j' k' : Fin 8), transformTensorF3 (GroupC2_3F3) mat_F3_C23_A mat_F3_C23_A mat_F3_C23_C i' j' k' = (DirectSumF3 Unit4F3 Unit4F3) i' j' k' :=
  transformTensorF3_of_steps step1_F3_C23 step2_F3_C23 step3_F3_C23
private def mat_F3_C4C2_A_arr : Array (Array F3) := #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two]]
def mat_F3_C4C2_A (i j : Fin 8) : F3 := (mat_F3_C4C2_A_arr.getD i.val #[]).getD j.val f3Zero

private def mat_F3_C4C2_C_arr : Array (Array F3) := #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One]]
def mat_F3_C4C2_C (i j : Fin 8) : F3 := (mat_F3_C4C2_C_arr.getD i.val #[]).getD j.val f3Zero

private def m1_F3_C4C2_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One]],
  #[#[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero]],
  #[#[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One]],
  #[#[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two]]
]
private def m1_F3_C4C2 (i j k : Fin 8) : F3 := ((m1_F3_C4C2_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private def m2_F3_C4C2_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two]]
]
private def m2_F3_C4C2 (i j k : Fin 8) : F3 := ((m2_F3_C4C2_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private theorem step1_F3_C4C2 : ∀ (i' j k : Fin 8), sumF3 (List.finRange 8) (fun i => f3Mul (mat_F3_C4C2_A i' i) (GroupC4xC2F3 i j k)) = m1_F3_C4C2 i' j k := by decide
private theorem step2_F3_C4C2 : ∀ (i' j' k : Fin 8), sumF3 (List.finRange 8) (fun j => f3Mul (mat_F3_C4C2_A j' j) (m1_F3_C4C2 i' j k)) = m2_F3_C4C2 i' j' k := by decide
private theorem step3_F3_C4C2 : ∀ (i' j' k' : Fin 8), sumF3 (List.finRange 8) (fun k => f3Mul (mat_F3_C4C2_C k' k) (m2_F3_C4C2 i' j' k)) = (DirectSumF3 (DirectSumF3 F9Tensor F9Tensor) Unit4F3) i' j' k' := by decide
theorem tensor_iso_F3_C4C2 : ∀ (i' j' k' : Fin 8), transformTensorF3 (GroupC4xC2F3) mat_F3_C4C2_A mat_F3_C4C2_A mat_F3_C4C2_C i' j' k' = (DirectSumF3 (DirectSumF3 F9Tensor F9Tensor) Unit4F3) i' j' k' :=
  transformTensorF3_of_steps step1_F3_C4C2 step2_F3_C4C2 step3_F3_C4C2
private def mat_F3_D4_A_arr : Array (Array F3) := #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two]]
def mat_F3_D4_A (i j : Fin 8) : F3 := (mat_F3_D4_A_arr.getD i.val #[]).getD j.val f3Zero

private def mat_F3_D4_C_arr : Array (Array F3) := #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One]]
def mat_F3_D4_C (i j : Fin 8) : F3 := (mat_F3_D4_C_arr.getD i.val #[]).getD j.val f3Zero

private def m1_F3_D4_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One]],
  #[#[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero]],
  #[#[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero]],
  #[#[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3One, f3Zero, f3Two], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two]]
]
private def m1_F3_D4 (i j k : Fin 8) : F3 := ((m1_F3_D4_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private def m2_F3_D4_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero], #[f3Zero, f3Two, f3Zero, f3One, f3Zero, f3Two, f3Zero, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One], #[f3One, f3Zero, f3Two, f3Zero, f3Two, f3Zero, f3One, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3One, f3One, f3Two, f3One, f3Two]]
]
private def m2_F3_D4 (i j k : Fin 8) : F3 := ((m2_F3_D4_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private theorem step1_F3_D4 : ∀ (i' j k : Fin 8), sumF3 (List.finRange 8) (fun i => f3Mul (mat_F3_D4_A i' i) (GroupD4F3 i j k)) = m1_F3_D4 i' j k := by decide
private theorem step2_F3_D4 : ∀ (i' j' k : Fin 8), sumF3 (List.finRange 8) (fun j => f3Mul (mat_F3_D4_A j' j) (m1_F3_D4 i' j k)) = m2_F3_D4 i' j' k := by decide
private theorem step3_F3_D4 : ∀ (i' j' k' : Fin 8), sumF3 (List.finRange 8) (fun k => f3Mul (mat_F3_D4_C k' k) (m2_F3_D4 i' j' k)) = (DirectSumF3 (MatMulF3 2 2 2) Unit4F3) i' j' k' := by decide
theorem tensor_iso_F3_D4 : ∀ (i' j' k' : Fin 8), transformTensorF3 (GroupD4F3) mat_F3_D4_A mat_F3_D4_A mat_F3_D4_C i' j' k' = (DirectSumF3 (MatMulF3 2 2 2) Unit4F3) i' j' k' :=
  transformTensorF3_of_steps step1_F3_D4 step2_F3_D4 step3_F3_D4
private def mat_F3_Q8_A_arr : Array (Array F3) := #[#[f3One, f3Two, f3Two, f3One, f3Zero, f3Zero, f3One, f3Two], #[f3Zero, f3Zero, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3Zero, f3Zero, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Two, f3One], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two]]
def mat_F3_Q8_A (i j : Fin 8) : F3 := (mat_F3_Q8_A_arr.getD i.val #[]).getD j.val f3Zero

private def mat_F3_Q8_C_arr : Array (Array F3) := #[#[f3One, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Two, f3One], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Zero, f3Zero, f3One, f3Two, f3Two, f3One, f3One, f3Two], #[f3One, f3Two, f3Two, f3One, f3Zero, f3Zero, f3One, f3Two], #[f3One, f3One, f3One, f3One, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3One, f3One]]
def mat_F3_Q8_C (i j : Fin 8) : F3 := (mat_F3_Q8_C_arr.getD i.val #[]).getD j.val f3Zero

private def m1_F3_Q8_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Two, f3Two, f3One, f3Zero, f3Zero, f3One, f3Two], #[f3Two, f3One, f3One, f3Two, f3Zero, f3Zero, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3Zero, f3Zero, f3One, f3Two, f3Two, f3One, f3One, f3Two], #[f3Two, f3One, f3Zero, f3Zero, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3Zero, f3Zero, f3Two, f3One, f3Two, f3One]],
  #[#[f3Zero, f3Zero, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3Zero, f3Zero, f3One, f3Two, f3Two, f3One, f3One, f3Two], #[f3One, f3Two, f3Zero, f3Zero, f3Two, f3One, f3Two, f3One], #[f3Two, f3One, f3Zero, f3Zero, f3One, f3Two, f3One, f3Two], #[f3Two, f3One, f3One, f3Two, f3Zero, f3Zero, f3Two, f3One], #[f3One, f3Two, f3Two, f3One, f3Zero, f3Zero, f3One, f3Two], #[f3One, f3Two, f3One, f3Two, f3One, f3Two, f3Zero, f3Zero], #[f3Two, f3One, f3Two, f3One, f3Two, f3One, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3One, f3Two, f3Zero, f3Zero, f3Two, f3One, f3One, f3Two], #[f3Two, f3One, f3Zero, f3Zero, f3One, f3Two, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3Zero, f3Zero, f3One, f3Two], #[f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Zero, f3Zero], #[f3Two, f3One, f3One, f3Two, f3Two, f3One, f3Zero, f3Zero]],
  #[#[f3One, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Two, f3One], #[f3Two, f3One, f3Two, f3One, f3Zero, f3Zero, f3One, f3Two], #[f3Two, f3One, f3One, f3Two, f3Two, f3One, f3Zero, f3Zero], #[f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Zero, f3Zero], #[f3Zero, f3Zero, f3One, f3Two, f3One, f3Two, f3One, f3Two], #[f3Zero, f3Zero, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3Zero, f3Zero, f3Two, f3One, f3One, f3Two], #[f3Two, f3One, f3Zero, f3Zero, f3One, f3Two, f3Two, f3One]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two], #[f3One, f3One, f3One, f3One, f3Two, f3Two, f3Two, f3Two]],
  #[#[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two], #[f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two], #[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two], #[f3One, f3One, f3Two, f3Two, f3One, f3One, f3Two, f3Two]],
  #[#[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two], #[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3One, f3One, f3Two, f3Two, f3Two, f3Two, f3One, f3One], #[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two], #[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two]]
]
private def m1_F3_Q8 (i j k : Fin 8) : F3 := ((m1_F3_Q8_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private def m2_F3_Q8_arr : Array (Array (Array F3)) := #[
  #[#[f3One, f3Two, f3Two, f3One, f3Zero, f3Zero, f3One, f3Two], #[f3Zero, f3Zero, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3One, f3Two, f3Two, f3One, f3Zero, f3Zero, f3One, f3Two], #[f3Zero, f3Zero, f3Two, f3One, f3One, f3Two, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Two, f3One, f3Two, f3One, f3Two, f3One], #[f3One, f3Two, f3One, f3Two, f3Zero, f3Zero, f3Two, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two, f3Two], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3Two, f3Two, f3One, f3One, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3One, f3One, f3Two, f3Two, f3One, f3One], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero]],
  #[#[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero, f3Zero], #[f3Two, f3Two, f3One, f3One, f3One, f3One, f3Two, f3Two]]
]
private def m2_F3_Q8 (i j k : Fin 8) : F3 := ((m2_F3_Q8_arr.getD i.val #[]).getD j.val #[]).getD k.val f3Zero
private theorem step1_F3_Q8 : ∀ (i' j k : Fin 8), sumF3 (List.finRange 8) (fun i => f3Mul (mat_F3_Q8_A i' i) (GroupQ8F3 i j k)) = m1_F3_Q8 i' j k := by decide
private theorem step2_F3_Q8 : ∀ (i' j' k : Fin 8), sumF3 (List.finRange 8) (fun j => f3Mul (mat_F3_Q8_A j' j) (m1_F3_Q8 i' j k)) = m2_F3_Q8 i' j' k := by decide
private theorem step3_F3_Q8 : ∀ (i' j' k' : Fin 8), sumF3 (List.finRange 8) (fun k => f3Mul (mat_F3_Q8_C k' k) (m2_F3_Q8 i' j' k)) = (DirectSumF3 (MatMulF3 2 2 2) Unit4F3) i' j' k' := by decide
theorem tensor_iso_F3_Q8 : ∀ (i' j' k' : Fin 8), transformTensorF3 (GroupQ8F3) mat_F3_Q8_A mat_F3_Q8_A mat_F3_Q8_C i' j' k' = (DirectSumF3 (MatMulF3 2 2 2) Unit4F3) i' j' k' :=
  transformTensorF3_of_steps step1_F3_Q8 step2_F3_Q8 step3_F3_Q8
private def mat_F2_S3_A_arr : Array (Array Bool) := #[#[true, true, false, false, true, true], #[false, true, true, true, false, true], #[false, true, true, true, true, false], #[true, false, true, false, true, true], #[true, true, true, false, false, false], #[true, true, true, true, true, true]]
def mat_F2_S3_A (i j : Fin 6) : Bool := (mat_F2_S3_A_arr.getD i.val #[]).getD j.val false

private def mat_F2_S3_C_arr : Array (Array Bool) := #[#[true, false, true, false, true, true], #[false, true, true, true, true, false], #[false, true, true, true, false, true], #[true, true, false, false, true, true], #[true, true, true, true, true, true], #[false, false, false, true, true, true]]
def mat_F2_S3_C (i j : Fin 6) : Bool := (mat_F2_S3_C_arr.getD i.val #[]).getD j.val false

private def m1_F2_S3_arr : Array (Array (Array Bool)) := #[
  #[#[true, true, false, false, true, true], #[false, true, true, true, false, true], #[true, false, true, true, true, false], #[false, true, true, true, false, true], #[true, false, true, true, true, false], #[true, true, false, false, true, true]],
  #[#[false, true, true, true, false, true], #[true, false, true, true, true, false], #[true, true, false, false, true, true], #[true, true, false, false, true, true], #[false, true, true, true, false, true], #[true, false, true, true, true, false]],
  #[#[false, true, true, true, true, false], #[true, false, true, false, true, true], #[true, true, false, true, false, true], #[true, false, true, false, true, true], #[true, true, false, true, false, true], #[false, true, true, true, true, false]],
  #[#[true, false, true, false, true, true], #[true, true, false, true, false, true], #[false, true, true, true, true, false], #[false, true, true, true, true, false], #[true, false, true, false, true, true], #[true, true, false, true, false, true]],
  #[#[true, true, true, false, false, false], #[true, true, true, false, false, false], #[true, true, true, false, false, false], #[false, false, false, true, true, true], #[false, false, false, true, true, true], #[false, false, false, true, true, true]],
  #[#[true, true, true, true, true, true], #[true, true, true, true, true, true], #[true, true, true, true, true, true], #[true, true, true, true, true, true], #[true, true, true, true, true, true], #[true, true, true, true, true, true]]
]
private def m1_F2_S3 (i j k : Fin 6) : Bool := ((m1_F2_S3_arr.getD i.val #[]).getD j.val #[]).getD k.val false
private def m2_F2_S3_arr : Array (Array (Array Bool)) := #[
  #[#[true, true, false, false, true, true], #[false, true, true, true, false, true], #[false, false, false, false, false, false], #[false, false, false, false, false, false], #[false, false, false, false, false, false], #[false, false, false, false, false, false]],
  #[#[false, false, false, false, false, false], #[false, false, false, false, false, false], #[true, true, false, false, true, true], #[false, true, true, true, false, true], #[false, false, false, false, false, false], #[false, false, false, false, false, false]],
  #[#[false, true, true, true, true, false], #[true, false, true, false, true, true], #[false, false, false, false, false, false], #[false, false, false, false, false, false], #[false, false, false, false, false, false], #[false, false, false, false, false, false]],
  #[#[false, false, false, false, false, false], #[false, false, false, false, false, false], #[false, true, true, true, true, false], #[true, false, true, false, true, true], #[false, false, false, false, false, false], #[false, false, false, false, false, false]],
  #[#[false, false, false, false, false, false], #[false, false, false, false, false, false], #[false, false, false, false, false, false], #[false, false, false, false, false, false], #[true, true, true, false, false, false], #[true, true, true, true, true, true]],
  #[#[false, false, false, false, false, false], #[false, false, false, false, false, false], #[false, false, false, false, false, false], #[false, false, false, false, false, false], #[true, true, true, true, true, true], #[false, false, false, false, false, false]]
]
private def m2_F2_S3 (i j k : Fin 6) : Bool := ((m2_F2_S3_arr.getD i.val #[]).getD j.val #[]).getD k.val false
private theorem step1_F2_S3 : ∀ (i' j k : Fin 6), lx (List.finRange 6) (fun i => mat_F2_S3_A i' i && (GroupS3F2 i j k)) = m1_F2_S3 i' j k := by decide
private theorem step2_F2_S3 : ∀ (i' j' k : Fin 6), lx (List.finRange 6) (fun j => mat_F2_S3_A j' j && m1_F2_S3 i' j k) = m2_F2_S3 i' j' k := by decide
private theorem step3_F2_S3 : ∀ (i' j' k' : Fin 6), lx (List.finRange 6) (fun k => mat_F2_S3_C k' k && m2_F2_S3 i' j' k) = (DirectSumF2 (MatMulF2 2 2 2) (PolyTruncF2 2)) i' j' k' := by decide
theorem tensor_iso_F2_S3 : ∀ (i' j' k' : Fin 6), transformTensor (GroupS3F2) mat_F2_S3_A mat_F2_S3_A mat_F2_S3_C i' j' k' = (DirectSumF2 (MatMulF2 2 2 2) (PolyTruncF2 2)) i' j' k' :=
  transformTensor_of_steps step1_F2_S3 step2_F2_S3 step3_F2_S3

theorem F3_Group_V4_ge_4 {r : Nat} {u v w : Fin r → Fin 4 → F3}
    (h : IsScheme3F3 GroupV4F3 r u v w) : 4 ≤ r := by
  have htr := IsScheme3F3_transform h mat_F3_V4_A mat_F3_V4_A mat_F3_V4_C
  have hds : IsScheme3F3 Unit4F3 r
      (fun t => matVecF3 mat_F3_V4_A (u t)) (fun t => matVecF3 mat_F3_V4_A (v t)) (fun t => matVecF3 mat_F3_V4_C (w t)) := by
    intro i j k; rw [← tensor_iso_F3_V4 i j k]; exact htr i j k
  obtain ⟨h1, u1, v1, w1, hs1⟩ := F3_direct_sum_unit_rank_drop hds
  obtain ⟨h2, u2, v2, w2, hs2⟩ := F3_direct_sum_unit_rank_drop hs1
  obtain ⟨h3, u3, v3, w3, hs3⟩ := F3_direct_sum_unit_rank_drop hs2
  have h4 := F3_unit_ge_1 hs3; omega

private def u_F3_Group_V4_codes : List Nat := [40, 70, 76, 52]
private def v_F3_Group_V4_codes : List Nat := [40, 70, 76, 52]
private def w_F3_Group_V4_codes : List Nat := [40, 70, 76, 52]
def u_F3_Group_V4 (t : Fin 4) (i : Fin 4) : F3 := tritVec u_F3_Group_V4_codes t.val i
def v_F3_Group_V4 (t : Fin 4) (j : Fin 4) : F3 := tritVec v_F3_Group_V4_codes t.val j
def w_F3_Group_V4 (t : Fin 4) (k : Fin 4) : F3 := tritVec w_F3_Group_V4_codes t.val k
theorem F3_Group_V4_r4_valid : IsScheme3F3 (GroupV4F3) 4 u_F3_Group_V4 v_F3_Group_V4 w_F3_Group_V4 := by
  intro i j k; revert i j k; decide
def w_F3_Group_V4_bad (t : Fin 4) (k : Fin 4) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (w_F3_Group_V4 t k) f3One else w_F3_Group_V4 t k
theorem F3_Group_V4_r4_corrupted_fails : ¬ IsScheme3F3 (GroupV4F3) 4 u_F3_Group_V4 v_F3_Group_V4 w_F3_Group_V4_bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  revert hce; decide

theorem F3_Group_V4_exact_4 :
    (∀ r < 4, ¬ ∃ u v w, IsScheme3F3 GroupV4F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 GroupV4F3 4 u v w) :=
  ⟨fun _ hr ⟨_, _, _, h⟩ => by have := F3_Group_V4_ge_4 h; omega, ⟨u_F3_Group_V4, v_F3_Group_V4, w_F3_Group_V4, F3_Group_V4_r4_valid⟩⟩

theorem F3_Group_C2_3_ge_8 {r : Nat} {u v w : Fin r → Fin 8 → F3}
    (h : IsScheme3F3 GroupC2_3F3 r u v w) : 8 ≤ r := by
  have htr := IsScheme3F3_transform h mat_F3_C23_A mat_F3_C23_A mat_F3_C23_C
  have hds : IsScheme3F3 (DirectSumF3 Unit4F3 Unit4F3) r
      (fun t => matVecF3 mat_F3_C23_A (u t)) (fun t => matVecF3 mat_F3_C23_A (v t)) (fun t => matVecF3 mat_F3_C23_C (w t)) := by
    intro i j k; rw [← tensor_iso_F3_C23 i j k]; exact htr i j k
  obtain ⟨h4, u4, v4, w4, hs4⟩ := F3_direct_sum_unit4_drop hds
  obtain ⟨h1, u1, v1, w1, hs1⟩ := F3_direct_sum_unit_rank_drop hs4
  obtain ⟨h2, u2, v2, w2, hs2⟩ := F3_direct_sum_unit_rank_drop hs1
  obtain ⟨h3, u3, v3, w3, hs3⟩ := F3_direct_sum_unit_rank_drop hs2
  have h0 := F3_unit_ge_1 hs3; omega

private def u_F3_Group_C2_3_codes : List Nat := [3280, 5740, 6232, 4264, 6520, 4120, 3640, 5560]
private def v_F3_Group_C2_3_codes : List Nat := [3280, 5740, 6232, 4264, 6520, 4120, 3640, 5560]
private def w_F3_Group_C2_3_codes : List Nat := [6560, 4100, 3608, 5576, 3320, 5720, 6200, 4280]
def u_F3_Group_C2_3 (t : Fin 8) (i : Fin 8) : F3 := tritVec u_F3_Group_C2_3_codes t.val i
def v_F3_Group_C2_3 (t : Fin 8) (j : Fin 8) : F3 := tritVec v_F3_Group_C2_3_codes t.val j
def w_F3_Group_C2_3 (t : Fin 8) (k : Fin 8) : F3 := tritVec w_F3_Group_C2_3_codes t.val k
theorem F3_Group_C2_3_r8_valid : IsScheme3F3 (GroupC2_3F3) 8 u_F3_Group_C2_3 v_F3_Group_C2_3 w_F3_Group_C2_3 := by
  intro i j k; revert i j k; decide
def w_F3_Group_C2_3_bad (t : Fin 8) (k : Fin 8) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (w_F3_Group_C2_3 t k) f3One else w_F3_Group_C2_3 t k
theorem F3_Group_C2_3_r8_corrupted_fails : ¬ IsScheme3F3 (GroupC2_3F3) 8 u_F3_Group_C2_3 v_F3_Group_C2_3 w_F3_Group_C2_3_bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  revert hce; decide

theorem F3_Group_C2_3_exact_8 :
    (∀ r < 8, ¬ ∃ u v w, IsScheme3F3 GroupC2_3F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 GroupC2_3F3 8 u v w) :=
  ⟨fun _ hr ⟨_, _, _, h⟩ => by have := F3_Group_C2_3_ge_8 h; omega, ⟨u_F3_Group_C2_3, v_F3_Group_C2_3, w_F3_Group_C2_3, F3_Group_C2_3_r8_valid⟩⟩

theorem F3_Group_C4xC2_ge_10 {r : Nat} {u v w : Fin r → Fin 8 → F3}
    (h : IsScheme3F3 GroupC4xC2F3 r u v w) : 10 ≤ r := by
  have htr := IsScheme3F3_transform h mat_F3_C4C2_A mat_F3_C4C2_A mat_F3_C4C2_C
  have hds : IsScheme3F3 (DirectSumF3 (DirectSumF3 F9Tensor F9Tensor) Unit4F3) r
      (fun t => matVecF3 mat_F3_C4C2_A (u t)) (fun t => matVecF3 mat_F3_C4C2_A (v t)) (fun t => matVecF3 mat_F3_C4C2_C (w t)) := by
    intro i j k; rw [← tensor_iso_F3_C4C2 i j k]; exact htr i j k
  obtain ⟨h4, u4, v4, w4, hs4⟩ := F3_direct_sum_unit4_drop hds
  obtain ⟨h3, r1, hr1, u1, v1, w1, hs1⟩ := F3_direct_sum_F9_add3 hs4
  have hbase : 3 ≤ r1 := by
    apply Classical.byContradiction; intro hlt; exact F9_no_scheme_le2 (by omega) hs1
  omega

private def u_F3_Group_C4xC2_codes : List Nat := [1558, 4674, 6232, 910, 2730, 3640, 3280, 5740, 6520, 4120]
private def v_F3_Group_C4xC2_codes : List Nat := [1558, 4674, 6232, 910, 2730, 3640, 3280, 5740, 6520, 4120]
private def w_F3_Group_C4xC2_codes : List Nat := [4264, 3608, 4674, 5560, 6200, 2730, 6560, 4100, 3320, 5720]
def u_F3_Group_C4xC2 (t : Fin 10) (i : Fin 8) : F3 := tritVec u_F3_Group_C4xC2_codes t.val i
def v_F3_Group_C4xC2 (t : Fin 10) (j : Fin 8) : F3 := tritVec v_F3_Group_C4xC2_codes t.val j
def w_F3_Group_C4xC2 (t : Fin 10) (k : Fin 8) : F3 := tritVec w_F3_Group_C4xC2_codes t.val k
theorem F3_Group_C4xC2_r10_valid : IsScheme3F3 (GroupC4xC2F3) 10 u_F3_Group_C4xC2 v_F3_Group_C4xC2 w_F3_Group_C4xC2 := by
  intro i j k; revert i j k; decide
def w_F3_Group_C4xC2_bad (t : Fin 10) (k : Fin 8) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (w_F3_Group_C4xC2 t k) f3One else w_F3_Group_C4xC2 t k
theorem F3_Group_C4xC2_r10_corrupted_fails : ¬ IsScheme3F3 (GroupC4xC2F3) 10 u_F3_Group_C4xC2 v_F3_Group_C4xC2 w_F3_Group_C4xC2_bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  revert hce; decide

theorem F3_Group_C4xC2_exact_10 :
    (∀ r < 10, ¬ ∃ u v w, IsScheme3F3 GroupC4xC2F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 GroupC4xC2F3 10 u v w) :=
  ⟨fun _ hr ⟨_, _, _, h⟩ => by have := F3_Group_C4xC2_ge_10 h; omega, ⟨u_F3_Group_C4xC2, v_F3_Group_C4xC2, w_F3_Group_C4xC2, F3_Group_C4xC2_r10_valid⟩⟩

private theorem F3_MatMul222_ge_7 {r : Nat} {u v w : Fin r → Fin 4 → F3}
    (h : IsScheme3F3 (MatMulF3 2 2 2) r u v w) : 7 ≤ r := by
  apply Classical.byContradiction; intro hlt
  have h6 : ∃ u' v' w', IsScheme3F3 (MatMulF3 2 2 2) 6 u' v' w' := by
    refine ⟨fun t i => if ht : t.val < r then u ⟨t.val, ht⟩ i else f3Zero,
            fun t j => if ht : t.val < r then v ⟨t.val, ht⟩ j else f3Zero,
            fun t k => if ht : t.val < r then w ⟨t.val, ht⟩ k else f3Zero, ?_⟩
    intro i j k
    rw [← h i j k]
    have hsplit : ∀ (m r0 : Nat) (hm : r0 ≤ m) (g : Fin m → F3),
        (∀ t : Fin m, r0 ≤ t.val → g t = f3Zero) →
        sumF3 (List.finRange m) g = sumF3 (List.finRange r0) (fun t => g ⟨t.val, by omega⟩) := by
      intro m
      induction m with
      | zero =>
        intro r0 hm _ _
        have hr0 : r0 = 0 := by omega
        subst hr0; rfl
      | succ m' ih =>
        intro r0 hm g hg
        by_cases hrm : r0 = m' + 1
        · subst hrm; rfl
        · have hrm' : r0 ≤ m' := by omega
          have hfin : List.finRange (m' + 1) =
              (List.finRange m').map (fun x : Fin m' => (⟨x.val, by omega⟩ : Fin (m' + 1))) ++ [⟨m', by omega⟩] := by
            rw [List.finRange_succ_last]; rfl
          have happ : ∀ (l1 l2 : List (Fin (m' + 1))), sumF3 (l1 ++ l2) g = f3Add (sumF3 l1 g) (sumF3 l2 g) := by
            intro l1 l2; induction l1 with
            | nil => change sumF3 l2 g = f3Add f3Zero (sumF3 l2 g); exact (f3Add_zero_left _).symm
            | cons a t ihl => simp only [List.cons_append, sumF3, ihl, f3Add_assoc]
          have hmap : ∀ (l : List (Fin m')), sumF3 (l.map (fun x : Fin m' => (⟨x.val, by omega⟩ : Fin (m' + 1)))) g =
              sumF3 l (fun x => g ⟨x.val, by omega⟩) := by
            intro l; induction l with
            | nil => rfl
            | cons a t ihl => simp only [List.map_cons, sumF3, ihl]
          rw [hfin, happ, hmap, sumF3_singleton', hg ⟨m', by omega⟩ (by omega), f3Add_zero_right]
          exact ih r0 hrm' (fun x => g ⟨x.val, by omega⟩) (fun t ht => hg ⟨t.val, by omega⟩ ht)
    rw [hsplit 6 r (by omega) _ (fun t ht => by
      have hnt : ¬ (t.val < r) := by omega
      simp [hnt, f3Mul_zero_left])]
    apply sumF3_congr; intro t _; simp [t.isLt]
  obtain ⟨u', v', w', h6'⟩ := h6
  exact MatMulKernel.F3_MatMul222_no_scheme_6 u' v' w' h6'

theorem F3_Group_D4_ge_11 {r : Nat} {u v w : Fin r → Fin 8 → F3}
    (h : IsScheme3F3 GroupD4F3 r u v w) : 11 ≤ r := by
  have htr := IsScheme3F3_transform h mat_F3_D4_A mat_F3_D4_A mat_F3_D4_C
  have hds : IsScheme3F3 (DirectSumF3 (MatMulF3 2 2 2) Unit4F3) r
      (fun t => matVecF3 mat_F3_D4_A (u t)) (fun t => matVecF3 mat_F3_D4_A (v t)) (fun t => matVecF3 mat_F3_D4_C (w t)) := by
    intro i j k; rw [← tensor_iso_F3_D4 i j k]; exact htr i j k
  obtain ⟨h4, u4, v4, w4, hs4⟩ := F3_direct_sum_unit4_drop hds
  have h7 := F3_MatMul222_ge_7 hs4; omega

private def u_F3_Group_D4_codes : List Nat := [11, 3640, 1558, 910, 4264, 3632, 4256, 3280, 5740, 6520, 4120]
private def v_F3_Group_D4_codes : List Nat := [11, 1558, 4256, 3632, 910, 4264, 3640, 3280, 5740, 6520, 4120]
private def w_F3_Group_D4_codes : List Nat := [11, 4280, 3616, 4288, 3608, 910, 1558, 6560, 4100, 3320, 5720]
def u_F3_Group_D4 (t : Fin 11) (i : Fin 8) : F3 := tritVec u_F3_Group_D4_codes t.val i
def v_F3_Group_D4 (t : Fin 11) (j : Fin 8) : F3 := tritVec v_F3_Group_D4_codes t.val j
def w_F3_Group_D4 (t : Fin 11) (k : Fin 8) : F3 := tritVec w_F3_Group_D4_codes t.val k
theorem F3_Group_D4_r11_valid : IsScheme3F3 (GroupD4F3) 11 u_F3_Group_D4 v_F3_Group_D4 w_F3_Group_D4 := by
  intro i j k; revert i j k; decide
def w_F3_Group_D4_bad (t : Fin 11) (k : Fin 8) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (w_F3_Group_D4 t k) f3One else w_F3_Group_D4 t k
theorem F3_Group_D4_r11_corrupted_fails : ¬ IsScheme3F3 (GroupD4F3) 11 u_F3_Group_D4 v_F3_Group_D4 w_F3_Group_D4_bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  revert hce; decide

theorem F3_Group_D4_exact_11 :
    (∀ r < 11, ¬ ∃ u v w, IsScheme3F3 GroupD4F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 GroupD4F3 11 u v w) :=
  ⟨fun _ hr ⟨_, _, _, h⟩ => by have := F3_Group_D4_ge_11 h; omega, ⟨u_F3_Group_D4, v_F3_Group_D4, w_F3_Group_D4, F3_Group_D4_r11_valid⟩⟩

theorem F3_Group_Q8_ge_11 {r : Nat} {u v w : Fin r → Fin 8 → F3}
    (h : IsScheme3F3 GroupQ8F3 r u v w) : 11 ≤ r := by
  have htr := IsScheme3F3_transform h mat_F3_Q8_A mat_F3_Q8_A mat_F3_Q8_C
  have hds : IsScheme3F3 (DirectSumF3 (MatMulF3 2 2 2) Unit4F3) r
      (fun t => matVecF3 mat_F3_Q8_A (u t)) (fun t => matVecF3 mat_F3_Q8_A (v t)) (fun t => matVecF3 mat_F3_Q8_C (w t)) := by
    intro i j k; rw [← tensor_iso_F3_Q8 i j k]; exact htr i j k
  obtain ⟨h4, u4, v4, w4, hs4⟩ := F3_direct_sum_unit4_drop hds
  have h7 := F3_MatMul222_ge_7 hs4; omega

private def u_F3_Group_Q8_codes : List Nat := [5, 4057, 3715, 5155, 619, 4055, 617, 3280, 6520, 6232, 3640]
private def v_F3_Group_Q8_codes : List Nat := [5, 3715, 617, 4055, 5155, 619, 4057, 3280, 6520, 6232, 3640]
private def w_F3_Group_Q8_codes : List Nat := [5, 473, 5677, 475, 5675, 3715, 5155, 6560, 3320, 3608, 6200]
def u_F3_Group_Q8 (t : Fin 11) (i : Fin 8) : F3 := tritVec u_F3_Group_Q8_codes t.val i
def v_F3_Group_Q8 (t : Fin 11) (j : Fin 8) : F3 := tritVec v_F3_Group_Q8_codes t.val j
def w_F3_Group_Q8 (t : Fin 11) (k : Fin 8) : F3 := tritVec w_F3_Group_Q8_codes t.val k
theorem F3_Group_Q8_r11_valid : IsScheme3F3 (GroupQ8F3) 11 u_F3_Group_Q8 v_F3_Group_Q8 w_F3_Group_Q8 := by
  intro i j k; revert i j k; decide
def w_F3_Group_Q8_bad (t : Fin 11) (k : Fin 8) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (w_F3_Group_Q8 t k) f3One else w_F3_Group_Q8 t k
theorem F3_Group_Q8_r11_corrupted_fails : ¬ IsScheme3F3 (GroupQ8F3) 11 u_F3_Group_Q8 v_F3_Group_Q8 w_F3_Group_Q8_bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  revert hce; decide

theorem F3_Group_Q8_exact_11 :
    (∀ r < 11, ¬ ∃ u v w, IsScheme3F3 GroupQ8F3 r u v w) ∧
    (∃ u v w, IsScheme3F3 GroupQ8F3 11 u v w) :=
  ⟨fun _ hr ⟨_, _, _, h⟩ => by have := F3_Group_Q8_ge_11 h; omega, ⟨u_F3_Group_Q8, v_F3_Group_Q8, w_F3_Group_Q8, F3_Group_Q8_r11_valid⟩⟩

private theorem F2_MatMul222_ge_7 {r : Nat} {u v w : Fin r → Fin 4 → Bool}
    (h : IsScheme3 (MatMulF2 2 2 2) r u v w) : 7 ≤ r := by
  apply Classical.byContradiction; intro hlt
  have h6 : ∃ u' v' w', IsScheme3 (MatMulF2 2 2 2) 6 u' v' w' := by
    refine ⟨fun t i => if ht : t.val < r then u ⟨t.val, ht⟩ i else false,
            fun t j => if ht : t.val < r then v ⟨t.val, ht⟩ j else false,
            fun t k => if ht : t.val < r then w ⟨t.val, ht⟩ k else false, ?_⟩
    intro i j k; rw [← h i j k]
    have hsplit : ∀ (m r0 : Nat) (hm : r0 ≤ m) (g : Fin m → Bool),
        (∀ t : Fin m, r0 ≤ t.val → g t = false) →
        lx (List.finRange m) g = lx (List.finRange r0) (fun t => g ⟨t.val, by omega⟩) := by
      intro m
      induction m with
      | zero =>
        intro r0 hm _ _
        have hr0 : r0 = 0 := by omega
        subst hr0; rfl
      | succ m' ih =>
        intro r0 hm g hg
        by_cases hrm : r0 = m' + 1
        · subst hrm; rfl
        · have hrm' : r0 ≤ m' := by omega
          have hfin : List.finRange (m' + 1) =
              (List.finRange m').map (fun x : Fin m' => (⟨x.val, by omega⟩ : Fin (m' + 1))) ++ [⟨m', by omega⟩] := by
            rw [List.finRange_succ_last]; rfl
          have happ : ∀ (l1 l2 : List (Fin (m' + 1))), lx (l1 ++ l2) g = (lx l1 g ^^ lx l2 g) := by
            intro l1 l2; induction l1 with
            | nil => simp [lx]
            | cons a t ihl => simp only [List.cons_append, lx, ihl, Bool.xor_assoc]
          have hmap : ∀ (l : List (Fin m')), lx (l.map (fun x : Fin m' => (⟨x.val, by omega⟩ : Fin (m' + 1)))) g =
              lx l (fun x => g ⟨x.val, by omega⟩) := by
            intro l; induction l with
            | nil => rfl
            | cons a t ihl => simp only [List.map_cons, lx, ihl]
          rw [hfin, happ, hmap]
          have hsing : lx [⟨m', by omega⟩] g = false := by
            change (g ⟨m', by omega⟩ ^^ false) = false; rw [hg ⟨m', by omega⟩ (by omega)]; rfl
          rw [hsing, Bool.xor_false]
          exact ih r0 hrm' (fun x => g ⟨x.val, by omega⟩) (fun t ht => hg ⟨t.val, by omega⟩ ht)
    rw [hsplit 6 r (by omega) _ (fun t ht => by
      have hnt : ¬ (t.val < r) := by omega
      simp [hnt])]
    apply lx_congr; intro t _; simp [t.isLt]
  obtain ⟨u', v', w', h6'⟩ := h6
  exact MatMulKernel.MatMul222_no_scheme_6 u' v' w' h6'

/-- Pure-Lean Tier-1 lower bound: `rk_{F_2}(F_2[S_3]) ≥ 10` (`F_2[S_3] ≅ M_2(F_2) ⊕ T_2` + `F2_direct_sum_T2_add3`). -/
theorem F2_Group_S3_ge_10 {r : Nat} {u v w : Fin r → Fin 6 → Bool}
    (h : IsScheme3 GroupS3F2 r u v w) : 10 ≤ r := by
  have htr := IsScheme3_transform h mat_F2_S3_A mat_F2_S3_A mat_F2_S3_C
  have hds : IsScheme3 (DirectSumF2 (MatMulF2 2 2 2) (PolyTruncF2 2)) r
      (fun t => matVec mat_F2_S3_A (u t)) (fun t => matVec mat_F2_S3_A (v t)) (fun t => matVec mat_F2_S3_C (w t)) := by
    intro i j k; rw [← tensor_iso_F2_S3 i j k]; exact htr i j k
  obtain ⟨h3, r', hr', u', v', w', hs'⟩ := F2_direct_sum_T2_add3 hds
  have h7 := F2_MatMul222_ge_7 hs'; omega

private def u_F2_Group_S3_masks : List Nat := [51, 54, 7, 27, 63, 43, 5, 63, 46, 30]
private def v_F2_Group_S3_masks : List Nat := [46, 51, 63, 45, 56, 43, 24, 63, 53, 54]
private def w_F2_Group_S3_masks : List Nat := [30, 53, 63, 29, 63, 27, 40, 56, 54, 51]
def u_F2_Group_S3 (t : Fin 10) (i : Fin 6) : Bool := bitVec u_F2_Group_S3_masks t.val i
def v_F2_Group_S3 (t : Fin 10) (j : Fin 6) : Bool := bitVec v_F2_Group_S3_masks t.val j
def w_F2_Group_S3 (t : Fin 10) (k : Fin 6) : Bool := bitVec w_F2_Group_S3_masks t.val k
theorem F2_Group_S3_r10_valid : IsScheme3 (GroupS3F2) 10 u_F2_Group_S3 v_F2_Group_S3 w_F2_Group_S3 := by
  intro i j k; revert i j k; decide
def w_F2_Group_S3_bad (t : Fin 10) (k : Fin 6) : Bool :=
  if t.val == 0 && k.val == 0 then !(w_F2_Group_S3 t k) else w_F2_Group_S3 t k
theorem F2_Group_S3_r10_corrupted_fails : ¬ IsScheme3 (GroupS3F2) 10 u_F2_Group_S3 v_F2_Group_S3 w_F2_Group_S3_bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
  revert hce; decide

/-- Exact pure-Lean Tier-1 theorem: `rk_{F_2}(F_2[S_3]) = 10`. -/
theorem F2_Group_S3_exact_10 :
    (∀ r < 10, ¬ ∃ u v w, IsScheme3 GroupS3F2 r u v w) ∧
    (∃ u v w, IsScheme3 GroupS3F2 10 u v w) :=
  ⟨fun _ hr ⟨_, _, _, h⟩ => by have := F2_Group_S3_ge_10 h; omega, ⟨u_F2_Group_S3, v_F2_Group_S3, w_F2_Group_S3, F2_Group_S3_r10_valid⟩⟩

/-! ### 7. Pure-Lean Zero-Search Exact Proof: `rk_{F_2}(F_2[V_4]) = 8` -/

private def jv4_B_tbl : Array (Array Nat) := #[#[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[1, 4, 3, 12], #[0, 0, 0, 0], #[1, 2, 5, 10], #[1, 2, 6, 9], #[0, 0, 0, 0], #[0, 0, 0, 0], #[1, 2, 9, 6], #[1, 2, 10, 5], #[0, 0, 0, 0], #[1, 4, 12, 3], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0]]
private def jv4_C_tbl : Array (Array Nat) := #[#[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[3, 12, 2, 8], #[0, 0, 0, 0], #[5, 10, 4, 8], #[9, 6, 4, 8], #[0, 0, 0, 0], #[0, 0, 0, 0], #[9, 6, 8, 4], #[5, 10, 8, 4], #[0, 0, 0, 0], #[3, 12, 8, 2], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0]]
private def v4CfgTbl : Array (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := #[(0,0,0,0,0,0,0), (6,10,12,2,8,14,4), (5,9,12,1,8,13,4), (0,0,0,0,0,0,0), (3,9,10,1,8,11,2), (0,0,0,0,0,0,0), (0,0,0,0,0,0,0), (3,5,6,8,13,14,11), (3,5,6,1,4,7,2), (0,0,0,0,0,0,0), (0,0,0,0,0,0,0), (3,9,10,4,13,14,7), (0,0,0,0,0,0,0), (5,9,12,2,11,14,7), (6,10,12,1,11,13,7), (0,0,0,0,0,0,0)]

private def jv4_B (s : Nat) (j' j : Fin 4) : Bool :=
  Nat.testBit ((jv4_B_tbl.getD s #[]).getD j'.val 0) j.val

private def jv4_C (s : Nat) (k' k : Fin 4) : Bool :=
  Nat.testBit ((jv4_C_tbl.getD s #[]).getD k'.val 0) k.val

private def v4MulMask (a b : Nat) : Nat :=
  MatMulKernel.bitsToNat (fun k : Fin 4 =>
    lx (List.finRange 4) (fun i =>
      lx (List.finRange 4) (fun j =>
        Nat.testBit a i.val && Nat.testBit b j.val && decide (v4Mul i j = k))))

private def v4PopOdd (x : Nat) : Bool :=
  Nat.testBit x 0 ^^ Nat.testBit x 1 ^^ Nat.testBit x 2 ^^ Nat.testBit x 3

private def v4IsNonSocleRad (s : Nat) : Bool :=
  s < 16 && s != 0 && s != 15 && !(v4PopOdd s)

private def v4IsUnit (u : Nat) : Bool :=
  u < 16 && v4PopOdd u

private def v4Ctot (u r : Nat) (k' k : Fin 4) : Bool :=
  let s := v4MulMask u r
  lx (List.finRange 4) (fun m => jv4_C s k' m && Nat.testBit u (v4Mul m k).val)

private theorem v4_jordan_slice0 :
    ∀ u r : Fin 16, v4IsUnit u.val = true → v4IsNonSocleRad r.val = true →
      ∀ j' k' : Fin 4,
        lx (List.finRange 4) (fun j => lx (List.finRange 4) (fun k =>
          jv4_B (v4MulMask u.val r.val) j' j && v4Ctot u.val r.val k' k &&
          lx (List.finRange 4) (fun i => Nat.testBit r.val i.val && decide (v4Mul i j = k)))) =
        MatMulKernel.jordanPencil2 2 ⟨0, by decide⟩ j' k' := by
  decide

private theorem v4_jordan_slice1 :
    ∀ u r : Fin 16, v4IsUnit u.val = true → v4IsNonSocleRad r.val = true →
      ∀ j' k' : Fin 4,
        lx (List.finRange 4) (fun j => lx (List.finRange 4) (fun k =>
          jv4_B (v4MulMask u.val r.val) j' j && v4Ctot u.val r.val k' k &&
          lx (List.finRange 4) (fun i => Nat.testBit u.val i.val && decide (v4Mul i j = k)))) =
        MatMulKernel.jordanPencil2 2 ⟨1, by decide⟩ j' k' := by
  decide

private theorem v4_rad_rank2 :
    ∀ r : Fin 16, v4IsNonSocleRad r.val = true →
      ∃ j0 j1 k0 k1 : Fin 4,
        ((lx (List.finRange 4) (fun i => Nat.testBit r.val i.val && decide (v4Mul i j0 = k0)) &&
          lx (List.finRange 4) (fun i => Nat.testBit r.val i.val && decide (v4Mul i j1 = k1))) ^^
         (lx (List.finRange 4) (fun i => Nat.testBit r.val i.val && decide (v4Mul i j0 = k1)) &&
          lx (List.finRange 4) (fun i => Nat.testBit r.val i.val && decide (v4Mul i j1 = k0)))) = true := by
  decide

/-- Any active list `A` computing `F_2[V_4]` on a non-socle radical `r` has at least `2` terms hitting `r`. -/
private theorem v4_rad_active_ge2 {r0 : Nat} {A : List (Fin r0)} {u v w : Fin r0 → Fin 4 → Bool}
    (rm : Fin 16) (hr : v4IsNonSocleRad rm.val = true)
    (hcomp : ∀ j k : Fin 4,
      lx A (fun t => dot (u t) (MatMulKernel.natToBits 4 rm.val) && v t j && w t k) =
      lx (List.finRange 4) (fun i => Nat.testBit rm.val i.val && decide (v4Mul i j = k))) :
    2 ≤ (A.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 rm.val))).length := by
  obtain ⟨j0, j1, k0, k1, hdet⟩ := v4_rad_rank2 rm hr
  let S := A.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 rm.val))
  have hS : ∀ j k : Fin 4, lx S (fun t => v t j && w t k) =
      lx (List.finRange 4) (fun i => Nat.testBit rm.val i.val && decide (v4Mul i j = k)) := by
    intro j k; rw [← hcomp j k]
    have hre : lx A (fun t => dot (u t) (MatMulKernel.natToBits 4 rm.val) && v t j && w t k) =
        lx A (fun t => dot (u t) (MatMulKernel.natToBits 4 rm.val) && (v t j && w t k)) := by
      apply lx_congr; intro t _; exact Bool.and_assoc _ _ _
    rw [hre]; exact (lx_filter A _ _).symm
  rw [← hS j0 k0, ← hS j1 k1, ← hS j0 k1, ← hS j1 k0] at hdet
  change 2 ≤ S.length
  cases hS_eq : S with
  | nil => rw [hS_eq] at hdet; simp [lx] at hdet
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hS_eq] at hdet
      simp only [lx, Bool.xor_false] at hdet
      exfalso; revert hdet
      generalize v a j0 = x0; generalize v a j1 = x1; generalize w a k0 = y0; generalize w a k1 = y1
      revert x0 x1 y0 y1; decide
    | cons _ _ => simp

/-- Any active list `A` computing `F_2[V_4]` on a unit `um` and non-socle radical `rm` has
    `|(A.filter (dot um || dot rm))| ≥ 6` (by transforming directly to `MatMulKernel.jordanPencil2 2`)! -/
private theorem v4_plane_active_ge6 {r0 : Nat} {A : List (Fin r0)} {u v w : Fin r0 → Fin 4 → Bool}
    (um rm : Fin 16) (hu : v4IsUnit um.val = true) (hr : v4IsNonSocleRad rm.val = true)
    (hcomp_r : ∀ j k : Fin 4,
      lx A (fun t => dot (u t) (MatMulKernel.natToBits 4 rm.val) && v t j && w t k) =
      lx (List.finRange 4) (fun i => Nat.testBit rm.val i.val && decide (v4Mul i j = k)))
    (hcomp_u : ∀ j k : Fin 4,
      lx A (fun t => dot (u t) (MatMulKernel.natToBits 4 um.val) && v t j && w t k) =
      lx (List.finRange 4) (fun i => Nat.testBit um.val i.val && decide (v4Mul i j = k))) :
    6 ≤ (A.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 um.val) ||
                            dot (u t) (MatMulKernel.natToBits 4 rm.val))).length := by
  let S := A.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 um.val) ||
                              dot (u t) (MatMulKernel.natToBits 4 rm.val))
  let uP : Fin S.length → Fin 2 → Bool := fun idx i =>
    if i.val == 0 then dot (u (S.get idx)) (MatMulKernel.natToBits 4 rm.val)
    else dot (u (S.get idx)) (MatMulKernel.natToBits 4 um.val)
  let vP : Fin S.length → Fin 4 → Bool := fun idx j' =>
    lx (List.finRange 4) (fun j => jv4_B (v4MulMask um.val rm.val) j' j && v (S.get idx) j)
  let wP : Fin S.length → Fin 4 → Bool := fun idx k' =>
    lx (List.finRange 4) (fun k => v4Ctot um.val rm.val k' k && w (S.get idx) k)
  have hS_scheme : IsScheme3 (MatMulKernel.jordanPencil2 2) S.length uP vP wP := by
    intro i' j' k'
    have hidx_sum : ∀ (f : Fin r0 → Bool), lx (List.finRange S.length) (fun idx => f (S.get idx)) = lx S f := by
      intro f
      calc lx (List.finRange S.length) (fun idx => f (S.get idx))
          = lx ((List.finRange S.length).map (fun idx => S.get idx)) f := (MatMulKernel.lx_map _ _ _).symm
        _ = lx S f := by rw [← MatMulKernel.list_eq_map_finRange S]
    have hterm_exp : ∀ t : Fin r0,
        ((if i'.val == 0 then dot (u t) (MatMulKernel.natToBits 4 rm.val)
          else dot (u t) (MatMulKernel.natToBits 4 um.val)) &&
         lx (List.finRange 4) (fun j => jv4_B (v4MulMask um.val rm.val) j' j && v t j) &&
         lx (List.finRange 4) (fun k => v4Ctot um.val rm.val k' k && w t k)) =
        lx (List.finRange 4) (fun j => lx (List.finRange 4) (fun k =>
          jv4_B (v4MulMask um.val rm.val) j' j && v4Ctot um.val rm.val k' k &&
          ((if i'.val == 0 then dot (u t) (MatMulKernel.natToBits 4 rm.val)
            else dot (u t) (MatMulKernel.natToBits 4 um.val)) && v t j && w t k))) := by
      intro t
      let c := if i'.val == 0 then dot (u t) (MatMulKernel.natToBits 4 rm.val)
               else dot (u t) (MatMulKernel.natToBits 4 um.val)
      change (c && lx (List.finRange 4) (fun j => jv4_B (v4MulMask um.val rm.val) j' j && v t j) &&
              lx (List.finRange 4) (fun k => v4Ctot um.val rm.val k' k && w t k)) =
             lx (List.finRange 4) (fun j => lx (List.finRange 4) (fun k =>
               jv4_B (v4MulMask um.val rm.val) j' j && v4Ctot um.val rm.val k' k && (c && v t j && w t k)))
      have h1 : ∀ j : Fin 4,
          (c && (jv4_B (v4MulMask um.val rm.val) j' j && v t j) &&
            lx (List.finRange 4) (fun k => v4Ctot um.val rm.val k' k && w t k)) =
          lx (List.finRange 4) (fun k =>
            jv4_B (v4MulMask um.val rm.val) j' j && v4Ctot um.val rm.val k' k && (c && v t j && w t k)) := by
        intro j; rw [lx_and_left]
        apply lx_congr; intro k _
        cases c <;> cases jv4_B (v4MulMask um.val rm.val) j' j <;> cases v t j <;>
        cases v4Ctot um.val rm.val k' k <;> cases w t k <;> rfl
      have h0 : (c && lx (List.finRange 4) (fun j => jv4_B (v4MulMask um.val rm.val) j' j && v t j)) =
          lx (List.finRange 4) (fun j => c && (jv4_B (v4MulMask um.val rm.val) j' j && v t j)) :=
        lx_and_left _ _ _
      rw [h0, lx_and_right]
      apply lx_congr; intro j _; exact h1 j
    change lx (List.finRange S.length) (fun idx => uP idx i' && vP idx j' && wP idx k') = _
    rw [hidx_sum (fun t =>
      (if i'.val == 0 then dot (u t) (MatMulKernel.natToBits 4 rm.val)
       else dot (u t) (MatMulKernel.natToBits 4 um.val)) &&
      lx (List.finRange 4) (fun j => jv4_B (v4MulMask um.val rm.val) j' j && v t j) &&
      lx (List.finRange 4) (fun k => v4Ctot um.val rm.val k' k && w t k))]
    simp only [hterm_exp]
    rw [lx_comm S (List.finRange 4)]
    have hsw : ∀ j : Fin 4,
        lx S (fun t => lx (List.finRange 4) (fun k =>
          jv4_B (v4MulMask um.val rm.val) j' j && v4Ctot um.val rm.val k' k &&
          ((if i'.val == 0 then dot (u t) (MatMulKernel.natToBits 4 rm.val)
            else dot (u t) (MatMulKernel.natToBits 4 um.val)) && v t j && w t k))) =
        lx (List.finRange 4) (fun k =>
          jv4_B (v4MulMask um.val rm.val) j' j && v4Ctot um.val rm.val k' k &&
          lx S (fun t =>
            (if i'.val == 0 then dot (u t) (MatMulKernel.natToBits 4 rm.val)
             else dot (u t) (MatMulKernel.natToBits 4 um.val)) && v t j && w t k)) := by
      intro j; rw [lx_comm S (List.finRange 4)]; apply lx_congr; intro k _; exact (lx_and_left _ _ _).symm
    simp only [hsw]
    have hS_eq_A : ∀ j k : Fin 4,
        lx S (fun t =>
          (if i'.val == 0 then dot (u t) (MatMulKernel.natToBits 4 rm.val)
           else dot (u t) (MatMulKernel.natToBits 4 um.val)) && v t j && w t k) =
        lx A (fun t =>
          (if i'.val == 0 then dot (u t) (MatMulKernel.natToBits 4 rm.val)
           else dot (u t) (MatMulKernel.natToBits 4 um.val)) && v t j && w t k) := by
      intro j k; dsimp only [S]; rw [← lx_filter]; apply lx_congr; intro t _
      cases hi : (i'.val == 0) <;> cases dot (u t) (MatMulKernel.natToBits 4 um.val) <;>
      cases dot (u t) (MatMulKernel.natToBits 4 rm.val) <;> simp
    simp only [hS_eq_A]
    rcases i' with ⟨iv, hiv⟩
    have hc : iv = 0 ∨ iv = 1 := by omega
    rcases hc with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, hcomp_r]
      exact v4_jordan_slice0 um rm hu hr j' k'
    · simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, hcomp_u]
      exact v4_jordan_slice1 um rm hu hr j' k'
  have hge := MatMulKernel.jordanPencil2_rank_ge 2 S.length uP vP wP hS_scheme
  omega

private def v4Dot (x y : Nat) : Bool :=
  (Nat.testBit x 0 && Nat.testBit y 0) ^^
  (Nat.testBit x 1 && Nat.testBit y 1) ^^
  (Nat.testBit x 2 && Nat.testBit y 2) ^^
  (Nat.testBit x 3 && Nat.testBit y 3)

private theorem v4Dot_eq_dot (u0 : Fin 4 → Bool) (a : Nat) :
    v4Dot (MatMulKernel.bitsToNat u0) a = dot u0 (MatMulKernel.natToBits 4 a) := by
  unfold v4Dot dot MatMulKernel.natToBits
  have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
  rw [hfr4]
  simp only [lx, Bool.xor_false, MatMulKernel.testBit_bitsToNat_lt u0 ⟨0, by decide⟩,
    MatMulKernel.testBit_bitsToNat_lt u0 ⟨1, by decide⟩,
    MatMulKernel.testBit_bitsToNat_lt u0 ⟨2, by decide⟩,
    MatMulKernel.testBit_bitsToNat_lt u0 ⟨3, by decide⟩]
  cases u0 ⟨0, by decide⟩ <;> cases u0 ⟨1, by decide⟩ <;> cases u0 ⟨2, by decide⟩ <;> cases u0 ⟨3, by decide⟩ <;>
  cases Nat.testBit a 0 <;> cases Nat.testBit a 1 <;> cases Nat.testBit a 2 <;> cases Nat.testBit a 3 <;> rfl

/-- Tabulated 256-case integer Farkas verification on `F_2[V_4] / I^2` (takes < 5 ms in kernel). -/
private theorem v4_farkas_tbl_ok :
    ∀ u0 : Fin 16, v4Dot u0.val 15 = true →
      let (r1, r2, r3, u1, u2, u3, u4) := v4CfgTbl.getD u0.val (0,0,0,0,0,0,0)
      r1 < 16 ∧ r2 < 16 ∧ r3 < 16 ∧ u1 < 16 ∧ u2 < 16 ∧ u3 < 16 ∧ u4 < 16 ∧
      v4Dot u0.val r1 = false ∧ v4Dot u0.val r2 = false ∧ v4Dot u0.val r3 = false ∧
      v4Dot u0.val u1 = false ∧ v4Dot u0.val u2 = false ∧ v4Dot u0.val u3 = false ∧ v4Dot u0.val u4 = false ∧
      v4IsNonSocleRad r1 = true ∧ v4IsNonSocleRad r2 = true ∧ v4IsNonSocleRad r3 = true ∧
      v4IsUnit u1 = true ∧ v4IsUnit u2 = true ∧ v4IsUnit u3 = true ∧ v4IsUnit u4 = true ∧
      ∀ f : Fin 16,
        (if v4Dot f.val r1 then 1 else 0) +
        (if v4Dot f.val r2 then 1 else 0) +
        (if v4Dot f.val r3 then 1 else 0) +
        2 * (if v4Dot f.val u1 || v4Dot f.val r1 then 1 else 0) +
        2 * (if v4Dot f.val u1 || v4Dot f.val r2 then 1 else 0) +
        2 * (if v4Dot f.val u1 || v4Dot f.val r3 then 1 else 0) +
        2 * (if v4Dot f.val u2 || v4Dot f.val r1 then 1 else 0) +
        2 * (if v4Dot f.val u3 || v4Dot f.val r2 then 1 else 0) +
        2 * (if v4Dot f.val u4 || v4Dot f.val r3 then 1 else 0) ≤ 12 := by
  decide

private theorem filter_cons_len_eq {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    ((x :: xs).filter p).length = (if p x then 1 else 0) + (xs.filter p).length := by
  cases h : p x <;> simp [h, Nat.add_comm]

/-- **PURE-LEAN ZERO-SEARCH LOWER BOUND: `rk_{F_2}(F_2[V_4]) ≥ 8`**!
    Peels the 1D socle `I^2 = span{1+g+h+gh} = span{xy}` (for `x = 1+g, y = 1+h`; `-1` term), leaving `A` (`|A| = r - 1`) computing the 3D
    complement `W = ker(u t0)`; applies `v4_rad_active_ge2` (`≥ 2`) on the 3 radicals and
    `v4_plane_active_ge6` (`≥ 6`, via `MatMulKernel.jordanPencil2_rank_ge 2`) on the 6 unit-planes,
    yielding `12 * (r - 1) ≥ 3*2 + 6*(2*6) = 78`, hence `r ≥ 8`! -/
theorem F2_Group_V4_ge_8 {r : Nat} {u v w : Fin r → Fin 4 → Bool}
    (h : IsScheme3 GroupV4F2 r u v w) : 8 ≤ r := by
  have hfull : ∀ (a : Nat) (j k : Fin 4),
      lx (List.finRange r) (fun t => dot (u t) (MatMulKernel.natToBits 4 a) && v t j && w t k) =
      lx (List.finRange 4) (fun i => Nat.testBit a i.val && decide (v4Mul i j = k)) := by
    intro a j k
    have h1 : ∀ i : Fin 4,
        (Nat.testBit a i.val && decide (v4Mul i j = k)) =
        lx (List.finRange r) (fun t => (u t i && Nat.testBit a i.val) && v t j && w t k) := by
      intro i; have hij := h i j k; unfold GroupV4F2 groupTensorF2 at hij
      rw [← hij, lx_and_left]; apply lx_congr; intro t _
      cases Nat.testBit a i.val <;> cases u t i <;> cases v t j <;> cases w t k <;> rfl
    simp only [h1]; rw [lx_comm (List.finRange 4) (List.finRange r)]
    apply lx_congr; intro t _
    unfold dot MatMulKernel.natToBits
    rw [lx_and_right, lx_and_right]
  have hex_t0 : ∃ t0 : Fin r, dot (u t0) (MatMulKernel.natToBits 4 15) = true := by
    apply Classical.byContradiction; intro hno
    have hall0 : ∀ t ∈ List.finRange r, dot (u t) (MatMulKernel.natToBits 4 15) = false := by
      intro t _; cases hv : dot (u t) (MatMulKernel.natToBits 4 15)
      · rfl
      · exact absurd ⟨t, hv⟩ hno
    have h00 := hfull 15 ⟨0, by decide⟩ ⟨0, by decide⟩
    have hlhs : lx (List.finRange r) (fun t => dot (u t) (MatMulKernel.natToBits 4 15) && v t ⟨0, by decide⟩ && w t ⟨0, by decide⟩) = false := by
      apply MatMulKernel.lx_eq_false; intro t ht; rw [hall0 t ht]; rfl
    rw [hlhs] at h00; revert h00; decide
  obtain ⟨t0, ht0⟩ := hex_t0
  let u0m : Fin 16 := ⟨MatMulKernel.bitsToNat (u t0), MatMulKernel.bitsToNat_lt _⟩
  have hu0_15 : v4Dot u0m.val 15 = true := by rw [v4Dot_eq_dot]; exact ht0
  have hcfg := v4_farkas_tbl_ok u0m hu0_15
  rcases hpair : v4CfgTbl.getD u0m.val (0,0,0,0,0,0,0) with ⟨r1n, r2n, r3n, u1n, u2n, u3n, u4n⟩
  rw [hpair] at hcfg; dsimp only at hcfg
  rcases hcfg with ⟨hr1_lt, hr2_lt, hr3_lt, hu1_lt, hu2_lt, hu3_lt, hu4_lt,
                    hr1_0, hr2_0, hr3_0, hu1_0, hu2_0, hu3_0, hu4_0,
                    hr1_ok, hr2_ok, hr3_ok, hu1_ok, hu2_ok, hu3_ok, hu4_ok, hfarkas⟩
  let r1 : Fin 16 := ⟨r1n, hr1_lt⟩; let r2 : Fin 16 := ⟨r2n, hr2_lt⟩; let r3 : Fin 16 := ⟨r3n, hr3_lt⟩
  let u1 : Fin 16 := ⟨u1n, hu1_lt⟩; let u2 : Fin 16 := ⟨u2n, hu2_lt⟩; let u3 : Fin 16 := ⟨u3n, hu3_lt⟩; let u4 : Fin 16 := ⟨u4n, hu4_lt⟩
  let A : List (Fin r) := (List.finRange r).erase t0
  have hA_len : A.length + 1 = r := by
    have hpos := List.length_pos_of_mem (List.mem_finRange t0)
    have he := List.length_erase_of_mem (List.mem_finRange t0)
    rw [List.length_finRange] at he hpos; dsimp only [A]; omega
  have hA_comp : ∀ a : Fin 16, v4Dot u0m.val a.val = false →
      ∀ j k : Fin 4,
        lx A (fun t => dot (u t) (MatMulKernel.natToBits 4 a.val) && v t j && w t k) =
        lx (List.finRange 4) (fun i => Nat.testBit a.val i.val && decide (v4Mul i j = k)) := by
    intro a ha0 j k; rw [← hfull a.val j k]
    have hperm := List.perm_cons_erase (List.mem_finRange t0)
    rw [lx_perm hperm, lx]
    have hdt0 : dot (u t0) (MatMulKernel.natToBits 4 a.val) = false := by
      rw [← v4Dot_eq_dot]; exact ha0
    rw [hdt0]; simp [A]
  have lb_r1 := v4_rad_active_ge2 (A := A) (u := u) (v := v) (w := w) r1 hr1_ok (hA_comp r1 hr1_0)
  have lb_r2 := v4_rad_active_ge2 (A := A) (u := u) (v := v) (w := w) r2 hr2_ok (hA_comp r2 hr2_0)
  have lb_r3 := v4_rad_active_ge2 (A := A) (u := u) (v := v) (w := w) r3 hr3_ok (hA_comp r3 hr3_0)
  have lb_p1 := v4_plane_active_ge6 (A := A) (u := u) (v := v) (w := w) u1 r1 hu1_ok hr1_ok (hA_comp r1 hr1_0) (hA_comp u1 hu1_0)
  have lb_p2 := v4_plane_active_ge6 (A := A) (u := u) (v := v) (w := w) u1 r2 hu1_ok hr2_ok (hA_comp r2 hr2_0) (hA_comp u1 hu1_0)
  have lb_p3 := v4_plane_active_ge6 (A := A) (u := u) (v := v) (w := w) u1 r3 hu1_ok hr3_ok (hA_comp r3 hr3_0) (hA_comp u1 hu1_0)
  have lb_p4 := v4_plane_active_ge6 (A := A) (u := u) (v := v) (w := w) u2 r1 hu2_ok hr1_ok (hA_comp r1 hr1_0) (hA_comp u2 hu2_0)
  have lb_p5 := v4_plane_active_ge6 (A := A) (u := u) (v := v) (w := w) u3 r2 hu3_ok hr2_ok (hA_comp r2 hr2_0) (hA_comp u3 hu3_0)
  have lb_p6 := v4_plane_active_ge6 (A := A) (u := u) (v := v) (w := w) u4 r3 hu4_ok hr3_ok (hA_comp r3 hr3_0) (hA_comp u4 hu4_0)
  have hdc : ∀ L : List (Fin r),
      (L.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 r1.val))).length +
      (L.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 r2.val))).length +
      (L.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 r3.val))).length +
      2 * (L.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 u1.val) || dot (u t) (MatMulKernel.natToBits 4 r1.val))).length +
      2 * (L.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 u1.val) || dot (u t) (MatMulKernel.natToBits 4 r2.val))).length +
      2 * (L.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 u1.val) || dot (u t) (MatMulKernel.natToBits 4 r3.val))).length +
      2 * (L.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 u2.val) || dot (u t) (MatMulKernel.natToBits 4 r1.val))).length +
      2 * (L.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 u3.val) || dot (u t) (MatMulKernel.natToBits 4 r2.val))).length +
      2 * (L.filter (fun t => dot (u t) (MatMulKernel.natToBits 4 u4.val) || dot (u t) (MatMulKernel.natToBits 4 r3.val))).length ≤
      12 * L.length := by
    intro L; induction L with
    | nil => simp
    | cons t ts iht =>
      have hterm := hfarkas ⟨MatMulKernel.bitsToNat (u t), MatMulKernel.bitsToNat_lt _⟩
      simp only [v4Dot_eq_dot] at hterm
      rw [filter_cons_len_eq, filter_cons_len_eq, filter_cons_len_eq,
          filter_cons_len_eq, filter_cons_len_eq, filter_cons_len_eq,
          filter_cons_len_eq, filter_cons_len_eq, filter_cons_len_eq, List.length_cons]
      dsimp only [r1, r2, r3, u1, u2, u3, u4] at hterm iht ⊢
      omega
  have hbound := hdc A
  omega

private def u_F2_Group_V4_masks : List Nat := [15, 8, 11, 1, 13, 2, 14, 4]
private def v_F2_Group_V4_masks : List Nat := [15, 8, 11, 1, 13, 2, 14, 4]
private def w_F2_Group_V4_masks : List Nat := [14, 15, 12, 9, 10, 5, 6, 3]
def u_F2_Group_V4 (t : Fin 8) (i : Fin 4) : Bool := bitVec u_F2_Group_V4_masks t.val i
def v_F2_Group_V4 (t : Fin 8) (j : Fin 4) : Bool := bitVec v_F2_Group_V4_masks t.val j
def w_F2_Group_V4 (t : Fin 8) (k : Fin 4) : Bool := bitVec w_F2_Group_V4_masks t.val k
theorem F2_Group_V4_r8_valid : IsScheme3 (GroupV4F2) 8 u_F2_Group_V4 v_F2_Group_V4 w_F2_Group_V4 := by
  intro i j k; revert i j k; decide
def w_F2_Group_V4_bad (t : Fin 8) (k : Fin 4) : Bool :=
  if t.val == 0 && k.val == 0 then !(w_F2_Group_V4 t k) else w_F2_Group_V4 t k
theorem F2_Group_V4_r8_corrupted_fails : ¬ IsScheme3 (GroupV4F2) 8 u_F2_Group_V4 v_F2_Group_V4 w_F2_Group_V4_bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  revert hce; decide

/-- **EXACT PURE-LEAN TIER-1 THEOREM**: `rk_{F_2}(F_2[V_4]) = 8` (beating `T_2 ⊗ T_2 = 9`). -/
theorem F2_Group_V4_exact_8 :
    (∀ r < 8, ¬ ∃ u v w, IsScheme3 GroupV4F2 r u v w) ∧
    (∃ u v w, IsScheme3 GroupV4F2 8 u v w) :=
  ⟨fun _ hr ⟨_, _, _, h⟩ => by have := F2_Group_V4_ge_8 h; omega, ⟨u_F2_Group_V4, v_F2_Group_V4, w_F2_Group_V4, F2_Group_V4_r8_valid⟩⟩

#print axioms F3_direct_sum_divAlg_add
#print axioms F3_divAlg_rank_ge_2d
#print axioms F3_direct_sum_divAlg_add2d_uncond
#print axioms F3_F27_exact_6
#print axioms F3_F81_ge_8
#print axioms F3_direct_sum_F81_add8_uncond
#print axioms F3_Cneg8_ge_16
#print axioms F3_F243_ge_10
#print axioms F3_direct_sum_F243_add10_uncond
#print axioms F3_C11_ge_21
#print axioms F3_Cneg11_ge_21
#print axioms F3_C8_exact_11
#print axioms F3_Group_V4_exact_4
#print axioms F3_Group_C2_3_exact_8
#print axioms F3_Group_C4xC2_exact_10
#print axioms F3_Group_D4_exact_11
#print axioms F3_Group_Q8_exact_11
#print axioms F2_Group_S3_exact_10
#print axioms F2_Group_V4_exact_8

end F2Schemata
