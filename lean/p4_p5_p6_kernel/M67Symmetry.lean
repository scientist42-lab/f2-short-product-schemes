import Meaning
import Spec
import CoreLemmas

/-!
# Pure Lean-4-Kernel Proof of the Order-32 Automorphism Reduction for `M(6, 7)` (`M67Symmetry.lean`)

Zero Mathlib, zero `native_decide`, zero `sorry`.
Proves:
1. All 5 explicit generators `(g0..g4)` preserve `PolyPartF2 6 7` via `IsScheme3_of_aut`.
2. `M67_aut32_reduction`: if `M(6, 7)` admits a rank-`r` scheme with some product `t0` having
   `u t0 5 = true` (i.e. `mask6 (u t0) ∈ 32..63`), then `M(6, 7)` admits a rank-`r` scheme with
   `u' t0 = e_5` (`mask6 (u' t0) = 32`).
3. Sharpness / positive controls directly in the Lean 4 kernel:
   - `M67_r16_exists`: `∃ u v w, IsScheme (PolyPartF2 6 7) 16 u v w`
   - `T7_r18_exists`: `∃ u v w, IsScheme (PolyTruncF2 7) 18 u v w`
4. Bug-injection negative controls (1-bit corruption breaks both `IsScheme` and `transformTensor`).
-/

open Meaning F2Schemata

namespace M67Symmetry

/-! ### 1. Five explicit F_2-automorphism generators of `M(6, 7) = PolyPartF2 6 7` -/

private def matFromRows {m n : Nat} (rows : List Nat) : Fin m → Fin n → Bool :=
  fun i j => (rows.getD i.val 0).testBit j.val

def m67GenA : Fin 5 → List Nat
  | ⟨0, _⟩ => [33, 2, 4, 8, 16, 32]
  | ⟨1, _⟩ => [1, 34, 4, 8, 16, 32]
  | ⟨2, _⟩ => [9, 2, 36, 8, 16, 32]
  | ⟨3, _⟩ => [17, 10, 4, 40, 16, 32]
  | ⟨4, _⟩ => [11, 10, 28, 8, 48, 32]

def m67GenC : Fin 5 → List Nat
  | ⟨0, _⟩ => [1, 2, 4, 8, 16, 32, 66]
  | ⟨1, _⟩ => [1, 2, 4, 8, 16, 34, 64]
  | ⟨2, _⟩ => [1, 2, 4, 8, 18, 32, 73]
  | ⟨3, _⟩ => [1, 2, 4, 10, 16, 40, 68]
  | ⟨4, _⟩ => [1, 2, 7, 10, 26, 32, 116]

def m67A (g : Fin 5) : Fin 6 → Fin 6 → Bool := matFromRows (m67GenA g)
def m67C (g : Fin 5) : Fin 7 → Fin 7 → Bool := matFromRows (m67GenC g)

private theorem lx_finRange7_singleton (k0 : Fin 7) (f : Fin 7 → Bool)
    (hz : ∀ k : Fin 7, k ≠ k0 → f k = false) :
    lx (List.finRange 7) f = f k0 := by
  have hp : (List.finRange 7).Perm (k0 :: (List.finRange 7).erase k0) :=
    List.perm_cons_erase (List.mem_finRange k0)
  rw [lx_perm hp, lx]
  have hrest : lx ((List.finRange 7).erase k0) f = false := by
    rw [lx_congr (g := fun _ => false), lx_false]
    intro k hk; exact hz k (fun e => List.Nodup.not_mem_erase (List.nodup_finRange 7) (e ▸ hk))
  rw [hrest, Bool.xor_false]

private theorem transform_PolyPartF2_67_eq (A B : Fin 6 → Fin 6 → Bool) (C : Fin 7 → Fin 7 → Bool)
    (i' j' : Fin 6) (k' : Fin 7) :
    transformTensor (PolyPartF2 6 7) A B C i' j' k' =
      lx (List.finRange 6) (fun i =>
        lx (List.finRange 6) (fun j =>
          if h : i.val + j.val < 7 then A i' i && B j' j && C k' ⟨i.val + j.val, h⟩ else false)) := by
  unfold transformTensor PolyPartF2
  apply lx_congr; intro i _
  apply lx_congr; intro j _
  by_cases h : i.val + j.val < 7
  · simp only [h, ↓reduceDIte]
    let k0 : Fin 7 := ⟨i.val + j.val, h⟩
    rw [lx_finRange7_singleton k0]
    · simp [k0]
    · intro k hk
      have hne : i.val + j.val ≠ k.val := fun e => hk (Fin.ext e.symm)
      simp [hne]
  · simp only [h, ↓reduceDIte]
    rw [lx_congr (g := fun _ => false), lx_false]
    intro k _
    have hne : i.val + j.val ≠ k.val := by have := k.isLt; omega
    simp [hne]

private theorem m67_gen_aut_inner :
    ∀ g : Fin 5, ∀ i' j' : Fin 6, ∀ k' : Fin 7,
      lx (List.finRange 6) (fun i =>
        lx (List.finRange 6) (fun j =>
          if h : i.val + j.val < 7 then m67A g i' i && m67A g j' j && m67C g k' ⟨i.val + j.val, h⟩ else false)) =
      PolyPartF2 6 7 i' j' k' := by
  decide

theorem m67_gen_aut (g : Fin 5) :
    ∀ i' j' : Fin 6, ∀ k' : Fin 7,
      transformTensor (PolyPartF2 6 7) (m67A g) (m67A g) (m67C g) i' j' k' = PolyPartF2 6 7 i' j' k' := by
  intro i' j' k'
  rw [transform_PolyPartF2_67_eq]
  exact m67_gen_aut_inner g i' j' k'

theorem IsScheme3_M67_gen {r : Nat} {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 7 → Bool}
    (h : IsScheme3 (PolyPartF2 6 7) r u v w) (g : Fin 5) :
    IsScheme3 (PolyPartF2 6 7) r
      (fun t => matVec (m67A g) (u t))
      (fun t => matVec (m67A g) (v t))
      (fun t => matVec (m67C g) (w t)) :=
  IsScheme3_of_aut h (m67A g) (m67A g) (m67C g) (m67_gen_aut g)

/-! ### 2. Ordered 5-bit product of generators maps every `x ∈ 32..63` to `32 = e_5` -/

def applyGenBit (b : Bool) (g : Fin 5) {r : Nat}
    (s : (Fin r → Fin 6 → Bool) × (Fin r → Fin 6 → Bool) × (Fin r → Fin 7 → Bool)) :
    (Fin r → Fin 6 → Bool) × (Fin r → Fin 6 → Bool) × (Fin r → Fin 7 → Bool) :=
  if b then
    (fun t => matVec (m67A g) (s.1 t),
     fun t => matVec (m67A g) (s.2.1 t),
     fun t => matVec (m67C g) (s.2.2 t))
  else s

theorem IsScheme3_applyGenBit {r : Nat} (b : Bool) (g : Fin 5)
    {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 7 → Bool}
    (h : IsScheme3 (PolyPartF2 6 7) r u v w) :
    let s := applyGenBit b g (u, v, w)
    IsScheme3 (PolyPartF2 6 7) r s.1 s.2.1 s.2.2 := by
  cases b with
  | false => exact h
  | true => exact IsScheme3_M67_gen h g

def applyMask32 (mask : Nat) {r : Nat}
    (s : (Fin r → Fin 6 → Bool) × (Fin r → Fin 6 → Bool) × (Fin r → Fin 7 → Bool)) :
    (Fin r → Fin 6 → Bool) × (Fin r → Fin 6 → Bool) × (Fin r → Fin 7 → Bool) :=
  let s0 := applyGenBit (mask.testBit 0) ⟨0, by decide⟩ s
  let s1 := applyGenBit (mask.testBit 1) ⟨1, by decide⟩ s0
  let s2 := applyGenBit (mask.testBit 2) ⟨2, by decide⟩ s1
  let s3 := applyGenBit (mask.testBit 3) ⟨3, by decide⟩ s2
  applyGenBit (mask.testBit 4) ⟨4, by decide⟩ s3

theorem IsScheme3_applyMask32 {r : Nat} (mask : Nat)
    {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 7 → Bool}
    (h : IsScheme3 (PolyPartF2 6 7) r u v w) :
    let s := applyMask32 mask (u, v, w)
    IsScheme3 (PolyPartF2 6 7) r s.1 s.2.1 s.2.2 := by
  unfold applyMask32
  exact IsScheme3_applyGenBit _ _ (IsScheme3_applyGenBit _ _ (IsScheme3_applyGenBit _ _
    (IsScheme3_applyGenBit _ _ (IsScheme3_applyGenBit _ _ h))))

def applyMask32Vec (mask : Nat) (x : Fin 6 → Bool) : Fin 6 → Bool :=
  let x0 := if mask.testBit 0 then matVec (m67A ⟨0, by decide⟩) x else x
  let x1 := if mask.testBit 1 then matVec (m67A ⟨1, by decide⟩) x0 else x0
  let x2 := if mask.testBit 2 then matVec (m67A ⟨2, by decide⟩) x1 else x1
  let x3 := if mask.testBit 3 then matVec (m67A ⟨3, by decide⟩) x2 else x2
  if mask.testBit 4 then matVec (m67A ⟨4, by decide⟩) x3 else x3

theorem applyMask32_fst_eq {r : Nat} (mask : Nat)
    (u v : Fin r → Fin 6 → Bool) (w : Fin r → Fin 7 → Bool) (t : Fin r) :
    (applyMask32 mask (u, v, w)).1 t = applyMask32Vec mask (u t) := by
  unfold applyMask32 applyMask32Vec applyGenBit
  cases mask.testBit 0 <;> cases mask.testBit 1 <;> cases mask.testBit 2 <;>
    cases mask.testBit 3 <;> cases mask.testBit 4 <;> rfl

def m67To32Masks : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 15, 14, 13, 12,
   20, 21, 22, 23, 16, 17, 18, 19, 30, 31, 28, 29, 27, 26, 25, 24]

private def vec6M (m : Nat) : Fin 6 → Bool := fun i => m.testBit i.val

private def mask6M (v : Fin 6 → Bool) : Nat :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) +
  (if v 3 then 8 else 0) + (if v 4 then 16 else 0) + (if v 5 then 32 else 0)

private theorem vec6M_mask6M (v : Fin 6 → Bool) : vec6M (mask6M v) = v := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp [vec6M, mask6M]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> cases v 5 <;> decide

private theorem mask6M_ge32_of_bit5 (v : Fin 6 → Bool) (h5 : v ⟨5, by decide⟩ = true) :
    32 ≤ mask6M v ∧ mask6M v < 64 := by
  unfold mask6M
  have h5' : v 5 = true := h5
  rw [h5']
  cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> decide

private theorem m67_all_to32 :
    ∀ k : Fin 32, ∀ i : Fin 6,
      applyMask32Vec (m67To32Masks.getD k.val 0) (vec6M (32 + k.val)) i = decide (i.val = 5) := by
  decide

/-- **Order-32 Automorphism Reduction Theorem for `M(6, 7)` (Pure Kernel)**:
    Every rank-`r` bilinear scheme of `M(6, 7)` having a product `t0` with `u t0 5 = true`
    (equivalently, `mask6 (u t0) ∈ 32..63`) can be mapped by the verified order-32 subgroup
    to a rank-`r` bilinear scheme of `M(6, 7)` with `u' t0 = e_5` (`mask6 (u' t0) = 32`). -/
theorem M67_aut32_reduction {r : Nat}
    (u v : Fin r → Fin 6 → Bool) (w : Fin r → Fin 7 → Bool)
    (h : IsScheme3 (PolyPartF2 6 7) r u v w)
    (t0 : Fin r) (ht0 : u t0 ⟨5, by decide⟩ = true) :
    ∃ (u' v' : Fin r → Fin 6 → Bool) (w' : Fin r → Fin 7 → Bool),
      IsScheme3 (PolyPartF2 6 7) r u' v' w' ∧ (∀ i : Fin 6, u' t0 i = decide (i.val = 5)) := by
  have ⟨hge, hlt⟩ := mask6M_ge32_of_bit5 (u t0) ht0
  let k : Fin 32 := ⟨mask6M (u t0) - 32, by omega⟩
  let mask := m67To32Masks.getD k.val 0
  let s := applyMask32 mask (u, v, w)
  refine ⟨s.1, s.2.1, s.2.2, IsScheme3_applyMask32 mask h, ?_⟩
  intro i
  rw [applyMask32_fst_eq]
  have hvec : u t0 = vec6M (32 + k.val) := by
    have heq : 32 + k.val = mask6M (u t0) := by simp [k]; omega
    rw [heq, vec6M_mask6M]
  rw [hvec]
  exact m67_all_to32 k i

/-- Restricted `5 × 6 × 7` tensor `TH = M(6, 7)|_{a_5 = 0}`. -/
def M67_TH : Fin 5 → Fin 6 → Fin 7 → Bool :=
  fun i j k => decide (i.val + j.val = k.val)

private theorem exists_true_of_lx_true_m67 {α : Type} {l : List α} {f : α → Bool}
    (h : lx l f = true) : ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp [lx] at h
  | cons a xs ih =>
    simp only [lx] at h
    cases hfa : f a with
    | true => exact ⟨a, by simp, hfa⟩
    | false =>
      rw [hfa, Bool.false_xor] at h
      obtain ⟨b, hb, hfb⟩ := ih h
      exact ⟨b, by simp [hb], hfb⟩

/-- **End-to-End Pure-Kernel Reduction (`M(6,7)` → `TH = M(6,7)|_{a_5=0}`)**:
    Every rank-`r` bilinear scheme of `PolyPartF2 6 7` satisfies `1 ≤ r` and induces a
    rank-`(r - 1)` bilinear scheme of `M67_TH` (since slice `(5,0,5)` forces some `u t0 5 = true`,
    `M67_aut32_reduction` maps `u' t0 = e_5`, and setting `a_5 = 0` drops `t0`). -/
theorem M67_reduce_to_TH {r : Nat}
    (u v : Fin r → Fin 6 → Bool) (w : Fin r → Fin 7 → Bool)
    (h : IsScheme3 (PolyPartF2 6 7) r u v w) :
    1 ≤ r ∧ ∃ (u' : Fin (r - 1) → Fin 5 → Bool) (v' : Fin (r - 1) → Fin 6 → Bool)
      (w' : Fin (r - 1) → Fin 7 → Bool), IsScheme3 M67_TH (r - 1) u' v' w' := by
  have h505 : lx (List.finRange r) (fun t => u t ⟨5, by decide⟩ && v t ⟨0, by decide⟩ && w t ⟨5, by decide⟩) = true := by
    rw [h ⟨5, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩]; rfl
  obtain ⟨t0, _, ht0_all⟩ := exists_true_of_lx_true_m67 h505
  have ht0 : u t0 ⟨5, by decide⟩ = true := by
    simp only [Bool.and_eq_true] at ht0_all; exact ht0_all.1.1
  have hr1 : 1 ≤ r := by have := t0.isLt; omega
  obtain ⟨u1, v1, w1, h1, hu1_t0⟩ := M67_aut32_reduction u v w h t0 ht0
  let rem : List (Fin r) := (List.finRange r).erase t0
  have hrem_len : rem.length = r - 1 := by
    have := List.length_erase_of_mem (List.mem_finRange t0)
    simp only [List.length_finRange] at this; exact this
  let idx : Fin (r - 1) → Fin r := fun s => rem[s.val]'(by omega)
  let u' : Fin (r - 1) → Fin 5 → Bool := fun s i => u1 (idx s) ⟨i.val, by omega⟩
  let v' : Fin (r - 1) → Fin 6 → Bool := fun s j => v1 (idx s) j
  let w' : Fin (r - 1) → Fin 7 → Bool := fun s k => w1 (idx s) k
  refine ⟨hr1, u', v', w', ?_⟩
  intro i j k
  let i6 : Fin 6 := ⟨i.val, by omega⟩
  have hfull := h1 i6 j k
  have hrem_map : rem = (List.finRange (r - 1)).map idx := by
    apply List.ext_getElem (by simp [hrem_len]); intro a _ _; simp [idx]
  have hmap_lx : ∀ (l : List (Fin (r - 1))) (g : Fin (r - 1) → Fin r) (f : Fin r → Bool),
      lx (l.map g) f = lx l (fun s => f (g s)) := by
    intro l g f; induction l with | nil => rfl | cons a xs ih => simp [lx, ih]
  have heq_rem : lx rem (fun t => u1 t i6 && v1 t j && w1 t k) =
      lx (List.finRange (r - 1)) (fun s => u' s i && v' s j && w' s k) := by
    rw [hrem_map, hmap_lx]
  rw [← heq_rem]
  have hp := List.perm_cons_erase (List.mem_finRange t0)
  rw [lx_perm hp, lx] at hfull
  have hz : u1 t0 i6 = false := by
    rw [hu1_t0 i6]; have : i6.val ≠ 5 := by simp only [i6]; have := i.isLt; omega
    simp [this]
  rw [hz, Bool.false_and, Bool.false_and, Bool.false_xor] at hfull
  exact hfull

/-! ### 3. Pure-Kernel Sharpness Witnesses (`M(6,7) <= 16` and `T_7 <= 18`) -/

def m67U16Mask : List Nat := [49, 13, 18, 16, 1, 4, 10, 15, 50, 51, 21, 3, 22, 9, 2, 5]
def m67V16Mask : List Nat := [45, 14, 22, 21, 1, 4, 8, 12, 46, 47, 18, 3, 16, 11, 2, 5]
def m67W16Mask : List Nat := [64, 24, 112, 48, 79, 52, 104, 56, 32, 96, 16, 98, 80, 8, 86, 4]

def m67U16 (t : Fin 16) (i : Fin 6) : Bool := (m67U16Mask.getD t.val 0).testBit i.val
def m67V16 (t : Fin 16) (j : Fin 6) : Bool := (m67V16Mask.getD t.val 0).testBit j.val
def m67W16 (t : Fin 16) (k : Fin 7) : Bool := (m67W16Mask.getD t.val 0).testBit k.val

theorem M67_r16_valid : IsScheme (PolyPartF2 6 7) 16 m67U16 m67V16 m67W16 := by
  unfold IsScheme PolyPartF2 m67U16 m67V16 m67W16
  decide

theorem M67_r16_exists :
    ∃ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 7 → Bool),
      IsScheme (PolyPartF2 6 7) 16 u v w :=
  ⟨m67U16, m67V16, m67W16, M67_r16_valid⟩

def t7U18Mask : List Nat := [14, 42, 29, 22, 24, 20, 69, 43, 27, 1, 19, 41, 40, 31, 4, 13, 18, 1]
def t7V18Mask : List Nat := [18, 40, 14, 23, 25, 21, 1, 41, 26, 83, 29, 43, 42, 13, 4, 19, 31, 1]
def t7W18Mask : List Nat := [56, 74, 28, 116, 76, 84, 64, 10, 44, 64, 36, 42, 106, 60, 16, 88, 100, 97]

def t7U18 (t : Fin 18) (i : Fin 7) : Bool := (t7U18Mask.getD t.val 0).testBit i.val
def t7V18 (t : Fin 18) (j : Fin 7) : Bool := (t7V18Mask.getD t.val 0).testBit j.val
def t7W18 (t : Fin 18) (k : Fin 7) : Bool := (t7W18Mask.getD t.val 0).testBit k.val

theorem T7_r18_valid : IsScheme (PolyTruncF2 7) 18 t7U18 t7V18 t7W18 := by
  unfold IsScheme PolyTruncF2 t7U18 t7V18 t7W18
  decide

theorem T7_r18_exists :
    ∃ (u v w : Fin 18 → Fin 7 → Bool),
      IsScheme (PolyTruncF2 7) 18 u v w :=
  ⟨t7U18, t7V18, t7W18, T7_r18_valid⟩

/-! ### 4. 1-Bit Bug-Injection Negative Controls -/

def m67W16Bad (t : Fin 16) (k : Fin 7) : Bool :=
  if t.val == 0 && k.val == 0 then !m67W16 t k else m67W16 t k

theorem M67_r16_corrupted_fails : ¬ IsScheme (PolyPartF2 6 7) 16 m67U16 m67V16 m67W16Bad := by
  intro h
  have hbad := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  have hdec : (List.finRange 16).foldl
      (fun acc t => acc ^^ (m67U16 t ⟨0, by decide⟩ && m67V16 t ⟨0, by decide⟩ && m67W16Bad t ⟨0, by decide⟩)) false ≠
      PolyPartF2 6 7 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ := by decide
  exact hdec hbad

def m67Gen0CBad : Fin 7 → Fin 7 → Bool :=
  matFromRows [1, 2, 4, 8, 16, 32, 67]

theorem m67_gen0_corrupted_fails :
    ¬ (∀ i' j' : Fin 6, ∀ k' : Fin 7,
      transformTensor (PolyPartF2 6 7) (m67A ⟨0, by decide⟩) (m67A ⟨0, by decide⟩) m67Gen0CBad i' j' k' =
      PolyPartF2 6 7 i' j' k') := by
  decide

end M67Symmetry

#print axioms M67Symmetry.M67_aut32_reduction
#print axioms M67Symmetry.M67_reduce_to_TH
#print axioms M67Symmetry.M67_r16_exists
#print axioms M67Symmetry.T7_r18_exists
#print axioms M67Symmetry.M67_r16_corrupted_fails
#print axioms M67Symmetry.m67_gen0_corrupted_fails
