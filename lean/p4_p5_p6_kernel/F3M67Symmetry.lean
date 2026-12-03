import Spec
import F3Meaning

set_option maxRecDepth 2000

/-!
# Pure Lean-4-Kernel Proof of the Order-243 Automorphism Reduction for `M(6, 7)` over F_3 (`F3M67Symmetry.lean`)

Zero Mathlib, zero `native_decide`, zero `sorry`.
Proves:
1. All 5 explicit generators (`g0` of order 9, `g1..g4` of order 3, `|⟨g0..g4⟩| = 243`) preserve `PolyPartF3 6 7` via `IsScheme3F3_of_aut`.
2. `F3_M67_aut243_reduction`: if `M(6, 7)` over F_3 admits a rank-`r` scheme with some product `t0`
   having `u t0 5 = 1`, then `M(6, 7)` admits a rank-`r` scheme with `u' t0 = e_5`.
3. `F3_M67_reduce_to_TH`: every rank-`r` scheme of `PolyPartF3 6 7` satisfies `1 ≤ r` and induces a
   rank-`(r - 1)` scheme of `F3_M67_TH = M(6, 7)|_{a_5 = 0}` (normalizing `u t0 5 = 2` if needed).
4. Verified explicit witnesses from `schemes/F3/M6_7_r14.json` and `schemes/F3/T7_r16.json`:
   - `F3_M67_r14_valid` / `F3_M67_r14_exists`
   - `F3_T7_r16_valid` / `F3_T7_r16_exists`
   - `F3_TH_r13_exists` (via `F3_M67_reduce_to_TH`)
5. Bug-injection negative controls (`F3_M67_r14_corrupted_fails`, `f3_m67_gen0_corrupted_fails`).
-/

open F2Schemata

namespace F3M67Symmetry

/-! ### 1. Five explicit F_3-automorphism generators of `M(6, 7) = PolyPartF3 6 7` -/

def matFromRowsF3 {m n : Nat} (rows : List (List Nat)) : Fin m → Fin n → F3 :=
  fun i j => ⟨((rows.getD i.val []).getD j.val 0) % 3, Nat.mod_lt _ (by decide)⟩

def f3M67GenA : Fin 5 → List (List Nat)
  | ⟨0, _⟩ =>
    [[1,1,2,2,0,0], [0,1,2,0,1,2], [0,0,1,0,2,1],
     [0,0,0,1,1,2], [0,0,0,0,1,2], [0,0,0,0,0,1]]
  | ⟨1, _⟩ =>
    [[1,0,2,0,1,0], [0,1,0,0,0,0], [0,0,1,0,1,0],
     [0,0,0,1,0,2], [0,0,0,0,1,0], [0,0,0,0,0,1]]
  | ⟨2, _⟩ =>
    [[1,0,0,0,0,0], [0,1,0,0,1,0], [0,0,1,0,0,2],
     [0,0,0,1,0,0], [0,0,0,0,1,0], [0,0,0,0,0,1]]
  | ⟨3, _⟩ =>
    [[1,0,0,0,1,0], [0,1,0,0,0,2], [0,0,1,0,0,0],
     [0,0,0,1,0,0], [0,0,0,0,1,0], [0,0,0,0,0,1]]
  | ⟨4, _⟩ =>
    [[1,0,0,0,0,2], [0,1,0,0,0,0], [0,0,1,0,0,0],
     [0,0,0,1,0,0], [0,0,0,0,1,0], [0,0,0,0,0,1]]

def f3M67GenC : Fin 5 → List (List Nat)
  | ⟨0, _⟩ =>
    [[1,0,0,0,0,0,0], [1,1,0,0,0,0,0], [1,0,1,0,0,0,0], [2,2,2,1,0,0,0],
     [1,1,1,1,1,0,0], [0,1,0,1,0,1,0], [1,0,0,1,2,2,1]]
  | ⟨1, _⟩ =>
    [[1,0,0,0,0,0,0], [0,1,0,0,0,0,0], [2,0,1,0,0,0,0], [0,1,0,1,0,0,0],
     [0,0,0,0,1,0,0], [0,1,0,2,0,1,0], [2,0,0,0,1,0,1]]
  | ⟨2, _⟩ =>
    [[1,0,0,0,0,0,0], [0,1,0,0,0,0,0], [0,0,1,0,0,0,0], [0,0,0,1,0,0,0],
     [0,2,0,0,1,0,0], [0,0,1,0,0,1,0], [0,0,0,0,0,0,1]]
  | ⟨3, _⟩ =>
    [[1,0,0,0,0,0,0], [0,1,0,0,0,0,0], [0,0,1,0,0,0,0], [0,0,0,1,0,0,0],
     [1,0,0,0,1,0,0], [0,0,0,0,0,1,0], [0,0,2,0,0,0,1]]
  | ⟨4, _⟩ =>
    [[1,0,0,0,0,0,0], [0,1,0,0,0,0,0], [0,0,1,0,0,0,0], [0,0,0,1,0,0,0],
     [0,0,0,0,1,0,0], [2,0,0,0,0,1,0], [0,1,0,0,0,0,1]]

def f3M67A (g : Fin 5) : Fin 6 → Fin 6 → F3 := matFromRowsF3 (f3M67GenA g)
def f3M67C (g : Fin 5) : Fin 7 → Fin 7 → F3 := matFromRowsF3 (f3M67GenC g)

private theorem sumF3_perm_local {α : Type} {l l' : List α} (h : l.Perm l') (f : α → F3) :
    sumF3 l f = sumF3 l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [sumF3, ih]
  | swap a b l =>
    simp only [sumF3, ← f3Add_assoc]
    rw [f3Add_comm (f b) (f a)]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

private theorem sumF3_finRange7_singleton (k0 : Fin 7) (f : Fin 7 → F3)
    (hz : ∀ k : Fin 7, k ≠ k0 → f k = f3Zero) :
    sumF3 (List.finRange 7) f = f k0 := by
  have hp : (List.finRange 7).Perm (k0 :: (List.finRange 7).erase k0) :=
    List.perm_cons_erase (List.mem_finRange k0)
  rw [sumF3_perm_local hp, sumF3]
  have hrest : sumF3 ((List.finRange 7).erase k0) f = f3Zero := by
    rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro k hk
    exact hz k (fun e => List.Nodup.not_mem_erase (List.nodup_finRange 7) (e ▸ hk))
  rw [hrest, f3Add_zero_right]

private theorem transform_PolyPartF3_67_eq (A B : Fin 6 → Fin 6 → F3) (C : Fin 7 → Fin 7 → F3)
    (i' j' : Fin 6) (k' : Fin 7) :
    transformTensorF3 (PolyPartF3 6 7) A B C i' j' k' =
      sumF3 (List.finRange 6) (fun i =>
        sumF3 (List.finRange 6) (fun j =>
          if h : i.val + j.val < 7 then
            f3Mul (f3Mul (A i' i) (B j' j)) (C k' ⟨i.val + j.val, h⟩)
          else f3Zero)) := by
  unfold transformTensorF3 PolyPartF3
  apply sumF3_congr; intro i _
  apply sumF3_congr; intro j _
  by_cases h : i.val + j.val < 7
  · simp only [h, ↓reduceDIte]
    let k0 : Fin 7 := ⟨i.val + j.val, h⟩
    rw [sumF3_finRange7_singleton k0]
    · simp only [k0, ↓reduceIte]
      exact f3Mul_one_right _
    · intro k hk
      have hne : i.val + j.val ≠ k.val := fun e => hk (Fin.ext e.symm)
      simp only [hne, ↓reduceIte]
      exact f3Mul_zero_right _
  · simp only [h, ↓reduceDIte]
    rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro k _
    have hne : i.val + j.val ≠ k.val := by have := k.isLt; omega
    simp only [hne, ↓reduceIte]
    exact f3Mul_zero_right _

private theorem f3_m67_gen_aut_inner :
    ∀ g : Fin 5, ∀ i' j' : Fin 6, ∀ k' : Fin 7,
      sumF3 (List.finRange 6) (fun i =>
        sumF3 (List.finRange 6) (fun j =>
          if h : i.val + j.val < 7 then
            f3Mul (f3Mul (f3M67A g i' i) (f3M67A g j' j)) (f3M67C g k' ⟨i.val + j.val, h⟩)
          else f3Zero)) =
      PolyPartF3 6 7 i' j' k' := by
  decide

theorem f3_m67_gen_aut (g : Fin 5) :
    ∀ i' j' : Fin 6, ∀ k' : Fin 7,
      transformTensorF3 (PolyPartF3 6 7) (f3M67A g) (f3M67A g) (f3M67C g) i' j' k' =
      PolyPartF3 6 7 i' j' k' := by
  intro i' j' k'
  rw [transform_PolyPartF3_67_eq]
  exact f3_m67_gen_aut_inner g i' j' k'

theorem IsScheme3F3_M67_gen {r : Nat} {u v : Fin r → Fin 6 → F3} {w : Fin r → Fin 7 → F3}
    (h : IsScheme3F3 (PolyPartF3 6 7) r u v w) (g : Fin 5) :
    IsScheme3F3 (PolyPartF3 6 7) r
      (fun t => matVecF3 (f3M67A g) (u t))
      (fun t => matVecF3 (f3M67A g) (v t))
      (fun t => matVecF3 (f3M67C g) (w t)) :=
  IsScheme3F3_of_aut h (f3M67A g) (f3M67A g) (f3M67C g) (f3_m67_gen_aut g)

/-! ### 2. Adaptive 5-step greedy reduction of all 243 vectors with `u_5 = 1` to `e_5` -/

def applyGenOnce (g : Fin 5) {r : Nat}
    (s : (Fin r → Fin 6 → F3) × (Fin r → Fin 6 → F3) × (Fin r → Fin 7 → F3)) :
    (Fin r → Fin 6 → F3) × (Fin r → Fin 6 → F3) × (Fin r → Fin 7 → F3) :=
  (fun t => matVecF3 (f3M67A g) (s.1 t),
   fun t => matVecF3 (f3M67A g) (s.2.1 t),
   fun t => matVecF3 (f3M67C g) (s.2.2 t))

def applyGenPow (d : F3) (g : Fin 5) {r : Nat}
    (s : (Fin r → Fin 6 → F3) × (Fin r → Fin 6 → F3) × (Fin r → Fin 7 → F3)) :
    (Fin r → Fin 6 → F3) × (Fin r → Fin 6 → F3) × (Fin r → Fin 7 → F3) :=
  match d.val with
  | 0 => s
  | 1 => applyGenOnce g s
  | _ => applyGenOnce g (applyGenOnce g s)

theorem IsScheme3F3_applyGenPow {r : Nat} (d : F3) (g : Fin 5)
    {u v : Fin r → Fin 6 → F3} {w : Fin r → Fin 7 → F3}
    (h : IsScheme3F3 (PolyPartF3 6 7) r u v w) :
    let s := applyGenPow d g (u, v, w)
    IsScheme3F3 (PolyPartF3 6 7) r s.1 s.2.1 s.2.2 := by
  rcases d with ⟨dv, hdv⟩
  match dv, hdv with
  | 0, _ => exact h
  | 1, _ => exact IsScheme3F3_M67_gen h g
  | 2, _ => exact IsScheme3F3_M67_gen (IsScheme3F3_M67_gen h g) g

def applyGenVecPow (d : F3) (g : Fin 5) (x : Fin 6 → F3) : Fin 6 → F3 :=
  match d.val with
  | 0 => x
  | 1 => matVecF3 (f3M67A g) x
  | _ => matVecF3 (f3M67A g) (matVecF3 (f3M67A g) x)

theorem applyGenPow_fst_eq {r : Nat} (d : F3) (g : Fin 5)
    (s : (Fin r → Fin 6 → F3) × (Fin r → Fin 6 → F3) × (Fin r → Fin 7 → F3))
    (t : Fin r) :
    (applyGenPow d g s).1 t = applyGenVecPow d g (s.1 t) := by
  rcases d with ⟨dv, hdv⟩
  match dv, hdv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

def reduceToE5 {r : Nat} (t0 : Fin r)
    (s : (Fin r → Fin 6 → F3) × (Fin r → Fin 6 → F3) × (Fin r → Fin 7 → F3)) :
    (Fin r → Fin 6 → F3) × (Fin r → Fin 6 → F3) × (Fin r → Fin 7 → F3) :=
  let s1 := applyGenPow (s.1 t0 ⟨4, by decide⟩) ⟨0, by decide⟩ s
  let s2 := applyGenPow (s1.1 t0 ⟨3, by decide⟩) ⟨1, by decide⟩ s1
  let s3 := applyGenPow (s2.1 t0 ⟨2, by decide⟩) ⟨2, by decide⟩ s2
  let s4 := applyGenPow (s3.1 t0 ⟨1, by decide⟩) ⟨3, by decide⟩ s3
  applyGenPow (s4.1 t0 ⟨0, by decide⟩) ⟨4, by decide⟩ s4

theorem IsScheme3F3_reduceToE5 {r : Nat} (t0 : Fin r)
    {u v : Fin r → Fin 6 → F3} {w : Fin r → Fin 7 → F3}
    (h : IsScheme3F3 (PolyPartF3 6 7) r u v w) :
    let s := reduceToE5 t0 (u, v, w)
    IsScheme3F3 (PolyPartF3 6 7) r s.1 s.2.1 s.2.2 := by
  unfold reduceToE5
  exact IsScheme3F3_applyGenPow _ _ (IsScheme3F3_applyGenPow _ _
    (IsScheme3F3_applyGenPow _ _ (IsScheme3F3_applyGenPow _ _
      (IsScheme3F3_applyGenPow _ _ h))))

def reduceToE5Vec (x : Fin 6 → F3) : Fin 6 → F3 :=
  let x1 := applyGenVecPow (x ⟨4, by decide⟩) ⟨0, by decide⟩ x
  let x2 := applyGenVecPow (x1 ⟨3, by decide⟩) ⟨1, by decide⟩ x1
  let x3 := applyGenVecPow (x2 ⟨2, by decide⟩) ⟨2, by decide⟩ x2
  let x4 := applyGenVecPow (x3 ⟨1, by decide⟩) ⟨3, by decide⟩ x3
  applyGenVecPow (x4 ⟨0, by decide⟩) ⟨4, by decide⟩ x4

theorem reduceToE5_fst_eq {r : Nat} (t0 : Fin r)
    (u v : Fin r → Fin 6 → F3) (w : Fin r → Fin 7 → F3) :
    (reduceToE5 t0 (u, v, w)).1 t0 = reduceToE5Vec (u t0) := by
  unfold reduceToE5 reduceToE5Vec
  simp only [applyGenPow_fst_eq]

def vec6From5 (a0 a1 a2 a3 a4 x5 : F3) : Fin 6 → F3
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => x5

private theorem vec6From5_eq (x : Fin 6 → F3) (hx5 : x ⟨5, by decide⟩ = f3One) :
    x = vec6From5 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
      (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) f3One := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => exact hx5

private theorem f3_m67_all_to_e5 :
    ∀ a0 a1 a2 a3 a4 : F3, ∀ i : Fin 6,
      reduceToE5Vec (vec6From5 a0 a1 a2 a3 a4 f3One) i =
      if i.val = 5 then f3One else f3Zero := by
  decide

/-- **Order-243 Automorphism Reduction Theorem for `M(6, 7)` over F_3 (Pure Kernel)**:
    Every rank-`r` bilinear scheme of `PolyPartF3 6 7` having a product `t0` with `u t0 5 = 1`
    can be mapped by the order-243 `(p, φ)` subgroup to a rank-`r` scheme with `u' t0 = e_5`. -/
theorem F3_M67_aut243_reduction {r : Nat}
    (u v : Fin r → Fin 6 → F3) (w : Fin r → Fin 7 → F3)
    (h : IsScheme3F3 (PolyPartF3 6 7) r u v w)
    (t0 : Fin r) (ht0 : u t0 ⟨5, by decide⟩ = f3One) :
    ∃ (u' v' : Fin r → Fin 6 → F3) (w' : Fin r → Fin 7 → F3),
      IsScheme3F3 (PolyPartF3 6 7) r u' v' w' ∧
      (∀ i : Fin 6, u' t0 i = if i.val = 5 then f3One else f3Zero) := by
  let s := reduceToE5 t0 (u, v, w)
  refine ⟨s.1, s.2.1, s.2.2, IsScheme3F3_reduceToE5 t0 h, ?_⟩
  intro i
  change (reduceToE5 t0 (u, v, w)).1 t0 i = _
  rw [reduceToE5_fst_eq, vec6From5_eq (u t0) ht0]
  exact f3_m67_all_to_e5 _ _ _ _ _ i

/-- Restricted `5 × 6 × 7` tensor `TH = M(6, 7)|_{a_5 = 0}` over F_3. -/
def F3_M67_TH : Fin 5 → Fin 6 → Fin 7 → F3 :=
  fun i j k => if i.val + j.val = k.val then f3One else f3Zero

private theorem exists_nz_of_sumF3_nz_m67 {α : Type} {l : List α} {f : α → F3}
    (h : sumF3 l f ≠ f3Zero) : ∃ a ∈ l, f a ≠ f3Zero := by
  induction l with
  | nil => exact absurd rfl h
  | cons a xs ih =>
    simp only [sumF3] at h
    by_cases hfa : f a = f3Zero
    · rw [hfa, f3Add_zero_left] at h
      obtain ⟨b, hb, hfb⟩ := ih h
      exact ⟨b, by simp [hb], hfb⟩
    · exact ⟨a, by simp, hfa⟩

private theorem f3Mul_ne_zero_left_m67 : ∀ a b : F3, f3Mul a b ≠ f3Zero → a ≠ f3Zero := by decide
private theorem f3One_ne_zero_m67 : f3One ≠ f3Zero := by decide
private theorem f3Mul_two_two_cancel :
    ∀ a b c : F3, f3Mul (f3Mul (f3Mul f3Two a) b) (f3Mul f3Two c) = f3Mul (f3Mul a b) c := by
  decide
private theorem f3Mul_two_two_eq_one : f3Mul f3Two f3Two = f3One := by decide

/-- **End-to-End Pure-Kernel Reduction (`M(6,7)` → `F3_M67_TH = M(6,7)|_{a_5=0}`)**:
    Every rank-`r` bilinear scheme of `PolyPartF3 6 7` satisfies `1 ≤ r` and induces a
    rank-`(r - 1)` bilinear scheme of `F3_M67_TH` (handling both `u t0 5 = 1` and `u t0 5 = 2`). -/
theorem F3_M67_reduce_to_TH {r : Nat}
    (u v : Fin r → Fin 6 → F3) (w : Fin r → Fin 7 → F3)
    (h : IsScheme3F3 (PolyPartF3 6 7) r u v w) :
    1 ≤ r ∧ ∃ (u' : Fin (r - 1) → Fin 5 → F3) (v' : Fin (r - 1) → Fin 6 → F3)
      (w' : Fin (r - 1) → Fin 7 → F3), IsScheme3F3 F3_M67_TH (r - 1) u' v' w' := by
  have h505 :
      sumF3 (List.finRange r)
        (fun t => f3Mul (f3Mul (u t ⟨5, by decide⟩) (v t ⟨0, by decide⟩)) (w t ⟨5, by decide⟩)) ≠
      f3Zero := by
    rw [h ⟨5, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩]
    exact f3One_ne_zero_m67
  obtain ⟨t0, _, ht0_all⟩ := exists_nz_of_sumF3_nz_m67 h505
  have ht0 : u t0 ⟨5, by decide⟩ ≠ f3Zero :=
    f3Mul_ne_zero_left_m67 _ _ (f3Mul_ne_zero_left_m67 _ _ ht0_all)
  have hr1 : 1 ≤ r := by have := t0.isLt; omega
  have hnorm :
      ∃ (u0 v0 : Fin r → Fin 6 → F3) (w0 : Fin r → Fin 7 → F3),
        IsScheme3F3 (PolyPartF3 6 7) r u0 v0 w0 ∧ u0 t0 ⟨5, by decide⟩ = f3One := by
    rcases hval : u t0 ⟨5, by decide⟩ with ⟨d, hd⟩
    match d, hd with
    | 0, _ => exact absurd hval ht0
    | 1, _ => exact ⟨u, v, w, h, hval⟩
    | 2, _ =>
      refine ⟨(fun t i => f3Mul f3Two (u t i)), v, (fun t k => f3Mul f3Two (w t k)), ?_, ?_⟩
      · intro i j k
        rw [← h i j k]
        apply sumF3_congr; intro t _
        exact f3Mul_two_two_cancel _ _ _
      · change f3Mul f3Two (u t0 ⟨5, by decide⟩) = f3One
        rw [hval]
        exact f3Mul_two_two_eq_one
  obtain ⟨u0, v0, w0, h0, hu0_t0⟩ := hnorm
  obtain ⟨u1, v1, w1, h1, hu1_t0⟩ := F3_M67_aut243_reduction u0 v0 w0 h0 t0 hu0_t0
  let rem : List (Fin r) := (List.finRange r).erase t0
  have hrem_len : rem.length = r - 1 := by
    have := List.length_erase_of_mem (List.mem_finRange t0)
    simp only [List.length_finRange] at this; exact this
  let idx : Fin (r - 1) → Fin r := fun s => rem[s.val]'(by omega)
  let u' : Fin (r - 1) → Fin 5 → F3 := fun s i => u1 (idx s) ⟨i.val, by omega⟩
  let v' : Fin (r - 1) → Fin 6 → F3 := fun s j => v1 (idx s) j
  let w' : Fin (r - 1) → Fin 7 → F3 := fun s k => w1 (idx s) k
  refine ⟨hr1, u', v', w', ?_⟩
  intro i j k
  let i6 : Fin 6 := ⟨i.val, by omega⟩
  have hfull := h1 i6 j k
  have hrem_map : rem = (List.finRange (r - 1)).map idx := by
    apply List.ext_getElem (by simp [hrem_len]); intro a _ _; simp [idx]
  have hmap_sum : ∀ (l : List (Fin (r - 1))) (g : Fin (r - 1) → Fin r) (f : Fin r → F3),
      sumF3 (l.map g) f = sumF3 l (fun s => f (g s)) := by
    intro l g f; induction l with | nil => rfl | cons a xs ih => simp [sumF3, ih]
  have heq_rem :
      sumF3 rem (fun t => f3Mul (f3Mul (u1 t i6) (v1 t j)) (w1 t k)) =
      sumF3 (List.finRange (r - 1)) (fun s => f3Mul (f3Mul (u' s i) (v' s j)) (w' s k)) := by
    rw [hrem_map, hmap_sum]
  rw [← heq_rem]
  have hp := List.perm_cons_erase (List.mem_finRange t0)
  rw [sumF3_perm_local hp, sumF3] at hfull
  have hz : u1 t0 i6 = f3Zero := by
    rw [hu1_t0 i6]; have : i6.val ≠ 5 := by simp only [i6]; have := i.isLt; omega
    simp [this]
  rw [hz, f3Mul_zero_left, f3Mul_zero_left, f3Add_zero_left] at hfull
  exact hfull

/-! ### 3. Pure-Kernel Sharpness Witnesses (`schemes/F3/M6_7_r14.json` and `schemes/F3/T7_r16.json`) -/

def f3M67U14Rows : List (List Nat) :=
  [[1,0,0,0,0,0], [0,1,0,0,2,0], [1,2,0,1,0,0], [1,0,1,0,1,0],
   [0,1,0,2,1,0], [0,1,2,1,1,0], [0,1,1,2,1,0], [0,0,1,2,2,1],
   [1,0,1,2,2,1], [0,1,1,2,2,1], [1,1,1,2,2,1], [1,1,2,1,2,0],
   [1,2,0,2,2,0], [1,0,1,0,2,0]]

def f3M67V14Rows : List (List Nat) := f3M67U14Rows

def f3M67W14Rows : List (List Nat) :=
  [[1,0,0,1,1,2,2], [0,0,1,0,0,0,1], [0,0,1,0,1,1,2], [0,0,1,1,1,0,1],
   [0,0,2,1,0,1,0], [0,0,1,1,2,2,2], [0,0,0,2,0,1,1], [0,1,2,2,2,0,0],
   [0,2,1,1,1,0,2], [0,2,1,1,1,2,0], [0,1,2,2,2,1,1], [0,0,2,0,1,2,0],
   [0,0,0,2,2,2,2], [0,0,2,2,0,1,2]]

def f3M67U14 : Fin 14 → Fin 6 → F3 := matFromRowsF3 f3M67U14Rows
def f3M67V14 : Fin 14 → Fin 6 → F3 := matFromRowsF3 f3M67V14Rows
def f3M67W14 : Fin 14 → Fin 7 → F3 := matFromRowsF3 f3M67W14Rows

/-- Positive control 1: `PolyPartF3 6 7` admits a rank-14 scheme over F_3. -/
theorem F3_M67_r14_valid : IsScheme3F3 (PolyPartF3 6 7) 14 f3M67U14 f3M67V14 f3M67W14 := by
  unfold IsScheme3F3 PolyPartF3 f3M67U14 f3M67V14 f3M67W14
  decide

theorem F3_M67_r14_exists :
    ∃ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 7 → F3),
      IsScheme3F3 (PolyPartF3 6 7) 14 u v w :=
  ⟨f3M67U14, f3M67V14, f3M67W14, F3_M67_r14_valid⟩

/-- Derived positive control: `F3_M67_TH` admits a rank-13 scheme over F_3 via `F3_M67_reduce_to_TH`. -/
theorem F3_TH_r13_exists :
    ∃ (u' : Fin 13 → Fin 5 → F3) (v' : Fin 13 → Fin 6 → F3) (w' : Fin 13 → Fin 7 → F3),
      IsScheme3F3 F3_M67_TH 13 u' v' w' :=
  (F3_M67_reduce_to_TH f3M67U14 f3M67V14 f3M67W14 F3_M67_r14_valid).2

def f3T7U16Rows : List (List Nat) :=
  [[1,0,0,0,0,0,0], [1,0,0,1,0,0,0], [0,0,1,1,0,0,0], [0,1,0,0,1,0,0],
   [1,2,1,0,1,0,0], [1,0,1,1,1,0,0], [0,1,2,1,1,0,0], [1,2,2,1,1,0,0],
   [1,1,2,2,1,0,0], [1,1,2,1,2,0,0], [0,0,1,2,0,1,0], [1,0,1,2,0,1,0],
   [0,1,1,2,0,1,0], [1,1,1,2,0,1,0], [0,1,2,1,1,0,1], [1,1,2,1,1,0,1]]

def f3T7V16Rows : List (List Nat) := f3T7U16Rows

def f3T7W16Rows : List (List Nat) :=
  [[1,0,0,0,1,1,0], [0,0,1,1,0,0,2], [0,0,1,2,1,2,2], [0,0,1,2,0,2,2],
   [0,0,1,1,1,0,1], [0,0,2,0,0,0,1], [0,0,0,2,1,0,1], [0,0,0,1,0,2,1],
   [0,0,1,2,2,0,1], [0,0,1,1,2,2,2], [0,1,2,2,0,2,0], [0,2,1,1,0,1,2],
   [0,2,1,1,0,0,0], [0,1,2,2,0,0,1], [0,0,0,0,0,0,2], [0,0,0,0,0,0,1]]

def f3T7U16 : Fin 16 → Fin 7 → F3 := matFromRowsF3 f3T7U16Rows
def f3T7V16 : Fin 16 → Fin 7 → F3 := matFromRowsF3 f3T7V16Rows
def f3T7W16 : Fin 16 → Fin 7 → F3 := matFromRowsF3 f3T7W16Rows

/-- Positive control 2: `PolyTruncF3 7` admits a rank-16 scheme over F_3. -/
theorem F3_T7_r16_valid : IsScheme3F3 (PolyTruncF3 7) 16 f3T7U16 f3T7V16 f3T7W16 := by
  unfold IsScheme3F3 PolyTruncF3 f3T7U16 f3T7V16 f3T7W16
  decide

theorem F3_T7_r16_exists :
    ∃ (u v w : Fin 16 → Fin 7 → F3),
      IsScheme3F3 (PolyTruncF3 7) 16 u v w :=
  ⟨f3T7U16, f3T7V16, f3T7W16, F3_T7_r16_valid⟩

/-! ### 4. 1-Trit Bug-Injection Negative Controls -/

def f3M67W14Bad (t : Fin 14) (k : Fin 7) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (f3M67W14 t k) f3One else f3M67W14 t k

theorem F3_M67_r14_corrupted_fails :
    ¬ IsScheme3F3 (PolyPartF3 6 7) 14 f3M67U14 f3M67V14 f3M67W14Bad := by
  intro h
  have hbad := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  have hdec :
      sumF3 (List.finRange 14) (fun t =>
        f3Mul (f3Mul (f3M67U14 t ⟨0, by decide⟩) (f3M67V14 t ⟨0, by decide⟩))
          (f3M67W14Bad t ⟨0, by decide⟩)) ≠
      PolyPartF3 6 7 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ := by
    decide
  exact hdec hbad

def f3M67Gen0CBad : Fin 7 → Fin 7 → F3 :=
  matFromRowsF3
    [[1,0,0,0,0,0,0], [1,1,0,0,0,0,0], [1,0,1,0,0,0,0], [2,2,2,1,0,0,0],
     [1,1,1,1,1,0,0], [0,1,0,1,0,1,0], [1,0,0,1,2,2,2]]

theorem f3_m67_gen0_corrupted_fails :
    ¬ (∀ i' j' : Fin 6, ∀ k' : Fin 7,
      transformTensorF3 (PolyPartF3 6 7) (f3M67A ⟨0, by decide⟩) (f3M67A ⟨0, by decide⟩)
        f3M67Gen0CBad i' j' k' =
      PolyPartF3 6 7 i' j' k') := by
  intro h
  have hbad := h ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩
  rw [transform_PolyPartF3_67_eq] at hbad
  have hdec :
      sumF3 (List.finRange 6) (fun i =>
        sumF3 (List.finRange 6) (fun j =>
          if hlt : i.val + j.val < 7 then
            f3Mul (f3Mul (f3M67A ⟨0, by decide⟩ ⟨5, by decide⟩ i)
              (f3M67A ⟨0, by decide⟩ ⟨1, by decide⟩ j))
              (f3M67Gen0CBad ⟨6, by decide⟩ ⟨i.val + j.val, hlt⟩)
          else f3Zero)) ≠
      PolyPartF3 6 7 ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩ := by
    decide
  exact hdec hbad

end F3M67Symmetry

#print axioms F3M67Symmetry.F3_M67_aut243_reduction
#print axioms F3M67Symmetry.F3_M67_reduce_to_TH
#print axioms F3M67Symmetry.F3_M67_r14_exists
#print axioms F3M67Symmetry.F3_TH_r13_exists
#print axioms F3M67Symmetry.F3_T7_r16_exists
