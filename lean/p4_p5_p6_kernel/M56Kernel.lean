import Meaning
import Spec
import CoreLemmas
import Lemma23

set_option maxHeartbeats 2000000

/-!
# Pure Lean-4 Kernel Proof of `F2: rk(M(5,6)) = 12` and `F2: rk(T_6) = 14` (`M56Kernel.lean`)

Zero Mathlib, zero `native_decide`, zero `sorry`, zero B&B branching, zero SAT.
Proves directly in the Lean 4 kernel:
  1. `M56_no_scheme_11`: `¬ IsScheme (PolyPartF2 5 6) 11 u v w` (`rk_{F_2}(M(5,6)) >= 12`).
  2. `T6_no_scheme_13`: `¬ IsScheme (PolyTruncF2 6) 13 u v w` (`rk_{F_2}(T_6) >= 14`, 1-line corollary of `Lemma23.T_no_scheme_of_M`).
  3. `M56_r12_valid` & `T6_r14_valid`: sharpness witnesses (`rk_{F_2}(M(5,6)) = 12`, `rk_{F_2}(T_6) = 14`).
  4. Positive & negative (1-bit corruption) controls.
-/

open Meaning F2Schemata

namespace M56Kernel

/-! ### 1. Tensors `M56 = PolyPartF2 5 6`, `TH = M56|_{a_4 = 0}`, and Bit Encodings -/

abbrev M56 : Fin 5 → Fin 5 → Fin 6 → Bool := PolyPartF2 5 6

def TH : Fin 4 → Fin 5 → Fin 6 → Bool :=
  fun i j k => decide (i.val + j.val = k.val)

def vecN (n a : Nat) : Fin n → Bool :=
  fun i => (a >>> i.val) &&& 1 == 1

def matOfRows (m n : Nat) (rows : List Nat) : Fin m → Fin n → Bool :=
  fun i j => ((rows.getD i.val 0) >>> j.val) &&& 1 == 1

def matT {m n : Nat} (M : Fin m → Fin n → Bool) : Fin n → Fin m → Bool :=
  fun j i => M i j

private theorem finRange2_eq : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
private theorem finRange4_eq : List.finRange 4 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
private theorem finRange5_eq : List.finRange 5 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
private theorem finRange6_eq : List.finRange 6 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide

def code4 (x : Fin 4 → Bool) : Nat :=
  (if x ⟨0, by decide⟩ then 1 else 0) +
  (if x ⟨1, by decide⟩ then 2 else 0) +
  (if x ⟨2, by decide⟩ then 4 else 0) +
  (if x ⟨3, by decide⟩ then 8 else 0)

def code5 (x : Fin 5 → Bool) : Nat :=
  (if x ⟨0, by decide⟩ then 1 else 0) +
  (if x ⟨1, by decide⟩ then 2 else 0) +
  (if x ⟨2, by decide⟩ then 4 else 0) +
  (if x ⟨3, by decide⟩ then 8 else 0) +
  (if x ⟨4, by decide⟩ then 16 else 0)

theorem code4_lt (x : Fin 4 → Bool) : code4 x < 16 := by
  unfold code4
  cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;>
    cases x ⟨2, by decide⟩ <;> cases x ⟨3, by decide⟩ <;> decide

theorem code5_lt (x : Fin 5 → Bool) : code5 x < 32 := by
  unfold code5
  cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
    cases x ⟨3, by decide⟩ <;> cases x ⟨4, by decide⟩ <;> decide

theorem vecN_code4 (x : Fin 4 → Bool) : vecN 4 (code4 x) = x := by
  funext ⟨i, hi⟩
  unfold vecN code4
  cases h0 : x ⟨0, by decide⟩ <;> cases h1 : x ⟨1, by decide⟩ <;>
    cases h2 : x ⟨2, by decide⟩ <;> cases h3 : x ⟨3, by decide⟩ <;>
    match i, hi with
    | 0, _ => simpa using h0.symm
    | 1, _ => simpa using h1.symm
    | 2, _ => simpa using h2.symm
    | 3, _ => simpa using h3.symm

theorem vecN_code5 (x : Fin 5 → Bool) : vecN 5 (code5 x) = x := by
  funext ⟨i, hi⟩
  unfold vecN code5
  cases h0 : x ⟨0, by decide⟩ <;> cases h1 : x ⟨1, by decide⟩ <;> cases h2 : x ⟨2, by decide⟩ <;>
    cases h3 : x ⟨3, by decide⟩ <;> cases h4 : x ⟨4, by decide⟩ <;>
    match i, hi with
    | 0, _ => simpa using h0.symm
    | 1, _ => simpa using h1.symm
    | 2, _ => simpa using h2.symm
    | 3, _ => simpa using h3.symm
    | 4, _ => simpa using h4.symm

theorem code5_ge16_of_bit4 (x : Fin 5 → Bool) (h : x ⟨4, by decide⟩ = true) : 16 ≤ code5 x := by
  unfold code5; rw [h]; simp

def dot4N (x a : Nat) : Bool :=
  dot (vecN 4 x) (vecN 4 a)

theorem dot_vecN4_eq (x : Fin 4 → Bool) (a : Nat) :
    dot x (vecN 4 a) = dot4N (code4 x) a := by
  unfold dot4N; rw [vecN_code4]

/-! ### 2. Hyperplane Reduction `M(5,6)` (rank 11) → `TH` (rank 10) via `Aut(M(5,6))` (order 16) -/

def autA_rows : List (List Nat) := [
  [1, 2, 4, 8, 16], [17, 2, 4, 8, 16], [1, 18, 4, 8, 16], [17, 18, 4, 8, 16],
  [21, 2, 20, 8, 16], [5, 2, 20, 8, 16], [21, 18, 20, 8, 16], [5, 18, 20, 8, 16],
  [5, 30, 4, 24, 16], [21, 30, 4, 24, 16], [5, 14, 4, 24, 16], [21, 14, 4, 24, 16],
  [1, 14, 20, 24, 16], [17, 14, 20, 24, 16], [1, 30, 20, 24, 16], [17, 30, 20, 24, 16]
]

def autC_rows : List (List Nat) := [
  [1, 2, 4, 8, 16, 32], [1, 2, 4, 8, 16, 34], [1, 2, 4, 8, 18, 32], [1, 2, 4, 8, 18, 34],
  [1, 2, 4, 10, 17, 40], [1, 2, 4, 10, 17, 42], [1, 2, 4, 10, 19, 40], [1, 2, 4, 10, 19, 42],
  [1, 2, 6, 8, 31, 42], [1, 2, 6, 8, 31, 40], [1, 2, 6, 8, 29, 42], [1, 2, 6, 8, 29, 40],
  [1, 2, 6, 10, 28, 32], [1, 2, 6, 10, 28, 34], [1, 2, 6, 10, 30, 32], [1, 2, 6, 10, 30, 34]
]

def autA (h : Fin 16) : Fin 5 → Fin 5 → Bool := matOfRows 5 5 (autA_rows.getD h.val [])
def autC (h : Fin 16) : Fin 6 → Fin 6 → Bool := matOfRows 6 6 (autC_rows.getD h.val [])

theorem aut_preserves_M56 :
    ∀ (h : Fin 16) (i j : Fin 5) (k : Fin 6),
      transformTensor M56 (autA h) (autA h) (autC h) i j k = M56 i j k := by
  decide

theorem aut_maps_to_e4 :
    ∀ (h : Fin 16) (i : Fin 5),
      matVec (autA h) (vecN 5 (16 + h.val)) i = decide (i.val = 4) := by
  decide

private theorem exists_true_of_lx_true_local {α : Type} {l : List α} {f : α → Bool}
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

private theorem lx_map_local {α β : Type} (l : List α) (g : α → β) (f : β → Bool) :
    lx (l.map g) f = lx l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lx, ih]

private theorem lx_finRange_drop {n : Nat} (t0 : Fin (n + 1)) (f : Fin (n + 1) → Bool)
    (h0 : f t0 = false) :
    lx (List.finRange (n + 1)) f =
    lx (List.finRange n) (fun t => f (if t.val < t0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩)) := by
  have ht0lt : t0.val < n + 1 := t0.isLt
  let g : Fin n → Fin (n + 1) := fun t => if t.val < t0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
  have hmem : t0 ∈ List.finRange (n + 1) := List.mem_finRange t0
  rw [lx_erase hmem, h0, Bool.false_xor]
  have heq : (List.finRange (n + 1)).erase t0 = (List.finRange n).map g := by
    have hsplit : List.finRange (n + 1) =
        (List.finRange t0.val).map (fun t => ⟨t.val, by omega⟩) ++
        (t0 :: (List.finRange (n - t0.val)).map (fun t => ⟨t.val + t0.val + 1, by omega⟩)) := by
      apply List.ext_getElem
      · simp; omega
      · intro p hp1 hp2
        simp only [List.length_finRange] at hp1
        simp only [List.getElem_finRange]
        by_cases hlt : p < t0.val
        · rw [List.getElem_append_left (by simp; omega)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          by_cases heq' : p = t0.val
          · subst heq'
            simp [Fin.ext_iff]
          · have hsub : p - ((List.finRange t0.val).map (fun t => (⟨t.val, by omega⟩ : Fin (n + 1)))).length =
                (p - t0.val - 1) + 1 := by simp; omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
            apply Fin.ext; simp; omega
    have hnotmem : t0 ∉ (List.finRange t0.val).map (fun t => (⟨t.val, by omega⟩ : Fin (n + 1))) := by
      intro hm; rcases List.mem_map.mp hm with ⟨t, _, ht⟩
      have := congrArg Fin.val ht; dsimp at this; omega
    have her : (List.finRange (n + 1)).erase t0 =
        (List.finRange t0.val).map (fun t => (⟨t.val, by omega⟩ : Fin (n + 1))) ++
        (List.finRange (n - t0.val)).map (fun t => (⟨t.val + t0.val + 1, by omega⟩ : Fin (n + 1))) := by
      rw [hsplit, List.erase_append_right _ hnotmem]; simp
    apply List.ext_getElem
    · rw [her]; simp; omega
    · intro idx h1 h2
      rw [List.length_map, List.length_finRange] at h2
      simp only [her, List.getElem_map, List.getElem_finRange]
      by_cases hlt : idx < t0.val
      · rw [List.getElem_append_left (by simp; omega)]
        simp [g, hlt]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, g]
        apply Fin.ext; simp [hlt]; omega
  rw [heq, lx_map_local]

theorem M56_reduce_to_TH {u v : Fin 11 → Fin 5 → Bool} {w : Fin 11 → Fin 6 → Bool}
    (h : IsScheme M56 11 u v w) :
    ∃ (u' : Fin 10 → Fin 4 → Bool) (v' : Fin 10 → Fin 5 → Bool) (w' : Fin 10 → Fin 6 → Bool),
      IsScheme3 TH 10 u' v' w' := by
  have hsch3 : IsScheme3 M56 11 u v w := (isScheme_iff _ _ _ _ _).mp h
  have h1 := hsch3 ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩
  have hm56 : M56 ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide
  rw [hm56] at h1
  obtain ⟨t0, _, ht0⟩ := exists_true_of_lx_true_local h1
  have hu4 : u t0 ⟨4, by decide⟩ = true := by
    cases hbit : u t0 ⟨4, by decide⟩ with
    | true => rfl
    | false => rw [hbit] at ht0; simp at ht0
  have hge16 : 16 ≤ code5 (u t0) := code5_ge16_of_bit4 (u t0) hu4
  have hlt32 : code5 (u t0) < 32 := code5_lt (u t0)
  let hh : Fin 16 := ⟨code5 (u t0) - 16, by omega⟩
  have haut := IsScheme3_of_aut hsch3 (autA hh) (autA hh) (autC hh) (aut_preserves_M56 hh)
  have hu0 : matVec (autA hh) (u t0) = fun i => decide (i.val = 4) := by
    funext i
    have hvec : u t0 = vecN 5 (16 + hh.val) := by
      have : 16 + hh.val = code5 (u t0) := by dsimp [hh]; omega
      rw [this, vecN_code5]
    rw [hvec, aut_maps_to_e4 hh i]
  let drop : Fin 10 → Fin 11 := fun t => if t.val < t0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
  refine ⟨fun t i => matVec (autA hh) (u (drop t)) ⟨i.val, by omega⟩,
          fun t => matVec (autA hh) (v (drop t)),
          fun t => matVec (autC hh) (w (drop t)), ?_⟩
  intro i j k
  have hraw := haut ⟨i.val, by omega⟩ j k
  have hzero : (matVec (autA hh) (u t0) ⟨i.val, by omega⟩ &&
      matVec (autA hh) (v t0) j && matVec (autC hh) (w t0) k) = false := by
    rw [hu0]; have hne : i.val ≠ 4 := by omega
    simp [hne]
  rw [lx_finRange_drop t0 _ hzero] at hraw
  exact hraw

/-! ### 3. 1D Slice Ranks and 2D Algebraic Plane Bounds on `TH` -/

def srkTH (a : Nat) : Nat :=
  if a == 8 then 3 else if a == 4 || a == 12 then 4 else 5

private theorem srkTH_le5 (a : Nat) : srkTH a ≤ 5 := by
  unfold srkTH
  split
  · omega
  · split <;> omega

def basis5 (j : Fin 5) : Fin 5 → Bool := fun j' => decide (j' = j)

theorem indep_TH_1d :
    ∀ a : Fin 15,
      indepCheck (srkTH (a.val + 1)) 6
        (fun l => slice TH (vecN 4 (a.val + 1)) (basis5 ⟨l.val, Nat.lt_of_lt_of_le l.isLt (srkTH_le5 _)⟩)) = true := by
  decide

theorem TH_1d_lb {r : Nat} {u : Fin r → Fin 4 → Bool} {v : Fin r → Fin 5 → Bool} {w : Fin r → Fin 6 → Bool}
    (h : IsScheme3 TH r u v w) (a : Nat) (ha1 : 1 ≤ a) (ha15 : a ≤ 15) :
    srkTH a ≤ (active u (vecN 4 a)).length := by
  let af : Fin 15 := ⟨a - 1, by omega⟩
  have haval : af.val + 1 = a := by dsimp [af]; omega
  rw [← haval]
  have hchk := indep_TH_1d af
  exact weight_bound h (vecN 4 (af.val + 1))
    (fun l => basis5 ⟨l.val, Nat.lt_of_lt_of_le l.isLt (srkTH_le5 _)⟩)
    (indep_of_check hchk)

def active2 {na r : Nat} (u : Fin r → Fin na → Bool) (a b : Fin na → Bool) : List (Fin r) :=
  (List.finRange r).filter (fun t => dot (u t) a || dot (u t) b)

private theorem dot_xor_right {na : Nat} (x a b : Fin na → Bool) :
    dot x (fun i => xor (a i) (b i)) = xor (dot x a) (dot x b) := by
  unfold dot
  rw [← lx_xor]
  apply lx_congr; intro i _
  cases h1 : x i <;> cases h2 : a i <;> cases h3 : b i <;> simp [h1, h2, h3]

theorem active2_double_count {na r : Nat} (u : Fin r → Fin na → Bool) (a b : Fin na → Bool) :
    2 * (active2 u a b).length =
    (active u a).length + (active u b).length + (active u (fun i => xor (a i) (b i))).length := by
  unfold active2 active
  have hgen : ∀ l : List (Fin r),
      2 * (l.filter (fun t => dot (u t) a || dot (u t) b)).length =
      (l.filter (fun t => dot (u t) a)).length +
      (l.filter (fun t => dot (u t) b)).length +
      (l.filter (fun t => dot (u t) (fun i => xor (a i) (b i)))).length := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.filter_cons]
      have hdx : dot (u t) (fun i => xor (a i) (b i)) = xor (dot (u t) a) (dot (u t) b) := dot_xor_right _ _ _
      rw [hdx]
      cases ha : dot (u t) a <;> cases hb : dot (u t) b <;> simp <;> omega
  exact hgen (List.finRange r)

theorem vecN4_xor (a b : Nat) (i : Fin 4) :
    xor (vecN 4 a i) (vecN 4 b i) = vecN 4 (a ^^^ b) i := by
  rcases i with ⟨i, hi⟩
  unfold vecN
  have hbit : ∀ (x y k : Nat),
      xor (((x >>> k) &&& 1) == 1) (((y >>> k) &&& 1) == 1) = ((((x ^^^ y) >>> k) &&& 1) == 1) := by
    intro x y k
    have h1 : ((x ^^^ y) >>> k) &&& 1 = ((x >>> k) &&& 1) ^^^ ((y >>> k) &&& 1) := by
      rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
    rw [h1]
    have hx : (x >>> k) &&& 1 < 2 := by
      rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hy : (y >>> k) &&& 1 < 2 := by
      rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    match (x >>> k) &&& 1, hx, (y >>> k) &&& 1, hy with
    | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ => rfl
  exact hbit a b i

theorem TH_2d_alg {r : Nat} {u : Fin r → Fin 4 → Bool} {v : Fin r → Fin 5 → Bool} {w : Fin r → Fin 6 → Bool}
    (h : IsScheme3 TH r u v w) (a b : Nat)
    (ha1 : 1 ≤ a) (ha15 : a ≤ 15) (hb1 : 1 ≤ b) (hb15 : b ≤ 15) (hne : a ≠ b)
    (hs1 : srkTH a = 5) (hs2 : srkTH b = 5) (hs3 : srkTH (a ^^^ b) = 5) :
    8 ≤ (active2 u (vecN 4 a) (vecN 4 b)).length := by
  have hc1 : 1 ≤ a ^^^ b ∧ a ^^^ b ≤ 15 := by
    have : ∀ x y : Fin 16, 1 ≤ x.val → 1 ≤ y.val → x.val ≠ y.val →
        1 ≤ (x.val ^^^ y.val) ∧ (x.val ^^^ y.val) ≤ 15 := by decide
    exact this ⟨a, by omega⟩ ⟨b, by omega⟩ ha1 hb1 hne
  have h1 := TH_1d_lb h a ha1 ha15
  have h2 := TH_1d_lb h b hb1 hb15
  have h3 := TH_1d_lb h (a ^^^ b) hc1.1 hc1.2
  have hdc := active2_double_count u (vecN 4 a) (vecN 4 b)
  have hxor : (fun i => xor (vecN 4 a i) (vecN 4 b i)) = vecN 4 (a ^^^ b) := by
    funext i; exact vecN4_xor a b i
  rw [hxor] at hdc
  omega

/-! ### 4. Canonical Jordan Pencil `(T1, T8)` Has Bilinear Rank `>= 8` + 4 Transports -/

def T1 : Fin 5 → Fin 6 → Bool := fun j k => decide (j.val = k.val)
def T8 : Fin 5 → Fin 6 → Bool := fun j k => decide (j.val + 3 = k.val)

def jordanPencil : Fin 2 → Fin 5 → Fin 6 → Bool :=
  fun i j k => if i.val == 0 then T1 j k else T8 j k

-- Standalone finite checks (zero free variables!) for `jordan_canonical_rank_ge_8`
private theorem chk_jp_T1 : indepCheck 5 6 (fun l : Fin 5 => slice jordanPencil (vecN 2 1) (basis5 l)) = true := by decide
private theorem chk_jp_T8 : indepCheck 3 6 (fun l : Fin 3 => slice jordanPencil (vecN 2 2) (basis5 ⟨l.val, by omega⟩)) = true := by decide
private theorem chk_jp_T18 : indepCheck 5 6 (fun l : Fin 5 => slice jordanPencil (vecN 2 3) (basis5 l)) = true := by decide
private theorem ker_jp_T8_v3 : ∀ k, slice jordanPencil (vecN 2 2) (basis5 ⟨3, by decide⟩) k = false := by decide
private theorem ker_jp_T8_v4 : ∀ k, slice jordanPencil (vecN 2 2) (basis5 ⟨4, by decide⟩) k = false := by decide
private theorem chk_jp_T8_w : indepCheck 3 5 (fun l : Fin 3 => slice (fun i k j => jordanPencil i j k) (vecN 2 2) (vecN 6 (1 <<< (l.val + 3)))) = true := by decide
private theorem ker_jp_T8_w0 : ∀ j, slice (fun i k j => jordanPencil i j k) (vecN 2 2) (vecN 6 1) j = false := by decide
private theorem ker_jp_T8_w1 : ∀ j, slice (fun i k j => jordanPencil i j k) (vecN 2 2) (vecN 6 2) j = false := by decide
private theorem ker_jp_T8_w2 : ∀ j, slice (fun i k j => jordanPencil i j k) (vecN 2 2) (vecN 6 4) j = false := by decide
private theorem chk_jp_T1_w : indepCheck 5 5 (fun l : Fin 5 => slice (fun i k j => jordanPencil i j k) (vecN 2 1) (vecN 6 (1 <<< l.val))) = true := by decide
private theorem ker_jp_T1_w5 : ∀ j, slice (fun i k j => jordanPencil i j k) (vecN 2 1) (vecN 6 32) j = false := by decide
private theorem chk_jp_T18_w : indepCheck 5 5 (fun l : Fin 5 => slice (fun i k j => jordanPencil i j k) (vecN 2 3) (vecN 6 (1 <<< l.val))) = true := by decide
private theorem ker_jp_T18_w25 : ∀ j, slice (fun i k j => jordanPencil i j k) (vecN 2 3) (vecN 6 36) j = false := by decide

private theorem dot2_1 (x : Fin 2 → Bool) : dot x (vecN 2 1) = x 0 := by
  unfold dot vecN; rw [finRange2_eq]; simp [lx]

private theorem dot2_2 (x : Fin 2 → Bool) : dot x (vecN 2 2) = x 1 := by
  unfold dot vecN; rw [finRange2_eq]; simp [lx]

private theorem dot2_3 (x : Fin 2 → Bool) : dot x (vecN 2 3) = xor (x 0) (x 1) := by
  unfold dot vecN; rw [finRange2_eq]; simp [lx]

private theorem dot5_basis (x : Fin 5 → Bool) (j : Fin 5) : dot x (basis5 j) = x j := by
  rcases j with ⟨j, hj⟩
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => unfold dot basis5; rw [finRange5_eq]; simp [lx]

private theorem dot6_e0 (x : Fin 6 → Bool) : dot x (vecN 6 1) = x 0 := by
  unfold dot vecN; rw [finRange6_eq]; simp [lx]
private theorem dot6_e1 (x : Fin 6 → Bool) : dot x (vecN 6 2) = x 1 := by
  unfold dot vecN; rw [finRange6_eq]; simp [lx]
private theorem dot6_e2 (x : Fin 6 → Bool) : dot x (vecN 6 4) = x 2 := by
  unfold dot vecN; rw [finRange6_eq]; simp [lx]
private theorem dot6_e5 (x : Fin 6 → Bool) : dot x (vecN 6 32) = x 5 := by
  unfold dot vecN; rw [finRange6_eq]; simp [lx]
private theorem dot6_e25 (x : Fin 6 → Bool) : dot x (vecN 6 36) = xor (x 2) (x 5) := by
  unfold dot vecN; rw [finRange6_eq]; simp [lx]

private theorem jordan_case2_arith :
    ∀ (v2 v3 : Fin 32) (c0a c0b c0c c1a c1b c1c : Bool),
      (∀ j : Fin 5,
        xor (xor (c0a && decide (j.val = 2)) (c0b && vecN 5 v2.val j)) (c0c && vecN 5 v3.val j) =
        decide (j.val = 0)) →
      (∀ j : Fin 5,
        xor (xor (c1a && decide (j.val = 2)) (c1b && vecN 5 v2.val j)) (c1c && vecN 5 v3.val j) =
        decide (j.val = 1)) →
      vecN 5 v2.val 3 = false ∧
      vecN 5 v2.val 4 = false ∧
      vecN 5 v3.val 3 = false ∧
      vecN 5 v3.val 4 = false ∧
      ∀ (a2 a3 : Bool),
        (a2 && vecN 5 v2.val 0) = (a3 && vecN 5 v3.val 0) →
        (a2 && vecN 5 v2.val 1) = (a3 && vecN 5 v3.val 1) →
        a2 = false ∧ a3 = false := by
  decide

private theorem list_len2_exists {α : Type} (l : List α) (h : l.length = 2) :
    ∃ a b : α, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

private theorem vec_span2_e2 {p1 p2 : Fin 5 → Bool} {c1 c2 : Bool}
    (he2 : ∀ j : Fin 5, xor (p1 j && c1) (p2 j && c2) = decide (j.val = 2)) :
    ∃ vr : Fin 5 → Bool,
      ∀ (a1 a2 : Bool), ∃ (b0 br : Bool),
        ∀ j : Fin 5, xor (p1 j && a1) (p2 j && a2) = xor (decide (j.val = 2) && b0) (vr j && br) := by
  cases c1 <;> cases c2
  · have h2 := he2 2; simp at h2
  · refine ⟨p1, fun a1 a2 => ⟨a2, a1, fun j => ?_⟩⟩
    have hp2 : p2 j = decide (j.val = 2) := by
      have := he2 j; cases h1 : p1 j <;> cases h2 : p2 j <;> cases h3 : decide (j.val = 2) <;> simp_all
    rw [hp2]; cases p1 j <;> cases decide (j.val = 2) <;> cases a1 <;> cases a2 <;> simp
  · refine ⟨p2, fun a1 a2 => ⟨a1, a2, fun j => ?_⟩⟩
    have hp1 : p1 j = decide (j.val = 2) := by
      have := he2 j; cases h1 : p1 j <;> cases h2 : p2 j <;> cases h3 : decide (j.val = 2) <;> simp_all
    rw [hp1]
  · refine ⟨p1, fun a1 a2 => ⟨a2, xor a1 a2, fun j => ?_⟩⟩
    have hp2 : p2 j = xor (p1 j) (decide (j.val = 2)) := by
      have := he2 j; cases h1 : p1 j <;> cases h2 : p2 j <;> cases h3 : decide (j.val = 2) <;> simp_all
    rw [hp2]; cases p1 j <;> cases decide (j.val = 2) <;> cases a1 <;> cases a2 <;> simp

theorem jordan_canonical_rank_ge_8 {r : Nat} (hr : r ≤ 7)
    {u : Fin r → Fin 2 → Bool} {v : Fin r → Fin 5 → Bool} {w : Fin r → Fin 6 → Bool}
    (h : IsScheme3 jordanPencil r u v w) : False := by
  let S1 := (List.finRange r).filter (fun t => u t 0 && !u t 1)
  let S2 := (List.finRange r).filter (fun t => !u t 0 && u t 1)
  let S3 := (List.finRange r).filter (fun t => u t 0 && u t 1)
  let A1 := active u (vecN 2 1)
  let A2 := active u (vecN 2 2)
  let A3 := active u (vecN 2 3)
  have hA1 : A1.length = S1.length + S3.length := by
    dsimp [A1, S1, S3, active]
    have : ∀ l : List (Fin r),
        (l.filter (fun t => dot (u t) (vecN 2 1))).length =
        (l.filter (fun t => u t 0 && !u t 1)).length +
        (l.filter (fun t => u t 0 && u t 1)).length := by
      intro l; induction l with
      | nil => rfl
      | cons t l ih =>
        simp only [List.filter_cons]
        have hd : dot (u t) (vecN 2 1) = u t 0 := dot2_1 (u t)
        rw [hd]
        cases h0 : u t 0 <;> cases h1 : u t 1 <;> simp <;> omega
    exact this (List.finRange r)
  have hA2 : A2.length = S2.length + S3.length := by
    dsimp [A2, S2, S3, active]
    have : ∀ l : List (Fin r),
        (l.filter (fun t => dot (u t) (vecN 2 2))).length =
        (l.filter (fun t => !u t 0 && u t 1)).length +
        (l.filter (fun t => u t 0 && u t 1)).length := by
      intro l; induction l with
      | nil => rfl
      | cons t l ih =>
        simp only [List.filter_cons]
        have hd : dot (u t) (vecN 2 2) = u t 1 := dot2_2 (u t)
        rw [hd]
        cases h0 : u t 0 <;> cases h1 : u t 1 <;> simp <;> omega
    exact this (List.finRange r)
  have hA3 : A3.length = S1.length + S2.length := by
    dsimp [A3, S1, S2, active]
    have : ∀ l : List (Fin r),
        (l.filter (fun t => dot (u t) (vecN 2 3))).length =
        (l.filter (fun t => u t 0 && !u t 1)).length +
        (l.filter (fun t => !u t 0 && u t 1)).length := by
      intro l; induction l with
      | nil => rfl
      | cons t l ih =>
        simp only [List.filter_cons]
        have hd : dot (u t) (vecN 2 3) = xor (u t 0) (u t 1) := dot2_3 (u t)
        rw [hd]
        cases h0 : u t 0 <;> cases h1 : u t 1 <;> simp <;> omega
    exact this (List.finRange r)
  have htot : S1.length + S2.length + S3.length ≤ r := by
    dsimp [S1, S2, S3]
    have : ∀ l : List (Fin r),
        (l.filter (fun t => u t 0 && !u t 1)).length +
        (l.filter (fun t => !u t 0 && u t 1)).length +
        (l.filter (fun t => u t 0 && u t 1)).length ≤ l.length := by
      intro l; induction l with
      | nil => simp
      | cons t l ih =>
        simp only [List.filter_cons]
        cases h0 : u t 0 <;> cases h1 : u t 1 <;> simp <;> omega
    simpa using this (List.finRange r)
  have hrk1 : 5 ≤ A1.length := weight_bound h (vecN 2 1) (fun l : Fin 5 => basis5 l) (indep_of_check chk_jp_T1)
  have hrk2 : 3 ≤ A2.length := weight_bound h (vecN 2 2) (fun l : Fin 3 => basis5 ⟨l.val, by omega⟩) (indep_of_check chk_jp_T8)
  have hrk3 : 5 ≤ A3.length := weight_bound h (vecN 2 3) (fun l : Fin 5 => basis5 l) (indep_of_check chk_jp_T18)
  let M1 : Fin 5 → Fin 6 → Bool := fun j k => lx S1 (fun t => v t j && w t k)
  let M2 : Fin 5 → Fin 6 → Bool := fun j k => lx S2 (fun t => v t j && w t k)
  let M3 : Fin 5 → Fin 6 → Bool := fun j k => lx S3 (fun t => v t j && w t k)
  have hM13 : ∀ j k, xor (M1 j k) (M3 j k) = T1 j k := by
    intro j k
    have h0 := h 0 j k
    dsimp [jordanPencil] at h0
    rw [← h0]
    dsimp [M1, M3, S1, S3]
    have : ∀ l : List (Fin r),
        xor (lx (l.filter (fun t => u t 0 && !u t 1)) (fun t => v t j && w t k))
            (lx (l.filter (fun t => u t 0 && u t 1)) (fun t => v t j && w t k)) =
        lx l (fun t => u t 0 && v t j && w t k) := by
      intro l; induction l with
      | nil => rfl
      | cons t l ih =>
        simp only [List.filter_cons]
        cases h0 : u t 0 <;> cases h1 : u t 1
        · simp [h0, h1, lx, ih]
        · simp [h0, h1, lx, ih]
        · simp only [h0, h1, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, lx, Bool.xor_assoc]; rw [ih]
        · simp only [h0, h1, Bool.not_true, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, lx]; rw [← ih]; exact Bool.xor_left_comm _ _ _
    exact this (List.finRange r)
  have hM23 : ∀ j k, xor (M2 j k) (M3 j k) = T8 j k := by
    intro j k
    have h1 := h 1 j k
    dsimp [jordanPencil] at h1
    rw [← h1]
    dsimp [M2, M3, S2, S3]
    have : ∀ l : List (Fin r),
        xor (lx (l.filter (fun t => !u t 0 && u t 1)) (fun t => v t j && w t k))
            (lx (l.filter (fun t => u t 0 && u t 1)) (fun t => v t j && w t k)) =
        lx l (fun t => u t 1 && v t j && w t k) := by
      intro l; induction l with
      | nil => rfl
      | cons t l ih =>
        simp only [List.filter_cons]
        cases h0 : u t 0 <;> cases h1 : u t 1
        · simp [h0, h1, lx, ih]
        · simp only [h0, h1, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, lx, Bool.xor_assoc]; rw [ih]
        · simp [h0, h1, lx, ih]
        · simp only [h0, h1, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, lx]; rw [← ih]; exact Bool.xor_left_comm _ _ _
    exact this (List.finRange r)
  have hS3_sub_A2 : ∀ t ∈ S3, t ∈ A2 := by
    intro t ht; simp only [S3, A2, active, List.mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩; rw [dot2_2]; exact (Bool.and_eq_true _ _).mp ht.2 |>.2
  have hcases : (A2.length = 3 ∧ S1.length = 4) ∨ (S1.length = 3 ∧ S2.length = 2 ∧ S3.length = 2) := by omega
  rcases hcases with ⟨hA2_eq, hS1_eq⟩ | ⟨hS1_eq, hS2_eq, hS3_eq⟩
  · -- Case 1: |A2| = 3 = rk(T8), |S1| = 4
    have hfv3 := forcing h (vecN 2 2) (fun l : Fin 3 => basis5 ⟨l.val, by omega⟩) (indep_of_check chk_jp_T8) hA2_eq (basis5 3) ker_jp_T8_v3
    have hfv4 := forcing h (vecN 2 2) (fun l : Fin 3 => basis5 ⟨l.val, by omega⟩) (indep_of_check chk_jp_T8) hA2_eq (basis5 4) ker_jp_T8_v4
    have hfw0 := forcing_w h (vecN 2 2) (fun l : Fin 3 => vecN 6 (1 <<< (l.val + 3))) (indep_of_check chk_jp_T8_w) hA2_eq (vecN 6 1) ker_jp_T8_w0
    have hfw1 := forcing_w h (vecN 2 2) (fun l : Fin 3 => vecN 6 (1 <<< (l.val + 3))) (indep_of_check chk_jp_T8_w) hA2_eq (vecN 6 2) ker_jp_T8_w1
    have hfw2 := forcing_w h (vecN 2 2) (fun l : Fin 3 => vecN 6 (1 <<< (l.val + 3))) (indep_of_check chk_jp_T8_w) hA2_eq (vecN 6 4) ker_jp_T8_w2
    have hM3_zero_row : ∀ (j : Fin 5), (j.val = 3 ∨ j.val = 4) → ∀ k : Fin 6, M3 j k = false := by
      intro j hj k; dsimp [M3]; rw [lx_congr (g := fun _ => false), lx_false]; intro t ht
      have hta := hS3_sub_A2 t ht
      rcases hj with hj | hj
      · have hv := hfv3 t hta; rw [dot5_basis] at hv; rw [(Fin.ext hj : j = 3), hv]; rfl
      · have hv := hfv4 t hta; rw [dot5_basis] at hv; rw [(Fin.ext hj : j = 4), hv]; rfl
    have hM3_zero_col : ∀ (j : Fin 5) (k : Fin 6), k.val < 3 → M3 j k = false := by
      intro j k hk; dsimp [M3]; rw [lx_congr (g := fun _ => false), lx_false]; intro t ht
      have hta := hS3_sub_A2 t ht
      match k, hk with
      | ⟨0, _⟩, _ => have hw := hfw0 t hta; rw [dot6_e0] at hw; change (v t j && w t 0) = false; rw [hw]; simp
      | ⟨1, _⟩, _ => have hw := hfw1 t hta; rw [dot6_e1] at hw; change (v t j && w t 1) = false; rw [hw]; simp
      | ⟨2, _⟩, _ => have hw := hfw2 t hta; rw [dot6_e2] at hw; change (v t j && w t 2) = false; rw [hw]; simp
    have hM1_indep : ∀ c : Fin 5 → Bool, (∃ l, c l = true) →
        ∃ k : Fin 6, lx (List.finRange 5) (fun l => c l && M1 l k) = true := by
      intro c ⟨l0, hl0⟩
      by_cases hlow : c 0 = true ∨ c 1 = true ∨ c 2 = true
      · rcases hlow with hc0 | hc1 | hc2
        · refine ⟨0, ?_⟩
          have hcol : ∀ l : Fin 5, M1 l 0 = decide (l.val = 0) := fun l => by
            have := hM13 l 0; rw [hM3_zero_col l 0 (by decide), Bool.xor_false] at this; exact this
          have h0 : M1 0 0 = true := hcol 0
          have h1 : M1 1 0 = false := hcol 1
          have h2 : M1 2 0 = false := hcol 2
          have h3 : M1 3 0 = false := hcol 3
          have h4 : M1 4 0 = false := hcol 4
          rw [finRange5_eq]; simp [lx, h0, h1, h2, h3, h4, hc0]
        · refine ⟨1, ?_⟩
          have hcol : ∀ l : Fin 5, M1 l 1 = decide (l.val = 1) := fun l => by
            have := hM13 l 1; rw [hM3_zero_col l 1 (by decide), Bool.xor_false] at this; exact this
          have h0 : M1 0 1 = false := hcol 0
          have h1 : M1 1 1 = true := hcol 1
          have h2 : M1 2 1 = false := hcol 2
          have h3 : M1 3 1 = false := hcol 3
          have h4 : M1 4 1 = false := hcol 4
          rw [finRange5_eq]; simp [lx, h0, h1, h2, h3, h4, hc1]
        · refine ⟨2, ?_⟩
          have hcol : ∀ l : Fin 5, M1 l 2 = decide (l.val = 2) := fun l => by
            have := hM13 l 2; rw [hM3_zero_col l 2 (by decide), Bool.xor_false] at this; exact this
          have h0 : M1 0 2 = false := hcol 0
          have h1 : M1 1 2 = false := hcol 1
          have h2 : M1 2 2 = true := hcol 2
          have h3 : M1 3 2 = false := hcol 3
          have h4 : M1 4 2 = false := hcol 4
          rw [finRange5_eq]; simp [lx, h0, h1, h2, h3, h4, hc2]
      · have hc0' : c 0 = false := by cases h0 : c 0 <;> simp_all
        have hc1' : c 1 = false := by cases h1 : c 1 <;> simp_all
        have hc2' : c 2 = false := by cases h2 : c 2 <;> simp_all
        have hhi : c 3 = true ∨ c 4 = true := by
          rcases l0 with ⟨l0, hl0'⟩
          match l0, hl0' with
          | 0, _ => change c 0 = true at hl0; rw [hc0'] at hl0; cases hl0
          | 1, _ => change c 1 = true at hl0; rw [hc1'] at hl0; cases hl0
          | 2, _ => change c 2 = true at hl0; rw [hc2'] at hl0; cases hl0
          | 3, _ => exact Or.inl hl0
          | 4, _ => exact Or.inr hl0
        rcases hhi with hc3 | hc4
        · refine ⟨3, ?_⟩
          have h33 : M1 3 3 = true := by
            have := hM13 3 3; rw [hM3_zero_row 3 (Or.inl rfl), Bool.xor_false] at this; exact this
          have h43 : M1 4 3 = false := by
            have := hM13 4 3; rw [hM3_zero_row 4 (Or.inr rfl), Bool.xor_false] at this; exact this
          rw [finRange5_eq]; simp [lx, hc0', hc1', hc2', hc3, h33, h43]
        · refine ⟨4, ?_⟩
          have h34 : M1 3 4 = false := by
            have := hM13 3 4; rw [hM3_zero_row 3 (Or.inl rfl), Bool.xor_false] at this; exact this
          have h44 : M1 4 4 = true := by
            have := hM13 4 4; rw [hM3_zero_row 4 (Or.inr rfl), Bool.xor_false] at this; exact this
          rw [finRange5_eq]; simp [lx, hc0', hc1', hc2', hc4, h34, h44]
    have h5le := rank_le S1 w (fun l t => v t l) M1 (fun _ _ => rfl) hM1_indep
    omega
  · -- Case 2: |S1| = 3, |S2| = 2, |S3| = 2
    have hA1_eq : A1.length = 5 := by omega
    have hA3_eq : A3.length = 5 := by omega
    have hS1_sub_A1 : ∀ t ∈ S1, t ∈ A1 := by
      intro t ht; simp only [S1, A1, active, List.mem_filter] at ht ⊢; refine ⟨ht.1, ?_⟩
      rw [dot2_1]; exact (Bool.and_eq_true _ _).mp ht.2 |>.1
    have hS3_sub_A1 : ∀ t ∈ S3, t ∈ A1 := by
      intro t ht; simp only [S3, A1, active, List.mem_filter] at ht ⊢; refine ⟨ht.1, ?_⟩
      rw [dot2_1]; exact (Bool.and_eq_true _ _).mp ht.2 |>.1
    have hS1_sub_A3 : ∀ t ∈ S1, t ∈ A3 := by
      intro t ht; simp only [S1, A3, active, List.mem_filter] at ht ⊢; refine ⟨ht.1, ?_⟩
      rw [dot2_3]
      have ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp ht.2
      have h1f : u t 1 = false := by cases hu1 : u t 1 <;> simp_all
      rw [h0, h1f]; rfl
    have hfw5 := forcing_w h (vecN 2 1) (fun l : Fin 5 => vecN 6 (1 <<< l.val)) (indep_of_check chk_jp_T1_w) hA1_eq (vecN 6 32) ker_jp_T1_w5
    have hfw25 := forcing_w h (vecN 2 3) (fun l : Fin 5 => vecN 6 (1 <<< l.val)) (indep_of_check chk_jp_T18_w) hA3_eq (vecN 6 36) ker_jp_T18_w25
    have hM1_col2 : ∀ j : Fin 5, M1 j 2 = false := by
      intro j; dsimp [M1]; rw [lx_congr (g := fun _ => false), lx_false]; intro t ht
      have h5 := hfw5 t (hS1_sub_A1 t ht); rw [dot6_e5] at h5
      have h25 := hfw25 t (hS1_sub_A3 t ht); rw [dot6_e25, h5, Bool.xor_false] at h25
      rw [h25]; simp
    have hM3_col5 : ∀ j : Fin 5, M3 j 5 = false := by
      intro j; dsimp [M3]; rw [lx_congr (g := fun _ => false), lx_false]; intro t ht
      have h5 := hfw5 t (hS3_sub_A1 t ht); rw [dot6_e5] at h5
      rw [h5]; simp
    have hM3_col2 : ∀ j : Fin 5, M3 j 2 = decide (j.val = 2) := fun j => by
      have := hM13 j 2; rw [hM1_col2 j, Bool.false_xor] at this; exact this
    have hM2_col5 : ∀ j : Fin 5, M2 j 5 = decide (j.val = 2) := fun j => by
      have := hM23 j 5; rw [hM3_col5 j, Bool.xor_false] at this; exact this
    obtain ⟨p1, p2, hS2_list⟩ := list_len2_exists S2 hS2_eq
    obtain ⟨q1, q2, hS3_list⟩ := list_len2_exists S3 hS3_eq
    have hM2_eq : ∀ j k, M2 j k = xor (v p1 j && w p1 k) (v p2 j && w p2 k) := fun j k => by
      dsimp [M2]; rw [hS2_list]; simp [lx]
    have hM3_eq : ∀ j k, M3 j k = xor (v q1 j && w q1 k) (v q2 j && w q2 k) := fun j k => by
      dsimp [M3]; rw [hS3_list]; simp [lx]
    obtain ⟨v2r, hv2r⟩ := vec_span2_e2 (fun j => by rw [← hM2_eq j 5]; exact hM2_col5 j)
    obtain ⟨v3r, hv3r⟩ := vec_span2_e2 (fun j => by rw [← hM3_eq j 2]; exact hM3_col2 j)
    obtain ⟨b2_3, r2_3, h2_3⟩ := hv2r (w p1 3) (w p2 3)
    obtain ⟨b3_3, r3_3, h3_3⟩ := hv3r (w q1 3) (w q2 3)
    obtain ⟨b2_4, r2_4, h2_4⟩ := hv2r (w p1 4) (w p2 4)
    obtain ⟨b3_4, r3_4, h3_4⟩ := hv3r (w q1 4) (w q2 4)
    have he0 : ∀ j : Fin 5,
        xor (xor ((xor b2_3 b3_3) && decide (j.val = 2)) (r2_3 && vecN 5 (code5 v2r) j))
            (r3_3 && vecN 5 (code5 v3r) j) = decide (j.val = 0) := by
      intro j; have hT := hM23 j 3
      rw [hM2_eq, hM3_eq, h2_3, h3_3] at hT; rw [vecN_code5, vecN_code5]
      have hT8 : T8 j 3 = decide (j.val = 0) := by
        rcases j with ⟨j, hj⟩; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      rw [hT8] at hT; rw [← hT]
      cases decide (j.val = 2) <;> cases v2r j <;> cases v3r j <;>
        cases b2_3 <;> cases b3_3 <;> cases r2_3 <;> cases r3_3 <;> simp
    have he1 : ∀ j : Fin 5,
        xor (xor ((xor b2_4 b3_4) && decide (j.val = 2)) (r2_4 && vecN 5 (code5 v2r) j))
            (r3_4 && vecN 5 (code5 v3r) j) = decide (j.val = 1) := by
      intro j; have hT := hM23 j 4
      rw [hM2_eq, hM3_eq, h2_4, h3_4] at hT; rw [vecN_code5, vecN_code5]
      have hT8 : T8 j 4 = decide (j.val = 1) := by
        rcases j with ⟨j, hj⟩; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      rw [hT8] at hT; rw [← hT]
      cases decide (j.val = 2) <;> cases v2r j <;> cases v3r j <;>
        cases b2_4 <;> cases b3_4 <;> cases r2_4 <;> cases r3_4 <;> simp
    have hprop := jordan_case2_arith ⟨code5 v2r, code5_lt v2r⟩ ⟨code5 v3r, code5_lt v3r⟩
      (xor b2_3 b3_3) r2_3 r3_3 (xor b2_4 b3_4) r2_4 r3_4 he0 he1
    obtain ⟨_, _, hv3_3, hv3_4, hdisj⟩ := hprop
    rw [vecN_code5] at hv3_3 hv3_4
    have hM3_r34 : ∀ (j : Fin 5), (j.val = 3 ∨ j.val = 4) → ∀ k : Fin 6, M3 j k = false := by
      intro j hj k; obtain ⟨b3, r3, h3⟩ := hv3r (w q1 k) (w q2 k); rw [hM3_eq, h3]
      rcases hj with hj | hj
      · rw [(Fin.ext hj : j = 3), hv3_3, show decide ((3 : Fin 5).val = 2) = false from rfl]; simp
      · rw [(Fin.ext hj : j = 4), hv3_4, show decide ((4 : Fin 5).val = 2) = false from rfl]; simp
    have hM3_c01 : ∀ (j : Fin 5), (j.val = 0 ∨ j.val = 1) → ∀ (k : Fin 6), (k.val = 0 ∨ k.val = 1) → M3 j k = false := by
      intro j hj k hk
      obtain ⟨b2, r2, h2⟩ := hv2r (w p1 k) (w p2 k)
      obtain ⟨b3, r3, h3⟩ := hv3r (w q1 k) (w q2 k)
      have h00 : (r2 && vecN 5 (code5 v2r) 0) = (r3 && vecN 5 (code5 v3r) 0) := by
        have hT := hM23 0 k
        have hT8 : T8 0 k = false := by
          rcases hk with hk | hk
          · rw [(Fin.ext hk : k = 0)]; rfl
          · rw [(Fin.ext hk : k = 1)]; rfl
        rw [hT8, hM2_eq, hM3_eq, h2, h3] at hT; rw [vecN_code5, vecN_code5]
        have hd0 : decide ((0 : Fin 5).val = 2) = false := rfl
        simp only [hd0, Bool.false_and, Bool.false_xor] at hT
        revert hT; cases r2 <;> cases r3 <;> cases v2r 0 <;> cases v3r 0 <;> decide
      have h11 : (r2 && vecN 5 (code5 v2r) 1) = (r3 && vecN 5 (code5 v3r) 1) := by
        have hT := hM23 1 k
        have hT8 : T8 1 k = false := by
          rcases hk with hk | hk
          · rw [(Fin.ext hk : k = 0)]; rfl
          · rw [(Fin.ext hk : k = 1)]; rfl
        rw [hT8, hM2_eq, hM3_eq, h2, h3] at hT; rw [vecN_code5, vecN_code5]
        have hd1 : decide ((1 : Fin 5).val = 2) = false := rfl
        simp only [hd1, Bool.false_and, Bool.false_xor] at hT
        revert hT; cases r2 <;> cases r3 <;> cases v2r 1 <;> cases v3r 1 <;> decide
      have ⟨_, hr3⟩ := hdisj r2 r3 h00 h11
      rw [hM3_eq, h3, hr3]
      rcases hj with hj | hj
      · rw [(Fin.ext hj : j = 0)]; simp
      · rw [(Fin.ext hj : j = 1)]; simp
    let idx4 : Fin 4 → Fin 5 := fun i =>
      match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 4
    have hM1_indep4 : ∀ c : Fin 4 → Bool, (∃ l, c l = true) →
        ∃ k : Fin 6, lx (List.finRange 4) (fun l => c l && M1 (idx4 l) k) = true := by
      intro c ⟨l0, hl0⟩
      by_cases hlow : c 0 = true ∨ c 1 = true
      · rcases hlow with hc0 | hc1
        · refine ⟨0, ?_⟩
          have h00 : M1 0 0 = true := by
            have := hM13 0 0; rw [hM3_c01 0 (Or.inl rfl) 0 (Or.inl rfl), Bool.xor_false] at this; exact this
          have h10 : M1 1 0 = false := by
            have := hM13 1 0; rw [hM3_c01 1 (Or.inr rfl) 0 (Or.inl rfl), Bool.xor_false] at this; exact this
          have h30 : M1 3 0 = false := by
            have := hM13 3 0; rw [hM3_r34 3 (Or.inl rfl), Bool.xor_false] at this; exact this
          have h40 : M1 4 0 = false := by
            have := hM13 4 0; rw [hM3_r34 4 (Or.inr rfl), Bool.xor_false] at this; exact this
          rw [finRange4_eq]; simp [idx4, lx, hc0, h00, h10, h30, h40]
        · refine ⟨1, ?_⟩
          have h01 : M1 0 1 = false := by
            have := hM13 0 1; rw [hM3_c01 0 (Or.inl rfl) 1 (Or.inr rfl), Bool.xor_false] at this; exact this
          have h11 : M1 1 1 = true := by
            have := hM13 1 1; rw [hM3_c01 1 (Or.inr rfl) 1 (Or.inr rfl), Bool.xor_false] at this; exact this
          have h31 : M1 3 1 = false := by
            have := hM13 3 1; rw [hM3_r34 3 (Or.inl rfl), Bool.xor_false] at this; exact this
          have h41 : M1 4 1 = false := by
            have := hM13 4 1; rw [hM3_r34 4 (Or.inr rfl), Bool.xor_false] at this; exact this
          rw [finRange4_eq]; simp [idx4, lx, hc1, h01, h11, h31, h41]
      · have hc0' : c 0 = false := by cases h0 : c 0 with | false => rfl | true => exact absurd (Or.inl h0) hlow
        have hc1' : c 1 = false := by cases h1 : c 1 with | false => rfl | true => exact absurd (Or.inr h1) hlow
        have hhi : c 2 = true ∨ c 3 = true := by
          rcases l0 with ⟨l0, hl0'⟩
          match l0, hl0' with
          | 0, _ => change c 0 = true at hl0; rw [hc0'] at hl0; cases hl0
          | 1, _ => change c 1 = true at hl0; rw [hc1'] at hl0; cases hl0
          | 2, _ => exact Or.inl hl0
          | 3, _ => exact Or.inr hl0
        rcases hhi with hc2 | hc3
        · refine ⟨3, ?_⟩
          have h33 : M1 3 3 = true := by
            have := hM13 3 3; rw [hM3_r34 3 (Or.inl rfl), Bool.xor_false] at this; exact this
          have h43 : M1 4 3 = false := by
            have := hM13 4 3; rw [hM3_r34 4 (Or.inr rfl), Bool.xor_false] at this; exact this
          rw [finRange4_eq]; simp [idx4, lx, hc0', hc1', hc2, h33, h43]
        · refine ⟨4, ?_⟩
          have h34 : M1 3 4 = false := by
            have := hM13 3 4; rw [hM3_r34 3 (Or.inl rfl), Bool.xor_false] at this; exact this
          have h44 : M1 4 4 = true := by
            have := hM13 4 4; rw [hM3_r34 4 (Or.inr rfl), Bool.xor_false] at this; exact this
          rw [finRange4_eq]; simp [idx4, lx, hc0', hc1', hc3, h34, h44]
    have h4le := rank_le S1 w (fun l t => v t (idx4 l)) (fun l => M1 (idx4 l)) (fun _ _ => rfl) hM1_indep4
    omega

/-! ### 5. Transport of `jordan_canonical_rank_ge_8` to the 4 Planes `{a, 8, a^^^8}` (`a ∈ {1, 3, 5, 7}`) -/

def restrict2TH (a : Nat) : Fin 2 → Fin 5 → Fin 6 → Bool :=
  fun i j k => if i.val == 0 then slice TH (vecN 4 a) (basis5 j) k else slice TH (vecN 4 8) (basis5 j) k

def id2 : Fin 2 → Fin 2 → Bool := fun i j => decide (i = j)

def eqP_rows : List (List Nat) := [
  [1, 2, 4, 8, 16],
  [3, 6, 4, 8, 16],
  [5, 2, 4, 8, 16],
  [7, 6, 4, 8, 16]
]

def eqQ_rows : List (List Nat) := [
  [1, 2, 4, 8, 16, 32],
  [61, 58, 60, 56, 48, 32],
  [17, 42, 20, 40, 16, 32],
  [29, 50, 44, 24, 48, 32]
]

def eqA_vals : List Nat := [1, 3, 5, 7]

def eqP (idx : Fin 4) : Fin 5 → Fin 5 → Bool := matOfRows 5 5 (eqP_rows.getD idx.val [])
def eqQT (idx : Fin 4) : Fin 6 → Fin 6 → Bool := matT (matOfRows 6 6 (eqQ_rows.getD idx.val []))

theorem jordan_strict_equiv_check :
    ∀ (idx : Fin 4) (i : Fin 2) (j : Fin 5) (k : Fin 6),
      transformTensor (restrict2TH (eqA_vals.getD idx.val 1)) id2 (eqP idx) (eqQT idx) i j k =
      jordanPencil i j k := by
  decide

private theorem lx_filter_finRange {r : Nat} (p : Fin r → Bool) (f : Fin r → Bool)
    (h0 : ∀ t : Fin r, p t = false → f t = false) :
    lx (List.finRange r) f =
    lx (List.finRange ((List.finRange r).filter p).length)
      (fun idx => f (((List.finRange r).filter p)[idx.val]'idx.isLt)) := by
  have h1 : ∀ l : List (Fin r), (∀ t ∈ l, p t = false → f t = false) → lx l f = lx (l.filter p) f := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, lx]
      cases hp : p a with
      | true => simp [lx, ih (fun t ht => hl t (by simp [ht]))]
      | false =>
        rw [hl a (by simp) hp, Bool.false_xor]
        exact ih (fun t ht => hl t (by simp [ht]))
  rw [h1 (List.finRange r) (fun t _ => h0 t)]
  generalize hL : (List.finRange r).filter p = L
  clear h1 h0 hL
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, List.finRange_succ, lx]
    rw [ih]
    have hstep : ∀ (ls : List (Fin l.length)),
        lx (ls.map Fin.succ) (fun idx => f ((a :: l)[idx.val]'idx.isLt)) =
        lx ls (fun idx => f (l[idx.val]'idx.isLt)) := by
      intro ls; induction ls with
      | nil => rfl
      | cons x xs ihs => simp [lx, ihs]
    rw [hstep]; rfl

theorem TH_jordan_plane_ge_8 {r : Nat} {u : Fin r → Fin 4 → Bool} {v : Fin r → Fin 5 → Bool} {w : Fin r → Fin 6 → Bool}
    (h : IsScheme3 TH r u v w) (idx : Fin 4) :
    8 ≤ (active2 u (vecN 4 (eqA_vals.getD idx.val 1)) (vecN 4 8)).length := by
  rcases Nat.lt_or_ge (active2 u (vecN 4 (eqA_vals.getD idx.val 1)) (vecN 4 8)).length 8 with hlt | hge
  · exfalso
    have hle : (active2 u (vecN 4 (eqA_vals.getD idx.val 1)) (vecN 4 8)).length ≤ 7 := by omega
    let a := eqA_vals.getD idx.val 1
    let S := active2 u (vecN 4 a) (vecN 4 8)
    let uSub : Fin S.length → Fin 2 → Bool := fun t i =>
      if i.val == 0 then dot (u (S[t.val]'t.isLt)) (vecN 4 a) else dot (u (S[t.val]'t.isLt)) (vecN 4 8)
    let vSub : Fin S.length → Fin 5 → Bool := fun t => v (S[t.val]'t.isLt)
    let wSub : Fin S.length → Fin 6 → Bool := fun t => w (S[t.val]'t.isLt)
    have hsub : IsScheme3 (restrict2TH a) S.length uSub vSub wSub := by
      intro i j k
      cases hi : i.val == 0 with
      | true =>
        have hs := slice_scheme h (vecN 4 a) (basis5 j) k
        simp only [restrict2TH, hi, ↓reduceIte, uSub, vSub, wSub]
        rw [hs]
        have hz : ∀ t : Fin r, (dot (u t) (vecN 4 a) || dot (u t) (vecN 4 8)) = false →
            (dot (u t) (vecN 4 a) && dot (v t) (basis5 j) && w t k) = false := by
          intro t ht; cases ha : dot (u t) (vecN 4 a) <;> simp_all
        rw [lx_filter_finRange _ _ hz]
        apply lx_congr; intro t _; rw [dot5_basis]; rfl
      | false =>
        have hs := slice_scheme h (vecN 4 8) (basis5 j) k
        simp only [restrict2TH, hi, Bool.false_eq_true, ↓reduceIte, uSub, vSub, wSub]
        rw [hs]
        have hz : ∀ t : Fin r, (dot (u t) (vecN 4 a) || dot (u t) (vecN 4 8)) = false →
            (dot (u t) (vecN 4 8) && dot (v t) (basis5 j) && w t k) = false := by
          intro t ht; cases h8 : dot (u t) (vecN 4 8) <;> cases ha : dot (u t) (vecN 4 a) <;> simp_all
        rw [lx_filter_finRange _ _ hz]
        apply lx_congr; intro t _; rw [dot5_basis]; rfl
    have htr := IsScheme3_transform hsub id2 (eqP idx) (eqQT idx)
    have hjord : IsScheme3 jordanPencil S.length
        (fun t => matVec id2 (uSub t)) (fun t => matVec (eqP idx) (vSub t)) (fun t => matVec (eqQT idx) (wSub t)) := by
      intro i j k; rw [← jordan_strict_equiv_check idx i j k]; exact htr i j k
    exact jordan_canonical_rank_ge_8 hle hjord
  · exact hge

/-! ### 6. Six Exact `Nat` Identities + Slack-0 Quotient `M(2,2)` → `TH_no_scheme_10` -/

private def sumListN {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumListN xs f

private theorem sumListN_add {α : Type} (l : List α) (f g : α → Nat) :
    sumListN l (fun x => f x + g x) = sumListN l f + sumListN l g := by
  induction l with | nil => rfl | cons x xs ih => simp only [sumListN, ih]; omega

private theorem sumListN_const {α : Type} (l : List α) (c : Nat) :
    sumListN l (fun _ => c) = c * l.length := by
  induction l with
  | nil => simp [sumListN]
  | cons x xs ih => simp only [sumListN, List.length_cons, ih, Nat.mul_succ]; omega

private theorem length_filter_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = sumListN l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.filter_cons, sumListN, ih]; cases p x <;> simp <;> omega

private theorem sumListN_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumListN l f ≤ sumListN l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumListN]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

private def b1 (b : Bool) : Nat := if b then 1 else 0
private def hit1 (x a : Nat) : Nat := b1 (dot4N x a)
private def hit2 (x a b : Nat) : Nat := b1 (dot4N x a || dot4N x b)

private theorem id1_pointwise : ∀ x : Fin 16,
    (if x.val == 4 then 4 else 0) + hit1 x.val 10 + hit2 x.val 1 2 + hit2 x.val 1 8 + hit2 x.val 2 9 + hit2 x.val 3 8 ≤ 4 := by
  decide
private theorem id2_pointwise : ∀ x : Fin 16,
    (if x.val == 5 then 4 else 0) + hit1 x.val 10 + hit2 x.val 2 5 + hit2 x.val 2 13 + hit2 x.val 5 8 + hit2 x.val 7 8 ≤ 4 := by
  decide
private theorem id3_pointwise : ∀ x : Fin 16,
    (if x.val == 6 then 4 else 0) + hit1 x.val 14 + hit2 x.val 1 6 + hit2 x.val 1 8 + hit2 x.val 6 9 + hit2 x.val 7 8 ≤ 4 := by
  decide
private theorem id4_pointwise : ∀ x : Fin 16,
    (if x.val == 7 then 4 else 0) + hit1 x.val 6 + hit2 x.val 3 8 + hit2 x.val 3 13 + hit2 x.val 5 8 + hit2 x.val 5 11 ≤ 4 := by
  decide
private theorem id5_pointwise : ∀ x : Fin 16,
    x.val ≠ 4 → x.val ≠ 5 → x.val ≠ 6 → x.val ≠ 7 →
    hit1 x.val 4 + hit1 x.val 12 + hit2 x.val 1 6 + hit2 x.val 2 9 + hit2 x.val 3 13 + hit2 x.val 5 10 ≤ 4 := by
  decide
private theorem id6_pointwise : ∀ x : Fin 16,
    x.val ≠ 4 → x.val ≠ 5 → x.val ≠ 6 → x.val ≠ 7 →
    (if x.val == 1 || x.val == 2 || x.val == 3 then 1 else 0) + hit1 x.val 4 + hit1 x.val 12 ≤ 1 := by
  decide
private theorem u_not_123_in_S4_or_S12 : ∀ x : Fin 16,
    x.val ≠ 4 → x.val ≠ 5 → x.val ≠ 6 → x.val ≠ 7 →
    (x.val == 1 || x.val == 2 || x.val == 3) = false →
    x.val ≠ 0 →
    dot4N x.val 4 = true ∨ dot4N x.val 12 = true := by
  decide

private theorem chk_TH_w4 : indepCheck 4 5 (fun l : Fin 4 => slice (fun i k j => TH i j k) (vecN 4 4) (vecN 6 (1 <<< (l.val + 2)))) = true := by decide
private theorem chk_TH_w12 : indepCheck 4 5 (fun l : Fin 4 => slice (fun i k j => TH i j k) (vecN 4 12) (vecN 6 (1 <<< (l.val + 2)))) = true := by decide
private theorem ker_TH_4_0 : ∀ j, slice (fun i k j => TH i j k) (vecN 4 4) (vecN 6 1) j = false := by decide
private theorem ker_TH_4_1 : ∀ j, slice (fun i k j => TH i j k) (vecN 4 4) (vecN 6 2) j = false := by decide
private theorem ker_TH_12_0 : ∀ j, slice (fun i k j => TH i j k) (vecN 4 12) (vecN 6 1) j = false := by decide
private theorem ker_TH_12_1 : ∀ j, slice (fun i k j => TH i j k) (vecN 4 12) (vecN 6 2) j = false := by decide
private theorem chk_M22_1 : indepCheck 2 2 (fun l : Fin 2 => slice (PolyPartF2 2 2) (vecN 2 1) (fun j => decide (j = l))) = true := by decide
private theorem chk_M22_2 : indepCheck 1 2 (fun _ : Fin 1 => slice (PolyPartF2 2 2) (vecN 2 2) (fun j => decide (j.val = 0))) = true := by decide
private theorem chk_M22_3 : indepCheck 2 2 (fun l : Fin 2 => slice (PolyPartF2 2 2) (vecN 2 3) (fun j => decide (j = l))) = true := by decide

theorem TH_no_scheme_10 (u : Fin 10 → Fin 4 → Bool) (v : Fin 10 → Fin 5 → Bool) (w : Fin 10 → Fin 6 → Bool)
    (h : IsScheme3 TH 10 u v w) : False := by
  let L := List.finRange 10
  have h1s : ∀ a : Nat, (active u (vecN 4 a)).length = sumListN L (fun t => hit1 (code4 (u t)) a) := fun a => by
    unfold active; rw [length_filter_eq_sum]; congr 1; funext t; unfold hit1 b1; rw [dot_vecN4_eq]
  have h2s : ∀ a b : Nat, (active2 u (vecN 4 a) (vecN 4 b)).length = sumListN L (fun t => hit2 (code4 (u t)) a b) := fun a b => by
    unfold active2; rw [length_filter_eq_sum]; congr 1; funext t; unfold hit2 b1; rw [dot_vecN4_eq, dot_vecN4_eq]
  have hS10 : 5 ≤ (active u (vecN 4 10)).length := TH_1d_lb h 10 (by decide) (by decide)
  have hS14 : 5 ≤ (active u (vecN 4 14)).length := TH_1d_lb h 14 (by decide) (by decide)
  have hS6  : 5 ≤ (active u (vecN 4 6)).length  := TH_1d_lb h 6  (by decide) (by decide)
  have hS4  : 4 ≤ (active u (vecN 4 4)).length  := TH_1d_lb h 4  (by decide) (by decide)
  have hS12 : 4 ≤ (active u (vecN 4 12)).length := TH_1d_lb h 12 (by decide) (by decide)
  have hP12  : 8 ≤ (active2 u (vecN 4 1) (vecN 4 2)).length  := TH_2d_alg h 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hP29  : 8 ≤ (active2 u (vecN 4 2) (vecN 4 9)).length  := TH_2d_alg h 2 9 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hP25  : 8 ≤ (active2 u (vecN 4 2) (vecN 4 5)).length  := TH_2d_alg h 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hP213 : 8 ≤ (active2 u (vecN 4 2) (vecN 4 13)).length := TH_2d_alg h 2 13 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hP16  : 8 ≤ (active2 u (vecN 4 1) (vecN 4 6)).length  := TH_2d_alg h 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hP69  : 8 ≤ (active2 u (vecN 4 6) (vecN 4 9)).length  := TH_2d_alg h 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hP313 : 8 ≤ (active2 u (vecN 4 3) (vecN 4 13)).length := TH_2d_alg h 3 13 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hP511 : 8 ≤ (active2 u (vecN 4 5) (vecN 4 11)).length := TH_2d_alg h 5 11 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hP510 : 8 ≤ (active2 u (vecN 4 5) (vecN 4 10)).length := TH_2d_alg h 5 10 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hJ1 : 8 ≤ (active2 u (vecN 4 1) (vecN 4 8)).length := TH_jordan_plane_ge_8 h ⟨0, by decide⟩
  have hJ3 : 8 ≤ (active2 u (vecN 4 3) (vecN 4 8)).length := TH_jordan_plane_ge_8 h ⟨1, by decide⟩
  have hJ5 : 8 ≤ (active2 u (vecN 4 5) (vecN 4 8)).length := TH_jordan_plane_ge_8 h ⟨2, by decide⟩
  have hJ7 : 8 ≤ (active2 u (vecN 4 7) (vecN 4 8)).length := TH_jordan_plane_ge_8 h ⟨3, by decide⟩
  -- Step 1: id1..id4 prove code4 (u t) ∉ {4, 5, 6, 7} for all t : Fin 10!
  have hsum_id1 : sumListN L (fun t => if code4 (u t) == 4 then 4 else 0) +
      (active u (vecN 4 10)).length + (active2 u (vecN 4 1) (vecN 4 2)).length +
      (active2 u (vecN 4 1) (vecN 4 8)).length + (active2 u (vecN 4 2) (vecN 4 9)).length +
      (active2 u (vecN 4 3) (vecN 4 8)).length ≤ 40 := by
    rw [h1s, h2s, h2s, h2s, h2s, ← sumListN_add, ← sumListN_add, ← sumListN_add, ← sumListN_add, ← sumListN_add]
    have := sumListN_le L _ (fun _ => 4) (fun t _ => id1_pointwise ⟨code4 (u t), code4_lt (u t)⟩)
    rw [sumListN_const] at this; simpa [L] using this
  have hsum_id2 : sumListN L (fun t => if code4 (u t) == 5 then 4 else 0) +
      (active u (vecN 4 10)).length + (active2 u (vecN 4 2) (vecN 4 5)).length +
      (active2 u (vecN 4 2) (vecN 4 13)).length + (active2 u (vecN 4 5) (vecN 4 8)).length +
      (active2 u (vecN 4 7) (vecN 4 8)).length ≤ 40 := by
    rw [h1s, h2s, h2s, h2s, h2s, ← sumListN_add, ← sumListN_add, ← sumListN_add, ← sumListN_add, ← sumListN_add]
    have := sumListN_le L _ (fun _ => 4) (fun t _ => id2_pointwise ⟨code4 (u t), code4_lt (u t)⟩)
    rw [sumListN_const] at this; simpa [L] using this
  have hsum_id3 : sumListN L (fun t => if code4 (u t) == 6 then 4 else 0) +
      (active u (vecN 4 14)).length + (active2 u (vecN 4 1) (vecN 4 6)).length +
      (active2 u (vecN 4 1) (vecN 4 8)).length + (active2 u (vecN 4 6) (vecN 4 9)).length +
      (active2 u (vecN 4 7) (vecN 4 8)).length ≤ 40 := by
    rw [h1s, h2s, h2s, h2s, h2s, ← sumListN_add, ← sumListN_add, ← sumListN_add, ← sumListN_add, ← sumListN_add]
    have := sumListN_le L _ (fun _ => 4) (fun t _ => id3_pointwise ⟨code4 (u t), code4_lt (u t)⟩)
    rw [sumListN_const] at this; simpa [L] using this
  have hsum_id4 : sumListN L (fun t => if code4 (u t) == 7 then 4 else 0) +
      (active u (vecN 4 6)).length + (active2 u (vecN 4 3) (vecN 4 8)).length +
      (active2 u (vecN 4 3) (vecN 4 13)).length + (active2 u (vecN 4 5) (vecN 4 8)).length +
      (active2 u (vecN 4 5) (vecN 4 11)).length ≤ 40 := by
    rw [h1s, h2s, h2s, h2s, h2s, ← sumListN_add, ← sumListN_add, ← sumListN_add, ← sumListN_add, ← sumListN_add]
    have := sumListN_le L _ (fun _ => 4) (fun t _ => id4_pointwise ⟨code4 (u t), code4_lt (u t)⟩)
    rw [sumListN_const] at this; simpa [L] using this
  have hsum_zero_mem : ∀ (v0 : Nat) (h0 : sumListN L (fun t => if code4 (u t) == v0 then 4 else 0) ≤ 3),
      ∀ t : Fin 10, code4 (u t) ≠ v0 := by
    intro v0 h0 t heq
    have hmem : t ∈ L := List.mem_finRange t
    have hge : ∀ l : List (Fin 10), t ∈ l → 4 ≤ sumListN l (fun s => if code4 (u s) == v0 then 4 else 0) := by
      intro l hm; induction l with
      | nil => cases hm
      | cons a l ih =>
        simp only [sumListN]
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp [heq]
        · have := ih hm'; omega
    have := hge L hmem; omega
  have hne4 : ∀ t : Fin 10, code4 (u t) ≠ 4 := hsum_zero_mem 4 (by omega)
  have hne5 : ∀ t : Fin 10, code4 (u t) ≠ 5 := hsum_zero_mem 5 (by omega)
  have hne6 : ∀ t : Fin 10, code4 (u t) ≠ 6 := hsum_zero_mem 6 (by omega)
  have hne7 : ∀ t : Fin 10, code4 (u t) ≠ 7 := hsum_zero_mem 7 (by omega)
  -- Step 2: id5 proves |S_4| = 4 and |S_12| = 4!
  have hsum_id5 : (active u (vecN 4 4)).length + (active u (vecN 4 12)).length +
      (active2 u (vecN 4 1) (vecN 4 6)).length + (active2 u (vecN 4 2) (vecN 4 9)).length +
      (active2 u (vecN 4 3) (vecN 4 13)).length + (active2 u (vecN 4 5) (vecN 4 10)).length ≤ 40 := by
    rw [h1s, h1s, h2s, h2s, h2s, h2s, ← sumListN_add, ← sumListN_add, ← sumListN_add, ← sumListN_add, ← sumListN_add]
    have := sumListN_le L _ (fun _ => 4) (fun t _ =>
      id5_pointwise ⟨code4 (u t), code4_lt (u t)⟩ (hne4 t) (hne5 t) (hne6 t) (hne7 t))
    rw [sumListN_const] at this; simpa [L] using this
  have hS4_eq : (active u (vecN 4 4)).length = 4 := by omega
  have hS12_eq : (active u (vecN 4 12)).length = 4 := by omega
  -- Step 3: Slack-0 forcing_w on S_4 and S_12 forces w_t[0] = w_t[1] = false on S_4 ∪ S_12!
  have hfw4_0 := forcing_w h (vecN 4 4) (fun l : Fin 4 => vecN 6 (1 <<< (l.val + 2))) (indep_of_check chk_TH_w4) hS4_eq (vecN 6 1) ker_TH_4_0
  have hfw4_1 := forcing_w h (vecN 4 4) (fun l : Fin 4 => vecN 6 (1 <<< (l.val + 2))) (indep_of_check chk_TH_w4) hS4_eq (vecN 6 2) ker_TH_4_1
  have hfw12_0 := forcing_w h (vecN 4 12) (fun l : Fin 4 => vecN 6 (1 <<< (l.val + 2))) (indep_of_check chk_TH_w12) hS12_eq (vecN 6 1) ker_TH_12_0
  have hfw12_1 := forcing_w h (vecN 4 12) (fun l : Fin 4 => vecN 6 (1 <<< (l.val + 2))) (indep_of_check chk_TH_w12) hS12_eq (vecN 6 2) ker_TH_12_1
  let p123 : Fin 10 → Bool := fun t => code4 (u t) == 1 || code4 (u t) == 2 || code4 (u t) == 3
  let S123 := L.filter p123
  have hM22 : IsScheme3 (PolyPartF2 2 2) S123.length
      (fun idx i => u (S123[idx.val]'idx.isLt) ⟨i.val, by omega⟩)
      (fun idx j => v (S123[idx.val]'idx.isLt) ⟨j.val, by omega⟩)
      (fun idx k => w (S123[idx.val]'idx.isLt) ⟨k.val, by omega⟩) := by
    intro i j k
    have hraw := h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
    have hzero : ∀ t : Fin 10, p123 t = false →
        (u t ⟨i.val, by omega⟩ && v t ⟨j.val, by omega⟩ && w t ⟨k.val, by omega⟩) = false := by
      intro t hnp
      by_cases hz : code4 (u t) = 0
      · have hu0 : u t ⟨i.val, by omega⟩ = false := by
          have := congrFun (vecN_code4 (u t)) ⟨i.val, by omega⟩
          rw [hz] at this; rw [← this]
          unfold vecN; simp
        rw [hu0]; rfl
      · have hor := u_not_123_in_S4_or_S12 ⟨code4 (u t), code4_lt (u t)⟩ (hne4 t) (hne5 t) (hne6 t) (hne7 t) hnp hz
        have hwk : w t ⟨k.val, by omega⟩ = false := by
          rcases hor with h4 | h12
          · have hm : t ∈ active u (vecN 4 4) := by
              simp only [active, List.mem_filter]; exact ⟨List.mem_finRange t, by rw [dot_vecN4_eq]; exact h4⟩
            rcases k with ⟨k, hk⟩
            match k, hk with
            | 0, _ => have := hfw4_0 t hm; rwa [dot6_e0] at this
            | 1, _ => have := hfw4_1 t hm; rwa [dot6_e1] at this
          · have hm : t ∈ active u (vecN 4 12) := by
              simp only [active, List.mem_filter]; exact ⟨List.mem_finRange t, by rw [dot_vecN4_eq]; exact h12⟩
            rcases k with ⟨k, hk⟩
            match k, hk with
            | 0, _ => have := hfw12_0 t hm; rwa [dot6_e0] at this
            | 1, _ => have := hfw12_1 t hm; rwa [dot6_e1] at this
        rw [hwk]; simp
    rw [lx_filter_finRange p123 _ hzero] at hraw
    exact hraw
  let u22 : Fin S123.length → Fin 2 → Bool := fun idx i => u (S123[idx.val]'idx.isLt) ⟨i.val, by omega⟩
  have hm22_1 : 2 ≤ (active u22 (vecN 2 1)).length :=
    weight_bound hM22 (vecN 2 1) (fun l : Fin 2 => fun j => decide (j = l)) (indep_of_check chk_M22_1)
  have hm22_2 : 1 ≤ (active u22 (vecN 2 2)).length :=
    weight_bound hM22 (vecN 2 2) (fun _ : Fin 1 => fun j => decide (j.val = 0)) (indep_of_check chk_M22_2)
  have hm22_3 : 2 ≤ (active u22 (vecN 2 3)).length :=
    weight_bound hM22 (vecN 2 3) (fun l : Fin 2 => fun j => decide (j = l)) (indep_of_check chk_M22_3)
  have hdc22 := active2_double_count u22 (vecN 2 1) (vecN 2 2)
  have hxor22 : (fun i => xor (vecN 2 1 i) (vecN 2 2 i)) = vecN 2 3 := by
    have hall : ∀ i : Fin 2, xor (vecN 2 1 i) (vecN 2 2 i) = vecN 2 3 i := by decide
    exact funext hall
  rw [hxor22] at hdc22
  have hle_len : (active2 u22 (vecN 2 1) (vecN 2 2)).length ≤ S123.length := by
    unfold active2
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hS123_ge3 : 3 ≤ S123.length := by omega
  -- Step 4: id6 proves |S123| + |S_4| + |S_12| <= 10, contradicting 3 + 4 + 4 = 11!
  have hsum_id6 : S123.length + (active u (vecN 4 4)).length + (active u (vecN 4 12)).length ≤ 10 := by
    have h123s : S123.length = sumListN L (fun t => if code4 (u t) == 1 || code4 (u t) == 2 || code4 (u t) == 3 then 1 else 0) := by
      dsimp [S123, p123]; rw [length_filter_eq_sum]
    rw [h123s, h1s, h1s, ← sumListN_add, ← sumListN_add]
    have := sumListN_le L _ (fun _ => 1) (fun t _ =>
      id6_pointwise ⟨code4 (u t), code4_lt (u t)⟩ (hne4 t) (hne5 t) (hne6 t) (hne7 t))
    rw [sumListN_const] at this; simpa [L] using this
  omega

/-! ### 7. Main Theorems: `M(5,6) >= 12`, `T_6 >= 14`, Sharpness Witnesses & Negative Controls -/

/-- Exact lower bound: `rk_{F_2}(M(5, 6)) >= 12`. -/
theorem M56_no_scheme_11 (u v : Fin 11 → Fin 5 → Bool) (w : Fin 11 → Fin 6 → Bool) :
    ¬ IsScheme (PolyPartF2 5 6) 11 u v w := by
  intro h
  obtain ⟨u', v', w', hth⟩ := M56_reduce_to_TH h
  exact TH_no_scheme_10 u' v' w' hth

/-- Exact lower bound: `rk_{F_2}(T_6) >= 14` (1-line corollary of `Lemma23.T_no_scheme_of_M` + `M56_no_scheme_11`). -/
theorem T6_no_scheme_13 (u v : Fin 13 → Fin 6 → Bool) (w : Fin 13 → Fin 6 → Bool) :
    ¬ IsScheme (PolyTruncF2 6) 13 u v w :=
  T_no_scheme_of_M 6 13 (by decide)
    (fun u' v' w' hm => M56_no_scheme_11 u' v' w' ((isScheme_iff _ _ _ _ _).mpr hm)) u v w

/-- Positive control: verified rank-12 scheme `schemes/F2/M5_6_r12.json` for `M(5, 6)`. -/
def m56_u12 : Fin 12 → Fin 5 → Bool := matOfRows 12 5 [14, 7, 25, 13, 3, 8, 6, 27, 10, 2, 26, 1]
def m56_v12 : Fin 12 → Fin 5 → Bool := matOfRows 12 5 [14, 7, 25, 13, 3, 8, 6, 27, 10, 2, 26, 1]
def m56_w12 : Fin 12 → Fin 6 → Bool := matOfRows 12 6 [56, 28, 32, 24, 46, 40, 44, 48, 8, 10, 16, 59]

theorem M56_r12_valid : IsScheme (PolyPartF2 5 6) 12 m56_u12 m56_v12 m56_w12 := by
  unfold IsScheme PolyPartF2 m56_u12 m56_v12 m56_w12 matOfRows; decide

/-- Positive control: verified rank-14 scheme `schemes/F2/T6_r14.json` for `T_6`. -/
def t6_u14 : Fin 14 → Fin 6 → Bool := matOfRows 14 6 [2, 1, 26, 4, 20, 6, 5, 36, 1, 11, 7, 1, 9, 3]
def t6_v14 : Fin 14 → Fin 6 → Bool := matOfRows 14 6 [17, 45, 3, 9, 2, 15, 11, 1, 19, 5, 12, 44, 4, 16]
def t6_w14 : Fin 14 → Fin 6 → Bool := matOfRows 14 6 [30, 27, 16, 28, 48, 20, 44, 32, 46, 24, 4, 59, 56, 62]

theorem T6_r14_valid : IsScheme (PolyTruncF2 6) 14 t6_u14 t6_v14 t6_w14 := by
  unfold IsScheme PolyTruncF2 t6_u14 t6_v14 t6_w14 matOfRows; decide

/-- Negative control: 1-bit corruption in `m56_w12` destroys `IsScheme (PolyPartF2 5 6) 12`. -/
def m56_w12_bad (t : Fin 12) (k : Fin 6) : Bool :=
  if t.val == 0 && k.val == 0 then !m56_w12 t k else m56_w12 t k

theorem M56_r12_corrupted_fails : ¬ IsScheme (PolyPartF2 5 6) 12 m56_u12 m56_v12 m56_w12_bad := by
  intro h
  have hbad := h ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
  have hdec : lx (List.finRange 12) (fun t => m56_u12 t ⟨1, by decide⟩ && m56_v12 t ⟨1, by decide⟩ && m56_w12_bad t ⟨0, by decide⟩) ≠
      PolyPartF2 5 6 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ := by decide
  exact hdec hbad

end M56Kernel

#print axioms M56Kernel.M56_no_scheme_11
#print axioms M56Kernel.T6_no_scheme_13
#print axioms M56Kernel.M56_r12_valid
#print axioms M56Kernel.T6_r14_valid
#print axioms M56Kernel.M56_r12_corrupted_fails
