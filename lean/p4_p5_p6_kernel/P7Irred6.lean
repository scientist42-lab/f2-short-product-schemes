import Meaning
import Spec
import CoreLemmas
import P4Kernel
import P5Kernel
import P6Irred5

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

/-!
# Stage 0 of Pure Lean-4 Kernel Proof of `F2: rk(P_7) >= 20` (`P7Irred6.lean`)

Zero Mathlib, zero `native_decide`, zero `sorry`.
Proves directly in the Lean 4 kernel:
  1. `P7_slice_rank_ge`: for every nonzero `a ∈ 1..127`, `7 ≤ (active u (vec7 a)).length`.
  2. `IsScheme3_P7_s3`: full `PGL_2(F_2) ≅ S_3` automorphism invariance of `P 7 = PolyFullF2 7`.
  3. `P7_irred6_active_ge12`: in any rank-19 scheme of `P 7`, EVERY monic irreducible sextic
     `f ∈ I_6 = [67, 73, 87, 91, 97, 103, 109, 115, 117]` satisfies `12 ≤ (active u (vec7 f)).length`
     (via 2-orbit `S_3` reduction + fiber counting `128 * |Im| ≤ 2^|Sf|` + Walsh-Hadamard `|Im|*|K|=64`
     + Hankel full rank `mod_irred6_weight_ge6` + Plotkin double counting for `Δ=1..4` and
     1-step shortening + Plotkin for `Δ=0`).
-/

open Meaning F2Schemata P4Kernel P5Kernel P6Kernel

namespace P7Kernel

/-! ### 1. Basic `F_2^7`, `F_2^13`, and `F_2^6` Bitmask Helpers -/

def vec7 (m : Nat) : Fin 7 → Bool := fun i => m.testBit i.val
def vec13 (m : Nat) : Fin 13 → Bool := fun i => m.testBit i.val

def dot7 (x y : Nat) : Bool := dot (vec7 x) (vec7 y)
def dot13 (x y : Nat) : Bool := dot (vec13 x) (vec13 y)

def mask7 (v : Fin 7 → Bool) : Nat :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) +
  (if v 2 then 4 else 0) + (if v 3 then 8 else 0) +
  (if v 4 then 16 else 0) + (if v 5 then 32 else 0) +
  (if v 6 then 64 else 0)

theorem mask7_lt (v : Fin 7 → Bool) : mask7 v < 128 := by
  unfold mask7
  cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> cases v 5 <;> cases v 6 <;> decide

theorem vec7_mask7 (v : Fin 7 → Bool) : vec7 (mask7 v) = v := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    simp [vec7, mask7]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> cases v 5 <;> cases v 6 <;> decide

theorem dot6_xor_left (x y z : Nat) : dot6 (x ^^^ y) z = (dot6 x z ^^ dot6 y z) := by
  rw [dot6_comm, dot6_xor_right, dot6_comm z x, dot6_comm z y]

theorem dot6_zero_right (x : Nat) : dot6 x 0 = false := by
  unfold dot6 dot vec6
  rw [lx_congr (g := fun _ => false), lx_false]
  intro i _; simp

theorem nonzero_vec7 (m : Nat) (hpos : 0 < m) (hlt : m < 128) : ∃ i : Fin 7, vec7 m i = true := by
  have hall : ∀ x : Fin 128, 0 < x.val → ∃ i : Fin 7, x.val.testBit i.val = true := by decide
  exact hall ⟨m, hlt⟩ hpos

theorem P7_slice_rank_ge {r : Nat} {u v : Fin r → Fin 7 → Bool} {w : Fin r → Fin 13 → Bool}
    (h : IsScheme3 (P 7) r u v w) (a : Nat) (ha0 : 0 < a) (ha128 : a < 128) :
    7 ≤ (active u (vec7 a)).length :=
  poly_slice_rank_ge h (vec7 a) (nonzero_vec7 a ha0 ha128)

/-! ### 2. Full `PGL_2(F_2) ≅ S_3` Automorphism Group of `P 7` -/

def matOfRowsP7 (m n : Nat) (rows : List Nat) : Fin m → Fin n → Bool :=
  fun i j => ((rows.getD i.val 0) >>> j.val) &&& 1 == 1

def s3A_rows : List (List Nat) := [
  [1, 2, 4, 8, 16, 32, 64],
  [1, 3, 5, 15, 17, 51, 85],
  [64, 32, 16, 8, 4, 2, 1],
  [64, 96, 80, 120, 68, 102, 85],
  [85, 102, 68, 120, 80, 96, 64],
  [85, 51, 17, 15, 5, 3, 1]
]

def s3C_rows : List (List Nat) := [
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096],
  [8191, 2730, 3276, 2184, 4336, 160, 192, 128, 7936, 2560, 3072, 2048, 4096],
  [4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1],
  [8191, 2730, 1638, 546, 481, 160, 96, 32, 31, 10, 6, 2, 1],
  [1, 2, 6, 10, 31, 32, 96, 160, 481, 546, 1638, 2730, 8191],
  [4096, 2048, 3072, 2560, 7936, 128, 192, 160, 4336, 2184, 3276, 2730, 8191]
]

def s3A (g : Fin 6) : Fin 7 → Fin 7 → Bool := matOfRowsP7 7 7 (s3A_rows.getD g.val [])
def s3C (g : Fin 6) : Fin 13 → Fin 13 → Bool := matOfRowsP7 13 13 (s3C_rows.getD g.val [])

private theorem transformTensor_P7 (A B : Fin 7 → Fin 7 → Bool) (C : Fin 13 → Fin 13 → Bool)
    (i' j' : Fin 7) (k' : Fin 13) :
    transformTensor (P 7) A B C i' j' k' =
    lx (List.finRange 7) (fun i =>
      lx (List.finRange 7) (fun j =>
        A i' i && B j' j && C k' ⟨i.val + j.val, by omega⟩)) := by
  unfold transformTensor P
  apply lx_congr; intro i _
  apply lx_congr; intro j _
  let k0 : Fin 13 := ⟨i.val + j.val, by omega⟩
  rw [lx_finRange_singleton k0]
  · simp [k0]
  · intro k hne
    have : i.val + j.val ≠ k.val := fun heq => hne (Fin.ext (by simp [k0, heq]))
    simp [this]

private theorem P7_s3_preserves_0 :
    ∀ (i j : Fin 7) (k : Fin 13),
      lx (List.finRange 7) (fun i' => lx (List.finRange 7) (fun j' =>
        s3A 0 i i' && s3A 0 j j' && s3C 0 k ⟨i'.val + j'.val, by omega⟩)) = P 7 i j k := by decide
private theorem P7_s3_preserves_1 :
    ∀ (i j : Fin 7) (k : Fin 13),
      lx (List.finRange 7) (fun i' => lx (List.finRange 7) (fun j' =>
        s3A 1 i i' && s3A 1 j j' && s3C 1 k ⟨i'.val + j'.val, by omega⟩)) = P 7 i j k := by decide
private theorem P7_s3_preserves_2 :
    ∀ (i j : Fin 7) (k : Fin 13),
      lx (List.finRange 7) (fun i' => lx (List.finRange 7) (fun j' =>
        s3A 2 i i' && s3A 2 j j' && s3C 2 k ⟨i'.val + j'.val, by omega⟩)) = P 7 i j k := by decide
private theorem P7_s3_preserves_3 :
    ∀ (i j : Fin 7) (k : Fin 13),
      lx (List.finRange 7) (fun i' => lx (List.finRange 7) (fun j' =>
        s3A 3 i i' && s3A 3 j j' && s3C 3 k ⟨i'.val + j'.val, by omega⟩)) = P 7 i j k := by decide
private theorem P7_s3_preserves_4 :
    ∀ (i j : Fin 7) (k : Fin 13),
      lx (List.finRange 7) (fun i' => lx (List.finRange 7) (fun j' =>
        s3A 4 i i' && s3A 4 j j' && s3C 4 k ⟨i'.val + j'.val, by omega⟩)) = P 7 i j k := by decide
private theorem P7_s3_preserves_5 :
    ∀ (i j : Fin 7) (k : Fin 13),
      lx (List.finRange 7) (fun i' => lx (List.finRange 7) (fun j' =>
        s3A 5 i i' && s3A 5 j j' && s3C 5 k ⟨i'.val + j'.val, by omega⟩)) = P 7 i j k := by decide

theorem P7_s3_preserves :
    ∀ (g : Fin 6) (i j : Fin 7) (k : Fin 13),
      transformTensor (P 7) (s3A g) (s3A g) (s3C g) i j k = P 7 i j k := by
  intro g i j k
  rw [transformTensor_P7]
  match g with
  | ⟨0, _⟩ => exact P7_s3_preserves_0 i j k
  | ⟨1, _⟩ => exact P7_s3_preserves_1 i j k
  | ⟨2, _⟩ => exact P7_s3_preserves_2 i j k
  | ⟨3, _⟩ => exact P7_s3_preserves_3 i j k
  | ⟨4, _⟩ => exact P7_s3_preserves_4 i j k
  | ⟨5, _⟩ => exact P7_s3_preserves_5 i j k

theorem IsScheme3_P7_s3 {r : Nat} {u v : Fin r → Fin 7 → Bool} {w : Fin r → Fin 13 → Bool}
    (h : IsScheme3 (P 7) r u v w) (g : Fin 6) :
    IsScheme3 (P 7) r (fun t => matVec (s3A g) (u t)) (fun t => matVec (s3A g) (v t)) (fun t => matVec (s3C g) (w t)) :=
  IsScheme3_of_aut h (s3A g) (s3A g) (s3C g) (P7_s3_preserves g)

def s3ActionA (g : Fin 6) (a : Nat) : Nat :=
  mask7 (fun j => lx (List.finRange 7) (fun i => s3A g i j && (vec7 a i)))

theorem dot_matVec_s3A (g : Fin 6) (x : Fin 7 → Bool) (a : Nat) :
    dot (matVec (s3A g) x) (vec7 a) = dot x (vec7 (s3ActionA g a)) := by
  unfold s3ActionA
  rw [vec7_mask7]
  unfold dot matVec
  have h1 : ∀ i : Fin 7,
      (lx (List.finRange 7) (fun j => s3A g i j && x j) && vec7 a i) =
      lx (List.finRange 7) (fun j => x j && (s3A g i j && vec7 a i)) := by
    intro i; rw [lx_and_right]; apply lx_congr; intro j _
    cases s3A g i j <;> cases x j <;> cases vec7 a i <;> rfl
  rw [lx_congr (fun i _ => h1 i), lx_comm]
  apply lx_congr; intro j _; rw [← lx_and_left]

theorem active_s3_eq {r : Nat} (u : Fin r → Fin 7 → Bool) (g : Fin 6) (a : Nat) :
    active (fun t => matVec (s3A g) (u t)) (vec7 a) = active u (vec7 (s3ActionA g a)) := by
  unfold active; apply List.filter_congr; intro t _; exact dot_matVec_s3A g (u t) a

/-! ### 3. Quotient Projection mod the 2 Canonical Irreducible Sextics (`67`, `73`) -/

def irred6RepList : List Nat := [67, 73]
def irred6List : List Nat := [67, 73, 87, 91, 97, 103, 109, 115, 117]

def rem67 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 3 | 7 => 6 | 8 => 12 | 9 => 24 | 10 => 48 | 11 => 35 | _ => 5

def rem73 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 9 | 7 => 18 | 8 => 36 | 9 => 1 | 10 => 2 | 11 => 4 | _ => 8

def remPoly6 (f : Nat) (k : Nat) : Nat :=
  if f == 67 then rem67 k else rem73 k

def projF6 (f : Nat) (w : Fin 13 → Bool) : Fin 6 → Bool :=
  fun q => lx (List.finRange 13) (fun k => w k && (remPoly6 f k.val).testBit q.val)

theorem projF6_lx {α : Type} (f : Nat) (l : List α) (g : α → Fin 13 → Bool) (q : Fin 6) :
    projF6 f (fun k => lx l (fun a => g a k)) q = lx l (fun a => projF6 f (g a) q) := by
  unfold projF6
  have step : ∀ k : Fin 13,
      (lx l (fun a => g a k) && (remPoly6 f k.val).testBit q.val) =
      lx l (fun a => g a k && (remPoly6 f k.val).testBit q.val) := fun k => lx_and_right _ l _
  rw [lx_congr (fun k _ => step k), lx_comm]

theorem dot_projF6 (f : Nat) (w : Fin 13 → Bool) (ell : Nat) :
    dot6 (mask6 (projF6 f w)) ell =
      lx (List.finRange 13) (fun k => w k && dot6 (remPoly6 f k.val) ell) := by
  unfold dot6 dot; rw [vec6_mask6]; unfold projF6 vec6
  have step1 : ∀ q : Fin 6,
      (lx (List.finRange 13) (fun k => w k && (remPoly6 f k.val).testBit q.val) && ell.testBit q.val) =
      lx (List.finRange 13) (fun k => w k && ((remPoly6 f k.val).testBit q.val && ell.testBit q.val)) := by
    intro q; rw [lx_and_right]; apply lx_congr; intro k _
    cases w k <;> cases (remPoly6 f k.val).testBit q.val <;> cases ell.testBit q.val <;> rfl
  rw [lx_congr (fun q _ => step1 q), lx_comm]
  apply lx_congr; intro k _; rw [← lx_and_left]

theorem projF6_slice_f_basis_zero :
    ∀ f ∈ irred6RepList, ∀ (j : Fin 7) (q : Fin 6),
      projF6 f (slice (P 7) (vec7 f) (basisVec 7 j)) q = false := by
  decide

theorem projF6_slice_f_zero (f : Nat) (hf : f ∈ irred6RepList) (b : Fin 7 → Bool) (q : Fin 6) :
    projF6 f (slice (P 7) (vec7 f) b) q = false := by
  have hlin : slice (P 7) (vec7 f) b = fun k => lx (List.finRange 7) (fun j => b j && slice (P 7) (vec7 f) (basisVec 7 j) k) := by
    funext k; exact slice_linear_b (P 7) (vec7 f) b k
  rw [hlin, projF6_lx]
  rw [lx_congr (g := fun _ => false), lx_false]
  intro j _
  unfold projF6; dsimp only
  have hstep : ∀ k : Fin 13, (b j && slice (P 7) (vec7 f) (basisVec 7 j) k && (remPoly6 f k.val).testBit q.val) =
      (b j && (slice (P 7) (vec7 f) (basisVec 7 j) k && (remPoly6 f k.val).testBit q.val)) := fun _ => Bool.and_assoc _ _ _
  rw [lx_congr (fun k _ => hstep k), ← lx_and_left]
  have hz := projF6_slice_f_basis_zero f hf j q
  unfold projF6 at hz
  rw [hz, Bool.and_false]

private def dot6F (x y : Nat) : Bool :=
  (((x % 2 == 1) && (y % 2 == 1)) ^^
   ((x / 2 % 2 == 1) && (y / 2 % 2 == 1)) ^^
   ((x / 4 % 2 == 1) && (y / 4 % 2 == 1)) ^^
   ((x / 8 % 2 == 1) && (y / 8 % 2 == 1)) ^^
   ((x / 16 % 2 == 1) && (y / 16 % 2 == 1)) ^^
   ((x / 32 % 2 == 1) && (y / 32 % 2 == 1)))

private theorem dot6F_eq_dot6 : ∀ x y : Fin 64, dot6F x.val y.val = dot6 x.val y.val := by decide

private theorem remPoly6_lt64 : ∀ f ∈ irred6RepList, ∀ k : Fin 13, remPoly6 f k.val < 64 := by decide

private theorem hankel_mod_irred6_fast :
    ∀ f ∈ irred6RepList, ∀ ell : Fin 64, 0 < ell.val →
      ∀ c : Fin 64, 0 < c.val →
        ∃ j : Fin 6,
          ((c.val % 2 == 1 && dot6F (remPoly6 f j.val) ell.val) ^^
           (c.val / 2 % 2 == 1 && dot6F (remPoly6 f (1 + j.val)) ell.val) ^^
           (c.val / 4 % 2 == 1 && dot6F (remPoly6 f (2 + j.val)) ell.val) ^^
           (c.val / 8 % 2 == 1 && dot6F (remPoly6 f (3 + j.val)) ell.val) ^^
           (c.val / 16 % 2 == 1 && dot6F (remPoly6 f (4 + j.val)) ell.val) ^^
           (c.val / 32 % 2 == 1 && dot6F (remPoly6 f (5 + j.val)) ell.val)) = true := by
  decide

private theorem finRange6_eq_local : List.finRange 6 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide

private theorem testBit_eq_div_mod_6 : ∀ (c : Fin 64) (i : Fin 6),
    c.val.testBit i.val = ((c.val / (2 ^ i.val)) % 2 == 1) := by decide

theorem hankel_mod_irred6_full_rank (f : Nat) (hf : f ∈ irred6RepList)
    (ell : Fin 64) (hell : 0 < ell.val) (c : Fin 64) (hc : 0 < c.val) :
    ∃ j : Fin 6,
      lx (List.finRange 6) (fun i => c.val.testBit i.val && dot6 (remPoly6 f (i.val + j.val)) ell.val) = true := by
  obtain ⟨j, hj⟩ := hankel_mod_irred6_fast f hf ell hell c hc
  refine ⟨j, ?_⟩
  rw [finRange6_eq_local]; simp only [lx, Bool.xor_false]
  have htb := fun (i : Fin 6) => testBit_eq_div_mod_6 c i
  have h0 := htb ⟨0, by decide⟩; have h1 := htb ⟨1, by decide⟩; have h2 := htb ⟨2, by decide⟩
  have h3 := htb ⟨3, by decide⟩; have h4 := htb ⟨4, by decide⟩; have h5 := htb ⟨5, by decide⟩
  have hd : ∀ (k : Fin 13), dot6 (remPoly6 f k.val) ell.val = dot6F (remPoly6 f k.val) ell.val := fun k =>
    (dot6F_eq_dot6 ⟨remPoly6 f k.val, remPoly6_lt64 f hf k⟩ ell).symm
  have hd0 := hd ⟨0 + j.val, by omega⟩
  have hd1 := hd ⟨1 + j.val, by omega⟩
  have hd2 := hd ⟨2 + j.val, by omega⟩
  have hd3 := hd ⟨3 + j.val, by omega⟩
  have hd4 := hd ⟨4 + j.val, by omega⟩
  have hd5 := hd ⟨5 + j.val, by omega⟩
  dsimp only at h0 h1 h2 h3 h4 h5 hd0 hd1 hd2 hd3 hd4 hd5
  simp only [Nat.pow_zero, Nat.div_one] at h0
  rw [h0, h1, h2, h3, h4, h5, hd0, hd1, hd2, hd3, hd4, hd5]
  simpa only [Nat.zero_add, Bool.xor_assoc] using hj

theorem slice_P7_basis_projF6 (f : Nat) (i j : Fin 6) (ell : Nat) :
    dot6 (mask6 (projF6 f (slice (P 7) (basisVec 7 ⟨i.val, by omega⟩) (basisVec 7 ⟨j.val, by omega⟩)))) ell =
      dot6 (remPoly6 f (i.val + j.val)) ell := by
  rw [dot_projF6]
  have hk_lt : i.val + j.val < 13 := by have := i.isLt; have := j.isLt; omega
  let k0 : Fin 13 := ⟨i.val + j.val, hk_lt⟩
  rw [lx_finRange_singleton k0]
  · have hs : slice (P 7) (basisVec 7 ⟨i.val, by omega⟩) (basisVec 7 ⟨j.val, by omega⟩) k0 = true := by
      rw [slice_P_basis]
      have hcond : j.val ≤ k0.val ∧ k0.val - j.val < 7 := by simp [k0]; have := i.isLt; omega
      rw [dite_eq_left hcond]; simp [basisVec, k0]
    rw [hs, Bool.true_and]
  · intro k hk
    have hs : slice (P 7) (basisVec 7 ⟨i.val, by omega⟩) (basisVec 7 ⟨j.val, by omega⟩) k = false := by
      rw [slice_P_basis]
      by_cases hcond : j.val ≤ k.val ∧ k.val - j.val < 7
      · rw [dite_eq_left hcond]
        have hne : k.val - j.val ≠ i.val := by intro heq; apply hk; apply Fin.ext; simp [k0]; omega
        simp [basisVec, Fin.ext_iff, hne]
      · rw [dite_eq_right hcond]
    rw [hs, Bool.false_and]

theorem mod_irred6_weight_ge6 {r : Nat} {u v : Fin r → Fin 7 → Bool} {w : Fin r → Fin 13 → Bool}
    (h : IsScheme3 (P 7) r u v w) (f : Nat) (hf : f ∈ irred6RepList)
    (inQ : Fin r → Bool) (ell : Nat) (hell0 : 0 < ell) (hell64 : ell < 64)
    (hQ : ∀ t : Fin r, inQ t = false → dot6 (mask6 (projF6 f (w t))) ell = false) :
    6 ≤ (((List.finRange r).filter inQ).filter (fun t => dot6 (mask6 (projF6 f (w t))) ell)).length := by
  let Q1 := ((List.finRange r).filter inQ).filter (fun t => dot6 (mask6 (projF6 f (w t))) ell)
  let N : Fin 6 → Fin r → Bool := fun i t => u t ⟨i.val, by omega⟩
  let ws : Fin r → Fin 6 → Bool := fun t j => v t ⟨j.val, by omega⟩
  let y : Fin 6 → Fin 6 → Bool := fun i j => dot6 (remPoly6 f (i.val + j.val)) ell
  refine rank_le Q1 ws N y ?_ ?_
  · intro i j
    have hs := slice_P7_basis_projF6 f i j ell
    have hs2 : ∀ k : Fin 13,
        slice (P 7) (basisVec 7 ⟨i.val, by omega⟩) (basisVec 7 ⟨j.val, by omega⟩) k =
        lx (List.finRange r) (fun t => u t ⟨i.val, by omega⟩ && v t ⟨j.val, by omega⟩ && w t k) := by
      intro k; rw [slice_scheme h]; apply lx_congr; intro t _
      have hd1 : dot (u t) (basisVec 7 ⟨i.val, by omega⟩) = u t ⟨i.val, by omega⟩ := by
        unfold dot basisVec
        rw [lx_finRange_singleton (⟨i.val, by omega⟩ : Fin 7)]
        · simp
        · intro l hne; simp [hne]
      have hd2 : dot (v t) (basisVec 7 ⟨j.val, by omega⟩) = v t ⟨j.val, by omega⟩ := by
        unfold dot basisVec
        rw [lx_finRange_singleton (⟨j.val, by omega⟩ : Fin 7)]
        · simp
        · intro l hne; simp [hne]
      rw [hd1, hd2]
    have hproj : dot6 (mask6 (projF6 f (slice (P 7) (basisVec 7 ⟨i.val, by omega⟩) (basisVec 7 ⟨j.val, by omega⟩)))) ell =
        lx (List.finRange r) (fun t => (u t ⟨i.val, by omega⟩ && v t ⟨j.val, by omega⟩) && dot6 (mask6 (projF6 f (w t))) ell) := by
      rw [dot_projF6]
      have step : ∀ k : Fin 13,
          (slice (P 7) (basisVec 7 ⟨i.val, by omega⟩) (basisVec 7 ⟨j.val, by omega⟩) k && dot6 (remPoly6 f k.val) ell) =
          lx (List.finRange r) (fun t => (u t ⟨i.val, by omega⟩ && v t ⟨j.val, by omega⟩) && (w t k && dot6 (remPoly6 f k.val) ell)) := by
        intro k; rw [hs2 k, lx_and_right]; apply lx_congr; intro t _
        cases u t ⟨i.val, by omega⟩ <;> cases v t ⟨j.val, by omega⟩ <;> cases w t k <;> cases dot6 (remPoly6 f k.val) ell <;> rfl
      rw [lx_congr (fun k _ => step k), lx_comm]
      apply lx_congr; intro t _; rw [← lx_and_left, ← dot_projF6]
    change dot6 (remPoly6 f (i.val + j.val)) ell = _
    rw [← hs, hproj]
    have hfilt : Q1 = (List.finRange r).filter (fun t => inQ t && dot6 (mask6 (projF6 f (w t))) ell) := by
      simp only [Q1, List.filter_filter]
      apply List.filter_congr; intro t _; exact Bool.and_comm _ _
    rw [hfilt, ← lx_filter]
    apply lx_congr; intro t _
    cases hq : inQ t
    · have hz := hQ t hq; simp [hz]
    · simp only [Bool.true_and, N, ws]
      cases u t ⟨i.val, by omega⟩ <;> cases v t ⟨j.val, by omega⟩ <;> cases dot6 (mask6 (projF6 f (w t))) ell <;> rfl
  · intro c ⟨l0, hl0⟩
    let cm := mask6 c
    have hcm_lt : cm < 64 := mask6_lt c
    have hcm_pos : 0 < cm := by
      by_cases h0 : 0 < cm
      · exact h0
      · exfalso
        have hze : cm = 0 := by omega
        have := congrFun (vec6_mask6 c) l0
        change vec6 cm l0 = c l0 at this
        rw [hze] at this; simp [vec6] at this; rw [this] at hl0; exact Bool.noConfusion hl0
    obtain ⟨j, hj⟩ := hankel_mod_irred6_full_rank f hf ⟨ell, hell64⟩ hell0 ⟨cm, hcm_lt⟩ hcm_pos
    refine ⟨j, ?_⟩; rw [← hj]; apply lx_congr; intro i _
    have := congrFun (vec6_mask6 c) i; simp only [vec6] at this; rw [this]

/-! ### 4. Finite Walsh-Hadamard Orthogonality on `F_2^6` and Fiber Counting -/

theorem xor_lt64 (a b : Nat) (ha : a < 64) (hb : b < 64) : (a ^^^ b) < 64 := by
  have hall : ∀ x y : Fin 64, (x.val ^^^ y.val) < 64 := by decide
  exact hall ⟨a, ha⟩ ⟨b, hb⟩

theorem dot6_range64_zero : ((List.range 64).filter (fun l => !dot6 0 l)).length = 64 := by decide

theorem dot6_range64_nz (x : Nat) (hx0 : 0 < x) (hx64 : x < 64) :
    ((List.range 64).filter (fun l => !dot6 x l)).length = 32 := by
  have hall : ∀ y : Fin 64, 0 < y.val → ((List.range 64).filter (fun l => !dot6 y.val l)).length = 32 := by decide
  exact hall ⟨x, hx64⟩ hx0

theorem half_hits6_of_xor_closed (S : List Nat) (hnd : S.Nodup)
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, (x ^^^ y) ∈ S)
    (a : Nat) (x0 : Nat) (hx0 : x0 ∈ S) (hdot : dot6 x0 a = true) :
    2 * (S.filter (fun x => dot6 x a)).length = S.length := by
  let S1 := S.filter (fun x => dot6 x a)
  let S0 := S.filter (fun x => !dot6 x a)
  have hsplit := length_filter_split S (fun x => dot6 x a)
  have hinj : ∀ x y, (x ^^^ x0) = (y ^^^ x0) → x = y := fun x y heq => by
    have h1 := congrArg (fun z => z ^^^ x0) heq
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1
  have hmap1 : S1.map (fun x => x ^^^ x0) ⊆ S0 := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have ⟨hxS, hxd⟩ := List.mem_filter.mp hx
    apply List.mem_filter.mpr; refine ⟨hclosed x hxS x0 hx0, ?_⟩
    rw [dot6_xor_left, hxd, hdot]; rfl
  have hle1 : S1.length ≤ S0.length := by
    have hnd1 := nodup_map_of_inj_on (fun x => x ^^^ x0) S1 (fun x _ y _ => hinj x y) (hnd.filter _)
    simpa using hnd1.length_le_of_subset hmap1
  have hmap0 : S0.map (fun x => x ^^^ x0) ⊆ S1 := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have ⟨hxS, hxd⟩ := List.mem_filter.mp hx
    have hxd' : dot6 x a = false := by simpa using hxd
    apply List.mem_filter.mpr; refine ⟨hclosed x hxS x0 hx0, ?_⟩
    rw [dot6_xor_left, hxd', hdot]; rfl
  have hle0 : S0.length ≤ S1.length := by
    have hnd0 := nodup_map_of_inj_on (fun x => x ^^^ x0) S0 (fun x _ y _ => hinj x y) (hnd.filter _)
    simpa using hnd0.length_le_of_subset hmap0
  change S1.length + S0.length = S.length at hsplit
  change 2 * S1.length = S.length
  omega

theorem subspace6_orth_mul (Im : List Nat) (hnd : Im.Nodup) (h0 : 0 ∈ Im)
    (hlt : ∀ x ∈ Im, x < 64) (hclosed : ∀ x ∈ Im, ∀ y ∈ Im, (x ^^^ y) ∈ Im) :
    let K := (List.range 64).filter (fun l => Im.all (fun x => !dot6 x l))
    Im.length * K.length = 64 := by
  intro K
  have lhs_eq : 2 * sumList (List.range 64) (fun l => (Im.filter (fun x => !dot6 x l)).length) =
      (64 + K.length) * Im.length := by
    have h2 : ∀ l : List Nat, ∀ f : Nat → Nat, 2 * sumList l f = sumList l (fun z => 2 * f z) := by
      intro l f; induction l with
      | nil => simp [sumList]
      | cons a xs ih => simp only [sumList]; omega
    rw [h2, sumList_filter_split (List.range 64) (fun l => Im.all (fun x => !dot6 x l))]
    have hpart1 : sumList K (fun l => 2 * (Im.filter (fun x => !dot6 x l)).length) = K.length * (2 * Im.length) := by
      rw [sumList_congr (g := fun _ => 2 * Im.length), sumList_const]
      intro l hl; have hall := (List.mem_filter.mp hl).2
      have hf : Im.filter (fun x => !dot6 x l) = Im := by
        rw [List.filter_eq_self]; intro x hx; exact List.all_eq_true.mp hall x hx
      rw [hf]
    have hpart2 : sumList ((List.range 64).filter (fun l => !Im.all (fun x => !dot6 x l)))
        (fun l => 2 * (Im.filter (fun x => !dot6 x l)).length) =
        ((List.range 64).filter (fun l => !Im.all (fun x => !dot6 x l))).length * Im.length := by
      rw [sumList_congr (g := fun _ => Im.length), sumList_const]
      intro l hl; have hna := (List.mem_filter.mp hl).2
      have hex : ∃ x ∈ Im, dot6 x l = true := by
        refine Classical.byContradiction (fun hno => ?_)
        have hall : Im.all (fun x => !dot6 x l) = true := by
          rw [List.all_eq_true]; intro x hx
          cases hd : dot6 x l
          · rfl
          · exact absurd ⟨x, hx, hd⟩ hno
        rw [hall] at hna; exact Bool.noConfusion hna
      obtain ⟨x0, hx0, hdot⟩ := hex
      have hhalf := half_hits6_of_xor_closed Im hnd hclosed l x0 hx0 hdot
      have hsp := length_filter_split Im (fun x => dot6 x l)
      omega
    have hKsplit := length_filter_split (List.range 64) (fun l => Im.all (fun x => !dot6 x l))
    simp only [List.length_range] at hKsplit
    change K.length + ((List.range 64).filter (fun l => !Im.all (fun x => !dot6 x l))).length = 64 at hKsplit
    have hKsub : ((List.range 64).filter (fun l => !Im.all (fun x => !dot6 x l))).length = 64 - K.length := by omega
    change sumList K _ + sumList ((List.range 64).filter (fun l => !Im.all (fun x => !dot6 x l))) _ = _
    rw [hpart1, hpart2, hKsub]
    calc K.length * (2 * Im.length) + (64 - K.length) * Im.length
        = (2 * K.length + (64 - K.length)) * Im.length := by
          rw [Nat.add_mul, Nat.mul_assoc]; congr 1; rw [Nat.mul_left_comm]
      _ = (64 + K.length) * Im.length := by congr 1; omega
  have rhs_eq : 2 * sumList (List.range 64) (fun l => (Im.filter (fun x => !dot6 x l)).length) =
      64 + 64 * Im.length := by
    have hswap : sumList (List.range 64) (fun l => (Im.filter (fun x => !dot6 x l)).length) =
        sumList Im (fun x => ((List.range 64).filter (fun l => !dot6 x l)).length) := by
      have ha : sumList (List.range 64) (fun l => (Im.filter (fun x => !dot6 x l)).length) =
          sumList (List.range 64) (fun l => sumList Im (fun x => if !dot6 x l then 1 else 0)) := by
        apply sumList_congr; intro l _; exact length_filter_eq_sumList Im _
      have hb : sumList Im (fun x => ((List.range 64).filter (fun l => !dot6 x l)).length) =
          sumList Im (fun x => sumList (List.range 64) (fun l => if !dot6 x l then 1 else 0)) := by
        apply sumList_congr; intro x _; exact length_filter_eq_sumList (List.range 64) _
      rw [ha, hb, sumList_comm]
    rw [hswap]
    have hp : Im.Perm (0 :: Im.erase 0) := List.perm_cons_erase h0
    rw [sumList_perm hp, sumList, dot6_range64_zero]
    have hrest : sumList (Im.erase 0) (fun x => ((List.range 64).filter (fun l => !dot6 x l)).length) =
        (Im.erase 0).length * 32 := by
      rw [sumList_congr (g := fun _ => 32), sumList_const]
      intro x hx
      have hne : x ≠ 0 := fun heq => List.Nodup.not_mem_erase hnd (heq ▸ hx)
      exact dot6_range64_nz x (by omega) (hlt x (List.mem_of_mem_erase hx))
    rw [hrest]
    have hlen := List.length_erase_of_mem h0
    have hpos := List.length_pos_of_mem h0
    omega
  rw [lhs_eq] at rhs_eq; rw [Nat.add_mul] at rhs_eq
  have : K.length * Im.length = 64 := by omega
  rw [Nat.mul_comm]; exact this

theorem span5_lt64 : ∀ vs : List Nat, (∀ v ∈ vs, v < 64) → ∀ x ∈ span5 vs, x < 64
  | [], _, x, hx => by simp [span5] at hx; subst hx; decide
  | v :: vs, hv, x, hx => by
    simp only [span5, List.mem_append, List.mem_filter, List.mem_map] at hx
    rcases hx with hx | ⟨⟨y, hy, rfl⟩, _⟩
    · exact span5_lt64 vs (fun u hu => hv u (by simp [hu])) x hx
    · exact xor_lt64 y v (span5_lt64 vs (fun u hu => hv u (by simp [hu])) y hy) (hv v (by simp))

theorem dot6_xorSel_projF6 {r : Nat} (f : Nat) (S : List (Fin r)) (w : Fin r → Fin 13 → Bool)
    (g : Fin r → Bool) (q : Fin 6) :
    (xorSel (S.map g) (S.map (fun t => mask6 (projF6 f (w t))))).testBit q.val =
      projF6 f (fun k => lx S (fun t => g t && w t k)) q := by
  induction S with
  | nil =>
    simp only [List.map_nil, xorSel, Nat.zero_testBit, lx]
    unfold projF6; rw [lx_congr (g := fun _ => false), lx_false]; intro k _; rfl
  | cons t ts ih =>
    simp only [List.map_cons, xorSel, Nat.testBit_xor, ih]
    have hsplit : projF6 f (fun k => lx (t :: ts) (fun x => g x && w x k)) q =
        (projF6 f (fun k => g t && w t k) q ^^ projF6 f (fun k => lx ts (fun x => g x && w x k)) q) := by
      unfold projF6; rw [← lx_xor]; apply lx_congr; intro k _
      simp only [lx]; cases g t <;> cases w t k <;> cases lx ts (fun x => g x && w x k) <;>
        cases (remPoly6 f k.val).testBit q.val <;> rfl
    rw [hsplit]; congr 1
    cases hgt : g t
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
      unfold projF6; rw [lx_congr (g := fun _ => false), lx_false]; intro k _; rfl
    · simp only [↓reduceIte, Bool.true_and]
      have := congrFun (vec6_mask6 (projF6 f (w t))) q; simpa [vec6] using this

theorem irred6_span_bound {r : Nat} {u v : Fin r → Fin 7 → Bool} {w : Fin r → Fin 13 → Bool}
    (h : IsScheme3 (P 7) r u v w) (f : Nat) (hf : f ∈ irred6RepList) :
    let Sf := active u (vec7 f)
    let Im := span5 (Sf.map (fun t => mask6 (projF6 f (w t))))
    128 * Im.length ≤ 2 ^ Sf.length := by
  intro Sf Im
  have hf_pos : 0 < f := by
    simp only [irred6RepList, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  have hf_lt : f < 128 := by
    simp only [irred6RepList, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  let vs := Sf.map (fun t => mask6 (projF6 f (w t)))
  let kb : Nat → List Bool := fun b => Sf.map (fun t => dot (v t) (vec7 b))
  have hkb_len : ∀ b, (kb b).length = Sf.length := fun b => by simp [kb]
  have hkb_zero : ∀ b, xorSel (kb b) vs = 0 := by
    intro b
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit]
    by_cases hi : i < 6
    · have := dot6_xorSel_projF6 f Sf w (fun t => dot (v t) (vec7 b)) ⟨i, hi⟩
      change (xorSel (kb b) vs).testBit i = false
      rw [this]
      have hsc : (fun k => lx Sf (fun t => dot (v t) (vec7 b) && w t k)) = slice (P 7) (vec7 f) (vec7 b) := by
        funext k; exact (slice_active h (vec7 f) (vec7 b) k).symm
      rw [hsc, projF6_slice_f_zero f hf (vec7 b) ⟨i, hi⟩]
    · have hlt : xorSel (kb b) vs < 64 := by
        have hmem : xorSel (kb b) vs ∈ Im := (span5_eq_xorSel vs _).mpr ⟨kb b, by simp [kb, vs], rfl⟩
        exact span5_lt64 vs (fun x hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact mask6_lt _) _ hmem
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)))
  have hkb_inj : ∀ b1 ∈ List.range 128, ∀ b2 ∈ List.range 128, kb b1 = kb b2 → b1 = b2 := by
    intro b1 hb1 b2 hb2 heq
    have hb1' := List.mem_range.mp hb1; have hb2' := List.mem_range.mp hb2
    have hsame : ∀ t ∈ Sf, dot (v t) (vec7 b1) = dot (v t) (vec7 b2) := List.map_inj_left.mp heq
    have hzero_slice : ∀ k : Fin 13, slice (P 7) (vec7 f) (vec7 (b1 ^^^ b2)) k = false := by
      intro k; rw [slice_active h, lx_congr (g := fun _ => false), lx_false]; intro t ht
      have hd : dot (v t) (vec7 (b1 ^^^ b2)) = (dot (v t) (vec7 b1) ^^ dot (v t) (vec7 b2)) := by
        unfold dot vec7; rw [← lx_xor]; apply lx_congr; intro j _
        rw [Nat.testBit_xor]; cases v t j <;> cases b1.testBit j.val <;> cases b2.testBit j.val <;> rfl
      rw [hd, hsame t ht, Bool.xor_self, Bool.false_and]
    have hvecz := poly_slice_inj (vec7 f) (nonzero_vec7 f hf_pos hf_lt) (vec7 (b1 ^^^ b2)) hzero_slice
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 7
    · have := hvecz ⟨i, hi⟩; simp only [vec7, Nat.testBit_xor] at this
      cases h1 : b1.testBit i <;> cases h2 : b2.testBit i <;> simp_all
    · have p : 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb1' p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb2' p)]
  have hrep : ∀ x ∈ Im, ∃ bs : List Bool, bs.length = Sf.length ∧ xorSel bs vs = x := by
    intro x hx; obtain ⟨bs, hl, he⟩ := (span5_eq_xorSel vs x).mp hx
    exact ⟨bs, by simpa [vs] using hl, he.symm⟩
  let rep : Nat → List Bool := fun x =>
    if hx : x ∈ Im then Classical.choose (hrep x hx) else List.replicate Sf.length false
  have hrep_len : ∀ x ∈ Im, (rep x).length = Sf.length := fun x hx => by
    simp only [rep, dite_eq_left hx]; exact (Classical.choose_spec (hrep x hx)).1
  have hrep_val : ∀ x ∈ Im, xorSel (rep x) vs = x := fun x hx => by
    simp only [rep, dite_eq_left hx]; exact (Classical.choose_spec (hrep x hx)).2
  let fiber : Nat → List (List Bool) := fun x => (List.range 128).map (fun b => List.zipWith xor (rep x) (kb b))
  have hfib_len : ∀ x ∈ Im, (fiber x).length = 128 := fun x _ => by simp [fiber]
  have hfib_nd : ∀ x ∈ Im, (fiber x).Nodup := by
    intro x hx
    apply nodup_map_of_inj_on _ _ _ List.nodup_range
    intro b1 hb1 b2 hb2 heq
    apply hkb_inj b1 hb1 b2 hb2
    have hlen1 : (rep x).length = (kb b1).length := by rw [hrep_len x hx, hkb_len]
    have hlen2 : (rep x).length = (kb b2).length := by rw [hrep_len x hx, hkb_len]
    have hcancel : ∀ (a b c : List Bool), a.length = b.length → a.length = c.length →
        List.zipWith xor a b = List.zipWith xor a c → b = c := by
      intro a; induction a with
      | nil => intro b c hb hc _; cases b <;> cases c <;> simp at hb hc ⊢
      | cons hd tl ih =>
        intro b c hb hc h
        cases b with
        | nil => simp at hb
        | cons b1 bs1 =>
          cases c with
          | nil => simp at hc
          | cons c1 cs1 =>
            simp only [List.zipWith_cons_cons, List.cons.injEq] at h
            have h1 : b1 = c1 := by cases hd <;> cases b1 <;> cases c1 <;> simp_all
            have h2 := ih bs1 cs1 (by simpa using hb) (by simpa using hc) h.2
            rw [h1, h2]
    exact hcancel (rep x) (kb b1) (kb b2) hlen1 hlen2 heq
  have hfib_disj : ∀ x ∈ Im, ∀ y ∈ Im, x ≠ y → ∀ z, z ∈ fiber x → z ∉ fiber y := by
    intro x hx y hy hne z hzx hzy
    obtain ⟨b1, _, rfl⟩ := List.mem_map.mp hzx
    obtain ⟨b2, _, heq⟩ := List.mem_map.mp hzy
    have hx_val : xorSel (List.zipWith xor (rep x) (kb b1)) vs = x := by
      rw [xorSel_zipXor _ _ vs (by rw [hrep_len x hx]; simp [vs]) (by rw [hkb_len]; simp [vs]),
          hrep_val x hx, hkb_zero b1, Nat.xor_zero]
    have hy_val : xorSel (List.zipWith xor (rep y) (kb b2)) vs = y := by
      rw [xorSel_zipXor _ _ vs (by rw [hrep_len y hy]; simp [vs]) (by rw [hkb_len]; simp [vs]),
          hrep_val y hy, hkb_zero b2, Nat.xor_zero]
    rw [heq] at hy_val; exact hne (hx_val.symm.trans hy_val)
  have hflat_nd : (Im.flatMap fiber).Nodup :=
    nodup_flatMap_of_disjoint Im fiber (span5_nodup vs) hfib_nd hfib_disj
  have hflat_sub : Im.flatMap fiber ⊆ allBools Sf.length := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hzx
    have hzl : (List.zipWith xor (rep x) (kb b)).length = Sf.length := by
      rw [List.length_zipWith, hrep_len x hx, hkb_len]; simp
    have := mem_allBools (List.zipWith xor (rep x) (kb b))
    rwa [hzl] at this
  have hle := hflat_nd.length_le_of_subset hflat_sub
  rw [length_flatMap_const Im fiber 128 hfib_len, length_allBools] at hle
  rw [Nat.mul_comm]; exact hle

/-! ### 5. Plotkin Double Counting + 1-Step Shortening → `P7_irred6_active_ge12` -/

private theorem plotkin6_bound {α : Type} (K : List Nat) (Q : List α) (g : α → Nat)
    (hK_nd : K.Nodup) (hK_0 : 0 ∈ K) (hK_closed : ∀ x ∈ K, ∀ y ∈ K, (x ^^^ y) ∈ K)
    (hge6 : ∀ ell ∈ K, 0 < ell → 6 ≤ (Q.filter (fun t => dot6 (g t) ell)).length) :
    12 * (K.length - 1) ≤ Q.length * K.length := by
  have h_lb : 12 * (K.length - 1) ≤
      2 * sumList K (fun ell => (Q.filter (fun t => dot6 (g t) ell)).length) := by
    have hp : K.Perm (0 :: K.erase 0) := List.perm_cons_erase hK_0
    rw [sumList_perm hp, sumList]
    have hrest : (K.erase 0).length * 6 ≤
        sumList (K.erase 0) (fun ell => (Q.filter (fun t => dot6 (g t) ell)).length) := by
      rw [← sumList_const]
      apply sumList_le; intro ell hell
      have hne : ell ≠ 0 := fun heq => List.Nodup.not_mem_erase hK_nd (heq ▸ hell)
      exact hge6 ell (List.mem_of_mem_erase hell) (by omega)
    have hlen := List.length_erase_of_mem hK_0
    omega
  have h_ub : 2 * sumList K (fun ell => (Q.filter (fun t => dot6 (g t) ell)).length) ≤
      Q.length * K.length := by
    have hswap : sumList K (fun ell => (Q.filter (fun t => dot6 (g t) ell)).length) =
        sumList Q (fun t => (K.filter (fun ell => dot6 (g t) ell)).length) := by
      have ha : sumList K (fun ell => (Q.filter (fun t => dot6 (g t) ell)).length) =
          sumList K (fun ell => sumList Q (fun t => if dot6 (g t) ell then 1 else 0)) := by
        apply sumList_congr; intro ell _; exact length_filter_eq_sumList Q _
      have hb : sumList Q (fun t => (K.filter (fun ell => dot6 (g t) ell)).length) =
          sumList Q (fun t => sumList K (fun ell => if dot6 (g t) ell then 1 else 0)) := by
        apply sumList_congr; intro t _; exact length_filter_eq_sumList K _
      rw [ha, hb, sumList_comm]
    rw [hswap]
    have h2 : ∀ (l : List α) (f : α → Nat), 2 * sumList l f = sumList l (fun t => 2 * f t) := by
      intro l f; induction l with
      | nil => simp [sumList]
      | cons a xs ih => simp only [sumList]; omega
    rw [h2]
    calc sumList Q (fun t => 2 * (K.filter (fun ell => dot6 (g t) ell)).length)
        ≤ sumList Q (fun _ => K.length) := by
          apply sumList_le; intro t _
          by_cases hex : ∃ ell0 ∈ K, dot6 ell0 (g t) = true
          · obtain ⟨ell0, hell0, hdot⟩ := hex
            have hhalf := half_hits6_of_xor_closed K hK_nd hK_closed (g t) ell0 hell0 hdot
            have hcongr : K.filter (fun ell => dot6 (g t) ell) = K.filter (fun ell => dot6 ell (g t)) := by
              apply List.filter_congr; intro ell _; exact dot6_comm _ _
            rw [hcongr, hhalf]; exact Nat.le_refl _
          · have hnil : K.filter (fun ell => dot6 (g t) ell) = [] := by
              rw [List.filter_eq_nil_iff]; intro ell hell
              cases hd : dot6 (g t) ell
              · intro hfalse; exact Bool.noConfusion hfalse
              · rw [dot6_comm] at hd; exact absurd ⟨ell, hell, hd⟩ hex
            rw [hnil]; simp
      _ = Q.length * K.length := sumList_const Q K.length
  omega

theorem P7_irred6_active_ge12_rep {u v : Fin 19 → Fin 7 → Bool} {w : Fin 19 → Fin 13 → Bool}
    (h : IsScheme3 (P 7) 19 u v w) (f : Nat) (hf : f ∈ irred6RepList) :
    12 ≤ (active u (vec7 f)).length := by
  have hf_pos : 0 < f := by
    simp only [irred6RepList, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  have hf_lt : f < 128 := by
    simp only [irred6RepList, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  have hge7 : 7 ≤ (active u (vec7 f)).length := P7_slice_rank_ge h f hf_pos hf_lt
  refine Classical.byContradiction (fun hlt12 => ?_)
  let Sf := active u (vec7 f)
  have hSf_ge : 7 ≤ Sf.length := hge7
  have hSf_lt : Sf.length < 12 := Nat.lt_of_not_le hlt12
  let inMin : Fin 19 → Bool := fun t => !dot (u t) (vec7 f)
  let Min := (List.finRange 19).filter inMin
  have hsplit := length_filter_split (List.finRange 19) (fun t => dot (u t) (vec7 f))
  simp only [List.length_finRange] at hsplit
  change Sf.length + Min.length = 19 at hsplit
  have hMin_len : Min.length = 19 - Sf.length := by omega
  let vs := Sf.map (fun t => mask6 (projF6 f (w t)))
  let Im := span5 vs
  let K := (List.range 64).filter (fun l => Im.all (fun x => !dot6 x l))
  have hmul : Im.length * K.length = 64 :=
    subspace6_orth_mul Im (span5_nodup vs) (span5_mem_zero vs)
      (span5_lt64 vs (fun x hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact mask6_lt _))
      (span5_closed vs)
  have hfib : 128 * Im.length ≤ 2 ^ Sf.length := irred6_span_bound h f hf
  have hK_nd : K.Nodup := List.nodup_range.filter _
  have hK_0 : 0 ∈ K := by
    apply List.mem_filter.mpr; refine ⟨by decide, ?_⟩
    rw [List.all_eq_true]; intro x _; rw [dot6_zero_right]; rfl
  have hK_closed : ∀ x ∈ K, ∀ y ∈ K, (x ^^^ y) ∈ K := by
    intro x hx y hy
    have hxlt : x < 64 := List.mem_range.mp (List.mem_filter.mp hx).1
    have hylt : y < 64 := List.mem_range.mp (List.mem_filter.mp hy).1
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (xor_lt64 x y hxlt hylt), ?_⟩
    rw [List.all_eq_true]; intro z hz
    have h1 : dot6 z x = false := by simpa using List.all_eq_true.mp (List.mem_filter.mp hx).2 z hz
    have h2 : dot6 z y = false := by simpa using List.all_eq_true.mp (List.mem_filter.mp hy).2 z hz
    rw [dot6_xor_right, h1, h2]; rfl
  have hK_ge6 : ∀ ell ∈ K, 0 < ell →
      6 ≤ (Min.filter (fun t => dot6 (mask6 (projF6 f (w t))) ell)).length := by
    intro ell hell hell0
    have hell64 : ell < 64 := List.mem_range.mp (List.mem_filter.mp hell).1
    have hall := (List.mem_filter.mp hell).2
    apply mod_irred6_weight_ge6 h f hf inMin ell hell0 hell64
    intro t ht
    have htSf : t ∈ Sf := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [inMin] at ht; exact ht⟩
    have hmem_vs : mask6 (projF6 f (w t)) ∈ vs := List.mem_map.mpr ⟨t, htSf, rfl⟩
    have hmem_Im : mask6 (projF6 f (w t)) ∈ Im := span5_mem_gen vs _ hmem_vs
    simpa using List.all_eq_true.mp hall _ hmem_Im
  -- Split Δ = 0 (Sf.length = 7) vs Δ ∈ {1,2,3,4} (Sf.length ∈ {8,9,10,11})
  by_cases h7 : Sf.length = 7
  · -- Δ = 0: |Min| = 12, |Im| = 1, |K| = 64. Shorten on any t0 ∈ Min with proj(w t0) ≠ 0 -> |K'| = 32, |Min'| = 11!
    have hIm1 : Im.length ≤ 1 := by
      have : 2 ^ Sf.length = 128 := by rw [h7]
      omega
    have hK64 : K.length = 64 := by
      have hpos : 0 < Im.length := List.length_pos_of_mem (span5_mem_zero vs)
      have hIm_eq : Im.length = 1 := by omega
      rw [hIm_eq] at hmul; omega
    have hK_all : ∀ ell, ell < 64 → ell ∈ K := by
      intro ell hell64
      have hperm : K.Perm (List.range 64) :=
        perm_of_nodup_subset_eq_length K (List.range 64) (List.nodup_range.filter _) List.nodup_range
          (fun x hx => (List.mem_filter.mp hx).1) (by simp [hK64])
      exact hperm.mem_iff.mpr (List.mem_range.mpr hell64)
    have h1hits : 6 ≤ (Min.filter (fun t => dot6 (mask6 (projF6 f (w t))) 1)).length :=
      hK_ge6 1 (hK_all 1 (by decide)) (by decide)
    have hne_nil : Min.filter (fun t => dot6 (mask6 (projF6 f (w t))) 1) ≠ [] := by
      intro hnil; rw [hnil] at h1hits; simp at h1hits
    obtain ⟨t0, ht0_mem⟩ := List.exists_mem_of_ne_nil _ hne_nil
    have ⟨ht0_Min, ht0_dot1⟩ := List.mem_filter.mp ht0_mem
    let p0 := mask6 (projF6 f (w t0))
    have hp0_lt : p0 < 64 := mask6_lt _
    have hp0_pos : 0 < p0 := by
      by_cases hp : 0 < p0
      · exact hp
      · exfalso; have hze : p0 = 0 := by omega
        change dot6 p0 1 = true at ht0_dot1; rw [hze] at ht0_dot1
        have : dot6 0 1 = false := by decide
        rw [this] at ht0_dot1; exact Bool.noConfusion ht0_dot1
    let K' := (List.range 64).filter (fun ell => !dot6 p0 ell)
    let Min' := Min.erase t0
    have hK'_len : K'.length = 32 := dot6_range64_nz p0 hp0_pos hp0_lt
    have hMin'_len : Min'.length = 11 := by
      change (Min.erase t0).length = 11
      rw [List.length_erase_of_mem ht0_Min]; omega
    have hK'_nd : K'.Nodup := List.nodup_range.filter _
    have hK'_0 : 0 ∈ K' := by
      apply List.mem_filter.mpr; refine ⟨by decide, ?_⟩; rw [dot6_zero_right]; rfl
    have hK'_closed : ∀ x ∈ K', ∀ y ∈ K', (x ^^^ y) ∈ K' := by
      intro x hx y hy
      have hxlt : x < 64 := List.mem_range.mp (List.mem_filter.mp hx).1
      have hylt : y < 64 := List.mem_range.mp (List.mem_filter.mp hy).1
      have h1 : dot6 p0 x = false := by simpa using (List.mem_filter.mp hx).2
      have h2 : dot6 p0 y = false := by simpa using (List.mem_filter.mp hy).2
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (xor_lt64 x y hxlt hylt), ?_⟩
      rw [dot6_xor_right, h1, h2]; rfl
    have hK'_ge6 : ∀ ell ∈ K', 0 < ell →
        6 ≤ (Min'.filter (fun t => dot6 (mask6 (projF6 f (w t))) ell)).length := by
      intro ell hell hell0
      have hell64 : ell < 64 := List.mem_range.mp (List.mem_filter.mp hell).1
      have h0off : dot6 (mask6 (projF6 f (w t0))) ell = false := by
        simpa [p0] using (List.mem_filter.mp hell).2
      have hfull := hK_ge6 ell (hK_all ell hell64) hell0
      have hperm : Min.Perm (t0 :: Min') := List.perm_cons_erase ht0_Min
      have hpf : (Min.filter (fun t => dot6 (mask6 (projF6 f (w t))) ell)).Perm
          ((t0 :: Min').filter (fun t => dot6 (mask6 (projF6 f (w t))) ell)) := hperm.filter _
      rw [hpf.length_eq, List.filter_cons, h0off] at hfull
      simpa using hfull
    have hplot := plotkin6_bound K' Min' (fun t => mask6 (projF6 f (w t))) hK'_nd hK'_0 hK'_closed hK'_ge6
    rw [hK'_len, hMin'_len] at hplot
    omega
  · -- Δ ∈ {1, 2, 3, 4}: Plotkin double-counting on K kills all four directly!
    have hplot := plotkin6_bound K Min (fun t => mask6 (projF6 f (w t))) hK_nd hK_0 hK_closed hK_ge6
    have hIm_pos : 0 < Im.length := List.length_pos_of_mem (span5_mem_zero vs)
    have hcases : Sf.length = 8 ∨ Sf.length = 9 ∨ Sf.length = 10 ∨ Sf.length = 11 := by omega
    rcases hcases with h8 | h9 | h10 | h11
    · have hpow : 2 ^ Sf.length = 256 := by rw [h8]
      have hIm_le : Im.length ≤ 2 := by omega
      have hK_ge : 32 ≤ K.length := by
        have : Im.length = 1 ∨ Im.length = 2 := by omega
        rcases this with he | he <;> (rw [he] at hmul; omega)
      have hMin11 : Min.length = 11 := by omega
      rw [hMin11] at hplot; omega
    · have hpow : 2 ^ Sf.length = 512 := by rw [h9]
      have hIm_le : Im.length ≤ 4 := by omega
      have hK_ge : 16 ≤ K.length := by
        have : Im.length = 1 ∨ Im.length = 2 ∨ Im.length = 3 ∨ Im.length = 4 := by omega
        rcases this with he | he | he | he <;> (rw [he] at hmul; omega)
      have hMin10 : Min.length = 10 := by omega
      rw [hMin10] at hplot; omega
    · have hpow : 2 ^ Sf.length = 1024 := by rw [h10]
      have hIm_le : Im.length ≤ 8 := by omega
      have hK_ge : 8 ≤ K.length := by
        rcases (show Im.length = 1 ∨ Im.length = 2 ∨ Im.length = 3 ∨ Im.length = 4 ∨
                     Im.length = 5 ∨ Im.length = 6 ∨ Im.length = 7 ∨ Im.length = 8 by omega)
          with he | he | he | he | he | he | he | he <;> (rw [he] at hmul; omega)
      have hMin9 : Min.length = 9 := by omega
      rw [hMin9] at hplot; omega
    · have hpow : 2 ^ Sf.length = 2048 := by rw [h11]
      have hIm_le : Im.length ≤ 16 := by omega
      have hK_ge : 4 ≤ K.length := by
        have hmul_le : 16 * K.length ≥ 64 := by
          have := Nat.mul_le_mul_right K.length hIm_le; omega
        omega
      have hMin8 : Min.length = 8 := by omega
      rw [hMin8] at hplot; omega

private theorem irred6_s3_orb_witness :
    ∀ f ∈ irred6List, ∃ g : Fin 6, ∃ rep ∈ irred6RepList, s3ActionA g rep = f := by
  decide

/-- MAIN STAGE-0 THEOREM: In any rank-19 scheme of `P 7`, EVERY monic irreducible sextic
    `f ∈ I_6 = [67, 73, 87, 91, 97, 103, 109, 115, 117]` has at least 12 active products! -/
theorem P7_irred6_active_ge12 {u v : Fin 19 → Fin 7 → Bool} {w : Fin 19 → Fin 13 → Bool}
    (h : IsScheme3 (P 7) 19 u v w) (f : Nat) (hf : f ∈ irred6List) :
    12 ≤ (active u (vec7 f)).length := by
  obtain ⟨g, rep, hrep, hmap⟩ := irred6_s3_orb_witness f hf
  have htr := IsScheme3_P7_s3 h g
  have hge := P7_irred6_active_ge12_rep htr rep hrep
  rw [active_s3_eq u g rep, hmap] at hge
  exact hge

end P7Kernel

#print axioms P7Kernel.P7_slice_rank_ge
#print axioms P7Kernel.IsScheme3_P7_s3
#print axioms P7Kernel.P7_irred6_active_ge12
