import Meaning
import Spec
import CoreLemmas
import P4Kernel
import P5Kernel
import P6Irred5
import P6Core
import P7Irred6

/-!
# Core Pure-Kernel Machinery for `P7 >= 20` (`P7Core`)

- ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms, ZERO Mathlib.
- Provides:
  1. Fast `Nat` bit operations (`pow2_21`, `bit21`, `dot7Fast`, `dot13Fast`, `dot21Fast`) proved equal to `Meaning.dot`.
  2. `W_0^perp` basis `[6, 10, 18, 34, 67]`, `uToCoset`, exact dual pairing, and `S_3` action on cosets (`s3CPerm`).
  3. Soundness of ALL 6 Stage-1 linear cut families:
     - Kind 1 (`1D` slice rank `7` / `I_6` bound `12` via `P7_irred6_active_ge12`)
     - Kind 2 (`2D_alg` double-counting)
     - Kind 3 (`2D_rank` explicit right-inverse `M * R^T = I_rhs`)
     - Kind 4 (`3D_alg` 7-point 3D subspace double-counting)
     - Kind 6/7 (`k`-slice image-intersection via a single 25-line injective Boolean map!)
     - Kind 8 (`M`-group `w`-span via a single 25-line injective Boolean map!)
  4. Stage-1 Nat-Farkas B&B tree verifier (`S1Tree` with subtree-split support) + `checkS1Tree_sound`.
  5. Canonical term sorting (`canonicalize_scheme`) + Stage-2 `v`-branching verifier (`S2Tree`) + `checkS2Tree_unsat`.
-/

open Meaning F2Schemata P4Kernel P5Kernel P6Kernel P7Kernel

namespace P7Kernel

set_option maxRecDepth 2000

/-! ### 1. Fast kernel-friendly bit operations (up to 21 bits) -/

def pow2_21 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64
  | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | 14 => 16384 | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | 19 => 524288
  | 20 => 1048576 | _ => 2097152

def bit21 (x k : Nat) : Bool := (x / pow2_21 k) % 2 == 1

theorem pow2_21_eq (k : Nat) (hk : k < 21) : pow2_21 k = 2 ^ k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
  | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _
  | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ => rfl
  | _ + 21, hk => omega

theorem bit21_eq_testBit (x k : Nat) (hk : k < 21) : bit21 x k = x.testBit k := by
  rw [bit21, pow2_21_eq k hk, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (x / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

theorem finRange7_eq : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide

theorem finRange13_eq : List.finRange 13 =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide

theorem finRange21_eq : List.finRange 21 =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := by decide

def vec21 (m : Nat) : Fin 21 → Bool := fun i => m.testBit i.val

def dot7Fast (x y : Nat) : Bool :=
  (((x % 2 == 1) && (y % 2 == 1)) ^^
   ((x / 2 % 2 == 1) && (y / 2 % 2 == 1)) ^^
   ((x / 4 % 2 == 1) && (y / 4 % 2 == 1)) ^^
   ((x / 8 % 2 == 1) && (y / 8 % 2 == 1)) ^^
   ((x / 16 % 2 == 1) && (y / 16 % 2 == 1)) ^^
   ((x / 32 % 2 == 1) && (y / 32 % 2 == 1)) ^^
   ((x / 64 % 2 == 1) && (y / 64 % 2 == 1)))

def dot13Fast (x y : Nat) : Bool :=
  (dot7Fast x y ^^
   ((x / 128 % 2 == 1) && (y / 128 % 2 == 1)) ^^
   ((x / 256 % 2 == 1) && (y / 256 % 2 == 1)) ^^
   ((x / 512 % 2 == 1) && (y / 512 % 2 == 1)) ^^
   ((x / 1024 % 2 == 1) && (y / 1024 % 2 == 1)) ^^
   ((x / 2048 % 2 == 1) && (y / 2048 % 2 == 1)) ^^
   ((x / 4096 % 2 == 1) && (y / 4096 % 2 == 1)))

def dot21Fast (x y : Nat) : Bool :=
  (dot13Fast x y ^^
   ((x / 8192 % 2 == 1) && (y / 8192 % 2 == 1)) ^^
   ((x / 16384 % 2 == 1) && (y / 16384 % 2 == 1)) ^^
   ((x / 32768 % 2 == 1) && (y / 32768 % 2 == 1)) ^^
   ((x / 65536 % 2 == 1) && (y / 65536 % 2 == 1)) ^^
   ((x / 131072 % 2 == 1) && (y / 131072 % 2 == 1)) ^^
   ((x / 262144 % 2 == 1) && (y / 262144 % 2 == 1)) ^^
   ((x / 524288 % 2 == 1) && (y / 524288 % 2 == 1)) ^^
   ((x / 1048576 % 2 == 1) && (y / 1048576 % 2 == 1)))

theorem dot7Fast_eq (x y : Nat) : dot7Fast x y = dot (vec7 x) (vec7 y) := by
  have hb : ∀ (z k : Nat), k < 21 → ((z / pow2_21 k) % 2 == 1) = z.testBit k := fun z k hk =>
    bit21_eq_testBit z k hk
  unfold dot7Fast dot vec7
  rw [finRange7_eq]; simp only [lx, Bool.xor_false]
  have h0 : (x % 2 == 1) = x.testBit 0 := by simpa [pow2_21] using hb x 0 (by decide)
  have h0y : (y % 2 == 1) = y.testBit 0 := by simpa [pow2_21] using hb y 0 (by decide)
  have h1 := hb x 1 (by decide); have h1y := hb y 1 (by decide)
  have h2 := hb x 2 (by decide); have h2y := hb y 2 (by decide)
  have h3 := hb x 3 (by decide); have h3y := hb y 3 (by decide)
  have h4 := hb x 4 (by decide); have h4y := hb y 4 (by decide)
  have h5 := hb x 5 (by decide); have h5y := hb y 5 (by decide)
  have h6 := hb x 6 (by decide); have h6y := hb y 6 (by decide)
  simp only [pow2_21] at h1 h1y h2 h2y h3 h3y h4 h4y h5 h5y h6 h6y
  rw [h0, h0y, h1, h1y, h2, h2y, h3, h3y, h4, h4y, h5, h5y, h6, h6y]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3:Fin 7).val) = 3 from rfl,
    show ((4:Fin 7).val) = 4 from rfl, show ((5:Fin 7).val) = 5 from rfl, show ((6:Fin 7).val) = 6 from rfl,
    Bool.xor_assoc]

theorem dot13Fast_eq (x y : Nat) : dot13Fast x y = dot (vec13 x) (vec13 y) := by
  have hb : ∀ (z k : Nat), k < 21 → ((z / pow2_21 k) % 2 == 1) = z.testBit k := fun z k hk =>
    bit21_eq_testBit z k hk
  unfold dot13Fast dot7Fast dot vec13
  rw [finRange13_eq]; simp only [lx, Bool.xor_false]
  have h0 : (x % 2 == 1) = x.testBit 0 := by simpa [pow2_21] using hb x 0 (by decide)
  have h0y : (y % 2 == 1) = y.testBit 0 := by simpa [pow2_21] using hb y 0 (by decide)
  have h1 := hb x 1 (by decide); have h1y := hb y 1 (by decide)
  have h2 := hb x 2 (by decide); have h2y := hb y 2 (by decide)
  have h3 := hb x 3 (by decide); have h3y := hb y 3 (by decide)
  have h4 := hb x 4 (by decide); have h4y := hb y 4 (by decide)
  have h5 := hb x 5 (by decide); have h5y := hb y 5 (by decide)
  have h6 := hb x 6 (by decide); have h6y := hb y 6 (by decide)
  have h7 := hb x 7 (by decide); have h7y := hb y 7 (by decide)
  have h8 := hb x 8 (by decide); have h8y := hb y 8 (by decide)
  have h9 := hb x 9 (by decide); have h9y := hb y 9 (by decide)
  have h10 := hb x 10 (by decide); have h10y := hb y 10 (by decide)
  have h11 := hb x 11 (by decide); have h11y := hb y 11 (by decide)
  have h12 := hb x 12 (by decide); have h12y := hb y 12 (by decide)
  simp only [pow2_21] at h1 h1y h2 h2y h3 h3y h4 h4y h5 h5y h6 h6y h7 h7y h8 h8y h9 h9y h10 h10y h11 h11y h12 h12y
  rw [h0, h0y, h1, h1y, h2, h2y, h3, h3y, h4, h4y, h5, h5y, h6, h6y,
      h7, h7y, h8, h8y, h9, h9y, h10, h10y, h11, h11y, h12, h12y]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3:Fin 13).val) = 3 from rfl,
    show ((4:Fin 13).val) = 4 from rfl, show ((5:Fin 13).val) = 5 from rfl, show ((6:Fin 13).val) = 6 from rfl,
    show ((7:Fin 13).val) = 7 from rfl, show ((8:Fin 13).val) = 8 from rfl, show ((9:Fin 13).val) = 9 from rfl,
    show ((10:Fin 13).val) = 10 from rfl, show ((11:Fin 13).val) = 11 from rfl, show ((12:Fin 13).val) = 12 from rfl,
    Bool.xor_assoc]

theorem dot21Fast_eq (x y : Nat) : dot21Fast x y = dot (vec21 x) (vec21 y) := by
  have hb : ∀ (z k : Nat), k < 21 → ((z / pow2_21 k) % 2 == 1) = z.testBit k := fun z k hk =>
    bit21_eq_testBit z k hk
  unfold dot21Fast dot13Fast dot7Fast dot vec21
  rw [finRange21_eq]; simp only [lx, Bool.xor_false]
  have h0 : (x % 2 == 1) = x.testBit 0 := by simpa [pow2_21] using hb x 0 (by decide)
  have h0y : (y % 2 == 1) = y.testBit 0 := by simpa [pow2_21] using hb y 0 (by decide)
  have h1 := hb x 1 (by decide); have h1y := hb y 1 (by decide)
  have h2 := hb x 2 (by decide); have h2y := hb y 2 (by decide)
  have h3 := hb x 3 (by decide); have h3y := hb y 3 (by decide)
  have h4 := hb x 4 (by decide); have h4y := hb y 4 (by decide)
  have h5 := hb x 5 (by decide); have h5y := hb y 5 (by decide)
  have h6 := hb x 6 (by decide); have h6y := hb y 6 (by decide)
  have h7 := hb x 7 (by decide); have h7y := hb y 7 (by decide)
  have h8 := hb x 8 (by decide); have h8y := hb y 8 (by decide)
  have h9 := hb x 9 (by decide); have h9y := hb y 9 (by decide)
  have h10 := hb x 10 (by decide); have h10y := hb y 10 (by decide)
  have h11 := hb x 11 (by decide); have h11y := hb y 11 (by decide)
  have h12 := hb x 12 (by decide); have h12y := hb y 12 (by decide)
  have h13 := hb x 13 (by decide); have h13y := hb y 13 (by decide)
  have h14 := hb x 14 (by decide); have h14y := hb y 14 (by decide)
  have h15 := hb x 15 (by decide); have h15y := hb y 15 (by decide)
  have h16 := hb x 16 (by decide); have h16y := hb y 16 (by decide)
  have h17 := hb x 17 (by decide); have h17y := hb y 17 (by decide)
  have h18 := hb x 18 (by decide); have h18y := hb y 18 (by decide)
  have h19 := hb x 19 (by decide); have h19y := hb y 19 (by decide)
  have h20 := hb x 20 (by decide); have h20y := hb y 20 (by decide)
  simp only [pow2_21] at h1 h1y h2 h2y h3 h3y h4 h4y h5 h5y h6 h6y h7 h7y h8 h8y h9 h9y h10 h10y
  simp only [pow2_21] at h11 h11y h12 h12y h13 h13y h14 h14y h15 h15y h16 h16y h17 h17y h18 h18y h19 h19y h20 h20y
  rw [h0, h0y, h1, h1y, h2, h2y, h3, h3y, h4, h4y, h5, h5y, h6, h6y,
      h7, h7y, h8, h8y, h9, h9y, h10, h10y, h11, h11y, h12, h12y,
      h13, h13y, h14, h14y, h15, h15y, h16, h16y, h17, h17y, h18, h18y, h19, h19y, h20, h20y]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3:Fin 21).val) = 3 from rfl,
    show ((4:Fin 21).val) = 4 from rfl, show ((5:Fin 21).val) = 5 from rfl, show ((6:Fin 21).val) = 6 from rfl,
    show ((7:Fin 21).val) = 7 from rfl, show ((8:Fin 21).val) = 8 from rfl, show ((9:Fin 21).val) = 9 from rfl,
    show ((10:Fin 21).val) = 10 from rfl, show ((11:Fin 21).val) = 11 from rfl, show ((12:Fin 21).val) = 12 from rfl,
    show ((13:Fin 21).val) = 13 from rfl, show ((14:Fin 21).val) = 14 from rfl, show ((15:Fin 21).val) = 15 from rfl,
    show ((16:Fin 21).val) = 16 from rfl, show ((17:Fin 21).val) = 17 from rfl, show ((18:Fin 21).val) = 18 from rfl,
    show ((19:Fin 21).val) = 19 from rfl, show ((20:Fin 21).val) = 20 from rfl,
    Bool.xor_assoc]

theorem dot7_xor_right (x a b : Nat) : dot7 x (a ^^^ b) = (dot7 x a ^^ dot7 x b) := by
  unfold dot7 dot vec7
  rw [← lx_xor]; apply lx_congr; intro i _
  rw [Nat.testBit_xor]; cases x.testBit i.val <;> cases a.testBit i.val <;> cases b.testBit i.val <;> rfl

theorem dot13_xor_left (a b y : Nat) : dot13 (a ^^^ b) y = (dot13 a y ^^ dot13 b y) := by
  unfold dot13 dot vec13
  rw [← lx_xor]; apply lx_congr; intro i _
  rw [Nat.testBit_xor]; cases a.testBit i.val <;> cases b.testBit i.val <;> cases y.testBit i.val <;> rfl

theorem dot13_xor_right (x a b : Nat) : dot13 x (a ^^^ b) = (dot13 x a ^^ dot13 x b) := by
  unfold dot13 dot vec13
  rw [← lx_xor]; apply lx_congr; intro i _
  rw [Nat.testBit_xor]; cases x.testBit i.val <;> cases a.testBit i.val <;> cases b.testBit i.val <;> rfl

theorem slice_P7_basis_eq_shift (a : Nat) (ha : a < 128) (j : Fin 7) (k : Fin 13) :
    slice (P 7) (vec7 a) (basisVec 7 j) k = (a * pow2_21 j.val).testBit k.val := by
  rw [pow2_21_eq j.val (by omega), ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, slice_P_basis]
  by_cases hc : j.val ≤ k.val ∧ k.val - j.val < 7
  · rw [dite_eq_left hc]; simp [vec7, hc.1]
  · rw [dite_eq_right hc]
    by_cases hjk : j.val ≤ k.val
    · have hge7 : 7 ≤ k.val - j.val := by omega
      have hp7 : 128 ≤ 2 ^ (k.val - j.val) := Nat.pow_le_pow_right (by decide : 0 < 2) hge7
      simp only [hjk, decide_true, Bool.true_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hp7)).symm
    · simp [hjk]

/-! ### 2. `W_0^perp`, Coset Projection `uToCoset`, Dual Pairing, and `S_3` Action -/

def w0pVec (c : Nat) : Nat :=
  (if bit21 c 0 then 6 else 0) ^^^
  (if bit21 c 1 then 10 else 0) ^^^
  (if bit21 c 2 then 18 else 0) ^^^
  (if bit21 c 3 then 34 else 0) ^^^
  (if bit21 c 4 then 67 else 0)

def uToCoset (u : Nat) : Nat :=
  (if dot7Fast u 6 then 1 else 0) +
  (if dot7Fast u 10 then 2 else 0) +
  (if dot7Fast u 18 then 4 else 0) +
  (if dot7Fast u 34 then 8 else 0) +
  (if dot7Fast u 67 then 16 else 0)

theorem w0pVec_pos_lt (c : Nat) (hc0 : 0 < c) (hc32 : c < 32) : 0 < w0pVec c ∧ w0pVec c < 128 := by
  have hall : ∀ x : Fin 32, 0 < x.val → 0 < w0pVec x.val ∧ w0pVec x.val < 128 := by decide
  exact hall ⟨c, hc32⟩ hc0

theorem w0pVec_xor (a b : Nat) (ha : a < 32) (hb : b < 32) :
    w0pVec (a ^^^ b) = w0pVec a ^^^ w0pVec b := by
  have hall : ∀ (x y : Fin 32), w0pVec (x.val ^^^ y.val) = w0pVec x.val ^^^ w0pVec y.val := by decide
  exact hall ⟨a, ha⟩ ⟨b, hb⟩

theorem uToCoset_lt32 (u : Nat) : uToCoset u < 32 := by
  unfold uToCoset
  cases dot7Fast u 6 <;> cases dot7Fast u 10 <;> cases dot7Fast u 18 <;>
    cases dot7Fast u 34 <;> cases dot7Fast u 67 <;> decide

private theorem dual_pairing_nat :
    ∀ (u : Fin 128) (c : Fin 32), dot7Fast u.val (w0pVec c.val) = dot5Fast (uToCoset u.val) c.val := by
  decide

theorem dual_pairing (u : Fin 7 → Bool) (c : Nat) (hc : c < 32) :
    dot u (vec7 (w0pVec c)) = dot5Fast (uToCoset (mask7 u)) c := by
  have h1 := dual_pairing_nat ⟨mask7 u, mask7_lt u⟩ ⟨c, hc⟩
  rw [dot7Fast_eq, vec7_mask7] at h1
  exact h1

def s3CPermTable : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30],
  [18, 1, 16, 27, 14, 29, 12, 7, 26, 9, 24, 19, 6, 21, 4, 15, 2, 17, 0, 11, 30, 13, 28, 23, 10, 25, 8, 3, 22, 5, 20],
  [3, 1, 5, 0, 4, 2, 6, 30, 26, 28, 24, 29, 25, 27, 23, 15, 19, 17, 21, 16, 20, 18, 22, 14, 10, 12, 8, 13, 9, 11, 7],
  [27, 1, 29, 18, 14, 16, 12, 20, 8, 22, 10, 5, 25, 3, 23, 15, 11, 17, 13, 2, 30, 0, 28, 4, 24, 6, 26, 21, 9, 19, 7],
  [13, 1, 11, 21, 23, 19, 25, 20, 26, 22, 24, 2, 12, 0, 14, 15, 29, 17, 27, 5, 7, 3, 9, 4, 10, 6, 8, 18, 28, 16, 30],
  [21, 1, 19, 13, 23, 11, 25, 30, 8, 28, 10, 16, 6, 18, 4, 15, 5, 17, 3, 29, 7, 27, 9, 14, 24, 12, 26, 0, 22, 2, 20]
]

def s3CPerm (g : Fin 6) (c : Nat) : Nat :=
  if c == 0 then 0 else ((s3CPermTable.getD g.val []).getD (c - 1) 0) + 1

private theorem uToCoset_s3_nat :
    ∀ (g : Fin 6) (u : Fin 128),
      uToCoset (mask7 (matVec (s3A g) (vec7 u.val))) = s3CPerm g (uToCoset u.val) := by
  decide

theorem uToCoset_s3 (g : Fin 6) (u : Fin 7 → Bool) :
    uToCoset (mask7 (matVec (s3A g) u)) = s3CPerm g (uToCoset (mask7 u)) := by
  have h := uToCoset_s3_nat g ⟨mask7 u, mask7_lt u⟩
  rwa [vec7_mask7] at h

private theorem s3CPerm_bijective :
    ∀ (g : Fin 6) (c1 c2 : Fin 32), s3CPerm g c1.val = s3CPerm g c2.val → c1 = c2 := by
  decide

theorem s3CPerm_lt32 : ∀ (g : Fin 6) (c : Fin 32), s3CPerm g c.val < 32 := by decide

theorem s3CPerm_pos : ∀ (g : Fin 6) (c : Fin 31), 0 < s3CPerm g (c.val + 1) := by decide

def permuteHist (g : Fin 6) (x : List Nat) : List Nat :=
  (List.range 31).map (fun j =>
    let src := (List.range 31).find? (fun c => (s3CPermTable.getD g.val []).getD c 0 == j)
    match src with
    | some c => x.getD c 0
    | none => 0)

private theorem s3CPermTable_inv_check :
    ∀ (g : Fin 6) (j : Fin 31),
      ∃ c : Fin 31,
        (List.range 31).find? (fun c0 => (s3CPermTable.getD g.val []).getD c0 0 == j.val) = some c.val ∧
        s3CPerm g (c.val + 1) = j.val + 1 := by
  decide

/-! ### 3. Coset Histogram `cosetCnt` and Sum-by-Coset Identity -/

def cosetCnt (u : Fin 19 → Fin 7 → Bool) (j : Nat) : Nat :=
  ((List.finRange 19).filter (fun t => uToCoset (mask7 (u t)) == j + 1)).length

theorem cosetCnt_sum_le19 (u : Fin 19 → Fin 7 → Bool) :
    sumList (List.range 31) (cosetCnt u) ≤ 19 := by
  have hcomm : sumList (List.range 31) (cosetCnt u) =
      sumList (List.finRange 19) (fun t =>
        sumList (List.range 31) (fun j => if uToCoset (mask7 (u t)) == j + 1 then 1 else 0)) := by
    rw [sumList_comm]
    apply sumList_congr; intro j _
    unfold cosetCnt; rw [length_filter_eq_sumList]
  rw [hcomm]
  have hle : sumList (List.finRange 19) (fun t =>
        sumList (List.range 31) (fun j => if uToCoset (mask7 (u t)) == j + 1 then 1 else 0)) ≤
      sumList (List.finRange 19) (fun _ => 1) := by
    apply sumList_le; intro t _
    have hlt := uToCoset_lt32 (mask7 (u t))
    have hcheck : ∀ c : Fin 32, sumList (List.range 31) (fun j => if c.val == j + 1 then 1 else 0) ≤ 1 := by decide
    exact hcheck ⟨uToCoset (mask7 (u t)), hlt⟩
  rw [sumList_const] at hle
  simpa using hle

theorem sumList_cosetCnt (u : Fin 19 → Fin 7 → Bool) (f : Nat → Nat) (hf0 : f 0 = 0) :
    sumList (List.finRange 19) (fun t => f (uToCoset (mask7 (u t)))) =
    sumList (List.range 31) (fun j => f (j + 1) * cosetCnt u j) := by
  have hrhs : sumList (List.range 31) (fun j => f (j + 1) * cosetCnt u j) =
      sumList (List.finRange 19) (fun t =>
        sumList (List.range 31) (fun j => if uToCoset (mask7 (u t)) == j + 1 then f (j + 1) else 0)) := by
    rw [sumList_comm]
    apply sumList_congr; intro j _
    unfold cosetCnt; rw [sumList_mul_ite]
  rw [hrhs]
  apply sumList_congr; intro t _
  have hlt := uToCoset_lt32 (mask7 (u t))
  by_cases hz : uToCoset (mask7 (u t)) = 0
  · rw [hz, hf0]
    have h0 : sumList (List.range 31) (fun j => if 0 == j + 1 then f (j + 1) else 0) =
        sumList (List.range 31) (fun _ => 0) := by
      apply sumList_congr; intro j _; simp
    rw [h0, sumList_const]; simp
  · let j0 := uToCoset (mask7 (u t)) - 1
    have hj0_lt : j0 < 31 := by omega
    have hj0_eq : j0 + 1 = uToCoset (mask7 (u t)) := by omega
    have hp : (List.range 31).Perm (j0 :: (List.range 31).erase j0) :=
      List.perm_cons_erase (List.mem_range.mpr hj0_lt)
    rw [sumList_perm hp, sumList, hj0_eq, beq_self_eq_true]
    simp only [↓reduceIte]
    have hrest : sumList ((List.range 31).erase j0)
        (fun j => if uToCoset (mask7 (u t)) == j + 1 then f (j + 1) else 0) =
        sumList ((List.range 31).erase j0) (fun _ => 0) := by
      apply sumList_congr; intro j hj
      have hne : j ≠ j0 := fun e => List.Nodup.not_mem_erase List.nodup_range (e ▸ hj)
      have hbf : (uToCoset (mask7 (u t)) == j + 1) = false := by
        cases h : (uToCoset (mask7 (u t)) == j + 1)
        · rfl
        · have := beq_iff_eq.mp h; omega
      simp [hbf]
    rw [hrest, sumList_const]; simp

theorem cosetCnt_s3 (g : Fin 6) (u : Fin 19 → Fin 7 → Bool) (x : List Nat)
    (hx : ∀ j, j < 31 → cosetCnt u j = x.getD j 0) :
    ∀ j, j < 31 → cosetCnt (fun t => matVec (s3A g) (u t)) j = (permuteHist g x).getD j 0 := by
  intro j hj
  obtain ⟨c, hfind, hmap⟩ := s3CPermTable_inv_check g ⟨j, hj⟩
  unfold permuteHist
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.getD_some, hfind]
  rw [← hx c.val c.isLt]
  unfold cosetCnt
  congr 1
  apply List.filter_congr; intro t _
  rw [uToCoset_s3]
  cases h1 : (s3CPerm g (uToCoset (mask7 (u t))) == j + 1) <;>
  cases h2 : (uToCoset (mask7 (u t)) == c.val + 1)
  · rfl
  · have he := beq_iff_eq.mp h2; rw [he, hmap, beq_self_eq_true] at h1; exact Bool.noConfusion h1
  · have he := beq_iff_eq.mp h1
    rw [← hmap] at he
    have hinj := s3CPerm_bijective g ⟨uToCoset (mask7 (u t)), uToCoset_lt32 _⟩ ⟨c.val + 1, by omega⟩ he
    have hval : uToCoset (mask7 (u t)) = c.val + 1 := congrArg Fin.val hinj
    rw [hval, beq_self_eq_true] at h2; exact Bool.noConfusion h2
  · rfl

/-! ### 4. Algebraic Soundness of Kind-2, Kind-3, Kind-6/7, Kind-8 Cuts -/

def active2P7 {r : Nat} (u : Fin r → Fin 7 → Bool) (a b : Nat) : List (Fin r) :=
  (List.finRange r).filter (fun t => dot (u t) (vec7 a) || dot (u t) (vec7 b))

theorem P7_2d_alg {r : Nat} (u : Fin r → Fin 7 → Bool) (a b l1 l2 l3 : Nat)
    (h1 : l1 ≤ (active u (vec7 a)).length)
    (h2 : l2 ≤ (active u (vec7 b)).length)
    (h3 : l3 ≤ (active u (vec7 (a ^^^ b))).length) :
    (l1 + l2 + l3 + 1) / 2 ≤ (active2P7 u a b).length := by
  have hpar : 2 * (active2P7 u a b).length =
      (active u (vec7 a)).length + (active u (vec7 b)).length + (active u (vec7 (a ^^^ b))).length := by
    unfold active2P7 active
    have hgen : ∀ l : List (Fin r),
        2 * (l.filter (fun t => dot (u t) (vec7 a) || dot (u t) (vec7 b))).length =
        (l.filter (fun t => dot (u t) (vec7 a))).length +
        (l.filter (fun t => dot (u t) (vec7 b))).length +
        (l.filter (fun t => dot (u t) (vec7 (a ^^^ b)))).length := by
      intro l; induction l with
      | nil => simp
      | cons t l ih =>
        simp only [List.filter_cons]
        have hxor : dot (u t) (vec7 (a ^^^ b)) = (dot (u t) (vec7 a) ^^ dot (u t) (vec7 b)) := by
          have := dot7_xor_right (mask7 (u t)) a b
          unfold dot7 at this; rwa [vec7_mask7] at this
        rw [hxor]
        cases dot (u t) (vec7 a) <;> cases dot (u t) (vec7 b) <;> simp <;> omega
    exact hgen (List.finRange r)
  omega

/-- Kind-3 (`2D_rank`): explicit right-inverse `R` proves `rhs ≤ |active2P7 u a1 a2|`. -/
theorem P7_2d_rank_cut {r : Nat} {u v : Fin r → Fin 7 → Bool} {w : Fin r → Fin 13 → Bool}
    (h : IsScheme3 (P 7) r u v w) (a1 a2 rhs : Nat) (ha1 : a1 < 128) (ha2 : a2 < 128)
    (picks : List (Nat × Nat)) (R : List Nat)
    (hplen : picks.length = rhs) (hRlen : R.length = rhs)
    (hpb : ∀ p ∈ picks, p.1 < 2 ∧ p.2 < 7)
    (hinv : ∀ (i j : Fin rhs),
      let p := picks.getD i.val (0, 0)
      let poly := if p.1 == 0 then a1 else a2
      dot13Fast (poly * pow2_21 p.2) (R.getD j.val 0) = decide (i.val = j.val)) :
    rhs ≤ (active2P7 u a1 a2).length := by
  let S := active2P7 u a1 a2
  let pickA : Fin rhs → Nat := fun i => if (picks.getD i.val (0, 0)).1 == 0 then a1 else a2
  let pickJ : Fin rhs → Fin 7 := fun i =>
    ⟨(picks.getD i.val (0, 0)).2, by
      have hi : i.val < picks.length := by omega
      have hmem : picks.getD i.val (0, 0) ∈ picks := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
      exact (hpb _ hmem).2⟩
  let N : Fin rhs → Fin r → Bool := fun i t => dot (u t) (vec7 (pickA i)) && v t (pickJ i)
  let y : Fin rhs → Fin 13 → Bool := fun i k => slice (P 7) (vec7 (pickA i)) (basisVec 7 (pickJ i)) k
  refine rank_le S w N y ?_ ?_
  · intro i k
    change slice (P 7) (vec7 (pickA i)) (basisVec 7 (pickJ i)) k = _
    rw [slice_scheme h]
    unfold S active2P7; rw [← lx_filter]; apply lx_congr; intro t _
    have hdv : dot (v t) (basisVec 7 (pickJ i)) = v t (pickJ i) := by
      unfold dot basisVec
      rw [lx_finRange_singleton (pickJ i)]
      · simp
      · intro l hne; simp [hne]
    rw [hdv]
    dsimp [N, pickA]
    cases h0 : ((picks.getD i.val (0, 0)).1 == 0) <;>
      cases h1 : dot (u t) (vec7 a1) <;> cases h2 : dot (u t) (vec7 a2) <;> simp [h0, h1, h2]
  · intro c ⟨i0, hi0⟩
    -- Take inner product with `vec13 (R.getD i0.val 0)` -> equals `c i0 = true`, so some k has true!
    have hdot_true : lx (List.finRange 13) (fun k =>
        vec13 (R.getD i0.val 0) k && lx (List.finRange rhs) (fun i => c i && y i k)) = true := by
      have hswap : lx (List.finRange 13) (fun k =>
          vec13 (R.getD i0.val 0) k && lx (List.finRange rhs) (fun i => c i && y i k)) =
          lx (List.finRange rhs) (fun i => c i && dot (y i) (vec13 (R.getD i0.val 0))) := by
        have hst : ∀ k : Fin 13,
            (vec13 (R.getD i0.val 0) k && lx (List.finRange rhs) (fun i => c i && y i k)) =
            lx (List.finRange rhs) (fun i => c i && (y i k && vec13 (R.getD i0.val 0) k)) := by
          intro k; rw [lx_and_left]; apply lx_congr; intro i _
          cases vec13 (R.getD i0.val 0) k <;> cases c i <;> cases y i k <;> rfl
        rw [lx_congr (fun k _ => hst k), lx_comm]
        apply lx_congr; intro i _; unfold dot; rw [← lx_and_left]
      rw [hswap]
      have hdy : ∀ i : Fin rhs, dot (y i) (vec13 (R.getD i0.val 0)) = decide (i.val = i0.val) := by
        intro i
        have h1 := hinv i i0
        dsimp only at h1
        rw [dot13Fast_eq] at h1
        have hy_eq : y i = vec13 (pickA i * pow2_21 (pickJ i).val) := by
          funext k
          have ha_lt : pickA i < 128 := by dsimp [pickA]; split <;> omega
          exact slice_P7_basis_eq_shift (pickA i) ha_lt (pickJ i) k
        rw [hy_eq]; exact h1
      rw [lx_congr (fun i _ => by rw [hdy i]), lx_finRange_singleton i0]
      · simp [hi0]
      · intro i hne
        have : i.val ≠ i0.val := fun e => hne (Fin.ext e)
        simp [this]
    refine Classical.byContradiction (fun hall => ?_)
    have hzero : lx (List.finRange 13) (fun k =>
        vec13 (R.getD i0.val 0) k && lx (List.finRange rhs) (fun i => c i && y i k)) = false := by
      rw [lx_congr (g := fun _ => false), lx_false]
      intro k _
      have hkf : lx (List.finRange rhs) (fun i => c i && y i k) = false := by
        cases hv : lx (List.finRange rhs) (fun i => c i && y i k)
        · rfl
        · exact absurd ⟨k, hv⟩ hall
      rw [hkf, Bool.and_false]
    rw [hzero] at hdot_true; exact Bool.noConfusion hdot_true

/-- Helper: if `phi ∈ V_a^perp` (orthogonal to all 7 shifts `a << j`), then `⟨phi, slice (P 7) (vec7 a) b⟩ = false`. -/
theorem dot_ann_slice7 (a phi : Nat) (ha : a < 128)
    (horth : ∀ j : Fin 7, dot13Fast phi (a * pow2_21 j.val) = false) (b : Fin 7 → Bool) :
    dot (vec13 phi) (slice (P 7) (vec7 a) b) = false := by
  unfold dot
  have hst : ∀ k : Fin 13, (vec13 phi k && slice (P 7) (vec7 a) b k) =
      lx (List.finRange 7) (fun j => b j && (vec13 phi k && slice (P 7) (vec7 a) (basisVec 7 j) k)) := by
    intro k; rw [slice_linear_b, lx_and_left]; apply lx_congr; intro j _
    cases vec13 phi k <;> cases b j <;> cases slice (P 7) (vec7 a) (basisVec 7 j) k <;> rfl
  rw [lx_congr (fun k _ => hst k), lx_comm]
  rw [lx_congr (g := fun _ => false), lx_false]
  intro j _
  rw [← lx_and_left]
  have h1 := horth j
  rw [dot13Fast_eq] at h1
  have h2 : lx (List.finRange 13) (fun k => vec13 phi k && slice (P 7) (vec7 a) (basisVec 7 j) k) = false := by
    have : (fun k => vec13 phi k && slice (P 7) (vec7 a) (basisVec 7 j) k) =
        (fun k => vec13 phi k && vec13 (a * pow2_21 j.val) k) := by
      funext k; rw [slice_P7_basis_eq_shift a ha j k]; rfl
    rw [this]; exact h1
  rw [h2, Bool.and_false]

/-- Helper: equality of concatenated mapped lists implies elementwise equality. -/
theorem flatMap_eq_len_inj {α : Type} :
    ∀ (ls : List α) (f g : α → List Bool),
      (∀ x ∈ ls, (f x).length = (g x).length) →
      ls.flatMap f = ls.flatMap g →
      ∀ x ∈ ls, f x = g x
  | [], _, _, _, _, _, hx => nomatch hx
  | a :: xs, f, g, hlen, heq, x, hx => by
    simp only [List.flatMap_cons] at heq
    have ⟨hf, hrest⟩ := List.append_inj heq (hlen a (List.mem_cons_self ..))
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hf
    · exact flatMap_eq_len_inj xs f g (fun y hy => hlen y (List.mem_cons_of_mem _ hy)) hrest x hmem

theorem length_flatMap_eq_sumList {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = sumList l (fun x => (f x).length) := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, List.length_append, sumList, ih]

/-- Generic Kind-6 / Kind-7 (`k`-slice image-intersection) cut via ONE injective Boolean map!
    Proves `7 * k - dcap ≤ sum_{p < k} |S_p| - |⋂_p S_p|` for ANY `k > 0` and `dcap ≤ 13`. -/
theorem P7_kslice_cut {r : Nat} {u v : Fin r → Fin 7 → Bool} {w : Fin r → Fin 13 → Bool}
    (h : IsScheme3 (P 7) r u v w) (slices : List Nat) (dcap : Nat)
    (hk_pos : 0 < slices.length) (hdcap : dcap ≤ 13)
    (hs_bounds : ∀ a ∈ slices, 0 < a ∧ a < 128)
    (picks : List (Nat × Nat)) (R : List Nat)
    (hplen : picks.length = 13 - dcap) (hRlen : R.length = 13 - dcap)
    (hpb : ∀ p ∈ picks, p.1 < slices.length ∧
      ∀ j : Fin 7, dot13Fast p.2 (slices.getD p.1 0 * pow2_21 j.val) = false)
    (hinv : ∀ (i j : Fin (13 - dcap)),
      dot13Fast (picks.getD i.val (0, 0)).2 (R.getD j.val 0) = decide (i.val = j.val)) :
    7 * slices.length - dcap ≤
      sumList (List.finRange r) (fun t =>
        sumList slices (fun a => if dot (u t) (vec7 a) then 1 else 0) -
        (if slices.all (fun a => dot (u t) (vec7 a)) then 1 else 0)) := by
  let k := slices.length
  let m := 13 - dcap
  let I : List (Fin r) := (List.finRange r).filter (fun t => slices.all (fun a => dot (u t) (vec7 a)))
  let Dp : Nat → List (Fin r) := fun a =>
    (List.finRange r).filter (fun t => dot (u t) (vec7 a) && !slices.all (fun a' => dot (u t) (vec7 a')))
  have hterm_len :
      sumList slices (fun a => (Dp a).length) + (k - 1) * I.length =
      sumList (List.finRange r) (fun t =>
        sumList slices (fun a => if dot (u t) (vec7 a) then 1 else 0) -
        (if slices.all (fun a => dot (u t) (vec7 a)) then 1 else 0)) := by
    have h1 : sumList slices (fun a => (Dp a).length) =
        sumList (List.finRange r) (fun t =>
          sumList slices (fun a => if dot (u t) (vec7 a) && !slices.all (fun a' => dot (u t) (vec7 a')) then 1 else 0)) := by
      rw [sumList_comm]; apply sumList_congr; intro a _
      unfold Dp; rw [length_filter_eq_sumList]
    have h2 : (k - 1) * I.length =
        sumList (List.finRange r) (fun t => if slices.all (fun a => dot (u t) (vec7 a)) then k - 1 else 0) := by
      unfold I; rw [length_filter_eq_sumList, sumList_mul_left]
      apply sumList_congr; intro t _; cases slices.all (fun a => dot (u t) (vec7 a)) <;> simp
    rw [h1, h2, ← sumList_add]
    apply sumList_congr; intro t _
    cases hall : slices.all (fun a => dot (u t) (vec7 a))
    · simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
    · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : sumList slices (fun _ => 0) = 0 := by rw [sumList_const]; simp
      have h1s : sumList slices (fun a => if dot (u t) (vec7 a) then 1 else 0) = k := by
        have htrue : ∀ a ∈ slices, dot (u t) (vec7 a) = true := List.all_eq_true.mp hall
        have hc : sumList slices (fun a => if dot (u t) (vec7 a) then 1 else 0) = sumList slices (fun _ => 1) :=
          sumList_congr (fun a ha => by simp [htrue a ha])
        rw [hc, sumList_const]; simp [k]
      rw [h0, h1s]; omega
  -- Construct injective map `Phi : Fin (2^(7*k + m)) -> List Bool` of length `(sum |Dp| + (k-1)*|I|) + 13`!
  let bx : Nat → Nat → Fin 7 → Bool := fun x p j => x.testBit (7 * p + j.val)
  let cx : Nat → Fin m → Bool := fun x idx => x.testBit (7 * k + idx.val)
  let a0 := slices.getD 0 0
  have ha0_mem : a0 ∈ slices := by
    dsimp [a0]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_pos]; exact List.getElem_mem hk_pos
  let outY : Nat → Fin 13 → Bool := fun x col =>
    xor (slice (P 7) (vec7 a0) (bx x 0) col)
        (lx (List.finRange m) (fun idx => cx x idx && vec13 (R.getD idx.val 0) col))
  let phi : Nat → List Bool := fun x =>
    (List.range k).flatMap (fun p => (Dp (slices.getD p 0)).map (fun t => dot (v t) (bx x p))) ++
    (List.range (k - 1)).flatMap (fun q => I.map (fun t => xor (dot (v t) (bx x 0)) (dot (v t) (bx x (q + 1))))) ++
    (List.finRange 13).map (fun col => outY x col)
  let L := sumList slices (fun a => (Dp a).length) + (k - 1) * I.length + 13
  have hphi_len : ∀ x, (phi x).length = L := by
    intro x
    simp only [phi, List.length_append, length_flatMap_eq_sumList, List.length_map, List.length_finRange, L]
    have hs1 : sumList (List.range k) (fun p => (Dp (slices.getD p 0)).length) = sumList slices (fun a => (Dp a).length) := by
      have hmap : slices = (List.range k).map (fun p => slices.getD p 0) := by
        apply List.ext_getElem (by simp [k])
        intro p hp1 hp2; simp [List.getD_eq_getElem?_getD, hp1]
      have hsm : ∀ (l : List Nat) (f : Nat → Nat) (g : Nat → Nat),
          sumList (l.map f) g = sumList l (fun p => g (f p)) := by
        intro l f g; induction l with | nil => rfl | cons a xs ih => simp [sumList, ih]
      calc sumList (List.range k) (fun p => (Dp (slices.getD p 0)).length)
          = sumList ((List.range k).map (fun p => slices.getD p 0)) (fun a => (Dp a).length) :=
              (hsm (List.range k) (fun p => slices.getD p 0) (fun a => (Dp a).length)).symm
        _ = sumList slices (fun a => (Dp a).length) := by rw [← hmap]
    have hs2 : sumList (List.range (k - 1)) (fun _ => I.length) = (k - 1) * I.length := by
      rw [sumList_const]; simp
    rw [hs1, hs2]
  have hphi_inj : ∀ x ∈ List.range (2 ^ (7 * k + m)), ∀ y ∈ List.range (2 ^ (7 * k + m)),
      phi x = phi y → x = y := by
    intro x hx y hy heq
    have hx' := List.mem_range.mp hx; have hy' := List.mem_range.mp hy
    have hlen1 : ((List.range k).flatMap (fun p => (Dp (slices.getD p 0)).map (fun t => dot (v t) (bx x p)))).length =
        ((List.range k).flatMap (fun p => (Dp (slices.getD p 0)).map (fun t => dot (v t) (bx y p)))).length := by
      simp [length_flatMap_eq_sumList]
    have hlen2 : ((List.range (k - 1)).flatMap (fun q => I.map (fun t => xor (dot (v t) (bx x 0)) (dot (v t) (bx x (q + 1)))))).length =
        ((List.range (k - 1)).flatMap (fun q => I.map (fun t => xor (dot (v t) (bx y 0)) (dot (v t) (bx y (q + 1)))))).length := by
      simp [length_flatMap_eq_sumList]
    have h12 := List.append_inj heq (by simp [hlen1, hlen2])
    have h1 := List.append_inj h12.1 hlen1
    have hD_eq := flatMap_eq_len_inj (List.range k) _ _ (fun _ _ => by simp) h1.1
    have hI_eq := flatMap_eq_len_inj (List.range (k - 1)) _ _ (fun _ _ => by simp) h1.2
    have hY_eq : ∀ col : Fin 13, outY x col = outY y col := fun col =>
      List.map_inj_left.mp h12.2 col (List.mem_finRange col)
    let db : Nat → Fin 7 → Bool := fun p j => xor (bx x p j) (bx y p j)
    let dc : Fin m → Bool := fun idx => xor (cx x idx) (cx y idx)
    have hdb_D : ∀ p, p < k → ∀ t ∈ Dp (slices.getD p 0), dot (v t) (db p) = false := by
      intro p hp t ht
      have hm := List.map_inj_left.mp (hD_eq p (List.mem_range.mpr hp)) t ht
      change dot (v t) (xorVec (bx x p) (bx y p)) = false
      rw [dot_xorVec, hm, Bool.xor_self]
    have hdb_I : ∀ p, p < k → ∀ t ∈ I, dot (v t) (db p) = dot (v t) (db 0) := by
      intro p hp t ht
      cases p with
      | zero => rfl
      | succ q =>
        have hq : q < k - 1 := by omega
        have hm := List.map_inj_left.mp (hI_eq q (List.mem_range.mpr hq)) t ht
        change dot (v t) (xorVec (bx x (q + 1)) (bx y (q + 1))) = dot (v t) (xorVec (bx x 0) (bx y 0))
        rw [dot_xorVec, dot_xorVec]
        revert hm
        cases dot (v t) (bx x 0) <;> cases dot (v t) (bx x (q + 1)) <;>
          cases dot (v t) (bx y 0) <;> cases dot (v t) (bx y (q + 1)) <;> decide
    let z : Fin 13 → Bool := fun col => lx I (fun t => dot (v t) (db 0) && w t col)
    have hslice_z : ∀ p, p < k → ∀ col : Fin 13, slice (P 7) (vec7 (slices.getD p 0)) (db p) col = z col := by
      intro p hp col
      have hap_mem : slices.getD p 0 ∈ slices := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
      have hmid : slice (P 7) (vec7 (slices.getD p 0)) (db p) col = lx I (fun t => dot (v t) (db p) && w t col) := by
        rw [slice_scheme h]; dsimp only [I]; rw [← lx_filter]; apply lx_congr; intro t _
        cases hall : slices.all (fun a => dot (u t) (vec7 a))
        · cases hact : dot (u t) (vec7 (slices.getD p 0))
          · simp
          · have htD : t ∈ Dp (slices.getD p 0) :=
              List.mem_filter.mpr ⟨List.mem_finRange t, by rw [hact, hall]; rfl⟩
            rw [hdb_D p hp t htD]; simp
        · have hact : dot (u t) (vec7 (slices.getD p 0)) = true := List.all_eq_true.mp hall _ hap_mem
          simp only [hact, Bool.true_and]
      rw [hmid]; apply lx_congr; intro t ht; rw [hdb_I p hp t ht]
    -- Every annihilator `picks[i].2` kills `z`!
    have hann_z : ∀ i : Fin m, dot (vec13 (picks.getD i.val (0, 0)).2) z = false := by
      intro i
      have hi : i.val < picks.length := by omega
      have hpmem : picks.getD i.val (0, 0) ∈ picks := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
      have ⟨hpos_lt, horth⟩ := hpb _ hpmem
      have ha_mem : slices.getD (picks.getD i.val (0, 0)).1 0 ∈ slices := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos_lt]; exact List.getElem_mem hpos_lt
      have ha_lt := (hs_bounds _ ha_mem).2
      have hz_eq : z = slice (P 7) (vec7 (slices.getD (picks.getD i.val (0, 0)).1 0)) (db (picks.getD i.val (0, 0)).1) := by
        funext col; exact (hslice_z _ hpos_lt col).symm
      rw [hz_eq]
      exact dot_ann_slice7 _ _ ha_lt horth _
    -- From `outY x col = outY y col`, we get `z col = lx (List.finRange m) (fun idx => dc idx && vec13 (R[idx]) col)`!
    have hz_R : ∀ col : Fin 13, z col = lx (List.finRange m) (fun idx => dc idx && vec13 (R.getD idx.val 0) col) := by
      intro col
      have hs0 := hslice_z 0 hk_pos col
      have hlin : slice (P 7) (vec7 a0) (db 0) col =
          xor (slice (P 7) (vec7 a0) (bx x 0) col) (slice (P 7) (vec7 a0) (bx y 0) col) := by
        unfold slice; rw [← lx_xor]; apply lx_congr; intro i _
        rw [← lx_xor]; apply lx_congr; intro j _
        dsimp [db]
        cases vec7 a0 i <;> cases bx x 0 j <;> cases bx y 0 j <;> cases P 7 i j col <;> decide
      have hRlin : lx (List.finRange m) (fun idx => dc idx && vec13 (R.getD idx.val 0) col) =
          xor (lx (List.finRange m) (fun idx => cx x idx && vec13 (R.getD idx.val 0) col))
              (lx (List.finRange m) (fun idx => cx y idx && vec13 (R.getD idx.val 0) col)) := by
        rw [← lx_xor]; apply lx_congr; intro idx _
        dsimp [dc]
        cases cx x idx <;> cases cx y idx <;> cases vec13 (R.getD idx.val 0) col <;> decide
      have hycol := hY_eq col
      dsimp [outY] at hycol
      rw [← hs0, hlin, hRlin]
      revert hycol
      cases slice (P 7) (vec7 a0) (bx x 0) col <;> cases slice (P 7) (vec7 a0) (bx y 0) col <;>
        cases lx (List.finRange m) (fun idx => cx x idx && vec13 (R.getD idx.val 0) col) <;>
        cases lx (List.finRange m) (fun idx => cx y idx && vec13 (R.getD idx.val 0) col) <;> decide
    -- Take `dot (vec13 picks[i].2)` of `hz_R` -> `dc i = false`!
    have hdc0 : ∀ i : Fin m, dc i = false := by
      intro i
      have h0 := hann_z i
      have hdot_eq : dot (vec13 (picks.getD i.val (0, 0)).2) z = dc i := by
        unfold dot
        have hst : ∀ col : Fin 13,
            (vec13 (picks.getD i.val (0, 0)).2 col && z col) =
            lx (List.finRange m) (fun idx => dc idx && (vec13 (picks.getD i.val (0, 0)).2 col && vec13 (R.getD idx.val 0) col)) := by
          intro col; rw [hz_R col, lx_and_left]; apply lx_congr; intro idx _
          cases vec13 (picks.getD i.val (0, 0)).2 col <;> cases dc idx <;> cases vec13 (R.getD idx.val 0) col <;> rfl
        rw [lx_congr (fun col _ => hst col), lx_comm]
        have hdi : ∀ idx : Fin m,
            lx (List.finRange 13) (fun col => dc idx && (vec13 (picks.getD i.val (0, 0)).2 col && vec13 (R.getD idx.val 0) col)) =
            (dc idx && decide (i.val = idx.val)) := by
          intro idx; rw [← lx_and_left]
          have h1 := hinv i idx; rw [dot13Fast_eq] at h1; exact congrArg (dc idx && ·) h1
        rw [lx_congr (fun idx _ => hdi idx), lx_finRange_singleton i]
        · simp
        · intro idx hne; have : i.val ≠ idx.val := fun e => hne (Fin.ext e.symm); simp [this]
      rw [hdot_eq] at h0; exact h0
    -- Therefore `z = 0`, so `db p = 0` for all `p < k`!
    have hz0 : ∀ col : Fin 13, z col = false := by
      intro col; rw [hz_R col, lx_congr (g := fun _ => false), lx_false]
      intro idx _; rw [hdc0 idx, Bool.false_and]
    have hdb0 : ∀ p, p < k → ∀ j : Fin 7, db p j = false := by
      intro p hp
      have hap_mem : slices.getD p 0 ∈ slices := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
      have ⟨ha_pos, ha_lt⟩ := hs_bounds _ hap_mem
      exact poly_slice_inj (vec7 (slices.getD p 0)) (nonzero_vec7 _ ha_pos ha_lt) (db p)
        (fun col => (hslice_z p hp col).trans (hz0 col))
    -- Reconstruct `x = y` bit-by-bit!
    apply Nat.eq_of_testBit_eq; intro bit
    by_cases h1 : bit < 7 * k
    · have hp : bit / 7 < k := by omega
      have hrem : bit % 7 < 7 := Nat.mod_lt bit (by decide)
      have hzero := hdb0 (bit / 7) hp ⟨bit % 7, hrem⟩
      have heqb : 7 * (bit / 7) + bit % 7 = bit := by omega
      dsimp [db, bx] at hzero; rw [heqb] at hzero
      cases hxb : x.testBit bit <;> cases hyb : y.testBit bit <;> simp_all
    · by_cases h2 : bit < 7 * k + m
      · have hzero := hdc0 ⟨bit - 7 * k, by omega⟩
        have heqb : 7 * k + (bit - 7 * k) = bit := by omega
        dsimp [dc, cx] at hzero; rw [heqb] at hzero
        cases hxb : x.testBit bit <;> cases hyb : y.testBit bit <;> simp_all
      · have hp : 2 ^ (7 * k + m) ≤ 2 ^ bit := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx' hp),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy' hp)]
  have hnd : ((List.range (2 ^ (7 * k + m))).map phi).Nodup :=
    nodup_map_of_inj_on phi _ hphi_inj List.nodup_range
  have hsub : (List.range (2 ^ (7 * k + m))).map phi ⊆ allBools L := by
    intro l hl; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    have := mem_allBools (phi x); rwa [hphi_len x] at this
  have hle := hnd.length_le_of_subset hsub
  simp only [List.length_map, List.length_range, length_allBools] at hle
  have hexp : 7 * k + m ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  dsimp [L, m, k] at hexp hterm_len
  omega

/-- Helper: XOR of shifted copies of `a` selected by a 7-bit mask `vm`. -/
def polyShiftMul (a vm : Nat) : Nat :=
  (if bit21 vm 0 then a else 0) ^^^
  (if bit21 vm 1 then a * 2 else 0) ^^^
  (if bit21 vm 2 then a * 4 else 0) ^^^
  (if bit21 vm 3 then a * 8 else 0) ^^^
  (if bit21 vm 4 then a * 16 else 0) ^^^
  (if bit21 vm 5 then a * 32 else 0) ^^^
  (if bit21 vm 6 then a * 64 else 0)

theorem slice_P7_vec7_eq_polyShiftMul (a vm : Nat) (ha : a < 128) (k : Fin 13) :
    slice (P 7) (vec7 a) (vec7 vm) k = (polyShiftMul a vm).testBit k.val := by
  rw [slice_linear_b, finRange7_eq]
  simp only [lx, Bool.xor_false, vec7]
  have hs : ∀ j : Fin 7, slice (P 7) (vec7 a) (basisVec 7 j) k = (a * pow2_21 j.val).testBit k.val :=
    fun j => slice_P7_basis_eq_shift a ha j k
  rw [hs 0, hs 1, hs 2, hs 3, hs 4, hs 5, hs 6]
  unfold polyShiftMul
  simp only [Nat.testBit_xor,
    bit21_eq_testBit vm 0 (by decide), bit21_eq_testBit vm 1 (by decide),
    bit21_eq_testBit vm 2 (by decide), bit21_eq_testBit vm 3 (by decide),
    bit21_eq_testBit vm 4 (by decide), bit21_eq_testBit vm 5 (by decide),
    bit21_eq_testBit vm 6 (by decide)]
  have hb : ∀ (c : Bool) (n : Nat), (if c then n else 0).testBit k.val = (c && n.testBit k.val) := by
    intro c n; cases c <;> simp
  rw [hb, hb, hb, hb, hb, hb, hb]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3:Fin 7).val) = 3 from rfl,
    show ((4:Fin 7).val) = 4 from rfl, show ((5:Fin 7).val) = 5 from rfl, show ((6:Fin 7).val) = 6 from rfl,
    pow2_21, Nat.mul_one, Bool.xor_assoc]

/-- First covering group index for a term `t` (with respect to `groups` of 7-bit `a`-masks). -/
def firstCoverIdx (groups : List (List Nat)) (p : Nat → Bool) : Option Nat :=
  (List.range groups.length).find? (fun m => (groups.getD m []).all p)

/-- Kind-8 (`M`-group `w`-span) cut via ONE injective Boolean map! -/
theorem P7_mgroup_cut {r : Nat} {u v : Fin r → Fin 7 → Bool} {w : Fin r → Fin 13 → Bool}
    (h : IsScheme3 (P 7) r u v w) (a0 : Nat) (ha0 : 0 < a0 ∧ a0 < 128)
    (groups : List (List Nat)) (need : Nat)
    (hgb : ∀ grp ∈ groups, ∀ b ∈ grp, 0 < b ∧ b < 128)
    (psis vMasks : List Nat) (decomps : List (List (List Nat)))
    (hpsilen : psis.length = need) (hvlen : vMasks.length = need) (hdlen : decomps.length = need)
    (hdec : ∀ (i : Fin need) (m : Fin groups.length),
      let phis := (decomps.getD i.val []).getD m.val []
      let grp := groups.getD m.val []
      phis.length = grp.length ∧
      phis.foldl (· ^^^ ·) 0 = psis.getD i.val 0 ∧
      ∀ (q : Fin grp.length), ∀ (j : Fin 7),
        dot13Fast (phis.getD q.val 0) (grp.getD q.val 0 * pow2_21 j.val) = false)
    (hdual : ∀ (i s : Fin need),
      dot13Fast (psis.getD i.val 0) (polyShiftMul a0 (vMasks.getD s.val 0)) = decide (i.val = s.val)) :
    need + 7 * sumList groups List.length ≤
      sumList (List.finRange r) (fun t =>
        (if dot (u t) (vec7 a0) && !groups.any (fun grp => grp.all (fun b => dot (u t) (vec7 b))) then 1 else 0) +
        sumList groups (fun grp => sumList grp (fun b => if dot (u t) (vec7 b) then 1 else 0))) := by
  let M := groups.length
  let Rem : List (Fin r) := (List.finRange r).filter (fun t =>
    dot (u t) (vec7 a0) && !groups.any (fun grp => grp.all (fun b => dot (u t) (vec7 b))))
  let Cm : Nat → List (Fin r) := fun m => (List.finRange r).filter (fun t =>
    dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some m))
  let flatMB : List (Nat × Nat) := (List.range M).flatMap (fun m => (groups.getD m []).map (fun b => (m, b)))
  have hflat_len : flatMB.length = sumList groups List.length := by
    dsimp [flatMB]; rw [length_flatMap_eq_sumList]
    have hmap : groups = (List.range M).map (fun m => groups.getD m []) := by
      apply List.ext_getElem (by simp [M]); intro m hm _; simp [List.getD_eq_getElem?_getD, hm]
    have hsm : ∀ (l : List Nat) (f : Nat → List Nat),
        sumList (l.map f) List.length = sumList l (fun m => (f m).length) := by
      intro l f; induction l with | nil => rfl | cons a xs ih => simp [sumList, ih]
    calc sumList (List.range M) (fun x => ((groups.getD x []).map (fun b => (x, b))).length)
        = sumList (List.range M) (fun x => (groups.getD x []).length) := sumList_congr (fun m _ => by simp)
      _ = sumList ((List.range M).map (fun m => groups.getD m [])) List.length := (hsm _ _).symm
      _ = sumList groups List.length := by rw [← hmap]
  let totB := flatMB.length
  have hsum_eq :
      Rem.length + sumList flatMB (fun mb => (active u (vec7 mb.2)).length) =
      sumList (List.finRange r) (fun t =>
        (if dot (u t) (vec7 a0) && !groups.any (fun grp => grp.all (fun b => dot (u t) (vec7 b))) then 1 else 0) +
        sumList groups (fun grp => sumList grp (fun b => if dot (u t) (vec7 b) then 1 else 0))) := by
    rw [sumList_add]
    congr 1
    · unfold Rem; rw [length_filter_eq_sumList]
    · have hfl : sumList flatMB (fun mb => (active u (vec7 mb.2)).length) =
          sumList groups (fun grp => sumList grp (fun b => (active u (vec7 b)).length)) := by
        dsimp [flatMB]
        have hsfm : ∀ (l : List Nat) (f : Nat → List (Nat × Nat)) (g : Nat × Nat → Nat),
            sumList (l.flatMap f) g = sumList l (fun m => sumList (f m) g) := by
          intro l f g; induction l with
          | nil => rfl
          | cons a xs ih => simp [List.flatMap_cons, sumList_append, sumList, ih]
        rw [hsfm]
        have hmap : groups = (List.range M).map (fun m => groups.getD m []) := by
          apply List.ext_getElem (by simp [M]); intro m hm _; simp [List.getD_eq_getElem?_getD, hm]
        have hsm : ∀ {α β : Type} (l : List α) (f : α → β) (g : β → Nat),
            sumList (l.map f) g = sumList l (fun x => g (f x)) := by
          intro α β l f g; induction l with | nil => rfl | cons a xs ih => simp [sumList, ih]
        calc sumList (List.range M) (fun m => sumList ((groups.getD m []).map (fun b => (m, b))) (fun mb => (active u (vec7 mb.2)).length))
            = sumList (List.range M) (fun m => sumList (groups.getD m []) (fun b => (active u (vec7 b)).length)) :=
                sumList_congr (fun m _ => hsm (groups.getD m []) (fun b => (m, b)) (fun mb => (active u (vec7 mb.2)).length))
          _ = sumList ((List.range M).map (fun m => groups.getD m [])) (fun grp => sumList grp (fun b => (active u (vec7 b)).length)) :=
                (hsm (List.range M) (fun m => groups.getD m []) (fun grp => sumList grp (fun b => (active u (vec7 b)).length))).symm
          _ = sumList groups (fun grp => sumList grp (fun b => (active u (vec7 b)).length)) := by rw [← hmap]
      rw [hfl, sumList_comm]
      apply sumList_congr; intro grp _
      rw [sumList_comm]
      apply sumList_congr; intro b _
      unfold active; rw [length_filter_eq_sumList]
  -- Construct injective map `phi : List.range (2^(need + 7 * totB)) -> List Bool`!
  let cx : Nat → Fin need → Bool := fun x s => x.testBit s.val
  let bx : Nat → Nat → Fin 7 → Bool := fun x idx j => x.testBit (need + 7 * idx + j.val)
  let yc : (Fin need → Bool) → Fin 7 → Bool := fun c j =>
    lx (List.finRange need) (fun s => c s && vec7 (vMasks.getD s.val 0) j)
  let phi : Nat → List Bool := fun x =>
    Rem.map (fun t => dot (v t) (yc (cx x))) ++
    (List.range totB).flatMap (fun idx =>
      let mb := flatMB.getD idx (0, 0)
      (active u (vec7 mb.2)).map (fun t =>
        xor (dot (v t) (bx x idx))
            (if dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some mb.1)
             then dot (v t) (yc (cx x)) else false)))
  let L := Rem.length + sumList flatMB (fun mb => (active u (vec7 mb.2)).length)
  have hphi_len : ∀ x, (phi x).length = L := by
    intro x
    simp only [phi, List.length_append, List.length_map, length_flatMap_eq_sumList, L]
    congr 1
    have hmap : flatMB = (List.range totB).map (fun idx => flatMB.getD idx (0, 0)) := by
      apply List.ext_getElem (by simp [totB]); intro idx hidx _; simp [List.getD_eq_getElem?_getD, hidx]
    have hsm : ∀ (l : List Nat) (f : Nat → Nat × Nat) (g : Nat × Nat → Nat),
        sumList (l.map f) g = sumList l (fun idx => g (f idx)) := by
      intro l f g; induction l with | nil => rfl | cons a xs ih => simp [sumList, ih]
    calc sumList (List.range totB) (fun idx => (active u (vec7 (flatMB.getD idx (0, 0)).2)).length)
        = sumList ((List.range totB).map (fun idx => flatMB.getD idx (0, 0))) (fun mb => (active u (vec7 mb.2)).length) :=
            (hsm (List.range totB) (fun idx => flatMB.getD idx (0, 0)) (fun mb => (active u (vec7 mb.2)).length)).symm
      _ = sumList flatMB (fun mb => (active u (vec7 mb.2)).length) := by rw [← hmap]
  -- Key helper: `foldl (· ^^^ ·) acc phis` distributes into `dot13`!
  have hdot_fold_xor : ∀ (phis : List Nat) (acc : Nat) (z : Fin 13 → Bool),
      dot (vec13 (phis.foldl (· ^^^ ·) acc)) z = xor (dot (vec13 acc) z) (lx phis (fun p => dot (vec13 p) z)) := by
    intro phis; induction phis with
    | nil => intro acc z; simp [lx]
    | cons p ps ih =>
      intro acc z; simp only [List.foldl_cons, lx]
      rw [ih (acc ^^^ p) z]
      have hax : dot (vec13 (acc ^^^ p)) z = xor (dot (vec13 acc) z) (dot (vec13 p) z) := by
        unfold dot vec13; rw [← lx_xor]; apply lx_congr; intro k _
        rw [Nat.testBit_xor]; cases acc.testBit k.val <;> cases p.testBit k.val <;> cases z k <;> decide
      rw [hax, Bool.xor_assoc]
  have hphi_inj : ∀ x ∈ List.range (2 ^ (need + 7 * totB)), ∀ y ∈ List.range (2 ^ (need + 7 * totB)),
      phi x = phi y → x = y := by
    intro x hx y hy heq
    have hx' := List.mem_range.mp hx; have hy' := List.mem_range.mp hy
    have hsp := List.append_inj heq (by simp)
    have hRem_eq : ∀ t ∈ Rem, dot (v t) (yc (cx x)) = dot (v t) (yc (cx y)) := List.map_inj_left.mp hsp.1
    have hB_eq := flatMap_eq_len_inj (List.range totB) _ _ (fun _ _ => by simp) hsp.2
    let dc : Fin need → Bool := fun s => xor (cx x s) (cx y s)
    let db : Nat → Fin 7 → Bool := fun idx j => xor (bx x idx j) (bx y idx j)
    have hyc_xor : ∀ j : Fin 7, yc dc j = xor (yc (cx x) j) (yc (cx y) j) := by
      intro j; dsimp [yc, dc]; rw [← lx_xor]; apply lx_congr; intro s _
      cases cx x s <;> cases cx y s <;> cases vec7 (vMasks.getD s.val 0) j <;> decide
    have hdot_yc_xor : ∀ t : Fin r, dot (v t) (yc dc) = xor (dot (v t) (yc (cx x))) (dot (v t) (yc (cx y))) := by
      intro t
      have : yc dc = xorVec (yc (cx x)) (yc (cx y)) := funext hyc_xor
      rw [this, dot_xorVec]
    have hRem0 : ∀ t ∈ Rem, dot (v t) (yc dc) = false := fun t ht => by
      rw [hdot_yc_xor, hRem_eq t ht, Bool.xor_self]
    -- For every `(m, b)` at index `idx < totB`, `slice (P 7) (vec7 b) (db idx) = zm m`!
    let zm : Nat → Fin 13 → Bool := fun m col => lx (Cm m) (fun t => dot (v t) (yc dc) && w t col)
    have hslice_zm : ∀ idx, idx < totB → ∀ col : Fin 13,
        let mb := flatMB.getD idx (0, 0)
        slice (P 7) (vec7 mb.2) (db idx) col = zm mb.1 col := by
      intro idx hidx col
      let mb := flatMB.getD idx (0, 0)
      have hmb_mem : mb ∈ flatMB := by
        dsimp [mb]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
      obtain ⟨m0, hm0_r, hm0_in⟩ := List.mem_flatMap.mp hmb_mem
      obtain ⟨b0, hb0_in, hmb_eq⟩ := List.mem_map.mp hm0_in
      have hmb1 : mb.1 = m0 := by rw [← hmb_eq]
      have hmb2 : mb.2 = b0 := by rw [← hmb_eq]
      have hm_eq := List.map_inj_left.mp (hB_eq idx (List.mem_range.mpr hidx))
      have hdb_act : ∀ t ∈ active u (vec7 mb.2),
          dot (v t) (db idx) = (if dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some mb.1)
                                then dot (v t) (yc dc) else false) := by
        intro t ht
        have hmt := hm_eq t ht
        have hdx : dot (v t) (db idx) = xor (dot (v t) (bx x idx)) (dot (v t) (bx y idx)) := by
          change dot (v t) (xorVec (bx x idx) (bx y idx)) = _; exact dot_xorVec _ _ _
        rw [hdx, hdot_yc_xor]
        cases hcond : (dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some mb.1))
        · have hcond' : (dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some (flatMB.getD idx (0, 0)).1)) = false := hcond
          simp only [hcond', Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at hmt
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hmt, Bool.xor_self]
        · have hcond' : (dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some (flatMB.getD idx (0, 0)).1)) = true := hcond
          simp only [hcond', ↓reduceIte] at hmt
          simp only [↓reduceIte]
          cases h1 : dot (v t) (bx x idx) <;> cases h2 : dot (v t) (bx y idx) <;>
            cases h3 : dot (v t) (yc (cx x)) <;> cases h4 : dot (v t) (yc (cx y)) <;>
            simp [h1, h2, h3, h4] at hmt ⊢
      change slice (P 7) (vec7 mb.2) (db idx) col = zm mb.1 col
      rw [slice_scheme h]
      dsimp [zm, Cm]
      rw [← lx_filter]
      have hact_f : lx (List.finRange r) (fun t => dot (u t) (vec7 mb.2) && dot (v t) (db idx) && w t col) =
          lx (active u (vec7 mb.2)) (fun t => dot (v t) (db idx) && w t col) := by
        unfold active; rw [← lx_filter]; apply lx_congr; intro t _
        cases dot (u t) (vec7 mb.2) <;> simp
      rw [hact_f, lx_congr (fun t ht => by rw [hdb_act t ht])]
      unfold active; rw [← lx_filter]; apply lx_congr; intro t _
      cases hcond : (dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some mb.1))
      · simp
      · have hfc := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).2
        have hall_m : (groups.getD mb.1 []).all (fun b => dot (u t) (vec7 b)) = true := by
          have := List.find?_some hfc; exact this
        have hbt : dot (u t) (vec7 mb.2) = true := List.all_eq_true.mp hall_m mb.2 (by rw [hmb1, hmb2]; exact hb0_in)
        simp [hbt]
    -- Show `∀ i : Fin need, ∀ m : Fin M, dot (vec13 (psis[i])) (zm m) = false`!
    have hpsi_zm : ∀ (i : Fin need) (m : Fin M), dot (vec13 (psis.getD i.val 0)) (zm m.val) = false := by
      intro i m
      have ⟨hplen_m, hfold_m, horth_m⟩ := hdec i m
      let phis := (decomps.getD i.val []).getD m.val []
      let grp := groups.getD m.val []
      rw [← hfold_m, hdot_fold_xor]
      have h0acc : dot (vec13 0) (zm m.val) = false := by
        unfold dot vec13; rw [lx_congr (g := fun _ => false), lx_false]; intro k _; simp
      rw [h0acc, Bool.false_xor]
      -- Each `p ∈ phis` is orthogonal to `V_{grp[q]}`, and `zm m ∈ V_{grp[q]}`!
      have hzero_each : ∀ q : Fin grp.length, dot (vec13 (phis.getD q.val 0)) (zm m.val) = false := by
        intro q
        have hq_mem : (m.val, grp.getD q.val 0) ∈ flatMB := by
          dsimp [flatMB]; apply List.mem_flatMap.mpr
          refine ⟨m.val, List.mem_range.mpr m.isLt, List.mem_map.mpr ⟨grp.getD q.val 0, ?_, rfl⟩⟩
          have hq' : q.val < grp.length := q.isLt
          have hgetq : grp.getD q.val 0 = grp[q.val]'hq' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq']; rfl
          rw [hgetq]; exact List.getElem_mem hq'
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hq_mem
        have hget : flatMB.getD idx (0, 0) = (m.val, grp.getD q.val 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; exact hidx_eq
        have hzm_sl : zm m.val = slice (P 7) (vec7 (grp.getD q.val 0)) (db idx) := by
          funext col
          have hs := hslice_zm idx hidx_lt col
          rw [hget] at hs; exact hs.symm
        have hgrp_mem : grp ∈ groups := by
          dsimp [grp]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem m.isLt]; exact List.getElem_mem m.isLt
        have hb_mem : grp.getD q.val 0 ∈ grp := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem q.isLt]; exact List.getElem_mem q.isLt
        have hb_lt := (hgb grp hgrp_mem _ hb_mem).2
        rw [hzm_sl]
        exact dot_ann_slice7 _ _ hb_lt (horth_m q) _
      -- Express `lx phis` as `lx (List.finRange grp.length)` using `phis.length = grp.length`
      have hphis_eq : phis = (List.finRange grp.length).map (fun q => phis.getD q.val 0) := by
        have hpl : phis.length = grp.length := hplen_m
        apply List.ext_getElem (by simp [hpl])
        intro q hq1 hq2; simp [List.getD_eq_getElem?_getD, hq1]
      have hlx_map : ∀ {α : Type} (l : List α) (g : α → Nat) (f : Nat → Bool),
          lx (l.map g) f = lx l (fun a => f (g a)) := by
        intro α l g f; induction l with | nil => rfl | cons a xs ih => simp [lx, ih]
      calc lx phis (fun p => dot (vec13 p) (zm m.val))
          = lx ((List.finRange grp.length).map (fun q => phis.getD q.val 0)) (fun p => dot (vec13 p) (zm m.val)) := by
              rw [← hphis_eq]
        _ = lx (List.finRange grp.length) (fun q => dot (vec13 (phis.getD q.val 0)) (zm m.val)) := hlx_map _ _ _
        _ = lx (List.finRange grp.length) (fun _ => false) := lx_congr (fun q _ => hzero_each q)
        _ = false := lx_false _
    -- Partition `slice (P 7) (vec7 a0) (yc dc) col = lx (List.range M) (fun m => zm m col)`!
    have ha0_decomp : ∀ col : Fin 13,
        slice (P 7) (vec7 a0) (yc dc) col = lx (List.range M) (fun m => zm m col) := by
      intro col
      rw [slice_scheme h]
      dsimp [zm, Cm]
      have hswap : lx (List.range M) (fun m => lx ((List.finRange r).filter (fun t =>
            dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some m)))
            (fun t => dot (v t) (yc dc) && w t col)) =
          lx (List.finRange r) (fun t =>
            lx (List.range M) (fun m =>
              (dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some m)) &&
              (dot (v t) (yc dc) && w t col))) := by
        have hst : ∀ m, lx ((List.finRange r).filter (fun t =>
            dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some m)))
            (fun t => dot (v t) (yc dc) && w t col) =
          lx (List.finRange r) (fun t =>
            (dot (u t) (vec7 a0) && (firstCoverIdx groups (fun b => dot (u t) (vec7 b)) == some m)) &&
            (dot (v t) (yc dc) && w t col)) := fun m => (lx_filter _ _ _).symm
        rw [lx_congr (fun m _ => hst m), lx_comm]
      rw [hswap]; apply lx_congr; intro t _
      cases ha0t : dot (u t) (vec7 a0)
      · simp only [Bool.false_and, lx_false]
      · simp only [Bool.true_and]
        cases hfc : firstCoverIdx groups (fun b => dot (u t) (vec7 b)) with
        | none =>
          -- Not covered by any group -> `t ∈ Rem`, so `dot (v t) (yc dc) = false`!
          have hno : groups.any (fun grp => grp.all (fun b => dot (u t) (vec7 b))) = false := by
            cases hany : groups.any (fun grp => grp.all (fun b => dot (u t) (vec7 b)))
            · rfl
            · exfalso
              obtain ⟨grp, hgrp_mem, hall⟩ := List.any_eq_true.mp hany
              obtain ⟨m0, hm0_lt, hm0_eq⟩ := List.getElem_of_mem hgrp_mem
              have hget : groups.getD m0 [] = grp := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm0_lt]; exact hm0_eq
              have hnot := List.find?_eq_none.mp hfc m0 (List.mem_range.mpr hm0_lt)
              rw [hget] at hnot; exact hnot hall
          have htRem : t ∈ Rem := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [ha0t, hno]⟩
          rw [hRem0 t htRem, Bool.false_and]
          rw [lx_congr (g := fun _ => false), lx_false]; intro m _; simp
        | some m0 =>
          have hm0_lt : m0 < M := List.mem_range.mp (List.mem_of_find?_eq_some hfc)
          have hperm : (List.range M).Perm (m0 :: (List.range M).erase m0) :=
            List.perm_cons_erase (List.mem_range.mpr hm0_lt)
          rw [lx_perm hperm, lx, beq_self_eq_true, Bool.true_and]
          have hrest : lx ((List.range M).erase m0) (fun m => (some m0 == some m) && (dot (v t) (yc dc) && w t col)) = false := by
            rw [lx_congr (g := fun _ => false), lx_false]
            intro m hm
            have hne : m ≠ m0 := fun e => List.Nodup.not_mem_erase List.nodup_range (e ▸ hm)
            have hbf : (some m0 == some m) = false := by
              cases h : (some m0 == some m)
              · rfl
              · have := Option.some.inj (beq_iff_eq.mp h); exact absurd this.symm hne
            simp [hbf]
          rw [hrest, Bool.xor_false]
    -- Take `dot (vec13 psis[i])` of `ha0_decomp` -> `dc i = false`!
    have hdc0 : ∀ i : Fin need, dc i = false := by
      intro i
      have hrhs0 : dot (vec13 (psis.getD i.val 0)) (slice (P 7) (vec7 a0) (yc dc)) = false := by
        unfold dot
        have hst : ∀ col : Fin 13,
            (vec13 (psis.getD i.val 0) col && slice (P 7) (vec7 a0) (yc dc) col) =
            lx (List.range M) (fun m => vec13 (psis.getD i.val 0) col && zm m col) := by
          intro col; rw [ha0_decomp col, lx_and_left]
        rw [lx_congr (fun col _ => hst col), lx_comm]
        rw [lx_congr (g := fun _ => false), lx_false]
        intro m hm
        exact hpsi_zm i ⟨m, List.mem_range.mp hm⟩
      have hlhs : dot (vec13 (psis.getD i.val 0)) (slice (P 7) (vec7 a0) (yc dc)) = dc i := by
        unfold dot
        have hlin : ∀ col : Fin 13, slice (P 7) (vec7 a0) (yc dc) col =
            lx (List.finRange need) (fun s => dc s && slice (P 7) (vec7 a0) (vec7 (vMasks.getD s.val 0)) col) := by
          intro col; unfold slice; dsimp [yc]
          have h1 : ∀ a' : Fin 7, lx (List.finRange 7) (fun b' =>
                vec7 a0 a' && lx (List.finRange need) (fun s => dc s && vec7 (vMasks.getD s.val 0) b') && P 7 a' b' col) =
              lx (List.finRange need) (fun s => dc s && lx (List.finRange 7) (fun b' =>
                vec7 a0 a' && vec7 (vMasks.getD s.val 0) b' && P 7 a' b' col)) := by
            intro a'
            have hinner : ∀ b' : Fin 7,
                (vec7 a0 a' && lx (List.finRange need) (fun s => dc s && vec7 (vMasks.getD s.val 0) b') && P 7 a' b' col) =
                lx (List.finRange need) (fun s => dc s && (vec7 a0 a' && vec7 (vMasks.getD s.val 0) b' && P 7 a' b' col)) := by
              intro b'
              have htmp : (vec7 a0 a' && lx (List.finRange need) (fun s => dc s && vec7 (vMasks.getD s.val 0) b')) =
                  lx (List.finRange need) (fun s => vec7 a0 a' && (dc s && vec7 (vMasks.getD s.val 0) b')) := lx_and_left _ _ _
              rw [htmp, lx_and_right]; apply lx_congr; intro s _
              cases vec7 a0 a' <;> cases dc s <;> cases vec7 (vMasks.getD s.val 0) b' <;> cases P 7 a' b' col <;> rfl
            rw [lx_congr (fun b' _ => hinner b'), lx_comm]
            apply lx_congr; intro s _; rw [← lx_and_left]
          rw [lx_congr (fun a' _ => h1 a'), lx_comm]
          apply lx_congr; intro s _; rw [← lx_and_left]
        have hst : ∀ col : Fin 13,
            (vec13 (psis.getD i.val 0) col && slice (P 7) (vec7 a0) (yc dc) col) =
            lx (List.finRange need) (fun s => dc s && (vec13 (psis.getD i.val 0) col && slice (P 7) (vec7 a0) (vec7 (vMasks.getD s.val 0)) col)) := by
          intro col; rw [hlin col, lx_and_left]; apply lx_congr; intro s _
          cases vec13 (psis.getD i.val 0) col <;> cases dc s <;> cases slice (P 7) (vec7 a0) (vec7 (vMasks.getD s.val 0)) col <;> rfl
        rw [lx_congr (fun col _ => hst col), lx_comm]
        have hds : ∀ s : Fin need,
            lx (List.finRange 13) (fun col => dc s && (vec13 (psis.getD i.val 0) col && slice (P 7) (vec7 a0) (vec7 (vMasks.getD s.val 0)) col)) =
            (dc s && decide (i.val = s.val)) := by
          intro s; rw [← lx_and_left]
          have h1 := hdual i s; rw [dot13Fast_eq] at h1
          have h2 : (fun col => vec13 (psis.getD i.val 0) col && slice (P 7) (vec7 a0) (vec7 (vMasks.getD s.val 0)) col) =
              (fun col => vec13 (psis.getD i.val 0) col && vec13 (polyShiftMul a0 (vMasks.getD s.val 0)) col) := by
            funext col; rw [slice_P7_vec7_eq_polyShiftMul a0 _ ha0.2 col]; rfl
          rw [h2]; exact congrArg (dc s && ·) h1
        rw [lx_congr (fun s _ => hds s), lx_finRange_singleton i]
        · simp
        · intro s hne; have : i.val ≠ s.val := fun e => hne (Fin.ext e.symm); simp [this]
      rw [hlhs] at hrhs0; exact hrhs0
    -- Therefore `yc dc = 0`, `zm m = 0`, so `db idx = 0` for all `idx < totB`!
    have hyc0 : ∀ j : Fin 7, yc dc j = false := fun j => by
      dsimp [yc]; rw [lx_congr (g := fun _ => false), lx_false]; intro s _; rw [hdc0 s, Bool.false_and]
    have hzm0 : ∀ m col, zm m col = false := fun m col => by
      dsimp [zm]; rw [lx_congr (g := fun _ => false), lx_false]; intro t _
      have hd0 : dot (v t) (yc dc) = false := by
        unfold dot; rw [lx_congr (g := fun _ => false), lx_false]; intro j _; rw [hyc0 j, Bool.and_false]
      rw [hd0, Bool.false_and]
    have hdb0 : ∀ idx, idx < totB → ∀ j : Fin 7, db idx j = false := by
      intro idx hidx
      let mb := flatMB.getD idx (0, 0)
      have hmb_mem : mb ∈ flatMB := by
        dsimp [mb]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
      obtain ⟨m0, hm0_r, hm0_in⟩ := List.mem_flatMap.mp hmb_mem
      obtain ⟨b0, hb0_in, hmb_eq⟩ := List.mem_map.mp hm0_in
      have hm0_lt : m0 < M := List.mem_range.mp hm0_r
      have hgrp_mem : groups.getD m0 [] ∈ groups := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm0_lt]; exact List.getElem_mem hm0_lt
      have ⟨hb_pos, hb_lt⟩ := hgb _ hgrp_mem b0 hb0_in
      have hmb2 : mb.2 = b0 := by rw [← hmb_eq]
      rw [← hmb2] at hb_pos hb_lt
      exact poly_slice_inj (vec7 mb.2) (nonzero_vec7 _ hb_pos hb_lt) (db idx)
        (fun col => (hslice_zm idx hidx col).trans (hzm0 mb.1 col))
    -- Reconstruct `x = y` bit-by-bit!
    apply Nat.eq_of_testBit_eq; intro bit
    by_cases h1 : bit < need
    · have hzero := hdc0 ⟨bit, h1⟩
      dsimp [dc, cx] at hzero
      cases hxb : x.testBit bit <;> cases hyb : y.testBit bit <;> simp_all
    · by_cases h2 : bit < need + 7 * totB
      · have hidx : (bit - need) / 7 < totB := by omega
        have hrem : (bit - need) % 7 < 7 := Nat.mod_lt _ (by decide)
        have hzero := hdb0 ((bit - need) / 7) hidx ⟨(bit - need) % 7, hrem⟩
        have heqb : need + 7 * ((bit - need) / 7) + (bit - need) % 7 = bit := by omega
        dsimp [db, bx] at hzero; rw [heqb] at hzero
        cases hxb : x.testBit bit <;> cases hyb : y.testBit bit <;> simp_all
      · have hp : 2 ^ (need + 7 * totB) ≤ 2 ^ bit := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx' hp),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy' hp)]
  have hnd : ((List.range (2 ^ (need + 7 * totB))).map phi).Nodup :=
    nodup_map_of_inj_on phi _ hphi_inj List.nodup_range
  have hsub : (List.range (2 ^ (need + 7 * totB))).map phi ⊆ allBools L := by
    intro l hl; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    have := mem_allBools (phi x); rwa [hphi_len x] at this
  have hle := hnd.length_le_of_subset hsub
  simp only [List.length_map, List.length_range, length_allBools] at hle
  have hexp : need + 7 * totB ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  dsimp [totB, L] at hexp
  rw [hflat_len, hsum_eq] at hexp
  exact hexp

/-! ### 5. Stage-1 Row Verification + Nat-Farkas B&B Tree Verifier (`S1Row`, `S1Tree`) -/

inductive S1Row
  | k1 (rhs aIdx : Nat)
  | k2 (rhs a1 a2 a3 : Nat)
  | k3 (rhs a1 a2 a3 : Nat) (picks : List (Nat × Nat)) (R : List Nat)
  | k4 (rhs c1 c2 c3 : Nat)
  | k67 (rhs : Nat) (slices : List Nat) (dcap : Nat) (picks : List (Nat × Nat)) (R : List Nat)
  | k8 (rhs a0 : Nat) (groups : List (List Nat)) (need : Nat)
       (psis vMasks : List Nat) (decomps : List (List (List Nat)))

def s1RowRhs : S1Row → Nat
  | S1Row.k1 rhs _ => rhs
  | S1Row.k2 rhs _ _ _ => rhs
  | S1Row.k3 rhs _ _ _ _ _ => rhs
  | S1Row.k4 rhs _ _ _ => rhs
  | S1Row.k67 rhs _ _ _ _ => rhs
  | S1Row.k8 rhs _ _ _ _ _ _ => rhs

def lb1P7 (aIdx : Nat) : Nat :=
  if irred6List.contains (w0pVec (aIdx + 1)) then 12 else 7

def s1RowCoeff : S1Row → Nat → Nat
  | S1Row.k1 _ aIdx, c => if dot5Fast c (aIdx + 1) then 1 else 0
  | S1Row.k2 _ a1 a2 _, c => if dot5Fast c (a1 + 1) || dot5Fast c (a2 + 1) then 1 else 0
  | S1Row.k3 _ a1 a2 _ _ _, c => if dot5Fast c (a1 + 1) || dot5Fast c (a2 + 1) then 1 else 0
  | S1Row.k4 _ c1 c2 c3, c => if c == 0 || c == c1 + 1 || c == c2 + 1 || c == c3 + 1 then 0 else 1
  | S1Row.k67 _ slices _ _ _, c =>
      sumList slices (fun a => if dot5Fast c (a + 1) then 1 else 0) -
      (if slices.all (fun a => dot5Fast c (a + 1)) then 1 else 0)
  | S1Row.k8 _ a0 groups _ _ _ _, c =>
      (if dot5Fast c (a0 + 1) && !groups.any (fun grp => grp.all (fun b => dot5Fast c (b + 1))) then 1 else 0) +
      sumList groups (fun grp => sumList grp (fun b => if dot5Fast c (b + 1) then 1 else 0))

theorem s1RowCoeff_zero (row : S1Row) (hpos : match row with | S1Row.k67 _ slices _ _ _ => 0 < slices.length | _ => True) :
    s1RowCoeff row 0 = 0 := by
  have hd0 : ∀ a, dot5Fast 0 a = false := fun a => by unfold dot5Fast; simp
  cases row with
  | k1 _ aIdx => simp [s1RowCoeff, hd0]
  | k2 _ a1 a2 _ => simp [s1RowCoeff, hd0]
  | k3 _ a1 a2 _ _ _ => simp [s1RowCoeff, hd0]
  | k4 _ c1 c2 c3 => simp [s1RowCoeff]
  | k67 _ slices _ _ _ =>
    simp only [s1RowCoeff, hd0]
    cases slices with
    | nil => simp at hpos
    | cons a xs =>
      simp only [List.all_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      have : sumList (a :: xs) (fun _ => 0) = 0 := by rw [sumList_const]; simp
      exact this
  | k8 _ a0 groups _ _ _ _ =>
    simp only [s1RowCoeff, hd0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have h1 : ∀ grp : List Nat, sumList grp (fun _ => 0) = 0 := fun grp => by rw [sumList_const]; simp
    rw [sumList_congr (fun grp _ => h1 grp), sumList_const]; simp

def checkS1Row : S1Row → Bool
  | S1Row.k1 rhs aIdx => (aIdx < 31) && (rhs ≤ lb1P7 aIdx)
  | S1Row.k2 rhs a1 a2 a3 =>
      (a1 < 31) && (a2 < 31) && (a3 < 31) &&
      (((a1 + 1) ^^^ (a2 + 1)) == a3 + 1) &&
      (rhs ≤ (lb1P7 a1 + lb1P7 a2 + lb1P7 a3 + 1) / 2)
  | S1Row.k3 rhs a1 a2 a3 picks R =>
      (a1 < 31) && (a2 < 31) && (a3 < 31) &&
      (picks.length == rhs) && (R.length == rhs) &&
      picks.all (fun p => p.1 < 2 && p.2 < 7) &&
      (List.range rhs).all (fun i =>
        let p := picks.getD i (0, 0)
        let poly := if p.1 == 0 then w0pVec (a1 + 1) else w0pVec (a2 + 1)
        (List.range rhs).all (fun j => dot13Fast (poly * pow2_21 p.2) (R.getD j 0) == (i == j)))
  | S1Row.k4 rhs c1 c2 c3 =>
      (c1 < 31) && (c2 < 31) && (c3 < 31) &&
      let F := (List.range 31).filter (fun a => !dot5Fast (c1 + 1) (a + 1) && !dot5Fast (c2 + 1) (a + 1))
      (List.range 32).all (fun c =>
        sumList F (fun a => if dot5Fast c (a + 1) then 1 else 0) ==
        4 * (if c == 0 || c == c1 + 1 || c == c2 + 1 || c == c3 + 1 then 0 else 1)) &&
      (rhs ≤ (sumList F lb1P7 + 3) / 4)
  | S1Row.k67 rhs slices dcap picks R =>
      (0 < slices.length) && (dcap ≤ 13) &&
      slices.all (fun a => a < 31) &&
      (picks.length == 13 - dcap) && (R.length == 13 - dcap) &&
      picks.all (fun p =>
        (p.1 < slices.length) &&
        (List.range 7).all (fun j => !dot13Fast p.2 (w0pVec (slices.getD p.1 0 + 1) * pow2_21 j))) &&
      (List.range (13 - dcap)).all (fun i =>
        (List.range (13 - dcap)).all (fun j =>
          dot13Fast (picks.getD i (0, 0)).2 (R.getD j 0) == (i == j))) &&
      (rhs ≤ 7 * slices.length - dcap)
  | S1Row.k8 rhs a0 groups need psis vMasks decomps =>
      (a0 < 31) &&
      groups.all (fun grp => grp.all (fun b => b < 31)) &&
      (psis.length == need) && (vMasks.length == need) && (decomps.length == need) &&
      (List.range need).all (fun i =>
        (List.range groups.length).all (fun m =>
          let phis := (decomps.getD i []).getD m []
          let grp := groups.getD m []
          (phis.length == grp.length) &&
          (phis.foldl (· ^^^ ·) 0 == psis.getD i 0) &&
          (List.range grp.length).all (fun q =>
            (List.range 7).all (fun j =>
              !dot13Fast (phis.getD q 0) (w0pVec (grp.getD q 0 + 1) * pow2_21 j))))) &&
      (List.range need).all (fun i =>
        (List.range need).all (fun s =>
          dot13Fast (psis.getD i 0) (polyShiftMul (w0pVec (a0 + 1)) (vMasks.getD s 0)) == (i == s))) &&
      (rhs ≤ need + 7 * sumList groups List.length)

theorem s1Row_holds {u v : Fin 19 → Fin 7 → Bool} {w : Fin 19 → Fin 13 → Bool}
    (h : IsScheme3 (P 7) 19 u v w) (row : S1Row) (hchk : checkS1Row row = true) :
    s1RowRhs row ≤ sumList (List.range 31) (fun j => s1RowCoeff row (j + 1) * cosetCnt u j) := by
  have h1d : ∀ aIdx, aIdx < 31 → lb1P7 aIdx ≤ (active u (vec7 (w0pVec (aIdx + 1)))).length := by
    intro aIdx ha
    have ⟨hpos, hlt⟩ := w0pVec_pos_lt (aIdx + 1) (by omega) (by omega)
    unfold lb1P7
    cases hc : irred6List.contains (w0pVec (aIdx + 1))
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact P7_slice_rank_ge h _ hpos hlt
    · simp only [↓reduceIte]; exact P7_irred6_active_ge12 h _ (List.elem_iff.mp hc)
  have hdot : ∀ (t : Fin 19) (aIdx : Nat), aIdx < 31 →
      dot5Fast (uToCoset (mask7 (u t))) (aIdx + 1) = dot (u t) (vec7 (w0pVec (aIdx + 1))) := fun t aIdx ha =>
    (dual_pairing (u t) (aIdx + 1) (by omega)).symm
  cases row with
  | k1 rhs aIdx =>
    simp only [checkS1Row, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨ha, hrhs⟩ := hchk
    rw [← sumList_cosetCnt u (s1RowCoeff (S1Row.k1 rhs aIdx)) (s1RowCoeff_zero _ trivial)]
    have hsum : sumList (List.finRange 19) (fun t => s1RowCoeff (S1Row.k1 rhs aIdx) (uToCoset (mask7 (u t)))) =
        (active u (vec7 (w0pVec (aIdx + 1)))).length := by
      unfold active; rw [length_filter_eq_sumList]; apply sumList_congr; intro t _
      simp only [s1RowCoeff, hdot t aIdx ha]
    have hge := h1d aIdx ha
    rw [hsum]; exact Nat.le_trans hrhs hge
  | k2 rhs a1 a2 a3 =>
    simp only [checkS1Row, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, hxor⟩, hrhs⟩ := hchk
    rw [← sumList_cosetCnt u (s1RowCoeff (S1Row.k2 rhs a1 a2 a3)) (s1RowCoeff_zero _ trivial)]
    have hsum : sumList (List.finRange 19) (fun t => s1RowCoeff (S1Row.k2 rhs a1 a2 a3) (uToCoset (mask7 (u t)))) =
        (active2P7 u (w0pVec (a1 + 1)) (w0pVec (a2 + 1))).length := by
      unfold active2P7; rw [length_filter_eq_sumList]; apply sumList_congr; intro t _
      simp only [s1RowCoeff, hdot t a1 ha1, hdot t a2 ha2]
    have hw3 : w0pVec (a1 + 1) ^^^ w0pVec (a2 + 1) = w0pVec (a3 + 1) := by
      rw [← w0pVec_xor (a1 + 1) (a2 + 1) (by omega) (by omega), hxor]
    have h3 : lb1P7 a3 ≤ (active u (vec7 (w0pVec (a1 + 1) ^^^ w0pVec (a2 + 1)))).length := by
      rw [hw3]; exact h1d a3 ha3
    have hge := P7_2d_alg u (w0pVec (a1 + 1)) (w0pVec (a2 + 1)) (lb1P7 a1) (lb1P7 a2) (lb1P7 a3)
      (h1d a1 ha1) (h1d a2 ha2) h3
    rw [hsum]; exact Nat.le_trans hrhs hge
  | k3 rhs a1 a2 a3 picks R =>
    simp only [checkS1Row, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨ha1, ha2⟩, _⟩, hplen⟩, hRlen⟩, hpb⟩, hinv⟩ := hchk
    rw [← sumList_cosetCnt u (s1RowCoeff (S1Row.k3 rhs a1 a2 a3 picks R)) (s1RowCoeff_zero _ trivial)]
    have hsum : sumList (List.finRange 19) (fun t => s1RowCoeff (S1Row.k3 rhs a1 a2 a3 picks R) (uToCoset (mask7 (u t)))) =
        (active2P7 u (w0pVec (a1 + 1)) (w0pVec (a2 + 1))).length := by
      unfold active2P7; rw [length_filter_eq_sumList]; apply sumList_congr; intro t _
      simp only [s1RowCoeff, hdot t a1 ha1, hdot t a2 ha2]
    rw [hsum]
    exact P7_2d_rank_cut h (w0pVec (a1 + 1)) (w0pVec (a2 + 1)) rhs
      (w0pVec_pos_lt (a1 + 1) (by omega) (by omega)).2
      (w0pVec_pos_lt (a2 + 1) (by omega) (by omega)).2
      picks R hplen hRlen hpb (fun i j => by
        change dot13Fast ((if ((picks.getD i.val (0, 0)).1 == 0) = true then w0pVec (a1 + 1) else w0pVec (a2 + 1)) *
            pow2_21 (picks.getD i.val (0, 0)).2) (R.getD j.val 0) = decide (i.val = j.val)
        simp only [beq_iff_eq]
        have hij := hinv i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)
        rw [hij]; by_cases heq : i.val = j.val
        · simp [heq]
        · have hb : (i.val == j.val) = false := by cases h' : (i.val == j.val); rfl; exact absurd (beq_iff_eq.mp h') heq
          simp [heq, hb])
  | k4 rhs c1 c2 c3 =>
    dsimp only [checkS1Row] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, ⟨hdc, hrhs⟩⟩ := hchk
    let F := (List.range 31).filter (fun a => !dot5Fast (c1 + 1) (a + 1) && !dot5Fast (c2 + 1) (a + 1))
    rw [← sumList_cosetCnt u (s1RowCoeff (S1Row.k4 rhs c1 c2 c3)) (s1RowCoeff_zero _ trivial)]
    have hmul4 : 4 * sumList (List.finRange 19) (fun t => s1RowCoeff (S1Row.k4 rhs c1 c2 c3) (uToCoset (mask7 (u t)))) =
        sumList F (fun a => (active u (vec7 (w0pVec (a + 1)))).length) := by
      rw [sumList_mul_left]
      have hL : sumList (List.finRange 19) (fun t => 4 * s1RowCoeff (S1Row.k4 rhs c1 c2 c3) (uToCoset (mask7 (u t)))) =
          sumList (List.finRange 19) (fun t => sumList F (fun a => if dot (u t) (vec7 (w0pVec (a + 1))) then 1 else 0)) := by
        apply sumList_congr; intro t _
        have hct := hdc (uToCoset (mask7 (u t))) (List.mem_range.mpr (uToCoset_lt32 _))
        change 4 * (if (uToCoset (mask7 (u t)) == 0 || uToCoset (mask7 (u t)) == c1 + 1 ||
            uToCoset (mask7 (u t)) == c2 + 1 || uToCoset (mask7 (u t)) == c3 + 1) = true then 0 else 1) = _
        rw [← hct]
        apply sumList_congr; intro a ha
        have halt : a < 31 := List.mem_range.mp (List.mem_filter.mp ha).1
        rw [hdot t a halt]
      rw [hL, sumList_comm]
      apply sumList_congr; intro a _
      unfold active; rw [length_filter_eq_sumList]
    have hsum_lb : sumList F lb1P7 ≤ sumList F (fun a => (active u (vec7 (w0pVec (a + 1)))).length) := by
      apply sumList_le; intro a ha
      exact h1d a (List.mem_range.mp (List.mem_filter.mp ha).1)
    have h1 : sumList F lb1P7 ≤ 4 * sumList (List.finRange 19) (fun t => s1RowCoeff (S1Row.k4 rhs c1 c2 c3) (uToCoset (mask7 (u t)))) := by
      rw [hmul4]; exact hsum_lb
    have h2 : rhs ≤ (sumList F lb1P7 + 3) / 4 := hrhs
    change rhs ≤ _
    omega
  | k67 rhs slices dcap picks R =>
    simp only [checkS1Row, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨hk_pos, hdcap⟩, hsl_lt⟩, hplen⟩, hRlen⟩, hpb⟩, hinv⟩, hrhs⟩ := hchk
    rw [← sumList_cosetCnt u (s1RowCoeff (S1Row.k67 rhs slices dcap picks R)) (s1RowCoeff_zero _ hk_pos)]
    let wSlices := slices.map (fun a => w0pVec (a + 1))
    have hcut := P7_kslice_cut h wSlices dcap (by simpa [wSlices] using hk_pos) hdcap
      (fun w0 hw0 => by
        obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hw0
        have ha_lt := hsl_lt a ha_mem
        exact w0pVec_pos_lt (a + 1) (by omega) (by omega))
      picks R hplen hRlen
      (fun p hp => by
        have ⟨hp1, hp2⟩ := hpb p hp
        refine ⟨by simpa [wSlices] using hp1, fun j => ?_⟩
        have hget : wSlices.getD p.1 0 = w0pVec (slices.getD p.1 0 + 1) := by
          dsimp [wSlices]; simp [List.getD_eq_getElem?_getD, hp1]
        rw [hget]
        have hj := hp2 j.val (List.mem_range.mpr j.isLt)
        simpa using hj)
      (fun i j => by
        have hij := hinv i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)
        rw [hij]; by_cases heq : i.val = j.val
        · simp [heq]
        · have hb : (i.val == j.val) = false := by cases h' : (i.val == j.val); rfl; exact absurd (beq_iff_eq.mp h') heq
          simp [heq, hb])
    have hsum_eq : sumList (List.finRange 19) (fun t => s1RowCoeff (S1Row.k67 rhs slices dcap picks R) (uToCoset (mask7 (u t)))) =
        sumList (List.finRange 19) (fun t =>
          sumList wSlices (fun a => if dot (u t) (vec7 a) then 1 else 0) -
          (if wSlices.all (fun a => dot (u t) (vec7 a)) then 1 else 0)) := by
      apply sumList_congr; intro t _
      dsimp [s1RowCoeff, wSlices]
      have hsm : ∀ l : List Nat, (∀ a ∈ l, a < 31) →
          sumList (l.map (fun a => w0pVec (a + 1))) (fun a => if dot (u t) (vec7 a) then 1 else 0) =
          sumList l (fun a => if dot5Fast (uToCoset (mask7 (u t))) (a + 1) then 1 else 0) := by
        intro l hl; induction l with
        | nil => rfl
        | cons a xs ih =>
          simp only [List.map_cons, sumList]
          rw [hdot t a (hl a (List.mem_cons_self ..)), ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
      have hall : (slices.map (fun a => w0pVec (a + 1))).all (fun a => dot (u t) (vec7 a)) =
          slices.all (fun a => dot5Fast (uToCoset (mask7 (u t))) (a + 1)) := by
        simp only [List.all_map, Function.comp_def]
        cases h1 : slices.all (fun a => dot (u t) (vec7 (w0pVec (a + 1)))) <;>
        cases h2 : slices.all (fun a => dot5Fast (uToCoset (mask7 (u t))) (a + 1))
        · rfl
        · exfalso
          have h2t := List.all_eq_true.mp h2
          have h1t : slices.all (fun a => dot (u t) (vec7 (w0pVec (a + 1)))) = true :=
            List.all_eq_true.mpr (fun a ha => by rw [← hdot t a (hsl_lt a ha)]; exact h2t a ha)
          rw [h1t] at h1; exact Bool.noConfusion h1
        · exfalso
          have h1t := List.all_eq_true.mp h1
          have h2t : slices.all (fun a => dot5Fast (uToCoset (mask7 (u t))) (a + 1)) = true :=
            List.all_eq_true.mpr (fun a ha => by rw [hdot t a (hsl_lt a ha)]; exact h1t a ha)
          rw [h2t] at h2; exact Bool.noConfusion h2
        · rfl
      rw [hsm slices hsl_lt, hall]
    rw [hsum_eq]; simp only [wSlices, List.length_map] at hcut
    exact Nat.le_trans hrhs hcut
  | k8 rhs a0 groups need psis vMasks decomps =>
    simp only [checkS1Row, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨ha0, hgb⟩, hpsilen⟩, hvlen⟩, hdlen⟩, hdec⟩, hdual⟩, hrhs⟩ := hchk
    rw [← sumList_cosetCnt u (s1RowCoeff (S1Row.k8 rhs a0 groups need psis vMasks decomps)) (s1RowCoeff_zero _ trivial)]
    let wGroups := groups.map (fun grp => grp.map (fun b => w0pVec (b + 1)))
    have hcut := P7_mgroup_cut h (w0pVec (a0 + 1)) (w0pVec_pos_lt (a0 + 1) (by omega) (by omega))
      wGroups need
      (fun grp hgrp w0 hw0 => by
        obtain ⟨g0, hg0_mem, rfl⟩ := List.mem_map.mp hgrp
        obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hw0
        have hb_lt := hgb g0 hg0_mem b hb_mem
        exact w0pVec_pos_lt (b + 1) (by omega) (by omega))
      psis vMasks decomps hpsilen hvlen hdlen
      (fun i m => by
        have hm_lt : m.val < groups.length := by simpa [wGroups] using m.isLt
        have ⟨⟨hpl, hfl⟩, hor⟩ := hdec i.val (List.mem_range.mpr i.isLt) m.val (List.mem_range.mpr hm_lt)
        have hwg : wGroups.getD m.val [] = (groups.getD m.val []).map (fun b => w0pVec (b + 1)) := by
          dsimp [wGroups]; simp [List.getD_eq_getElem?_getD, hm_lt]
        have hlen_w : (wGroups.getD m.val []).length = (groups.getD m.val []).length := by
          rw [hwg, List.length_map]
        refine ⟨by rw [hlen_w]; exact hpl, hfl, fun q j => ?_⟩
        have hq_lt : q.val < (groups.getD m.val []).length := by omega
        have hq_lt' : q.val < (groups[m.val]?.getD []).length := by simpa [List.getD_eq_getElem?_getD] using hq_lt
        have hwb : (wGroups.getD m.val []).getD q.val 0 = w0pVec ((groups.getD m.val []).getD q.val 0 + 1) := by
          simp only [hwg, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq_lt',
            Option.map_some, Option.getD_some]
        rw [hwb]
        have hj := hor q.val (List.mem_range.mpr hq_lt) j.val (List.mem_range.mpr j.isLt)
        simpa using hj)
      (fun i s => by
        have his := hdual i.val (List.mem_range.mpr i.isLt) s.val (List.mem_range.mpr s.isLt)
        rw [his]; by_cases heq : i.val = s.val
        · simp [heq]
        · have hb : (i.val == s.val) = false := by cases h' : (i.val == s.val); rfl; exact absurd (beq_iff_eq.mp h') heq
          simp [heq, hb])
    have hwlen : sumList wGroups List.length = sumList groups List.length := by
      dsimp [wGroups]
      have : ∀ gs : List (List Nat), sumList (gs.map (fun grp => grp.map (fun b => w0pVec (b + 1)))) List.length =
          sumList gs List.length := by
        intro gs; induction gs with | nil => rfl | cons g gs ih => simp [sumList, ih]
      exact this groups
    have hsum_eq : sumList (List.finRange 19) (fun t => s1RowCoeff (S1Row.k8 rhs a0 groups need psis vMasks decomps) (uToCoset (mask7 (u t)))) =
        sumList (List.finRange 19) (fun t =>
          (if dot (u t) (vec7 (w0pVec (a0 + 1))) && !wGroups.any (fun grp => grp.all (fun b => dot (u t) (vec7 b))) then 1 else 0) +
          sumList wGroups (fun grp => sumList grp (fun b => if dot (u t) (vec7 b) then 1 else 0))) := by
      apply sumList_congr; intro t _
      dsimp [s1RowCoeff, wGroups]
      rw [hdot t a0 ha0]
      have hany_eq : (groups.map (fun grp => grp.map (fun b => w0pVec (b + 1)))).any (fun grp => grp.all (fun b => dot (u t) (vec7 b))) =
          groups.any (fun grp => grp.all (fun b => dot5Fast (uToCoset (mask7 (u t))) (b + 1))) := by
        have hall_eq : ∀ grp ∈ groups, (grp.map (fun b => w0pVec (b + 1))).all (fun b => dot (u t) (vec7 b)) =
            grp.all (fun b => dot5Fast (uToCoset (mask7 (u t))) (b + 1)) := by
          intro grp hgrp
          simp only [List.all_map, Function.comp_def]
          cases h1 : grp.all (fun b => dot (u t) (vec7 (w0pVec (b + 1)))) <;>
          cases h2 : grp.all (fun b => dot5Fast (uToCoset (mask7 (u t))) (b + 1))
          · rfl
          · exfalso
            have h2t := List.all_eq_true.mp h2
            have h1t : grp.all (fun b => dot (u t) (vec7 (w0pVec (b + 1)))) = true :=
              List.all_eq_true.mpr (fun b hb => by rw [← hdot t b (hgb grp hgrp b hb)]; exact h2t b hb)
            rw [h1t] at h1; exact Bool.noConfusion h1
          · exfalso
            have h1t := List.all_eq_true.mp h1
            have h2t : grp.all (fun b => dot5Fast (uToCoset (mask7 (u t))) (b + 1)) = true :=
              List.all_eq_true.mpr (fun b hb => by rw [hdot t b (hgb grp hgrp b hb)]; exact h1t b hb)
            rw [h2t] at h2; exact Bool.noConfusion h2
          · rfl
        simp only [List.any_map, Function.comp_def]
        cases h1 : groups.any (fun grp => (grp.map (fun b => w0pVec (b + 1))).all (fun b => dot (u t) (vec7 b))) <;>
        cases h2 : groups.any (fun grp => grp.all (fun b => dot5Fast (uToCoset (mask7 (u t))) (b + 1)))
        · rfl
        · exfalso
          obtain ⟨g, hg, hgt⟩ := List.any_eq_true.mp h2
          have h1t : groups.any (fun grp => (grp.map (fun b => w0pVec (b + 1))).all (fun b => dot (u t) (vec7 b))) = true :=
            List.any_eq_true.mpr ⟨g, hg, by rw [hall_eq g hg]; exact hgt⟩
          rw [h1t] at h1; exact Bool.noConfusion h1
        · exfalso
          obtain ⟨g, hg, hgt⟩ := List.any_eq_true.mp h1
          have h2t : groups.any (fun grp => grp.all (fun b => dot5Fast (uToCoset (mask7 (u t))) (b + 1))) = true :=
            List.any_eq_true.mpr ⟨g, hg, by rw [← hall_eq g hg]; exact hgt⟩
          rw [h2t] at h2; exact Bool.noConfusion h2
        · rfl
      have hss_eq : sumList (groups.map (fun grp => grp.map (fun b => w0pVec (b + 1))))
            (fun grp => sumList grp (fun b => if dot (u t) (vec7 b) then 1 else 0)) =
          sumList groups (fun grp => sumList grp (fun b => if dot5Fast (uToCoset (mask7 (u t))) (b + 1) then 1 else 0)) := by
        have hgo : ∀ gs : List (List Nat), (∀ g ∈ gs, ∀ b ∈ g, b < 31) →
            sumList (gs.map (fun grp => grp.map (fun b => w0pVec (b + 1))))
              (fun grp => sumList grp (fun b => if dot (u t) (vec7 b) then 1 else 0)) =
            sumList gs (fun grp => sumList grp (fun b => if dot5Fast (uToCoset (mask7 (u t))) (b + 1) then 1 else 0)) := by
          intro gs hgs; induction gs with
          | nil => rfl
          | cons g rest ih =>
            simp only [List.map_cons, sumList]
            congr 1
            · have hin : ∀ l : List Nat, (∀ b ∈ l, b < 31) →
                  sumList (l.map (fun b => w0pVec (b + 1))) (fun b => if dot (u t) (vec7 b) then 1 else 0) =
                  sumList l (fun b => if dot5Fast (uToCoset (mask7 (u t))) (b + 1) then 1 else 0) := by
                intro l hl; induction l with
                | nil => rfl
                | cons b bs ihb =>
                  simp only [List.map_cons, sumList]
                  rw [hdot t b (hl b (List.mem_cons_self ..)), ihb (fun b' hb' => hl b' (List.mem_cons_of_mem _ hb'))]
              exact hin g (hgs g (List.mem_cons_self ..))
            · exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
        exact hgo groups hgb
      rw [hany_eq, hss_eq]
    rw [hsum_eq]; rw [hwlen] at hcut
    exact Nat.le_trans hrhs hcut

/-! ### 6. Stage-1 Tree with Subtree Splitting (`S1Tree`) -/

inductive S1Tree
  | farkas (D : Nat) (ys : List (Nat × Nat))
  | sol (x : List Nat) (orbId : Nat) (gIdx : Nat)
  | sub (subIdx : Nat)
  | branch (varIdx split : Nat) (left right : S1Tree)

def checkS1Tree (sLim nr : Nat) (rowCols : List (List (Nat × List Nat)))
    (orbXs : List (List Nat)) (subBoxes : List (List Nat × List Nat))
    (lo hi : List Nat) : S1Tree → Bool
  | S1Tree.farkas D ys => checkLeaf 31 sLim nr rowCols lo hi D ys
  | S1Tree.sol x orbId gIdx =>
      (x.length == 31) && (lo == x) && (hi == x) &&
      (orbId < orbXs.length) && (gIdx < 6) &&
      (if hg : gIdx < 6 then permuteHist ⟨gIdx, hg⟩ x == orbXs.getD orbId [] else false)
  | S1Tree.sub subIdx =>
      (subIdx < subBoxes.length) &&
      let box := subBoxes.getD subIdx ([], [])
      (lo == box.1) && (hi == box.2)
  | S1Tree.branch j sp l r =>
      (j < 31) &&
      checkS1Tree sLim nr rowCols orbXs subBoxes lo (setAt hi j sp) l &&
      checkS1Tree sLim nr rowCols orbXs subBoxes (setAt lo j (sp + 1)) hi r

theorem checkS1Tree_sound (sLim nr : Nat) (rowCols : List (List (Nat × List Nat)))
    (orbXs : List (List Nat)) (subBoxes : List (List Nat × List Nat))
    (x : Nat → Nat)
    (hsum : sumList (List.range 31) x ≤ sLim)
    (hrows : ∀ r, r < nr →
      (getChunk rowCols 32 r (0, [])).1 ≤
      sumList (List.range 31) (fun j => (getChunk rowCols 32 r (0, [])).2.getD j 0 * x j))
    (hsubs : ∀ idx, idx < subBoxes.length →
      let box := subBoxes.getD idx ([], [])
      (∀ j, j < 31 → box.1.getD j 0 ≤ x j ∧ x j ≤ box.2.getD j 0) →
      ∃ orbId : Fin orbXs.length, ∃ g : Fin 6, ∃ xL : List Nat,
        xL.length = 31 ∧ (∀ j, j < 31 → x j = xL.getD j 0) ∧
        permuteHist g xL = orbXs.getD orbId.val []) :
    ∀ (t : S1Tree) (lo hi : List Nat),
      lo.length = 31 → hi.length = 31 →
      (∀ j, j < 31 → lo.getD j 0 ≤ x j ∧ x j ≤ hi.getD j 0) →
      checkS1Tree sLim nr rowCols orbXs subBoxes lo hi t = true →
      ∃ orbId : Fin orbXs.length, ∃ g : Fin 6, ∃ xL : List Nat,
        xL.length = 31 ∧ (∀ j, j < 31 → x j = xL.getD j 0) ∧
        permuteHist g xL = orbXs.getD orbId.val []
  | S1Tree.farkas D ys, lo, hi, _, _, hb, hchk =>
    False.elim (checkLeaf_unsat 31 sLim nr rowCols x lo hi D ys hsum hb hrows hchk)
  | S1Tree.sol xL orbId gIdx, lo, hi, _, _, hb, hchk => by
    simp only [checkS1Tree, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hxlen, hlo⟩, hhi⟩, horb⟩, hg⟩, hperm⟩ := hchk
    rw [dite_eq_left hg] at hperm
    refine ⟨⟨orbId, horb⟩, ⟨gIdx, hg⟩, xL, hxlen, fun j hj => ?_, beq_iff_eq.mp hperm⟩
    have ⟨h1, h2⟩ := hb j hj
    rw [hlo] at h1; rw [hhi] at h2; omega
  | S1Tree.sub subIdx, lo, hi, _, _, hb, hchk => by
    dsimp only [checkS1Tree] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    obtain ⟨hidx, ⟨hlo, hhi⟩⟩ := hchk
    refine hsubs subIdx hidx (fun j hj => ?_)
    have ⟨h1, h2⟩ := hb j hj
    rw [hlo] at h1; rw [hhi] at h2; exact ⟨h1, h2⟩
  | S1Tree.branch j sp l r, lo, hi, hloL, hhiL, hb, hchk => by
    simp only [checkS1Tree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hj, hl⟩, hr⟩ := hchk
    by_cases hle : x j ≤ sp
    · refine checkS1Tree_sound sLim nr rowCols orbXs subBoxes x hsum hrows hsubs l lo (setAt hi j sp)
        hloL (by rw [length_setAt, hhiL]) ?_ hl
      intro k hk
      by_cases heq : k = j
      · subst heq; refine ⟨(hb k hk).1, ?_⟩; rw [getD_setAt_eq hi k sp (by omega)]; exact hle
      · rw [getD_setAt_ne hi j k sp heq]; exact hb k hk
    · refine checkS1Tree_sound sLim nr rowCols orbXs subBoxes x hsum hrows hsubs r (setAt lo j (sp + 1)) hi
        (by rw [length_setAt, hloL]) hhiL ?_ hr
      intro k hk
      by_cases heq : k = j
      · subst heq; refine ⟨?_, (hb k hk).2⟩; rw [getD_setAt_eq lo k (sp + 1) (by omega)]; omega
      · rw [getD_setAt_ne lo j k (sp + 1) heq]; exact hb k hk

def buildS1RowCols (rowChunks : List (List S1Row)) : List (List (Nat × List Nat)) :=
  rowChunks.map (fun ch => ch.map (fun row =>
    (s1RowRhs row, (List.range 31).map (fun j => s1RowCoeff row (j + 1)))))

/-! ### 7. Canonical Term Sorting + Stage-2 `v`-Branching Verifier (`S2Tree`) -/

def termKey (u v : Fin 19 → Fin 7 → Bool) (t : Fin 19) : Nat :=
  uToCoset (mask7 (u t)) * 128 + mask7 (v t)

def insertByKey (key : Fin 19 → Nat) (a : Fin 19) : List (Fin 19) → List (Fin 19)
  | [] => [a]
  | b :: bs => if key a ≤ key b then a :: b :: bs else b :: insertByKey key a bs

def sortByKey (key : Fin 19 → Nat) : List (Fin 19) → List (Fin 19)
  | [] => []
  | a :: xs => insertByKey key a (sortByKey key xs)

private theorem insertByKey_perm (key : Fin 19 → Nat) (a : Fin 19) :
    ∀ l : List (Fin 19), (insertByKey key a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: bs => by
    unfold insertByKey
    by_cases h : key a ≤ key b
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact (List.Perm.cons b (insertByKey_perm key a bs)).trans (List.Perm.swap a b bs)

theorem sortByKey_perm (key : Fin 19 → Nat) :
    ∀ l : List (Fin 19), (sortByKey key l).Perm l
  | [] => List.Perm.refl _
  | a :: xs => (insertByKey_perm key a (sortByKey key xs)).trans (List.Perm.cons a (sortByKey_perm key xs))

def isSortedKey (key : Fin 19 → Nat) : List (Fin 19) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => key a ≤ key b ∧ isSortedKey key (b :: rest)

private theorem insertByKey_sorted (key : Fin 19 → Nat) (a : Fin 19) :
    ∀ l : List (Fin 19), isSortedKey key l → isSortedKey key (insertByKey key a l)
  | [], _ => trivial
  | [b], _ => by
    unfold insertByKey; by_cases h : key a ≤ key b
    · simp [h, isSortedKey]
    · simp only [h, ↓reduceIte, insertByKey, isSortedKey]; exact ⟨by omega, trivial⟩
  | b :: c :: rest, ⟨hbc, hrest⟩ => by
    unfold insertByKey
    by_cases hab : key a ≤ key b
    · rw [if_pos hab]; exact ⟨hab, hbc, hrest⟩
    · rw [if_neg hab]
      have ih := insertByKey_sorted key a (c :: rest) hrest
      unfold insertByKey at ih ⊢
      by_cases hac : key a ≤ key c
      · rw [if_pos hac] at ih ⊢; exact ⟨by omega, ih⟩
      · rw [if_neg hac] at ih ⊢; exact ⟨hbc, ih⟩

theorem sortByKey_sorted (key : Fin 19 → Nat) :
    ∀ l : List (Fin 19), isSortedKey key (sortByKey key l)
  | [] => trivial
  | a :: xs => insertByKey_sorted key a (sortByKey key xs) (sortByKey_sorted key xs)

theorem isSortedKey_getElem (key : Fin 19 → Nat) :
    ∀ (l : List (Fin 19)), isSortedKey key l →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≤ j → key (l[i]'hi) ≤ key (l[j]'hj)
  | [], _, _, _, hi, _, _ => by simp at hi
  | [_], _, i, j, hi, hj, _ => by
    have : i = 0 := by simp at hi; omega
    have : j = 0 := by simp at hj; omega
    subst_vars; exact Nat.le_refl _
  | a :: b :: rest, ⟨hab, hrest⟩, i, j, hi, hj, hij => by
    cases i with
    | zero =>
      cases j with
      | zero => exact Nat.le_refl _
      | succ j' =>
        have h1 := isSortedKey_getElem key (b :: rest) hrest 0 j' (by simp) (by simpa using hj) (Nat.zero_le _)
        exact Nat.le_trans hab h1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact isSortedKey_getElem key (b :: rest) hrest i' j' (by simpa using hi) (by simpa using hj) (by omega)

def expandHist (x : List Nat) : List Nat :=
  (List.range 31).flatMap (fun c => List.replicate (x.getD c 0) (c + 1))

private theorem sorted_nat_eq_of_perm :
    ∀ (l1 l2 : List Nat), l1.Perm l2 →
      (∀ i j, (hi : i < l1.length) → (hj : j < l1.length) → i ≤ j → l1[i]'hi ≤ l1[j]'hj) →
      (∀ i j, (hi : i < l2.length) → (hj : j < l2.length) → i ≤ j → l2[i]'hi ≤ l2[j]'hj) →
      l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => by have := hp.length_eq; simp at this
  | _ :: _, [], hp, _, _ => by have := hp.length_eq; simp at this
  | a :: xs, b :: ys, hp, hs1, hs2 => by
    have ha_in : a ∈ b :: ys := hp.mem_iff.mp (List.mem_cons_self ..)
    have hb_in : b ∈ a :: xs := hp.symm.mem_iff.mp (List.mem_cons_self ..)
    have hle1 : a ≤ b := by
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hb_in
      have := hs1 0 j (by simp) hj (Nat.zero_le _); simpa [hjeq] using this
    have hle2 : b ≤ a := by
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ha_in
      have := hs2 0 j (by simp) hj (Nat.zero_le _); simpa [hjeq] using this
    have hab : a = b := by omega
    subst hab
    congr 1
    exact sorted_nat_eq_of_perm xs ys (hp.cons_inv)
      (fun i j hi hj hij => hs1 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega))
      (fun i j hi hj hij => hs2 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega))

private theorem range_indicator_sum (n c : Nat) :
    sumList (List.range n) (fun j => if c == j + 1 then 1 else 0) = if 0 < c ∧ c ≤ n then 1 else 0 := by
  induction n with
  | zero =>
    have h0 : ¬(0 < c ∧ c ≤ 0) := by omega
    simp only [List.range_zero, sumList, h0, ↓reduceIte]
  | succ k ih =>
    rw [List.range_succ, sumList_append, ih, sumList, sumList]
    by_cases h1 : c = k + 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      split <;> split <;> omega
    · have hbeq : (c == k + 1) = false := by cases h' : (c == k + 1); rfl; exact absurd (beq_iff_eq.mp h') h1
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      split <;> split <;> omega

private theorem range31_indicator_sum (c : Fin 32) :
    sumList (List.range 31) (fun j => if c.val == j + 1 then 1 else 0) = if c.val == 0 then 0 else 1 := by
  rw [range_indicator_sum 31 c.val]
  have hc := c.isLt
  by_cases h0 : c.val = 0
  · simp [h0]
  · have hpos : 0 < c.val ∧ c.val ≤ 31 := by omega
    have hbeq : (c.val == 0) = false := by cases h' : (c.val == 0); rfl; exact absurd (beq_iff_eq.mp h') h0
    simp [hpos, hbeq]

private theorem exists_sorted_perm (key : Fin 19 → Nat) (l : List (Fin 19)) :
    ∃ perm : List (Fin 19), perm.Perm l ∧ isSortedKey key perm :=
  ⟨sortByKey key l, sortByKey_perm key l, sortByKey_sorted key l⟩

private theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem canonicalize_scheme {u v : Fin 19 → Fin 7 → Bool} {w : Fin 19 → Fin 13 → Bool}
    (h : IsScheme3 (P 7) 19 u v w) (xOrb uList : List Nat)
    (hx : ∀ j, j < 31 → cosetCnt u j = xOrb.getD j 0)
    (hu_eq : uList = expandHist xOrb) (hu_len : uList.length = 19) :
    ∃ (u' v' : Fin 19 → Fin 7 → Bool) (w' : Fin 19 → Fin 13 → Bool),
      IsScheme3 (P 7) 19 u' v' w' ∧
      (∀ t : Fin 19, uToCoset (mask7 (u' t)) = uList.getD t.val 0) ∧
      (∀ t : Fin 19, 0 < t.val → uList.getD (t.val - 1) 0 = uList.getD t.val 0 →
        mask7 (v' ⟨t.val - 1, by omega⟩) ≤ mask7 (v' t)) := by
  obtain ⟨perm, hperm, hsort⟩ := exists_sorted_perm (termKey u v) (List.finRange 19)
  have hplen : perm.length = 19 := by rw [hperm.length_eq]; simp
  let idx : Fin 19 → Fin 19 := fun t => perm[t.val]'(by omega)
  let u' : Fin 19 → Fin 7 → Bool := fun t => u (idx t)
  let v' : Fin 19 → Fin 7 → Bool := fun t => v (idx t)
  let w' : Fin 19 → Fin 13 → Bool := fun t => w (idx t)
  have hsch' : IsScheme3 (P 7) 19 u' v' w' := by
    intro i j k
    have hmap : perm = (List.finRange 19).map idx := by
      apply List.ext_getElem (by simp [hplen]); intro t ht _; simp [idx]
    have h1 : lx (List.finRange 19) (fun t => u' t i && v' t j && w' t k) =
        lx perm (fun t => u t i && v t j && w t k) := by
      have hlm : ∀ (l : List (Fin 19)) (g : Fin 19 → Fin 19) (f : Fin 19 → Bool),
          lx (l.map g) f = lx l (fun t => f (g t)) := by
        intro l g f; induction l with | nil => rfl | cons a xs ih => simp [lx, ih]
      calc lx (List.finRange 19) (fun t => u' t i && v' t j && w' t k)
          = lx ((List.finRange 19).map idx) (fun t => u t i && v t j && w t k) :=
              (hlm (List.finRange 19) idx (fun t => u t i && v t j && w t k)).symm
        _ = lx perm (fun t => u t i && v t j && w t k) := by rw [← hmap]
    rw [h1, lx_perm hperm]; exact h i j k
  -- Show `(List.finRange 19).map (fun t => uToCoset (mask7 (u' t)))` is sorted AND a perm of `uList`!
  let cs := perm.map (fun t => uToCoset (mask7 (u t)))
  have hcs_sorted : ∀ i j, (hi : i < cs.length) → (hj : j < cs.length) → i ≤ j → cs[i]'hi ≤ cs[j]'hj := by
    intro i j hi hj hij
    have hi' : i < perm.length := by simpa [cs] using hi
    have hj' : j < perm.length := by simpa [cs] using hj
    have hks := isSortedKey_getElem (termKey u v) perm hsort i j hi' hj' hij
    simp only [cs, List.getElem_map]
    unfold termKey at hks
    have hv1 := mask7_lt (v (perm[i]'hi')); have hv2 := mask7_lt (v (perm[j]'hj'))
    omega
  have hu_sorted : ∀ i j, (hi : i < uList.length) → (hj : j < uList.length) → i ≤ j → uList[i]'hi ≤ uList[j]'hj := by
    -- `expandHist xOrb` is nondecreasing because `List.range 31` is increasing!
    have hgen : ∀ (lo : Nat) (ns : List Nat),
        let l := (List.range ns.length).flatMap (fun k => List.replicate (ns.getD k 0) (lo + k))
        ∀ i j, (hi : i < l.length) → (hj : j < l.length) → i ≤ j → l[i]'hi ≤ l[j]'hj := by
      intro lo ns; induction ns generalizing lo with
      | nil => intro l i j hi; simp [l] at hi
      | cons n rest ih =>
        have hstep : (List.range (n :: rest).length).flatMap (fun k => List.replicate ((n :: rest).getD k 0) (lo + k)) =
            List.replicate n lo ++
            (List.range rest.length).flatMap (fun k => List.replicate (rest.getD k 0) ((lo + 1) + k)) := by
          simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.getD_cons_zero,
            Nat.add_zero, List.flatMap_map]
          congr 1; apply flatMap_congr; intro k _
          simp only [Function.comp_def, List.getD_cons_succ, show lo + (k + 1) = (lo + 1) + k by omega]
        intro l i j hi hj hij
        have hl_eq : l = List.replicate n lo ++
            (List.range rest.length).flatMap (fun k => List.replicate (rest.getD k 0) ((lo + 1) + k)) := hstep
        let R := (List.range rest.length).flatMap (fun k => List.replicate (rest.getD k 0) ((lo + 1) + k))
        have hR_ge : ∀ x ∈ R, lo + 1 ≤ x := by
          intro x hx; obtain ⟨k, _, hxk⟩ := List.mem_flatMap.mp hx
          have := List.eq_of_mem_replicate hxk; omega
        revert hi hj; rw [hl_eq]; intro hi hj
        have hlenR_j : j < n + R.length := by
          have := hj; rw [List.length_append, List.length_replicate] at this; exact this
        have hlenR_i : i < n + R.length := by
          have := hi; rw [List.length_append, List.length_replicate] at this; exact this
        by_cases h1 : i < n
        · have hi_eq : (List.replicate n lo ++ R)[i]'hi = lo := by
            rw [List.getElem_append_left (by simp [h1])]; simp
          rw [hi_eq]
          by_cases h2 : j < n
          · rw [List.getElem_append_left (by simp [h2])]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hjR : j - (List.replicate n lo).length < R.length := by rw [List.length_replicate]; dsimp only [R] at hlenR_j ⊢; omega
            have hmem : R[j - (List.replicate n lo).length]'hjR ∈ R := List.getElem_mem hjR
            have hge := hR_ge _ hmem
            dsimp only [R] at hge
            omega
        · have h2 : ¬ (j < n) := by omega
          rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
          have hiR : i - (List.replicate n lo).length < R.length := by rw [List.length_replicate]; dsimp only [R] at hlenR_i ⊢; omega
          have hjR : j - (List.replicate n lo).length < R.length := by rw [List.length_replicate]; dsimp only [R] at hlenR_j ⊢; omega
          exact ih (lo + 1) (i - (List.replicate n lo).length) (j - (List.replicate n lo).length) hiR hjR (by omega)
    rw [hu_eq]; unfold expandHist
    let ns := (List.range 31).map (fun c => xOrb.getD c 0)
    have hns_len : ns.length = 31 := by simp [ns]
    have hsame : (List.range 31).flatMap (fun c => List.replicate (xOrb.getD c 0) (c + 1)) =
        (List.range ns.length).flatMap (fun k => List.replicate (ns.getD k 0) (1 + k)) := by
      rw [hns_len]; apply flatMap_congr; intro c hc
      have hclt := List.mem_range.mp hc
      simp only [ns, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hclt,
        Option.map_some, Option.getD_some, Nat.add_comm]
    rw [hsame]; exact hgen 1 ns
  -- Show `cs.Perm uList` by checking `count` of every `v : Nat`!
  have hcs_perm : cs.Perm uList := by
    rw [List.perm_iff_count]; intro val
    have hcs_cnt : cs.count val = ((List.finRange 19).filter (fun t => uToCoset (mask7 (u t)) == val)).length := by
      have hp1 : cs.Perm ((List.finRange 19).map (fun t => uToCoset (mask7 (u t)))) := hperm.map _
      rw [hp1.count_eq, List.count_eq_length_filter, List.filter_map, List.length_map]; rfl
    have hu_cnt : uList.count val = if 1 ≤ val ∧ val ≤ 31 then xOrb.getD (val - 1) 0 else 0 := by
      rw [hu_eq]; unfold expandHist
      have hcf : ∀ (l : List Nat), l.Nodup →
          (l.flatMap (fun c => List.replicate (xOrb.getD c 0) (c + 1))).count val =
          if ∃ c ∈ l, c + 1 = val then xOrb.getD (val - 1) 0 else 0 := by
        intro l hnd; induction l with
        | nil => simp
        | cons c xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.flatMap_cons, List.count_append, List.count_replicate]
          rw [ih hnd.2]
          by_cases hcv : c + 1 = val
          · subst hcv
            have hnot : ¬ (∃ c' ∈ xs, c' + 1 = c + 1) := by
              rintro ⟨c', hc', heq⟩
              have heq' : c' = c := by omega
              exact hnd.1 (heq' ▸ hc')
            have hex0 : ∃ c' ∈ c :: xs, c' + 1 = c + 1 := ⟨c, by simp, rfl⟩
            simp only [beq_self_eq_true, ↓reduceIte, hnot, hex0, Nat.add_zero, Nat.add_sub_cancel]
          · have hbf : (c + 1 == val) = false := by
              cases h : (c + 1 == val); rfl; exact absurd (beq_iff_eq.mp h) hcv
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            by_cases hex : ∃ c' ∈ xs, c' + 1 = val
            · have hex' : ∃ c' ∈ c :: xs, c' + 1 = val := by obtain ⟨c', hc', he⟩ := hex; exact ⟨c', by simp [hc'], he⟩
              simp only [hex, hex', ↓reduceIte]
            · have hno' : ¬ (∃ c' ∈ c :: xs, c' + 1 = val) := by
                rintro ⟨c', hc', he⟩; rcases List.mem_cons.mp hc' with rfl | hmem
                · exact hcv he
                · exact hex ⟨c', hmem, he⟩
              simp only [hex, hno', ↓reduceIte]
      rw [hcf (List.range 31) List.nodup_range]
      by_cases hcond : 1 ≤ val ∧ val ≤ 31
      · have hex : ∃ c ∈ List.range 31, c + 1 = val := ⟨val - 1, List.mem_range.mpr (by omega), by omega⟩
        simp only [hcond, and_self, hex, ↓reduceIte]
      · have hno : ¬ (∃ c ∈ List.range 31, c + 1 = val) := fun ⟨c, hc, heq⟩ => by
          have := List.mem_range.mp hc; omega
        simp only [hcond, hno, ↓reduceIte]
    rw [hcs_cnt, hu_cnt]
    by_cases hcond : 1 ≤ val ∧ val ≤ 31
    · simp only [hcond, and_self, ↓reduceIte]
      have h1 := hx (val - 1) (by omega)
      unfold cosetCnt at h1
      rw [show val - 1 + 1 = val by omega] at h1; exact h1
    · simp only [hcond, ↓reduceIte]
      -- If `val = 0`, prove no `t` has `uToCoset = 0` because `sum_{j=0..30} cosetCnt u j = uList.length = 19`!
      by_cases hv0 : val = 0
      · subst hv0
        have hsum19 : sumList (List.range 31) (cosetCnt u) = 19 := by
          have h1 : sumList (List.range 31) (cosetCnt u) = sumList (List.range 31) (fun j => xOrb.getD j 0) :=
            sumList_congr (fun j hj => hx j (List.mem_range.mp hj))
          have h2 : uList.length = sumList (List.range 31) (fun j => xOrb.getD j 0) := by
            rw [hu_eq]; unfold expandHist; rw [length_flatMap_eq_sumList]
            apply sumList_congr; intro j _; simp
          omega
        have hcomm : sumList (List.range 31) (cosetCnt u) =
            sumList (List.finRange 19) (fun t => if uToCoset (mask7 (u t)) == 0 then 0 else 1) := by
          have h0 : sumList (List.range 31) (cosetCnt u) =
              sumList (List.range 31) (fun j => sumList (List.finRange 19) (fun t => if uToCoset (mask7 (u t)) == j + 1 then 1 else 0)) :=
            sumList_congr (fun j _ => by unfold cosetCnt; exact length_filter_eq_sumList _ _)
          rw [h0, sumList_comm]
          apply sumList_congr; intro t _
          exact range31_indicator_sum ⟨uToCoset (mask7 (u t)), uToCoset_lt32 _⟩
        have hsplit := length_filter_split (List.finRange 19) (fun t => uToCoset (mask7 (u t)) == 0)
        simp only [List.length_finRange] at hsplit
        have hne0 : ((List.finRange 19).filter (fun t => !(uToCoset (mask7 (u t)) == 0))).length = 19 := by
          rw [length_filter_eq_sumList]
          have : sumList (List.finRange 19) (fun t => if !(uToCoset (mask7 (u t)) == 0) then 1 else 0) =
              sumList (List.finRange 19) (fun t => if uToCoset (mask7 (u t)) == 0 then 0 else 1) := by
            apply sumList_congr; intro t _; cases (uToCoset (mask7 (u t)) == 0) <;> rfl
          rw [this, ← hcomm, hsum19]
        omega
      · have hgt : 32 ≤ val := by omega
        have hnil : (List.finRange 19).filter (fun t => uToCoset (mask7 (u t)) == val) = [] := by
          rw [List.filter_eq_nil_iff]; intro t _
          have hlt := uToCoset_lt32 (mask7 (u t))
          intro heq; have := beq_iff_eq.mp heq; omega
        rw [hnil]; rfl
  have hcs_eq : cs = uList := sorted_nat_eq_of_perm cs uList hcs_perm hcs_sorted hu_sorted
  refine ⟨u', v', w', hsch', ?_, ?_⟩
  · intro t
    have ht1 : t.val < cs.length := by simp [cs, hplen, t.isLt]
    rw [← hcs_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some]
    simp [cs, u', idx]
  · intro t ht0 hsame
    have hks := isSortedKey_getElem (termKey u v) perm hsort (t.val - 1) t.val
      (by omega) (by omega) (by omega)
    unfold termKey at hks
    have hu1 : uToCoset (mask7 (u (perm[t.val - 1]'(by omega)))) = uList.getD (t.val - 1) 0 := by
      have ht1 : t.val - 1 < cs.length := by simp [cs, hplen]; omega
      rw [← hcs_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some]
      simp [cs]
    have hu2 : uToCoset (mask7 (u (perm[t.val]'(by omega)))) = uList.getD t.val 0 := by
      have ht2 : t.val < cs.length := by simp [cs, hplen, t.isLt]
      rw [← hcs_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2, Option.getD_some]
      simp [cs]
    rw [hu1, hu2, hsame] at hks
    dsimp [v', idx]
    omega

/-! ### 8. Stage-2 `v`-Branching Prune Witness & Tree Verifier -/

def feCol (e : List Nat) (col : Nat) : Nat :=
  (List.range e.length).foldl (fun acc s =>
    let a := w0pVec (e.getD s 0)
    let col7 := (List.range 7).foldl (fun c7 j =>
      if bit21 (a * pow2_21 j) col then c7 + pow2_21 j else c7) 0
    acc + col7 * pow2_21 (7 * s)) 0

def piETensorV (e : List Nat) (uc v7 : Nat) : Nat :=
  (List.range e.length).foldl (fun acc s =>
    if dot5Fast uc (e.getD s 0) then acc + v7 * pow2_21 (7 * s) else acc) 0

def uActiveOnE (e : List Nat) (uc : Nat) : Bool :=
  e.any (fun a => dot5Fast uc a)

private theorem testBit_add_mul_pow2 (acc val m k : Nat) (hacc : acc < 2 ^ m) :
    (acc + val * 2 ^ m).testBit k = if k < m then acc.testBit k else val.testBit (k - m) := by
  have htb : ∀ n j : Nat, n.testBit j = ((n / 2 ^ j) % 2 == 1) := fun n j => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hlt : (n / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : (n / 2 ^ j) % 2 with
    | zero => rfl
    | succ r => have hr0 : r = 0 := by omega
                rw [hr0]; rfl
  rw [htb, htb, htb]
  by_cases hkm : k < m
  · simp only [hkm, ↓reduceIte]
    have hm : 2 ^ m = 2 ^ k * (2 * 2 ^ (m - k - 1)) := by
      have hm' : 2 ^ m = 2 ^ (k + (1 + (m - k - 1))) := congrArg (2 ^ ·) (by omega)
      rw [hm', Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    have hdiv : (acc + val * 2 ^ m) / 2 ^ k = acc / 2 ^ k + 2 * (val * 2 ^ (m - k - 1)) := by
      have hrearr : val * (2 ^ k * (2 * 2 ^ (m - k - 1))) = 2 * (val * 2 ^ (m - k - 1)) * 2 ^ k := by
        rw [Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, Nat.mul_left_comm val 2]
      rw [hm, hrearr]
      exact Nat.add_mul_div_right acc _ hpos
    rw [hdiv, Nat.add_mul_mod_self_left]
  · simp only [hkm, ↓reduceIte]
    have hk : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by
      rw [← Nat.pow_add, show m + (k - m) = k by omega]
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
    have hdiv1 : (acc + val * 2 ^ m) / 2 ^ m = val := by
      rw [Nat.add_mul_div_right acc val hpos, Nat.div_eq_of_lt hacc, Nat.zero_add]
    rw [hk, ← Nat.div_div_eq_div_mul, hdiv1]

private theorem bit21_add_shift7 (acc val s k : Nat) (hs : s < 3) (hacc : acc < pow2_21 (7 * s))
    (hval : val < 128) (hk : k < 21) :
    (acc + val * pow2_21 (7 * s)).testBit k =
    if k < 7 * s then acc.testBit k
    else if k < 7 * (s + 1) then val.testBit (k - 7 * s)
    else false := by
  have hp : pow2_21 (7 * s) = 2 ^ (7 * s) := pow2_21_eq (7 * s) (by omega)
  rw [hp] at hacc ⊢
  rw [testBit_add_mul_pow2 acc val (7 * s) k hacc]
  by_cases h1 : k < 7 * s
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k < 7 * (s + 1)
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      have h7 : 7 ≤ k - 7 * s := by omega
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide : 0 < 2) h7))

theorem bit_feCol (e : List Nat) (he : e.length ≤ 3) (heb : ∀ a ∈ e, a < 32)
    (col : Fin 13) (k : Fin 21) :
    (feCol e col.val).testBit k.val =
    if hs : k.val / 7 < e.length then
      slice (P 7) (vec7 (w0pVec (e.getD (k.val / 7) 0))) (basisVec 7 ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩) col
    else false := by
  have hcol7 : ∀ (a : Nat) (j : Nat), j < 7 →
      let c7 := (List.range 7).foldl (fun c7 j0 => if bit21 (a * pow2_21 j0) col.val then c7 + pow2_21 j0 else c7) 0
      c7 < 128 ∧ c7.testBit j = bit21 (a * pow2_21 j) col.val := by
    intro a
    have hg : ∀ (m : Nat), m ≤ 7 →
        let c := (List.range m).foldl (fun c7 j0 => if bit21 (a * pow2_21 j0) col.val then c7 + pow2_21 j0 else c7) 0
        c < 2 ^ m ∧ ∀ j < 7, c.testBit j = (if j < m then bit21 (a * pow2_21 j) col.val else false) := by
      intro m; induction m with
      | zero => intro _; refine ⟨by simp, fun j _ => by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨hlt, htb⟩ := ih (by omega)
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        let c := (List.range m).foldl (fun c7 j0 => if bit21 (a * pow2_21 j0) col.val then c7 + pow2_21 j0 else c7) 0
        have hp : pow2_21 m = 2 ^ m := pow2_21_eq m (by omega)
        change (if bit21 (a * pow2_21 m) col.val then c + pow2_21 m else c) < 2 ^ (m + 1) ∧
          ∀ j < 7, (if bit21 (a * pow2_21 m) col.val then c + pow2_21 m else c).testBit j =
            (if j < m + 1 then bit21 (a * pow2_21 j) col.val else false)
        cases hb : bit21 (a * pow2_21 m) col.val
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨by rw [Nat.pow_succ]; omega, fun j hj => ?_⟩
          rw [htb j hj]
          by_cases hjm : j < m
          · simp [hjm, show j < m + 1 by omega]
          · by_cases hje : j = m
            · subst hje; simp [hb]
            · simp [hjm, show ¬ (j < m + 1) by omega]
        · simp only [↓reduceIte, hp]
          refine ⟨by rw [Nat.pow_succ]; omega, fun j hj => ?_⟩
          have h1mul : c + 2 ^ m = c + 1 * 2 ^ m := by omega
          rw [h1mul, testBit_add_mul_pow2 c 1 m j hlt]
          by_cases hjm : j < m
          · have h1 := htb j hj; simp only [hjm, ↓reduceIte] at h1
            simp only [hjm, show j < m + 1 by omega, ↓reduceIte]; exact h1
          · by_cases hje : j = m
            · subst hje; simp [hb]
            · have h1t : (1 : Nat).testBit (j - m) = false := by
                cases hd : j - m with
                | zero => omega
                | succ d => simp [Nat.testBit_succ]
              simp [hjm, h1t, show ¬ (j < m + 1) by omega]
    intro j hj
    have ⟨h1, h2⟩ := hg 7 (Nat.le_refl 7)
    exact ⟨h1, by simpa [hj] using h2 j hj⟩
  have hfold : ∀ (d : Nat), d ≤ e.length →
      let acc := (List.range d).foldl (fun acc s =>
        let a := w0pVec (e.getD s 0)
        let col7 := (List.range 7).foldl (fun c7 j =>
          if bit21 (a * pow2_21 j) col.val then c7 + pow2_21 j else c7) 0
        acc + col7 * pow2_21 (7 * s)) 0
      acc < pow2_21 (7 * d) ∧
      acc.testBit k.val =
        if k.val / 7 < d then
          bit21 (w0pVec (e.getD (k.val / 7) 0) * pow2_21 (k.val % 7)) col.val
        else false := by
    intro d; induction d with
    | zero => intro _; refine ⟨by simp [pow2_21], by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨hlt, htb⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let acc := (List.range d).foldl (fun acc s =>
        let a := w0pVec (e.getD s 0)
        let col7 := (List.range 7).foldl (fun c7 j =>
          if bit21 (a * pow2_21 j) col.val then c7 + pow2_21 j else c7) 0
        acc + col7 * pow2_21 (7 * s)) 0
      let c7 := (List.range 7).foldl (fun c7 j =>
        if bit21 (w0pVec (e.getD d 0) * pow2_21 j) col.val then c7 + pow2_21 j else c7) 0
      change acc + c7 * pow2_21 (7 * d) < pow2_21 (7 * (d + 1)) ∧
        (acc + c7 * pow2_21 (7 * d)).testBit k.val =
          if k.val / 7 < d + 1 then bit21 (w0pVec (e.getD (k.val / 7) 0) * pow2_21 (k.val % 7)) col.val else false
      have hc7_lt : c7 < 128 := (hcol7 (w0pVec (e.getD d 0)) 0 (by decide)).1
      refine ⟨?_, ?_⟩
      · have hp1 : pow2_21 (7 * d) = 2 ^ (7 * d) := pow2_21_eq (7 * d) (by omega)
        have hp2 : pow2_21 (7 * (d + 1)) = 128 * 2 ^ (7 * d) := by
          match d, hd with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
          | _ + 3, _ => omega
        rw [hp1] at hlt ⊢; rw [hp2]
        have hmul : c7 * 2 ^ (7 * d) ≤ 127 * 2 ^ (7 * d) := Nat.mul_le_mul_right _ (by omega)
        omega
      · rw [bit21_add_shift7 acc c7 d k.val (by omega) hlt hc7_lt k.isLt]
        by_cases h1 : k.val < 7 * d
        · have hdiv : k.val / 7 < d := by omega
          have hdiv2 : k.val / 7 < d + 1 := by omega
          simp only [h1, ↓reduceIte, hdiv2]
          change _ = _; rw [htb]; simp [hdiv]
        · by_cases h2 : k.val < 7 * (d + 1)
          · have hdiv : k.val / 7 = d := by omega
            have hmod : k.val - 7 * d = k.val % 7 := by omega
            simp only [h1, h2, ↓reduceIte, hdiv, hmod, Nat.lt_succ_self]
            exact (hcol7 (w0pVec (e.getD d 0)) (k.val % 7) (Nat.mod_lt _ (by decide))).2
          · have hnot : ¬ (k.val / 7 < d + 1) := by omega
            simp [h1, h2, hnot]
  have hres := (hfold e.length (Nat.le_refl _)).2
  dsimp [feCol]
  rw [hres]
  by_cases hs : k.val / 7 < e.length
  · simp only [hs, ↓reduceDIte, ↓reduceIte]
    have ha_mem : e.getD (k.val / 7) 0 ∈ e := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; exact List.getElem_mem hs
    have ha_lt32 := heb _ ha_mem
    have hw_lt : w0pVec (e.getD (k.val / 7) 0) < 128 := by
      by_cases hz : e.getD (k.val / 7) 0 = 0
      · rw [hz]; decide
      · exact (w0pVec_pos_lt _ (by omega) ha_lt32).2
    rw [bit21_eq_testBit _ _ (by omega)]
    exact (slice_P7_basis_eq_shift _ hw_lt ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩ col).symm
  · simp [hs]

theorem bit_piETensorV (e : List Nat) (he : e.length ≤ 3) (uc v7 : Nat) (hv7 : v7 < 128) (k : Fin 21) :
    (piETensorV e uc v7).testBit k.val =
    if k.val / 7 < e.length then
      dot5Fast uc (e.getD (k.val / 7) 0) && v7.testBit (k.val % 7)
    else false := by
  have hfold : ∀ (d : Nat), d ≤ e.length →
      let acc := (List.range d).foldl (fun acc s =>
        if dot5Fast uc (e.getD s 0) then acc + v7 * pow2_21 (7 * s) else acc) 0
      acc < pow2_21 (7 * d) ∧
      acc.testBit k.val =
        if k.val / 7 < d then dot5Fast uc (e.getD (k.val / 7) 0) && v7.testBit (k.val % 7) else false := by
    intro d; induction d with
    | zero => intro _; refine ⟨by simp [pow2_21], by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨hlt, htb⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let acc := (List.range d).foldl (fun acc s =>
        if dot5Fast uc (e.getD s 0) then acc + v7 * pow2_21 (7 * s) else acc) 0
      change (if dot5Fast uc (e.getD d 0) then acc + v7 * pow2_21 (7 * d) else acc) < pow2_21 (7 * (d + 1)) ∧
        (if dot5Fast uc (e.getD d 0) then acc + v7 * pow2_21 (7 * d) else acc).testBit k.val =
          if k.val / 7 < d + 1 then dot5Fast uc (e.getD (k.val / 7) 0) && v7.testBit (k.val % 7) else false
      have hp1 : pow2_21 (7 * d) = 2 ^ (7 * d) := pow2_21_eq (7 * d) (by omega)
      have hp2 : pow2_21 (7 * (d + 1)) = 128 * 2 ^ (7 * d) := by
        match d, hd with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | _ + 3, _ => omega
      cases hact : dot5Fast uc (e.getD d 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rw [hp1] at hlt; rw [hp2]; omega, ?_⟩
        change (List.foldl (fun acc s => if dot5Fast uc (e.getD s 0) = true then acc + v7 * pow2_21 (7 * s) else acc) 0 (List.range d)).testBit k.val = _
        rw [htb]
        by_cases h1 : k.val / 7 < d
        · simp [h1, show k.val / 7 < d + 1 by omega]
        · by_cases h2 : k.val / 7 = d
          · rw [if_neg h1, h2, if_pos (by omega : d < d + 1), hact]; rfl
          · simp [h1, show ¬ (k.val / 7 < d + 1) by omega]
      · simp only [↓reduceIte]
        refine ⟨?_, ?_⟩
        · rw [hp1] at hlt ⊢; rw [hp2]
          have hmul : v7 * 2 ^ (7 * d) ≤ 127 * 2 ^ (7 * d) := Nat.mul_le_mul_right _ (by omega)
          omega
        · rw [bit21_add_shift7 acc v7 d k.val (by omega) hlt hv7 k.isLt]
          by_cases h1 : k.val < 7 * d
          · have hdiv : k.val / 7 < d := by omega
            rw [if_pos h1, if_pos (by omega : k.val / 7 < d + 1)]
            change (List.foldl (fun acc s => if dot5Fast uc (e.getD s 0) = true then acc + v7 * pow2_21 (7 * s) else acc) 0 (List.range d)).testBit k.val = _
            rw [htb, if_pos hdiv]
          · by_cases h2 : k.val < 7 * (d + 1)
            · have hdiv : k.val / 7 = d := by omega
              have hmod : k.val - 7 * d = k.val % 7 := by omega
              rw [if_neg h1, if_pos h2, if_pos (by omega : k.val / 7 < d + 1), hdiv, hmod, hact]; rfl
            · simp [h1, h2, show ¬ (k.val / 7 < d + 1) by omega]
  exact (hfold e.length (Nat.le_refl _)).2

theorem dot21Fast_feCol_eq {u v : Fin 19 → Fin 7 → Bool} {w : Fin 19 → Fin 13 → Bool}
    (h : IsScheme3 (P 7) 19 u v w) (e : List Nat) (he : e.length ≤ 3) (heb : ∀ a ∈ e, a < 32)
    (alpha : Nat) (col : Fin 13) :
    dot21Fast alpha (feCol e col.val) =
    lx (List.finRange 19) (fun t =>
      w t col && dot21Fast alpha (piETensorV e (uToCoset (mask7 (u t))) (mask7 (v t)))) := by
  rw [dot21Fast_eq]; unfold dot vec21
  have hbit : ∀ k : Fin 21,
      (alpha.testBit k.val && (feCol e col.val).testBit k.val) =
      lx (List.finRange 19) (fun t =>
        w t col && (alpha.testBit k.val && (piETensorV e (uToCoset (mask7 (u t))) (mask7 (v t))).testBit k.val)) := by
    intro k
    rw [bit_feCol e he heb col k]
    by_cases hs : k.val / 7 < e.length
    · simp only [hs, ↓reduceDIte]
      have ha_mem : e.getD (k.val / 7) 0 ∈ e := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; exact List.getElem_mem hs
      have ha_lt := heb _ ha_mem
      rw [slice_scheme h, lx_and_left]
      apply lx_congr; intro t _
      rw [bit_piETensorV e he _ _ (mask7_lt _) k]
      simp only [hs, ↓reduceIte]
      rw [dual_pairing (u t) _ ha_lt]
      have hdv : dot (v t) (basisVec 7 ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩) = (mask7 (v t)).testBit (k.val % 7) := by
        have h1 : dot (v t) (basisVec 7 ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩) = v t ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩ := by
          unfold dot basisVec
          rw [lx_finRange_singleton ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩]
          · simp
          · intro l hne; simp [hne]
        rw [h1]; have := congrFun (vec7_mask7 (v t)) ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩; exact this.symm
      rw [hdv]
      cases alpha.testBit k.val <;> cases dot5Fast (uToCoset (mask7 (u t))) (e.getD (k.val / 7) 0) <;>
        cases (mask7 (v t)).testBit (k.val % 7) <;> cases w t col <;> rfl
    · simp only [hs, ↓reduceDIte, Bool.and_false]
      rw [lx_congr (g := fun _ => false), lx_false]
      intro t _; rw [bit_piETensorV e he _ _ (mask7_lt _) k]; simp [hs]
  rw [lx_congr (fun k _ => hbit k), lx_comm]
  apply lx_congr; intro t _
  rw [← lx_and_left, dot21Fast_eq]; rfl

theorem piETensorV_inactive (e : List Nat) (he : e.length ≤ 3) (uc v7 : Nat) (hv7 : v7 < 128)
    (hinact : uActiveOnE e uc = false) (alpha : Nat) :
    dot21Fast alpha (piETensorV e uc v7) = false := by
  rw [dot21Fast_eq]; unfold dot vec21
  rw [lx_congr (g := fun _ => false), lx_false]
  intro k _
  rw [bit_piETensorV e he uc v7 hv7 k]
  by_cases hs : k.val / 7 < e.length
  · simp only [hs, ↓reduceIte]
    have ha_mem : e.getD (k.val / 7) 0 ∈ e := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; exact List.getElem_mem hs
    have hfalse : dot5Fast uc (e.getD (k.val / 7) 0) = false := by
      cases hd : dot5Fast uc (e.getD (k.val / 7) 0)
      · rfl
      · exfalso
        have htrue : uActiveOnE e uc = true := List.any_eq_true.mpr ⟨_, ha_mem, hd⟩
        rw [htrue] at hinact; exact Bool.noConfusion hinact
    rw [hfalse]; simp
  · simp [hs]

structure PruneWit where
  e : List Nat
  cols : List Nat
  alphas : List Nat
  betas : List Nat

inductive S2Tree
  | branch (term uc lo : Nat) (prunes : List PruneWit) (children : List (Nat × S2Tree))

def checkPruneWit (uList : List Nat) (assigned : List (Option Nat)) (term uc : Nat) (pw : PruneWit) : Bool :=
  (0 < pw.e.length) && (pw.e.length ≤ 3) &&
  pw.e.all (fun a => 0 < a && a < 32) &&
  uActiveOnE pw.e uc &&
  let fe := (List.range 13).map (fun col => feCol pw.e col)
  let unass := (List.range 19).filter (fun t =>
    (assigned.getD t none).isNone && uActiveOnE pw.e (uList.getD t 0))
  let kE := unass.length
  let assXs := ((List.range 19).filter (fun t =>
    (assigned.getD t none).isSome && uActiveOnE pw.e (uList.getD t 0))).map (fun t =>
      piETensorV pw.e (uList.getD t 0) ((assigned.getD t none).getD 0))
  (pw.cols.length == kE) && (pw.alphas.length == kE) &&
  pw.cols.all (fun c => c < 13) &&
  (List.range kE).all (fun i =>
    let ai := pw.alphas.getD i 0
    assXs.all (fun xt => !dot21Fast ai xt) &&
    (List.range kE).all (fun r => dot21Fast ai (fe.getD (pw.cols.getD r 0) 0) == (i == r))) &&
  pw.betas.all (fun b =>
    assXs.all (fun xt => !dot21Fast b xt) &&
    (List.range kE).all (fun r => !dot21Fast b (fe.getD (pw.cols.getD r 0) 0)))

def vSurvivesPrunes (uc : Nat) (prunes : List PruneWit) (v7 : Nat) : Bool :=
  prunes.all (fun pw =>
    let xv := piETensorV pw.e uc v7
    pw.betas.all (fun b => !dot21Fast b xv) &&
    pw.alphas.any (fun a => dot21Fast a xv))

def setAssigned : List (Option Nat) → Nat → Nat → List (Option Nat)
  | [], _, _ => []
  | _ :: xs, 0, v => some v :: xs
  | x :: xs, i + 1, v => x :: setAssigned xs i v

private theorem getD_setAssigned_eq : ∀ (l : List (Option Nat)) (i v : Nat),
    i < l.length → (setAssigned l i v).getD i none = some v
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by simp [setAssigned]
  | _ :: xs, i + 1, v, h => by simp only [setAssigned, List.getD_cons_succ]; exact getD_setAssigned_eq xs i v (by simpa using h)

private theorem getD_setAssigned_ne : ∀ (l : List (Option Nat)) (i j v : Nat),
    j ≠ i → (setAssigned l i v).getD j none = l.getD j none
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => by simp [setAssigned]
  | _ :: _, _ + 1, 0, _, _ => by simp [setAssigned]
  | _ :: xs, i + 1, j + 1, v, h => by simp only [setAssigned, List.getD_cons_succ]; exact getD_setAssigned_ne xs i j v (by omega)

private theorem length_setAssigned : ∀ (l : List (Option Nat)) (i v : Nat),
    (setAssigned l i v).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, v => by simp [setAssigned, length_setAssigned xs i v]

def checkS2Tree (uList : List Nat) (assigned : List (Option Nat)) : S2Tree → Bool
  | S2Tree.branch term uc lo prunes children =>
      (term < 19) &&
      (assigned.getD term none).isNone &&
      (uList.getD term 0 == uc) &&
      (if term > 0 && uList.getD (term - 1) 0 == uc then
         assigned.getD (term - 1) none == some lo
       else lo == 0) &&
      prunes.all (checkPruneWit uList assigned term uc) &&
      (List.range (128 - lo)).all (fun off =>
        let v7 := lo + off
        !vSurvivesPrunes uc prunes v7 || children.any (fun p => p.1 == v7)) &&
      checkS2Children uList assigned term children
where
  checkS2Children (uList : List Nat) (assigned : List (Option Nat)) (term : Nat) : List (Nat × S2Tree) → Bool
    | [] => true
    | (cv, ch) :: rest =>
        checkS2Tree uList (setAssigned assigned term cv) ch &&
        checkS2Children uList assigned term rest

/-- Soundness of a single `PruneWit` via `Meaning.rank_le` on `U_rem` (length `kE - 1`)! -/
theorem pruneWit_sound {u v : Fin 19 → Fin 7 → Bool} {w : Fin 19 → Fin 13 → Bool}
    (h : IsScheme3 (P 7) 19 u v w) (uList : List Nat) (assigned : List (Option Nat))
    (hu : ∀ t : Fin 19, uToCoset (mask7 (u t)) = uList.getD t.val 0)
    (hass : ∀ t : Fin 19, ∀ v0 : Nat, assigned.getD t.val none = some v0 → mask7 (v t) = v0)
    (t0 : Fin 19) (ht0_none : (assigned.getD t0.val none).isNone = true)
    (pw : PruneWit) (hchk : checkPruneWit uList assigned t0.val (uList.getD t0.val 0) pw = true) :
    let xv := piETensorV pw.e (uList.getD t0.val 0) (mask7 (v t0))
    pw.betas.all (fun b => !dot21Fast b xv) = true ∧ pw.alphas.any (fun a => dot21Fast a xv) = true := by
  dsimp only [checkPruneWit] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨_, he3⟩, heb⟩, hact0⟩, ⟨⟨⟨⟨hclen, halen⟩, hcols13⟩, halphas⟩, hbetas⟩⟩ := hchk
  let unassF : List (Fin 19) := (List.finRange 19).filter (fun t =>
    (assigned.getD t.val none).isNone && uActiveOnE pw.e (uList.getD t.val 0))
  have hunass_len : unassF.length = ((List.range 19).filter (fun t =>
      (assigned.getD t none).isNone && uActiveOnE pw.e (uList.getD t 0))).length := by
    have hmap : List.range 19 = (List.finRange 19).map Fin.val := by decide
    rw [hmap, List.filter_map, List.length_map]; rfl
  let kE := unassF.length
  have hclen' : pw.cols.length = kE := by rw [hclen]; exact hunass_len.symm
  have halen' : pw.alphas.length = kE := by rw [halen]; exact hunass_len.symm
  have ht0_mem : t0 ∈ unassF := List.mem_filter.mpr ⟨List.mem_finRange t0, by rw [ht0_none, hact0]; rfl⟩
  let Urem : List (Fin 19) := unassF.erase t0
  have hUrem_len : Urem.length = kE - 1 := List.length_erase_of_mem ht0_mem
  have hperm_unass : unassF.Perm (t0 :: Urem) := List.perm_cons_erase ht0_mem
  have heb32 : ∀ a ∈ pw.e, a < 32 := fun a ha => (heb a ha).2
  -- For any `alpha` orthogonal to all assigned active terms, `dot21Fast alpha (feCol col)` = XOR over `unassF`!
  have hdot_unass : ∀ (alpha : Nat),
      (∀ t : Fin 19, (assigned.getD t.val none).isSome = true → uActiveOnE pw.e (uList.getD t.val 0) = true →
        dot21Fast alpha (piETensorV pw.e (uList.getD t.val 0) (mask7 (v t))) = false) →
      ∀ col : Fin 13,
        dot21Fast alpha (feCol pw.e col.val) =
        lx unassF (fun t => w t col && dot21Fast alpha (piETensorV pw.e (uList.getD t.val 0) (mask7 (v t)))) := by
    intro alpha horth col
    rw [dot21Fast_feCol_eq h pw.e he3 heb32 alpha col]
    dsimp only [unassF]; rw [← lx_filter]; apply lx_congr; intro t _
    rw [hu t]
    cases hact : uActiveOnE pw.e (uList.getD t.val 0)
    · rw [piETensorV_inactive pw.e he3 _ _ (mask7_lt _) hact alpha]; simp
    · cases hopt : assigned.getD t.val none with
      | none => simp only [Option.isNone_none, Bool.and_self, Bool.true_and]
      | some v0 =>
        have hor := horth t (by rw [hopt]; rfl) hact
        rw [hor]; simp
  let colFin : Fin kE → Fin 13 := fun r =>
    ⟨pw.cols.getD r.val 0, by
      have hr : r.val < pw.cols.length := by omega
      have hmem : pw.cols.getD r.val 0 ∈ pw.cols := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; exact List.getElem_mem hr
      exact hcols13 _ hmem⟩
  let A : Fin kE → Fin 19 → Bool := fun i t =>
    dot21Fast (pw.alphas.getD i.val 0) (piETensorV pw.e (uList.getD t.val 0) (mask7 (v t)))
  let W : Fin 19 → Fin kE → Bool := fun t r => w t (colFin r)
  have hAW : ∀ (i r : Fin kE), lx unassF (fun t => A i t && W t r) = decide (i.val = r.val) := by
    intro i r
    have hi_r : i.val < ((List.range 19).filter (fun t =>
        (assigned.getD t none).isNone && uActiveOnE pw.e (uList.getD t 0))).length := by rw [← hunass_len]; exact i.isLt
    have hr_r : r.val < ((List.range 19).filter (fun t =>
        (assigned.getD t none).isNone && uActiveOnE pw.e (uList.getD t 0))).length := by rw [← hunass_len]; exact r.isLt
    have ⟨ha_ass, ha_fe⟩ := halphas i.val (List.mem_range.mpr hi_r)
    have horth : ∀ t : Fin 19, (assigned.getD t.val none).isSome = true → uActiveOnE pw.e (uList.getD t.val 0) = true →
        dot21Fast (pw.alphas.getD i.val 0) (piETensorV pw.e (uList.getD t.val 0) (mask7 (v t))) = false := by
      intro t hsome hact
      cases hopt : assigned.getD t.val none with
      | none => rw [hopt] at hsome; cases hsome
      | some v0 =>
        have hvt := hass t v0 hopt
        rw [hvt]
        have hxt_mem : piETensorV pw.e (uList.getD t.val 0) v0 ∈
            ((List.range 19).filter (fun t1 => (assigned.getD t1 none).isSome && uActiveOnE pw.e (uList.getD t1 0))).map
              (fun t1 => piETensorV pw.e (uList.getD t1 0) ((assigned.getD t1 none).getD 0)) := by
          apply List.mem_map.mpr
          refine ⟨t.val, List.mem_filter.mpr ⟨List.mem_range.mpr t.isLt, by rw [hopt, hact]; rfl⟩, by rw [hopt]; rfl⟩
        have h1 := ha_ass _ hxt_mem
        cases hv : dot21Fast (pw.alphas.getD i.val 0) (piETensorV pw.e (uList.getD t.val 0) v0)
        · rfl
        · rw [hv] at h1; cases h1
    have hd := hdot_unass (pw.alphas.getD i.val 0) horth (colFin r)
    have hfe_get : ((List.range 13).map (fun col => feCol pw.e col)).getD (pw.cols.getD r.val 0) 0 =
        feCol pw.e (colFin r).val := by
      have hlt13 : pw.cols.getD r.val 0 < 13 := (colFin r).isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt13]; rfl
    have hdelta := ha_fe r.val (List.mem_range.mpr hr_r)
    have hbeq_dec : (i.val == r.val) = decide (i.val = r.val) := by
      by_cases heq : i.val = r.val
      · simp [heq]
      · have hb : (i.val == r.val) = false := by cases h' : (i.val == r.val); rfl; exact absurd (beq_iff_eq.mp h') heq
        simp [heq, hb]
    rw [hfe_get, hbeq_dec] at hdelta
    rw [← hdelta, hd]
    apply lx_congr; intro t _; exact Bool.and_comm _ _
  have hI_indep : ∀ c : Fin kE → Bool, (∃ l, c l = true) →
      ∃ r : Fin kE, lx (List.finRange kE) (fun i => c i && decide (i.val = r.val)) = true := by
    intro c ⟨l0, hl0⟩
    refine ⟨l0, ?_⟩
    rw [lx_finRange_singleton l0]
    · simp [hl0]
    · intro i hne; have : i.val ≠ l0.val := fun e => hne (Fin.ext e); simp [this]
  refine ⟨?_, ?_⟩
  · -- Rule 2: No `beta ∈ pw.betas` can hit `xv`!
    rw [List.all_eq_true]; intro b hb
    cases hhit : dot21Fast b (piETensorV pw.e (uList.getD t0.val 0) (mask7 (v t0)))
    · rfl
    · exfalso
      have ⟨hb_ass, hb_fe⟩ := hbetas b hb
      have horth : ∀ t : Fin 19, (assigned.getD t.val none).isSome = true → uActiveOnE pw.e (uList.getD t.val 0) = true →
          dot21Fast b (piETensorV pw.e (uList.getD t.val 0) (mask7 (v t))) = false := by
        intro t hsome hact
        cases hopt : assigned.getD t.val none with
        | none => rw [hopt] at hsome; cases hsome
        | some v0 =>
          have hvt := hass t v0 hopt; rw [hvt]
          have hxt_mem : piETensorV pw.e (uList.getD t.val 0) v0 ∈
              ((List.range 19).filter (fun t1 => (assigned.getD t1 none).isSome && uActiveOnE pw.e (uList.getD t1 0))).map
                (fun t1 => piETensorV pw.e (uList.getD t1 0) ((assigned.getD t1 none).getD 0)) := by
            apply List.mem_map.mpr
            refine ⟨t.val, List.mem_filter.mpr ⟨List.mem_range.mpr t.isLt, by rw [hopt, hact]; rfl⟩, by rw [hopt]; rfl⟩
          have h1 := hb_ass _ hxt_mem
          cases hv : dot21Fast b (piETensorV pw.e (uList.getD t.val 0) v0)
          · rfl
          · rw [hv] at h1; cases h1
      -- `W t0 r = lx Urem (fun t => bv t && W t r)`!
      let bv : Fin 19 → Bool := fun t => dot21Fast b (piETensorV pw.e (uList.getD t.val 0) (mask7 (v t)))
      have hWt0 : ∀ r : Fin kE, W t0 r = lx Urem (fun t => bv t && W t r) := by
        intro r
        have hr_r : r.val < ((List.range 19).filter (fun t =>
            (assigned.getD t none).isNone && uActiveOnE pw.e (uList.getD t 0))).length := by rw [← hunass_len]; exact r.isLt
        have hfe_get : ((List.range 13).map (fun col => feCol pw.e col)).getD (pw.cols.getD r.val 0) 0 =
            feCol pw.e (colFin r).val := by
          have hlt13 : pw.cols.getD r.val 0 < 13 := (colFin r).isLt
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt13]; rfl
        have hb0 : dot21Fast b (feCol pw.e (colFin r).val) = false := by
          have h1 := hb_fe r.val (List.mem_range.mpr hr_r)
          rw [hfe_get] at h1
          cases hv : dot21Fast b (feCol pw.e (colFin r).val)
          · rfl
          · rw [hv] at h1; cases h1
        have hsum0 : lx unassF (fun t => bv t && W t r) = false := by
          have hd := hdot_unass b horth (colFin r)
          rw [hb0] at hd
          rw [hd]; apply lx_congr; intro t _; exact Bool.and_comm _ _
        rw [lx_perm hperm_unass, lx] at hsum0
        have hbt0 : bv t0 = true := hhit
        rw [hbt0, Bool.true_and] at hsum0
        cases h1 : W t0 r <;> cases h2 : lx Urem (fun t => bv t && W t r) <;> simp_all
      -- Eliminate `t0` from `A · W = I`, leaving `kE` independent rows spanned by `Urem` (`kE - 1` terms)!
      have hle : kE ≤ Urem.length := rank_le Urem W (fun i t => xor (A i t) (A i t0 && bv t))
        (fun i r => decide (i.val = r.val)) (fun i r => by
          rw [← hAW i r, lx_perm hperm_unass, lx, hWt0 r]
          have hmul : (A i t0 && lx Urem (fun t => bv t && W t r)) =
              lx Urem (fun t => (A i t0 && bv t) && W t r) := by
            rw [lx_and_left]; apply lx_congr; intro t _
            cases A i t0 <;> cases bv t <;> cases W t r <;> rfl
          rw [hmul, ← lx_xor]; apply lx_congr; intro t _
          cases A i t <;> cases A i t0 <;> cases bv t <;> cases W t r <;> decide) hI_indep
      have hpos : 0 < kE := List.length_pos_of_mem ht0_mem
      omega
  · -- Rule 1: At least one `alpha ∈ pw.alphas` must be non-zero on `xv`!
    cases hany : pw.alphas.any (fun a => dot21Fast a (piETensorV pw.e (uList.getD t0.val 0) (mask7 (v t0))))
    · exfalso
      have hall0 : ∀ i : Fin kE, A i t0 = false := by
        intro i
        have hi : i.val < pw.alphas.length := by omega
        have hmem : pw.alphas.getD i.val 0 ∈ pw.alphas := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
        cases hv : A i t0
        · rfl
        · have ht : pw.alphas.any (fun a => dot21Fast a (piETensorV pw.e (uList.getD t0.val 0) (mask7 (v t0)))) = true :=
            List.any_eq_true.mpr ⟨pw.alphas.getD i.val 0, hmem, hv⟩
          rw [ht] at hany; exact Bool.noConfusion hany
      have hle : kE ≤ Urem.length := rank_le Urem W A (fun i r => decide (i.val = r.val)) (fun i r => by
        rw [← hAW i r, lx_perm hperm_unass, lx, hall0 i, Bool.false_and, Bool.false_xor]) hI_indep
      have hpos : 0 < kE := List.length_pos_of_mem ht0_mem
      omega
    · rfl

theorem checkS2Tree_unsat {u v : Fin 19 → Fin 7 → Bool} {w : Fin 19 → Fin 13 → Bool}
    (h : IsScheme3 (P 7) 19 u v w) (uList : List Nat)
    (hu : ∀ t : Fin 19, uToCoset (mask7 (u t)) = uList.getD t.val 0)
    (hord : ∀ t : Fin 19, 0 < t.val → uList.getD (t.val - 1) 0 = uList.getD t.val 0 →
      mask7 (v ⟨t.val - 1, by omega⟩) ≤ mask7 (v t)) :
    ∀ (t : S2Tree) (assigned : List (Option Nat)),
      assigned.length = 19 →
      (∀ s : Fin 19, ∀ v0 : Nat, assigned.getD s.val none = some v0 → mask7 (v s) = v0) →
      checkS2Tree uList assigned t = true → False
  | S2Tree.branch term uc lo prunes children, assigned, halen, hass, hchk => by
    unfold checkS2Tree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hterm19, ht_none⟩, huc⟩, hlo_cond⟩, hprunes⟩, hcov⟩, hchs⟩ := hchk
    let t0 : Fin 19 := ⟨term, hterm19⟩
    have hlo_le : lo ≤ mask7 (v t0) := by
      by_cases hprev : term > 0 ∧ uList.getD (term - 1) 0 = uc
      · simp only [hprev, ↓reduceIte] at hlo_cond
        have hlo_eq : assigned.getD (term - 1) none = some lo := beq_iff_eq.mp hlo_cond
        have hvprev := hass ⟨term - 1, by omega⟩ lo hlo_eq
        have hle := hord t0 hprev.1 (by rw [hprev.2, huc])
        rw [hvprev] at hle; exact hle
      · simp only [hprev, ↓reduceIte] at hlo_cond
        have hlo0 : lo = 0 := beq_iff_eq.mp hlo_cond
        omega
    -- Every prune witness passes on `mask7 (v t0)`, so `vSurvivesPrunes uc prunes (mask7 (v t0)) = true`!
    have hsurv : vSurvivesPrunes uc prunes (mask7 (v t0)) = true := by
      unfold vSurvivesPrunes; rw [List.all_eq_true]; intro pw hpw
      have hpchk := hprunes pw hpw
      rw [← huc] at hpchk
      have ⟨h1, h2⟩ := pruneWit_sound h uList assigned hu hass t0 ht_none pw hpchk
      rw [huc] at h1 h2; simp [h1, h2]
    have hv_lt : mask7 (v t0) < 128 := mask7_lt (v t0)
    have hoff : mask7 (v t0) - lo < 128 - lo := by omega
    have hcv := hcov (mask7 (v t0) - lo) (List.mem_range.mpr hoff)
    have hadd : lo + (mask7 (v t0) - lo) = mask7 (v t0) := by omega
    simp only [hadd, hsurv, Bool.not_true, Bool.false_or] at hcv
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hcv
    have hpeq : p.1 = mask7 (v t0) := beq_iff_eq.mp hp_eq
    -- Extract the check on child `p.2` from `checkS2Tree.checkS2Children`!
    have hchild_chk : ∀ (cs : List (Nat × S2Tree)),
        checkS2Tree.checkS2Children uList assigned term cs = true →
        ∀ q ∈ cs, checkS2Tree uList (setAssigned assigned term q.1) q.2 = true := by
      intro cs; induction cs with
      | nil => intro _ _ hq; nomatch hq
      | cons hd tl ih =>
        intro hc q hq
        simp only [checkS2Tree.checkS2Children, Bool.and_eq_true] at hc
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact hc.1
        · exact ih hc.2 q hmem
    have hch_ok := hchild_chk children hchs p hp_mem
    refine checkS2Tree_unsat h uList hu hord p.2 (setAssigned assigned term p.1)
      (by rw [length_setAssigned, halen]) ?_ hch_ok
    intro s v0 hs_eq
    by_cases heq : s.val = term
    · rw [heq, getD_setAssigned_eq assigned term p.1 (by omega)] at hs_eq
      have hv0_eq : p.1 = v0 := Option.some.inj hs_eq
      have hs_eq_t0 : s = t0 := Fin.ext heq
      rw [hs_eq_t0, ← hv0_eq, hpeq]
    · rw [getD_setAssigned_ne assigned term s.val p.1 heq] at hs_eq
      exact hass s v0 hs_eq
termination_by t => sizeOf t
decreasing_by
  have hsz : sizeOf p.2 < sizeOf children := by
    have hmem_lt : ∀ (cs : List (Nat × S2Tree)) (q : Nat × S2Tree), q ∈ cs → sizeOf q.2 < sizeOf cs := by
      intro cs; induction cs with
      | nil => intro _ hq; nomatch hq
      | cons hd tl ih =>
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · cases q; simp; omega
        · have := ih q hmem; simp; omega
    exact hmem_lt children p hp_mem
  simp; omega

/-! ### 9. Top-Level Bridge Theorem (`P7_no_scheme_19_of_cert`) -/

theorem P7_no_scheme_19_of_cert
    (nr : Nat) (rowChunks : List (List S1Row))
    (orbXs orbUs : List (List Nat))
    (subBoxes : List (List Nat × List Nat))
    (trunk : S1Tree) (subTrees : List S1Tree) (s2Trees : List S2Tree)
    (hrows_idx : ∀ r, r < nr → (r / 32 < rowChunks.length) ∧ (r % 32 < (rowChunks.getD (r / 32) []).length))
    (hrows_ok : ∀ ch ∈ rowChunks, ∀ row ∈ ch, checkS1Row row = true)
    (htrunk_ok : checkS1Tree 19 nr (buildS1RowCols rowChunks) orbXs subBoxes
      (List.replicate 31 0) (List.replicate 31 19) trunk = true)
    (hsubs_len : subTrees.length = subBoxes.length)
    (hsubs_ok : ∀ idx, idx < subBoxes.length →
      let box := subBoxes.getD idx ([], [])
      box.1.length = 31 ∧ box.2.length = 31 ∧
      checkS1Tree 19 nr (buildS1RowCols rowChunks) orbXs [] box.1 box.2 (subTrees.getD idx (S1Tree.sub 0)) = true)
    (hs2_len : orbUs.length = orbXs.length ∧ s2Trees.length = orbXs.length)
    (hs2_ok : ∀ oid, oid < orbXs.length →
      orbUs.getD oid [] = expandHist (orbXs.getD oid []) ∧
      (orbUs.getD oid []).length = 19 ∧
      checkS2Tree (orbUs.getD oid []) (List.replicate 19 none) (s2Trees.getD oid (S2Tree.branch 0 0 0 [] [])) = true)
    {u v : Fin 19 → Fin 7 → Bool} {w : Fin 19 → Fin 13 → Bool}
    (h : IsScheme3 (P 7) 19 u v w) : False := by
  let rowCols := buildS1RowCols rowChunks
  have hrow_ineq : ∀ r, r < nr →
      (getChunk rowCols 32 r (0, [])).1 ≤
      sumList (List.range 31) (fun j => (getChunk rowCols 32 r (0, [])).2.getD j 0 * cosetCnt u j) := by
    intro r hr
    have ⟨hci, hoi⟩ := hrows_idx r hr
    let ch := rowChunks[r / 32]'hci
    have hch_eq : rowChunks.getD (r / 32) [] = ch := by simp [List.getD_eq_getElem?_getD, hci, ch]
    rw [hch_eq] at hoi
    let row := ch[r % 32]'hoi
    have hgetR : getChunk rowCols 32 r (0, []) =
        (s1RowRhs row, (List.range 31).map (fun j => s1RowCoeff row (j + 1))) := by
      unfold getChunk rowCols buildS1RowCols
      have h1 : (rowChunks.map (fun c => c.map (fun r0 => (s1RowRhs r0, (List.range 31).map (fun j => s1RowCoeff r0 (j + 1)))))).getD (r / 32) [] =
          ch.map (fun r0 => (s1RowRhs r0, (List.range 31).map (fun j => s1RowCoeff r0 (j + 1)))) := by
        simp [List.getD_eq_getElem?_getD, hci, ch]
      rw [h1]; simp [List.getD_eq_getElem?_getD, hoi, row]
    rw [hgetR]
    have hhold := s1Row_holds h row (hrows_ok ch (List.getElem_mem hci) row (List.getElem_mem hoi))
    have heq : sumList (List.range 31) (fun j => ((List.range 31).map (fun j0 => s1RowCoeff row (j0 + 1))).getD j 0 * cosetCnt u j) =
        sumList (List.range 31) (fun j => s1RowCoeff row (j + 1) * cosetCnt u j) := by
      apply sumList_congr; intro j hj
      have hjlt : j < 31 := List.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, hjlt]
    rw [heq]; exact hhold
  have hsum19 : sumList (List.range 31) (cosetCnt u) ≤ 19 := cosetCnt_sum_le19 u
  have hsubs_sound : ∀ idx, idx < subBoxes.length →
      let box := subBoxes.getD idx ([], [])
      (∀ j, j < 31 → box.1.getD j 0 ≤ cosetCnt u j ∧ cosetCnt u j ≤ box.2.getD j 0) →
      ∃ orbId : Fin orbXs.length, ∃ g : Fin 6, ∃ xL : List Nat,
        xL.length = 31 ∧ (∀ j, j < 31 → cosetCnt u j = xL.getD j 0) ∧
        permuteHist g xL = orbXs.getD orbId.val [] := by
    intro idx hidx box hbox
    have ⟨hl1, hl2, hsub_chk⟩ := hsubs_ok idx hidx
    exact checkS1Tree_sound 19 nr rowCols orbXs [] (cosetCnt u) hsum19 hrow_ineq
      (fun _ hlt _ => False.elim (by simp at hlt))
      (subTrees.getD idx (S1Tree.sub 0)) (subBoxes.getD idx ([], [])).1 (subBoxes.getD idx ([], [])).2
      hl1 hl2 hbox hsub_chk
  obtain ⟨orbId, g, xL, _, hxL, hperm_eq⟩ :=
    checkS1Tree_sound 19 nr rowCols orbXs subBoxes (cosetCnt u) hsum19 hrow_ineq hsubs_sound
      trunk (List.replicate 31 0) (List.replicate 31 19) (by simp) (by simp)
      (fun j hj => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hj, ↓reduceIte, Option.getD_some]
        refine ⟨Nat.zero_le _, ?_⟩
        have hp := List.perm_cons_erase (List.mem_range.mpr hj)
        have hle : cosetCnt u j ≤ sumList (List.range 31) (cosetCnt u) := by
          rw [sumList_perm hp, sumList]; omega
        omega)
      htrunk_ok
  have htr := IsScheme3_P7_s3 h g
  have hcnt_tr : ∀ j, j < 31 → cosetCnt (fun t => matVec (s3A g) (u t)) j = (orbXs.getD orbId.val []).getD j 0 := by
    intro j hj
    rw [← hperm_eq]
    exact cosetCnt_s3 g u xL hxL j hj
  have ⟨hu_exp, hu_len, hs2_chk⟩ := hs2_ok orbId.val orbId.isLt
  obtain ⟨u', v', w', hsch', hu', hord'⟩ :=
    canonicalize_scheme htr (orbXs.getD orbId.val []) (orbUs.getD orbId.val []) hcnt_tr hu_exp hu_len
  have hrep_none : ∀ (s : Fin 19), (List.replicate 19 (none : Option Nat)).getD s.val none = none := fun s => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, s.isLt, ↓reduceIte, Option.getD_some]
  exact checkS2Tree_unsat hsch' (orbUs.getD orbId.val []) hu' hord'
    (s2Trees.getD orbId.val (S2Tree.branch 0 0 0 [] [])) (List.replicate 19 none)
    (by simp) (fun s v0 hs => by rw [hrep_none s] at hs; cases hs) hs2_chk

end P7Kernel
