import Meaning
import P4Kernel
import P5Kernel
import P6Irred5

/-!
# Core Pure-Kernel Machinery for `P6 >= 17` (`P6Core`)

- ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms, ZERO Mathlib.
- Provides:
  1. Fast `Nat`-arithmetic bit operations (`bitF`, `dot11Fast`, `dot6Fast`, `dot5Fast`) proved equal to `Meaning.dot`.
  2. Full `S_3` automorphism group of `P 6` (`IsScheme3_P6_rev`, `IsScheme3_P6_shift`, `IsScheme3_P6_s3`).
  3. Pre-verified 63x5 annihilator basis `ann63` of `Im(T_a)^⊥` (`ann63_orth`).
  4. Fast `2D` (`P6_2d_alg`, `P6_2d_cut_of_check`) and `k=3` (`P6_k3_cut_of_check`) cut verifiers + `S_3` transport.
  5. Generic pure-`Nat` Farkas B&B tree verifier (`checkTree_unsat`, `kill_orbit_of_check`).
-/

open Meaning P4Kernel P5Kernel P6Kernel

namespace P6Kernel

/-! ### 1. Fast kernel-friendly bit operations (pure Nat div/mod) -/

def pow2_11 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | _ => 2048

def bitF (x k : Nat) : Bool := (x / pow2_11 k) % 2 == 1

theorem bitF_eq_testBit (x : Nat) (k : Nat) (hk : k < 11) : bitF x k = x.testBit k := by
  have hp : pow2_11 k = 2 ^ k := by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  rw [bitF, hp, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (x / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

theorem finRange5_eq : List.finRange 5 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide

theorem finRange6_eq : List.finRange 6 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide

theorem finRange11_eq : List.finRange 11 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩,
     ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide

def vec11 (m : Nat) : Fin 11 → Bool := fun i => m.testBit i.val

def dot11Fast (x y : Nat) : Bool :=
  (((x % 2 == 1) && (y % 2 == 1)) ^^
   ((x / 2 % 2 == 1) && (y / 2 % 2 == 1)) ^^
   ((x / 4 % 2 == 1) && (y / 4 % 2 == 1)) ^^
   ((x / 8 % 2 == 1) && (y / 8 % 2 == 1)) ^^
   ((x / 16 % 2 == 1) && (y / 16 % 2 == 1)) ^^
   ((x / 32 % 2 == 1) && (y / 32 % 2 == 1)) ^^
   ((x / 64 % 2 == 1) && (y / 64 % 2 == 1)) ^^
   ((x / 128 % 2 == 1) && (y / 128 % 2 == 1)) ^^
   ((x / 256 % 2 == 1) && (y / 256 % 2 == 1)) ^^
   ((x / 512 % 2 == 1) && (y / 512 % 2 == 1)) ^^
   ((x / 1024 % 2 == 1) && (y / 1024 % 2 == 1)))

theorem dot11Fast_eq (x y : Nat) : dot11Fast x y = dot (vec11 x) (vec11 y) := by
  have hb : ∀ (z k : Nat), k < 11 → ((z / pow2_11 k) % 2 == 1) = z.testBit k := fun z k hk =>
    bitF_eq_testBit z k hk
  unfold dot11Fast dot vec11
  rw [finRange11_eq]
  simp only [lx, Bool.xor_false]
  have h0 : (x % 2 == 1) = x.testBit 0 := by simpa [pow2_11] using hb x 0 (by decide)
  have h0y : (y % 2 == 1) = y.testBit 0 := by simpa [pow2_11] using hb y 0 (by decide)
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
  simp only [pow2_11] at h1 h1y h2 h2y h3 h3y h4 h4y h5 h5y h6 h6y h7 h7y h8 h8y h9 h9y h10 h10y
  rw [h0, h0y, h1, h1y, h2, h2y, h3, h3y, h4, h4y, h5, h5y, h6, h6y, h7, h7y, h8, h8y, h9, h9y, h10, h10y]
  simp only [Bool.xor_assoc]

def dot6Fast (x y : Nat) : Bool :=
  (((x % 2 == 1) && (y % 2 == 1)) ^^
   ((x / 2 % 2 == 1) && (y / 2 % 2 == 1)) ^^
   ((x / 4 % 2 == 1) && (y / 4 % 2 == 1)) ^^
   ((x / 8 % 2 == 1) && (y / 8 % 2 == 1)) ^^
   ((x / 16 % 2 == 1) && (y / 16 % 2 == 1)) ^^
   ((x / 32 % 2 == 1) && (y / 32 % 2 == 1)))

theorem dot6Fast_eq (x y : Nat) : dot6Fast x y = dot6 x y := by
  have hb : ∀ (z k : Nat), k < 11 → ((z / pow2_11 k) % 2 == 1) = z.testBit k := fun z k hk =>
    bitF_eq_testBit z k hk
  unfold dot6Fast dot6 dot vec6
  rw [finRange6_eq]
  simp only [lx, Bool.xor_false]
  have h0 : (x % 2 == 1) = x.testBit 0 := by simpa [pow2_11] using hb x 0 (by decide)
  have h0y : (y % 2 == 1) = y.testBit 0 := by simpa [pow2_11] using hb y 0 (by decide)
  have h1 := hb x 1 (by decide); have h1y := hb y 1 (by decide)
  have h2 := hb x 2 (by decide); have h2y := hb y 2 (by decide)
  have h3 := hb x 3 (by decide); have h3y := hb y 3 (by decide)
  have h4 := hb x 4 (by decide); have h4y := hb y 4 (by decide)
  have h5 := hb x 5 (by decide); have h5y := hb y 5 (by decide)
  simp only [pow2_11] at h1 h1y h2 h2y h3 h3y h4 h4y h5 h5y
  rw [h0, h0y, h1, h1y, h2, h2y, h3, h3y, h4, h4y, h5, h5y]
  simp only [Bool.xor_assoc]

def dot5Fast (x y : Nat) : Bool :=
  (((x % 2 == 1) && (y % 2 == 1)) ^^
   ((x / 2 % 2 == 1) && (y / 2 % 2 == 1)) ^^
   ((x / 4 % 2 == 1) && (y / 4 % 2 == 1)) ^^
   ((x / 8 % 2 == 1) && (y / 8 % 2 == 1)) ^^
   ((x / 16 % 2 == 1) && (y / 16 % 2 == 1)))

theorem dot5Fast_eq (x y : Nat) : dot5Fast x y = dot5 x y := by
  have hb : ∀ (z k : Nat), k < 11 → ((z / pow2_11 k) % 2 == 1) = z.testBit k := fun z k hk =>
    bitF_eq_testBit z k hk
  unfold dot5Fast dot5 dot vec5
  rw [finRange5_eq]
  simp only [lx, Bool.xor_false]
  have h0 : (x % 2 == 1) = x.testBit 0 := by simpa [pow2_11] using hb x 0 (by decide)
  have h0y : (y % 2 == 1) = y.testBit 0 := by simpa [pow2_11] using hb y 0 (by decide)
  have h1 := hb x 1 (by decide); have h1y := hb y 1 (by decide)
  have h2 := hb x 2 (by decide); have h2y := hb y 2 (by decide)
  have h3 := hb x 3 (by decide); have h3y := hb y 3 (by decide)
  have h4 := hb x 4 (by decide); have h4y := hb y 4 (by decide)
  simp only [pow2_11] at h1 h1y h2 h2y h3 h3y h4 h4y
  rw [h0, h0y, h1, h1y, h2, h2y, h3, h3y, h4, h4y]
  simp only [Bool.xor_assoc]

theorem slice_P6_basis_eq_shift (a : Nat) (ha : a < 64) (j : Fin 6) (k : Fin 11) :
    slice (P 6) (vec6 a) (basisVec 6 j) k = (a * pow2_11 j.val).testBit k.val := by
  have hp : pow2_11 j.val = 2 ^ j.val := by
    match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  rw [hp, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, slice_P_basis]
  by_cases hc : j.val ≤ k.val ∧ k.val - j.val < 6
  · rw [dite_eq_left hc]; simp [vec6, hc.1]
  · rw [dite_eq_right hc]
    by_cases hjk : j.val ≤ k.val
    · have hge6 : 6 ≤ k.val - j.val := by omega
      have hp6 : 64 ≤ 2 ^ (k.val - j.val) := Nat.pow_le_pow_right (by decide : 0 < 2) hge6
      simp only [hjk, decide_true, Bool.true_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hp6)).symm
    · simp [hjk]

/-! ### 2. Full `S_3` automorphism group of `P 6` -/

def binom2 (n k : Nat) : Bool :=
  (k % 2 ≤ n % 2) && (k / 2 % 2 ≤ n / 2 % 2) && (k / 4 % 2 ≤ n / 4 % 2) && (k / 8 % 2 ≤ n / 8 % 2)

def rev6Vec (x : Fin 6 → Bool) : Fin 6 → Bool := fun i => x ⟨5 - i.val, by omega⟩
def rev11Vec (y : Fin 11 → Bool) : Fin 11 → Bool := fun k => y ⟨10 - k.val, by omega⟩

def sh6TVec (x : Fin 6 → Bool) : Fin 6 → Bool :=
  fun i => lx (List.finRange 6) (fun p => binom2 i.val p.val && x p)

def sh11Vec (y : Fin 11 → Bool) : Fin 11 → Bool :=
  fun k => lx (List.finRange 11) (fun m => binom2 m.val k.val && y m)

theorem IsScheme3_P6_rev {r : Nat} {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) :
    IsScheme3 (P 6) r (fun t => rev6Vec (u t)) (fun t => rev6Vec (v t)) (fun t => rev11Vec (w t)) := by
  intro i j k
  have h1 := h ⟨5 - i.val, by omega⟩ ⟨5 - j.val, by omega⟩ ⟨10 - k.val, by omega⟩
  unfold rev6Vec rev11Vec
  rw [h1]
  unfold P
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
  by_cases heq : i.val + j.val = k.val
  · have h2 : (5 - i.val) + (5 - j.val) = 10 - k.val := by omega
    simp [heq, h2]
  · have h2 : (5 - i.val) + (5 - j.val) ≠ 10 - k.val := by omega
    simp [heq, h2]

theorem P6_shift_tensor_inv_inner :
    ∀ (i j : Fin 6) (k : Fin 11),
      lx (List.finRange 6) (fun p =>
        lx (List.finRange 6) (fun q =>
          binom2 i.val p.val && binom2 j.val q.val && binom2 (p.val + q.val) k.val)) = P 6 i j k := by
  decide

theorem IsScheme3_P6_shift {r : Nat} {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) :
    IsScheme3 (P 6) r (fun t => sh6TVec (u t)) (fun t => sh6TVec (v t)) (fun t => sh11Vec (w t)) := by
  intro i j k
  unfold sh6TVec sh11Vec
  have hstep : ∀ t : Fin r,
      (lx (List.finRange 6) (fun p => binom2 i.val p.val && u t p) &&
       lx (List.finRange 6) (fun q => binom2 j.val q.val && v t q) &&
       lx (List.finRange 11) (fun m => binom2 m.val k.val && w t m)) =
      lx (List.finRange 6) (fun p =>
        lx (List.finRange 6) (fun q =>
          lx (List.finRange 11) (fun m =>
            binom2 i.val p.val && binom2 j.val q.val && binom2 m.val k.val && (u t p && v t q && w t m)))) := by
    intro t
    rw [lx_mul2 (List.finRange 6) (List.finRange 6)]
    rw [lx_and_right]
    apply lx_congr; intro p _
    rw [lx_and_right]
    apply lx_congr; intro q _
    rw [lx_and_left]
    apply lx_congr; intro m _
    cases binom2 i.val p.val <;> cases u t p <;> cases binom2 j.val q.val <;>
      cases v t q <;> cases binom2 m.val k.val <;> cases w t m <;> rfl
  rw [lx_congr (fun t _ => hstep t), lx_comm]
  have h1 : ∀ p : Fin 6,
      lx (List.finRange r) (fun t => lx (List.finRange 6) (fun q => lx (List.finRange 11) (fun m =>
        binom2 i.val p.val && binom2 j.val q.val && binom2 m.val k.val && (u t p && v t q && w t m)))) =
      lx (List.finRange 6) (fun q =>
        binom2 i.val p.val && binom2 j.val q.val && binom2 (p.val + q.val) k.val) := by
    intro p; rw [lx_comm]; apply lx_congr; intro q _; rw [lx_comm]
    have hinner : ∀ m : Fin 11,
        lx (List.finRange r) (fun t => binom2 i.val p.val && binom2 j.val q.val && binom2 m.val k.val && (u t p && v t q && w t m)) =
        (binom2 i.val p.val && binom2 j.val q.val && binom2 m.val k.val && P 6 p q m) := by
      intro m; rw [← lx_and_left, h p q m]
    rw [lx_congr (fun m _ => hinner m)]
    have hlt : p.val + q.val < 11 := by have := p.isLt; have := q.isLt; omega
    rw [lx_finRange_singleton ⟨p.val + q.val, hlt⟩]
    · simp [P]
    · intro m hm
      have hne : p.val + q.val ≠ m.val := fun e => hm (Fin.ext e.symm)
      simp [P, hne]
  rw [lx_congr (fun p _ => h1 p), P6_shift_tensor_inv_inner]

-- Nat-level S_3 actions on u (dual) and a (primal), matching rev6Vec and sh6TVec!
def rev6N (x : Nat) : Nat := mask6 (rev6Vec (vec6 x))
def sh6TN (x : Nat) : Nat := mask6 (sh6TVec (vec6 x))
def sh6AN (a : Nat) : Nat :=
  mask6 (fun k => lx (List.finRange 6) (fun i => binom2 i.val k.val && (vec6 a) i))

def s3U (g : Nat) (x : Nat) : Nat :=
  match g with
  | 0 => x
  | 1 => rev6N x
  | 2 => sh6TN x
  | 3 => rev6N (sh6TN x)
  | 4 => sh6TN (rev6N x)
  | _ => rev6N (sh6TN (rev6N x))

def s3A (g : Nat) (a : Nat) : Nat :=
  match g with
  | 0 => a
  | 1 => rev6N a
  | 2 => sh6AN a
  | 3 => sh6AN (rev6N a)
  | 4 => rev6N (sh6AN a)
  | _ => rev6N (sh6AN (rev6N a))

def s3ApplyU {r : Nat} (g : Nat) (u : Fin r → Fin 6 → Bool) : Fin r → Fin 6 → Bool :=
  match g with
  | 0 => u
  | 1 => fun t => rev6Vec (u t)
  | 2 => fun t => sh6TVec (u t)
  | 3 => fun t => rev6Vec (sh6TVec (u t))
  | 4 => fun t => sh6TVec (rev6Vec (u t))
  | _ => fun t => rev6Vec (sh6TVec (rev6Vec (u t)))

def s3ApplyW {r : Nat} (g : Nat) (w : Fin r → Fin 11 → Bool) : Fin r → Fin 11 → Bool :=
  match g with
  | 0 => w
  | 1 => fun t => rev11Vec (w t)
  | 2 => fun t => sh11Vec (w t)
  | 3 => fun t => rev11Vec (sh11Vec (w t))
  | 4 => fun t => sh11Vec (rev11Vec (w t))
  | _ => fun t => rev11Vec (sh11Vec (rev11Vec (w t)))

theorem IsScheme3_P6_s3 {r : Nat} {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) (g : Nat) :
    IsScheme3 (P 6) r (s3ApplyU g u) (s3ApplyU g v) (s3ApplyW g w) := by
  match g with
  | 0 => exact h
  | 1 => exact IsScheme3_P6_rev h
  | 2 => exact IsScheme3_P6_shift h
  | 3 => exact IsScheme3_P6_rev (IsScheme3_P6_shift h)
  | 4 => exact IsScheme3_P6_shift (IsScheme3_P6_rev h)
  | _ + 5 => exact IsScheme3_P6_rev (IsScheme3_P6_shift (IsScheme3_P6_rev h))

theorem mask6_s3ApplyU {r : Nat} (g : Nat) (u : Fin r → Fin 6 → Bool) (t : Fin r) :
    mask6 (s3ApplyU g u t) = s3U g (mask6 (u t)) := by
  have h1 : ∀ (v : Fin 6 → Bool), mask6 (rev6Vec v) = rev6N (mask6 v) := fun v => by
    unfold rev6N; rw [vec6_mask6]
  have h2 : ∀ (v : Fin 6 → Bool), mask6 (sh6TVec v) = sh6TN (mask6 v) := fun v => by
    unfold sh6TN; rw [vec6_mask6]
  match g with
  | 0 => rfl
  | 1 => exact h1 (u t)
  | 2 => exact h2 (u t)
  | 3 => simp only [s3ApplyU, s3U]; rw [h1, h2]
  | 4 => simp only [s3ApplyU, s3U]; rw [h2, h1]
  | _ + 5 => simp only [s3ApplyU, s3U]; rw [h1, h2, h1]

theorem dot6_rev6N (x a : Nat) : dot6 (rev6N x) a = dot6 x (rev6N a) := by
  unfold dot6 dot rev6N rev6Vec
  rw [vec6_mask6, vec6_mask6, finRange6_eq]
  simp only [lx, Bool.xor_false]
  -- Both sides are XOR of the same 6 terms in reverse order:
  have hc : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (b5 ^^ (b4 ^^ (b3 ^^ (b2 ^^ (b1 ^^ b0))))) = (b0 ^^ (b1 ^^ (b2 ^^ (b3 ^^ (b4 ^^ b5))))) := by decide
  exact hc _ _ _ _ _ _

theorem dot6_sh6TN (x a : Nat) : dot6 (sh6TN x) a = dot6 x (sh6AN a) := by
  unfold dot6 dot sh6TN sh6AN sh6TVec
  rw [vec6_mask6, vec6_mask6]
  have h1 : ∀ i : Fin 6,
      (lx (List.finRange 6) (fun p => binom2 i.val p.val && vec6 x p) && vec6 a i) =
      lx (List.finRange 6) (fun p => vec6 x p && (binom2 i.val p.val && vec6 a i)) := by
    intro i; rw [lx_and_right]; apply lx_congr; intro p _
    cases binom2 i.val p.val <;> cases vec6 x p <;> cases vec6 a i <;> rfl
  rw [lx_congr (fun i _ => h1 i), lx_comm]
  apply lx_congr; intro p _; rw [← lx_and_left]

theorem dot_s3_adj (g : Fin 6) (x a : Nat) :
    dot6 (s3U g.val x) a = dot6 x (s3A g.val a) := by
  match g with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => exact dot6_rev6N x a
  | ⟨2, _⟩ => exact dot6_sh6TN x a
  | ⟨3, _⟩ => simp only [s3U, s3A]; rw [dot6_rev6N, dot6_sh6TN]
  | ⟨4, _⟩ => simp only [s3U, s3A]; rw [dot6_sh6TN, dot6_rev6N]
  | ⟨5, _⟩ => simp only [s3U, s3A]; rw [dot6_rev6N, dot6_sh6TN, dot6_rev6N]

theorem dot_s3ApplyU {r : Nat} (g : Fin 6) (u : Fin r → Fin 6 → Bool) (t : Fin r) (a : Nat) :
    dot (s3ApplyU g.val u t) (vec6 a) = dot (u t) (vec6 (s3A g.val a)) := by
  have hm := mask6_s3ApplyU g.val u t
  have h1 : dot (s3ApplyU g.val u t) (vec6 a) = dot6 (s3U g.val (mask6 (u t))) a := by
    unfold dot6; rw [← hm, vec6_mask6]
  have h2 : dot (u t) (vec6 (s3A g.val a)) = dot6 (mask6 (u t)) (s3A g.val a) := by
    unfold dot6; rw [vec6_mask6]
  rw [h1, h2]
  exact dot_s3_adj g (mask6 (u t)) a

theorem s3U_in_orbit (u0 x : Nat) (hmem : (List.range 6).any (fun g => s3U g x == u0) = true) :
    ∃ g : Fin 6, s3U g.val x = u0 := by
  rw [List.any_eq_true] at hmem
  obtain ⟨g, hg, heq⟩ := hmem
  exact ⟨⟨g, List.mem_range.mp hg⟩, beq_iff_eq.mp heq⟩

/-! ### 3. 2D algebraic bound and fast 2D rank cut (`P6_2d_cut_of_check`) -/

def active2 {r : Nat} (u : Fin r → Fin 6 → Bool) (a b : Nat) : List (Fin r) :=
  (List.finRange r).filter (fun t => dot (u t) (vec6 a) || dot (u t) (vec6 b))

theorem P6_2d_parity {r : Nat} (u : Fin r → Fin 6 → Bool) (a b : Nat) :
    2 * (active2 u a b).length =
      (active u (vec6 a)).length + (active u (vec6 b)).length + (active u (vec6 (a ^^^ b))).length := by
  simp only [active2, active, length_filter_eq_sumList, ← sumList_add]
  have h2 : ∀ l : List (Fin r), ∀ f : Fin r → Nat, 2 * sumList l f = sumList l (fun t => 2 * f t) := by
    intro l f; induction l with
    | nil => simp [sumList]
    | cons x xs ih => simp only [sumList]; omega
  rw [h2]
  apply sumList_congr; intro t _
  have hxor : dot (u t) (vec6 (a ^^^ b)) = (dot (u t) (vec6 a) ^^ dot (u t) (vec6 b)) := by
    have := dot6_xor_right (mask6 (u t)) a b
    unfold dot6 at this; rwa [vec6_mask6] at this
  rw [hxor]
  cases dot (u t) (vec6 a) <;> cases dot (u t) (vec6 b) <;> rfl

theorem P6_2d_alg {r : Nat} (u : Fin r → Fin 6 → Bool) (a b : Nat) (la lb lc : Nat)
    (ha : la ≤ (active u (vec6 a)).length)
    (hb : lb ≤ (active u (vec6 b)).length)
    (hc : lc ≤ (active u (vec6 (a ^^^ b))).length) :
    (la + lb + lc + 1) / 2 ≤ (active2 u a b).length := by
  have hp := P6_2d_parity u a b; omega

def pickVal2D (a b : Nat) (pk : Bool × Nat) : Nat :=
  (if pk.1 then b else a) * pow2_11 pk.2

def check2D (a b d : Nat) (picks : List (Bool × Nat)) (R : List Nat) : Bool :=
  (0 < a) && (a < 64) && (0 < b) && (b < 64) &&
  (picks.length == d) && (R.length == d) &&
  picks.all (fun pk => pk.2 < 6) &&
  (List.range d).all (fun i =>
    (List.range d).all (fun j =>
      dot11Fast (pickVal2D a b (picks.getD i (false, 0))) (R.getD j 0) == (i == j)))

theorem P6_2d_cut_of_check {r : Nat} {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) (a b d : Nat) (picks : List (Bool × Nat)) (R : List Nat)
    (hchk : check2D a b d picks R = true) :
    d ≤ (active2 u a b).length := by
  simp only [check2D, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨ha0, ha64⟩, hb0⟩, hb64⟩, hpl⟩, hrl⟩, hpk6⟩, hmat⟩ := hchk
  have hpk_lt : ∀ l : Fin d, (picks.getD l.val (false, 0)).2 < 6 := by
    intro l
    have hlt : l.val < picks.length := by omega
    have hget : picks.getD l.val (false, 0) = picks[l.val]'hlt := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget]; exact hpk6 _ (List.getElem_mem hlt)
  let N : Fin d → Fin r → Bool := fun l t =>
    dot (u t) (vec6 (if (picks.getD l.val (false, 0)).1 then b else a)) &&
      dot (v t) (basisVec 6 ⟨(picks.getD l.val (false, 0)).2, hpk_lt l⟩)
  let Y : Fin d → Fin 11 → Bool := fun l k =>
    slice (P 6) (vec6 (if (picks.getD l.val (false, 0)).1 then b else a))
      (basisVec 6 ⟨(picks.getD l.val (false, 0)).2, hpk_lt l⟩) k
  refine rank_le (active2 u a b) w N Y ?_ ?_
  · intro l k
    simp only [Y, N, active2]
    rw [slice_scheme h, ← lx_filter]
    apply lx_congr; intro t _
    cases (picks.getD l.val (false, 0)).1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      (cases dot (u t) (vec6 a) <;> cases dot (u t) (vec6 b) <;>
       cases dot (v t) (basisVec 6 ⟨(picks.getD l.val (false, 0)).2, hpk_lt l⟩) <;> cases w t k <;> rfl)
  · intro c ⟨l0, hl0⟩
    refine Classical.byContradiction (fun hno => ?_)
    have hallz : ∀ k : Fin 11, lx (List.finRange d) (fun l => c l && Y l k) = false := by
      intro k
      cases hv : lx (List.finRange d) (fun l => c l && Y l k)
      · rfl
      · exact absurd ⟨k, hv⟩ hno
    let rvec : Fin 11 → Bool := vec11 (R.getD l0.val 0)
    have hzero : lx (List.finRange 11) (fun k => rvec k && lx (List.finRange d) (fun l => c l && Y l k)) = false := by
      rw [lx_congr (g := fun _ => false), lx_false]; intro k _; rw [hallz k, Bool.and_false]
    have hval : lx (List.finRange 11) (fun k => rvec k && lx (List.finRange d) (fun l => c l && Y l k)) = c l0 := by
      have st1 : ∀ k : Fin 11, (rvec k && lx (List.finRange d) (fun l => c l && Y l k)) =
          lx (List.finRange d) (fun l => c l && (Y l k && rvec k)) := by
        intro k; rw [lx_and_left]; apply lx_congr; intro l _
        cases rvec k <;> cases c l <;> cases Y l k <;> rfl
      rw [lx_congr (fun k _ => st1 k), lx_comm]
      have st2 : ∀ l : Fin d, lx (List.finRange 11) (fun k => c l && (Y l k && rvec k)) = (c l && decide (l = l0)) := by
        intro l; rw [← lx_and_left]; congr 1
        have hYeq : ∀ k : Fin 11, Y l k = vec11 (pickVal2D a b (picks.getD l.val (false, 0))) k := by
          intro k
          simp only [Y, vec11, pickVal2D]
          have hlt64 : (if (picks.getD l.val (false, 0)).1 then b else a) < 64 := by split <;> omega
          exact slice_P6_basis_eq_shift _ hlt64 _ k
        have hd : lx (List.finRange 11) (fun k => Y l k && rvec k) =
            dot11Fast (pickVal2D a b (picks.getD l.val (false, 0))) (R.getD l0.val 0) := by
          rw [dot11Fast_eq]; unfold dot; apply lx_congr; intro k _; rw [hYeq k]
        rw [hd]
        have hm := hmat l.val (List.mem_range.mpr l.isLt) l0.val (List.mem_range.mpr l0.isLt)
        rw [hm]
        by_cases he : l = l0
        · subst he; simp
        · have hne : l.val ≠ l0.val := fun e => he (Fin.ext e)
          simp [he, hne]
      rw [lx_congr (fun l _ => st2 l), lx_finRange_singleton l0]
      · simp
      · intro l hl; simp [hl]
    rw [hval, hl0] at hzero; exact Bool.noConfusion hzero

/-! ### 4. Pre-verified 63x5 annihilator table `ann63` and fast `k = 3` checker -/

def ann63Arr : List (List Nat) :=
  [ [0,0,0,0,0]
  , [64,128,256,512,1024]
  , [1,128,256,512,1024]
  , [127,128,256,512,1024]
  , [1,2,256,512,1024]
  , [85,170,256,512,1024]
  , [1,254,256,512,1024]
  , [109,182,256,512,1024]
  , [1,2,4,512,1024]
  , [73,146,292,512,1024]
  , [1,170,340,512,1024]
  , [233,314,116,512,1024]
  , [1,2,508,512,1024]
  , [185,370,92,512,1024]
  , [1,218,364,512,1024]
  , [409,170,204,512,1024]
  , [1,2,4,8,1024]
  , [273,546,68,136,1024]
  , [1,146,292,584,1024]
  , [401,690,356,712,1024]
  , [1,2,340,680,1024]
  , [81,162,276,552,1024]
  , [1,466,628,232,1024]
  , [209,370,564,104,1024]
  , [1,2,4,1016,1024]
  , [753,482,964,376,1024]
  , [1,370,740,184,1024]
  , [113,146,292,568,1024]
  , [1,2,436,728,1024]
  , [177,354,628,88,1024]
  , [1,818,340,408,1024]
  , [561,594,660,792,1024]
  , [1,2,4,8,16]
  , [1057,66,132,264,528]
  , [1,546,1092,136,272]
  , [1569,610,1220,392,784]
  , [1,2,292,584,1168]
  , [1313,578,420,840,1680]
  , [1,802,1380,712,1424]
  , [1825,354,1508,968,1936]
  , [1,2,4,680,1360]
  , [1697,1346,644,936,1872]
  , [1,162,324,552,1104]
  , [1185,1506,964,808,1616]
  , [1,2,932,1256,464]
  , [1953,1858,292,1512,976]
  , [1,418,740,1128,208]
  , [1441,1762,100,1384,720]
  , [1,2,4,8,2032]
  , [993,1986,1924,1800,1520]
  , [1,1506,964,1928,752]
  , [481,546,1092,136,240]
  , [1,2,740,1480,368]
  , [1761,1474,1380,712,880]
  , [1,226,292,584,1136]
  , [1249,1314,1700,1352,1648]
  , [1,2,4,872,1456]
  , [1889,1730,1412,1128,1968]
  , [1,354,708,1256,176]
  , [1377,1954,1860,1000,688]
  , [1,2,1636,680,816]
  , [609,1218,996,1448,304]
  , [1,1122,1188,1320,1584]
  , [97,162,292,552,1072] ]

def ann63 (a q : Nat) : Nat := (ann63Arr.getD a []).getD q 0

theorem ann63_orth_fast :
    (List.range 63).all (fun i =>
      let a := i + 1
      (List.range 5).all (fun q =>
        let y := ann63 a q
        (List.range 6).all (fun j =>
          !dot11Fast y (a * pow2_11 j)))) = true := by
  decide

theorem ann63_orth (a : Nat) (ha0 : 0 < a) (ha64 : a < 64) (q : Fin 5) (j : Fin 6) :
    dot (vec11 (ann63 a q.val)) (slice (P 6) (vec6 a) (basisVec 6 j)) = false := by
  have h1 := List.all_eq_true.mp ann63_orth_fast (a - 1) (List.mem_range.mpr (by omega))
  have hae : a - 1 + 1 = a := by omega
  simp only [hae] at h1
  have h2 := List.all_eq_true.mp h1 q.val (List.mem_range.mpr q.isLt)
  have h3 := List.all_eq_true.mp h2 j.val (List.mem_range.mpr j.isLt)
  have h4 : dot11Fast (ann63 a q.val) (a * pow2_11 j.val) = false := by simpa using h3
  rw [dot11Fast_eq] at h4
  rw [← h4]; unfold dot; apply lx_congr; intro k _
  rw [slice_P6_basis_eq_shift a ha64 j k]; rfl

def pick3N (a1 a2 a3 s : Nat) : Nat :=
  match s with
  | 0 => a1
  | 1 => a2
  | _ => a3

def xorDot11Col (yinv_k : Nat) (Y : List Nat) (q : Nat) : Bool :=
  (((yinv_k % 2 == 1) && bitF (Y.getD 0 0) q) ^^
   ((yinv_k / 2 % 2 == 1) && bitF (Y.getD 1 0) q) ^^
   ((yinv_k / 4 % 2 == 1) && bitF (Y.getD 2 0) q) ^^
   ((yinv_k / 8 % 2 == 1) && bitF (Y.getD 3 0) q) ^^
   ((yinv_k / 16 % 2 == 1) && bitF (Y.getD 4 0) q) ^^
   ((yinv_k / 32 % 2 == 1) && bitF (Y.getD 5 0) q) ^^
   ((yinv_k / 64 % 2 == 1) && bitF (Y.getD 6 0) q) ^^
   ((yinv_k / 128 % 2 == 1) && bitF (Y.getD 7 0) q) ^^
   ((yinv_k / 256 % 2 == 1) && bitF (Y.getD 8 0) q) ^^
   ((yinv_k / 512 % 2 == 1) && bitF (Y.getD 9 0) q) ^^
   ((yinv_k / 1024 % 2 == 1) && bitF (Y.getD 10 0) q))

theorem xorDot11Col_eq (yinv_k : Nat) (Y : List Nat) (q : Fin 11) :
    xorDot11Col yinv_k Y q.val =
      lx (List.finRange 11) (fun p => vec11 yinv_k p && vec11 (Y.getD p.val 0) q) := by
  have hb : ∀ (z k : Nat), k < 11 → ((z / pow2_11 k) % 2 == 1) = z.testBit k := fun z k hk =>
    bitF_eq_testBit z k hk
  unfold xorDot11Col vec11
  rw [finRange11_eq]
  simp only [lx, Bool.xor_false, bitF_eq_testBit _ q.val q.isLt]
  have h0 : (yinv_k % 2 == 1) = yinv_k.testBit 0 := by simpa [pow2_11] using hb yinv_k 0 (by decide)
  have h1 := hb yinv_k 1 (by decide); have h2 := hb yinv_k 2 (by decide)
  have h3 := hb yinv_k 3 (by decide); have h4 := hb yinv_k 4 (by decide)
  have h5 := hb yinv_k 5 (by decide); have h6 := hb yinv_k 6 (by decide)
  have h7 := hb yinv_k 7 (by decide); have h8 := hb yinv_k 8 (by decide)
  have h9 := hb yinv_k 9 (by decide); have h10 := hb yinv_k 10 (by decide)
  simp only [pow2_11] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  simp only [Bool.xor_assoc]

def checkK3 (a1 a2 a3 : Nat) (sel : List (Nat × Nat)) (Yinv : List Nat) : Bool :=
  (0 < a1) && (a1 < 64) && (0 < a2) && (a2 < 64) && (0 < a3) && (a3 < 64) &&
  (sel.length == 11) && (Yinv.length == 11) &&
  sel.all (fun sq => sq.1 < 3 && sq.2 < 5) &&
  let Y := sel.map (fun sq => ann63 (pick3N a1 a2 a3 sq.1) sq.2)
  (List.range 11).all (fun k =>
    let yk := Yinv.getD k 0
    (List.range 11).all (fun q => xorDot11Col yk Y q == (k == q)))

def k3Term (u : Fin 6 → Bool) (a1 a2 a3 : Nat) : Nat :=
  let p1 := dot u (vec6 a1)
  let p2 := dot u (vec6 a2)
  let p3 := dot u (vec6 a3)
  (if p1 then 1 else 0) + (if p2 then 1 else 0) + (if p3 then 1 else 0) -
    (if p1 && p2 && p3 then 1 else 0)

theorem pick3_eq_pick3N (a1 a2 a3 : Nat) (s : Fin 3) : pick3 a1 a2 a3 s = pick3N a1 a2 a3 s.val := by
  match s with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

theorem pick3N_bounds (a1 a2 a3 s : Nat) (hs : s < 3)
    (h1 : 0 < a1 ∧ a1 < 64) (h2 : 0 < a2 ∧ a2 < 64) (h3 : 0 < a3 ∧ a3 < 64) :
    0 < pick3N a1 a2 a3 s ∧ pick3N a1 a2 a3 s < 64 := by
  match s, hs with
  | 0, _ => exact h1
  | 1, _ => exact h2
  | 2, _ => exact h3

theorem P6_k3_cut_of_check {r : Nat} {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) (a1 a2 a3 : Nat) (sel : List (Nat × Nat)) (Yinv : List Nat)
    (hchk : checkK3 a1 a2 a3 sel Yinv = true) :
    18 ≤ sumList (List.finRange r) (fun t => k3Term (u t) a1 a2 a3) := by
  simp only [checkK3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1_0, ha1_64⟩, ha2_0⟩, ha2_64⟩, ha3_0⟩, ha3_64⟩, hsel_l⟩, hyinv_l⟩, hsel_b⟩, hmat⟩ := hchk
  let YL := sel.map (fun sq => ann63 (pick3N a1 a2 a3 sq.1) sq.2)
  have hsq : ∀ p : Fin 11, (sel.getD p.val (0, 0)).1 < 3 ∧ (sel.getD p.val (0, 0)).2 < 5 := by
    intro p
    have hlt : p.val < sel.length := by omega
    have hget : sel.getD p.val (0, 0) = sel[p.val]'hlt := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget]; exact hsel_b _ (List.getElem_mem hlt)
  let Yfn : Fin 11 → Fin 11 → Bool := fun p => vec11 (YL.getD p.val 0)
  let srcfn : Fin 11 → Fin 3 := fun p => ⟨(sel.getD p.val (0, 0)).1, (hsq p).1⟩
  let Yinvfn : Fin 11 → Fin 11 → Bool := fun k => vec11 (Yinv.getD k.val 0)
  refine P6_k3_cut h a1 a2 a3 ⟨ha1_0, ha1_64⟩ ⟨ha2_0, ha2_64⟩ ⟨ha3_0, ha3_64⟩ Yfn srcfn Yinvfn ?_ ?_
  · intro p j
    have hlt : p.val < sel.length := by omega
    have hYL : YL.getD p.val 0 = ann63 (pick3N a1 a2 a3 (sel.getD p.val (0, 0)).1) (sel.getD p.val (0, 0)).2 := by
      simp [YL, List.getD_eq_getElem?_getD, hlt]
    have hp3 : pick3 a1 a2 a3 (srcfn p) = pick3N a1 a2 a3 (sel.getD p.val (0, 0)).1 :=
      pick3_eq_pick3N a1 a2 a3 (srcfn p)
    have hab := pick3N_bounds a1 a2 a3 (sel.getD p.val (0, 0)).1 (hsq p).1 ⟨ha1_0, ha1_64⟩ ⟨ha2_0, ha2_64⟩ ⟨ha3_0, ha3_64⟩
    simp only [Yfn, hYL, hp3]
    exact ann63_orth _ hab.1 hab.2 ⟨(sel.getD p.val (0, 0)).2, (hsq p).2⟩ j
  · intro k q
    have hx := xorDot11Col_eq (Yinv.getD k.val 0) YL q
    change lx (List.finRange 11) (fun p => vec11 (Yinv.getD k.val 0) p && vec11 (YL.getD p.val 0) q) = decide (k = q)
    rw [← hx]
    have hm := hmat k.val (List.mem_range.mpr k.isLt) q.val (List.mem_range.mpr q.isLt)
    rw [hm]
    by_cases he : k = q
    · subst he; simp
    · have hne : k.val ≠ q.val := fun e => he (Fin.ext e)
      simp [he, hne]

/-! ### 5. `S_3` transport of 2D and k=3 cuts -/

theorem P6_2d_cut_s3 {r : Nat} (a b d : Nat)
    (hbase : ∀ (u v : Fin r → Fin 6 → Bool) (w : Fin r → Fin 11 → Bool),
      IsScheme3 (P 6) r u v w → d ≤ (active2 u a b).length)
    (g : Fin 6) {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) :
    d ≤ (active2 u (s3A g.val a) (s3A g.val b)).length := by
  have h1 := hbase _ _ _ (IsScheme3_P6_s3 h g.val)
  have heq : active2 (s3ApplyU g.val u) a b = active2 u (s3A g.val a) (s3A g.val b) := by
    unfold active2
    apply List.filter_congr; intro t _
    rw [dot_s3ApplyU g u t a, dot_s3ApplyU g u t b]
  rwa [heq] at h1

theorem P6_k3_cut_s3 {r : Nat} (a1 a2 a3 : Nat)
    (hbase : ∀ (u v : Fin r → Fin 6 → Bool) (w : Fin r → Fin 11 → Bool),
      IsScheme3 (P 6) r u v w → 18 ≤ sumList (List.finRange r) (fun t => k3Term (u t) a1 a2 a3))
    (g : Fin 6) {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) :
    18 ≤ sumList (List.finRange r) (fun t => k3Term (u t) (s3A g.val a1) (s3A g.val a2) (s3A g.val a3)) := by
  have h1 := hbase _ _ _ (IsScheme3_P6_s3 h g.val)
  have heq : sumList (List.finRange r) (fun t => k3Term (s3ApplyU g.val u t) a1 a2 a3) =
      sumList (List.finRange r) (fun t => k3Term (u t) (s3A g.val a1) (s3A g.val a2) (s3A g.val a3)) := by
    apply sumList_congr; intro t _
    unfold k3Term
    rw [dot_s3ApplyU g u t a1, dot_s3ApplyU g u t a2, dot_s3ApplyU g u t a3]
  rwa [heq] at h1

/-! ### 6. Projection to 5D coset space `ker(u0)` (`proj5` & `comb5`) -/

def proj5 (b0 b1 b2 b3 b4 x : Nat) : Nat :=
  (if dot6Fast x b0 then 1 else 0) +
  (if dot6Fast x b1 then 2 else 0) +
  (if dot6Fast x b2 then 4 else 0) +
  (if dot6Fast x b3 then 8 else 0) +
  (if dot6Fast x b4 then 16 else 0)

def comb5 (b0 b1 b2 b3 b4 c : Nat) : Nat :=
  (if bitF c 0 then b0 else 0) ^^^
  (if bitF c 1 then b1 else 0) ^^^
  (if bitF c 2 then b2 else 0) ^^^
  (if bitF c 3 then b3 else 0) ^^^
  (if bitF c 4 then b4 else 0)

theorem proj5_zero (b0 b1 b2 b3 b4 : Nat) : proj5 b0 b1 b2 b3 b4 0 = 0 := by
  unfold proj5 dot6Fast; simp

theorem proj5_lt32 (b0 b1 b2 b3 b4 x : Nat) : proj5 b0 b1 b2 b3 b4 x < 32 := by
  unfold proj5
  cases dot6Fast x b0 <;> cases dot6Fast x b1 <;> cases dot6Fast x b2 <;>
    cases dot6Fast x b3 <;> cases dot6Fast x b4 <;> decide

theorem proj5_testBit (b0 b1 b2 b3 b4 x : Nat) :
    (proj5 b0 b1 b2 b3 b4 x).testBit 0 = dot6Fast x b0 ∧
    (proj5 b0 b1 b2 b3 b4 x).testBit 1 = dot6Fast x b1 ∧
    (proj5 b0 b1 b2 b3 b4 x).testBit 2 = dot6Fast x b2 ∧
    (proj5 b0 b1 b2 b3 b4 x).testBit 3 = dot6Fast x b3 ∧
    (proj5 b0 b1 b2 b3 b4 x).testBit 4 = dot6Fast x b4 := by
  unfold proj5
  cases dot6Fast x b0 <;> cases dot6Fast x b1 <;> cases dot6Fast x b2 <;>
    cases dot6Fast x b3 <;> cases dot6Fast x b4 <;> decide

theorem dot6_zero_right (x : Nat) : dot6 x 0 = false := by
  unfold dot6 dot vec6; rw [lx_congr (g := fun _ => false), lx_false]; intro i _; simp

theorem dot6_comb5 (b0 b1 b2 b3 b4 x c : Nat) :
    dot6 x (comb5 b0 b1 b2 b3 b4 c) = dot5Fast (proj5 b0 b1 b2 b3 b4 x) c := by
  rw [dot5Fast_eq]
  unfold comb5
  simp only [dot6_xor_right]
  have hbit := proj5_testBit b0 b1 b2 b3 b4 x
  have hc0 : bitF c 0 = c.testBit 0 := bitF_eq_testBit c 0 (by decide)
  have hc1 : bitF c 1 = c.testBit 1 := bitF_eq_testBit c 1 (by decide)
  have hc2 : bitF c 2 = c.testBit 2 := bitF_eq_testBit c 2 (by decide)
  have hc3 : bitF c 3 = c.testBit 3 := bitF_eq_testBit c 3 (by decide)
  have hc4 : bitF c 4 = c.testBit 4 := bitF_eq_testBit c 4 (by decide)
  rw [hc0, hc1, hc2, hc3, hc4]
  have h5 : dot5 (proj5 b0 b1 b2 b3 b4 x) c =
      (((proj5 b0 b1 b2 b3 b4 x).testBit 0 && c.testBit 0) ^^
       (((proj5 b0 b1 b2 b3 b4 x).testBit 1 && c.testBit 1) ^^
        (((proj5 b0 b1 b2 b3 b4 x).testBit 2 && c.testBit 2) ^^
         (((proj5 b0 b1 b2 b3 b4 x).testBit 3 && c.testBit 3) ^^
          ((proj5 b0 b1 b2 b3 b4 x).testBit 4 && c.testBit 4))))) := by
    unfold dot5 dot vec5; rw [finRange5_eq]; simp only [lx, Bool.xor_false]
  rw [h5, hbit.1, hbit.2.1, hbit.2.2.1, hbit.2.2.2.1, hbit.2.2.2.2]
  simp only [dot6Fast_eq]
  have hf : ∀ (cond : Bool) (b : Nat), dot6 x (if cond then b else 0) = (dot6 x b && cond) := by
    intro cond b; cases cond <;> simp [dot6_zero_right]
  rw [hf, hf, hf, hf, hf]
  simp only [Bool.xor_assoc]

/-! ### 7. Generic pure-`Nat` Farkas B&B tree verifier -/

inductive FTree
  | leaf (D : Nat) (ys : List (Nat × Nat))
  | branch (varIdx : Nat) (split : Nat) (left : FTree) (right : FTree)

def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setAt xs i v

theorem getD_setAt_eq : ∀ (l : List Nat) (i v : Nat), i < l.length → (setAt l i v).getD i 0 = v
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by simp [setAt]
  | _ :: xs, i + 1, v, h => by simp only [setAt, List.getD_cons_succ]; exact getD_setAt_eq xs i v (by simpa using h)

theorem getD_setAt_ne : ∀ (l : List Nat) (i j v : Nat), j ≠ i → (setAt l i v).getD j 0 = l.getD j 0
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => by simp [setAt]
  | _ :: _, _ + 1, 0, _, _ => by simp [setAt]
  | _ :: xs, i + 1, j + 1, v, h => by
    simp only [setAt, List.getD_cons_succ]
    exact getD_setAt_ne xs i j v (by omega)

theorem length_setAt : ∀ (l : List Nat) (i v : Nat), (setAt l i v).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, v => by simp [setAt, length_setAt xs i v]

def getChunk {α : Type} (cs : List (List α)) (sz i : Nat) (d : α) : α :=
  (cs.getD (i / sz) []).getD (i % sz) d

def addScaled : List Nat → Nat → List Nat → List Nat
  | [], _, _ => []
  | a :: as, _, [] => a :: as
  | a :: as, w, b :: bs => (a + w * b) :: addScaled as w bs

theorem length_addScaled : ∀ (as bs : List Nat) (w : Nat), (addScaled as w bs).length = as.length
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: as, _ :: bs, w => by simp [addScaled, length_addScaled as bs w]

theorem getD_addScaled : ∀ (as bs : List Nat) (w j : Nat), j < as.length →
    (addScaled as w bs).getD j 0 = as.getD j 0 + w * bs.getD j 0
  | [], _, _, _, h => by simp at h
  | a :: _, [], _, 0, _ => by simp [addScaled]
  | _ :: as, [], w, j + 1, h => by
    simp only [addScaled, List.getD_cons_succ, List.getD_nil, Nat.mul_zero, Nat.add_zero]
  | a :: _, b :: _, w, 0, _ => by simp [addScaled]
  | _ :: as, _ :: bs, w, j + 1, h => by
    simp only [addScaled, List.getD_cons_succ]
    exact getD_addScaled as bs w j (by simpa using h)

def accumCols (rowCols : List (List (Nat × List Nat))) (nv : Nat) : List (Nat × Nat) → List Nat
  | [] => List.replicate nv 0
  | rw :: rest => addScaled (accumCols rowCols nv rest) rw.2 (getChunk rowCols 32 rw.1 (0, [])).2

theorem length_accumCols (rowCols : List (List (Nat × List Nat))) (nv : Nat) :
    ∀ ys : List (Nat × Nat), (accumCols rowCols nv ys).length = nv
  | [] => by simp [accumCols]
  | rw :: rest => by rw [accumCols, length_addScaled, length_accumCols rowCols nv rest]

def colVal (rowCols : List (List (Nat × List Nat))) (ys : List (Nat × Nat)) (j : Nat) : Nat :=
  sumList ys (fun rw => rw.2 * ((getChunk rowCols 32 rw.1 (0, [])).2.getD j 0))

theorem getD_accumCols (rowCols : List (List (Nat × List Nat))) (nv : Nat) :
    ∀ (ys : List (Nat × Nat)) (j : Nat), j < nv →
      (accumCols rowCols nv ys).getD j 0 = colVal rowCols ys j
  | [], j, hj => by simp [accumCols, colVal, sumList, List.getD_eq_getElem?_getD, hj]
  | rw :: rest, j, hj => by
    unfold accumCols colVal
    rw [getD_addScaled _ _ _ j (by rw [length_accumCols]; exact hj),
        getD_accumCols rowCols nv rest j hj]
    unfold colVal; simp only [sumList]; omega

def checkLeaf (nv sLim nr : Nat) (rowCols : List (List (Nat × List Nat)))
    (lo hi : List Nat) (D : Nat) (ys : List (Nat × Nat)) : Bool :=
  ys.all (fun rw => rw.1 < nr) &&
  let cols := accumCols rowCols nv ys
  let rhsBase := sumList ys (fun rw => rw.2 * (getChunk rowCols 32 rw.1 (0, [])).1)
  let lhs := D * sLim + sumList (List.range nv) (fun j =>
    let cj := cols.getD j 0
    if D < cj then (cj - D) * hi.getD j 0 else 0)
  let rhs := rhsBase + sumList (List.range nv) (fun j =>
    let cj := cols.getD j 0
    if cj ≤ D then (D - cj) * lo.getD j 0 else 0)
  lhs < rhs

def checkTree (nv sLim nr : Nat) (rowCols : List (List (Nat × List Nat)))
    (lo hi : List Nat) : FTree → Bool
  | FTree.leaf D ys => checkLeaf nv sLim nr rowCols lo hi D ys
  | FTree.branch j sp l r =>
    (j < nv) &&
    checkTree nv sLim nr rowCols lo (setAt hi j sp) l &&
    checkTree nv sLim nr rowCols (setAt lo j (sp + 1)) hi r

theorem sumList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    c * sumList l f = sumList l (fun x => c * f x) := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, Nat.mul_add, ih]

theorem sumList_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    sumList l f * c = sumList l (fun x => f x * c) := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, Nat.add_mul, ih]

theorem checkLeaf_unsat (nv sLim nr : Nat) (rowCols : List (List (Nat × List Nat)))
    (x : Nat → Nat) (lo hi : List Nat) (D : Nat) (ys : List (Nat × Nat))
    (hsum : sumList (List.range nv) x ≤ sLim)
    (hbounds : ∀ j, j < nv → lo.getD j 0 ≤ x j ∧ x j ≤ hi.getD j 0)
    (hrows : ∀ r, r < nr →
      (getChunk rowCols 32 r (0, [])).1 ≤ sumList (List.range nv) (fun j => (getChunk rowCols 32 r (0, [])).2.getD j 0 * x j))
    (hchk : checkLeaf nv sLim nr rowCols lo hi D ys = true) : False := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hys_lt, hstrict⟩ := hchk
  have hcols_l : sumList (List.range nv) (fun j =>
      if D < (accumCols rowCols nv ys).getD j 0 then ((accumCols rowCols nv ys).getD j 0 - D) * hi.getD j 0 else 0) =
      sumList (List.range nv) (fun j => if D < colVal rowCols ys j then (colVal rowCols ys j - D) * hi.getD j 0 else 0) := by
    apply sumList_congr; intro j hj; rw [getD_accumCols rowCols nv ys j (List.mem_range.mp hj)]
  have hcols_r : sumList (List.range nv) (fun j =>
      if (accumCols rowCols nv ys).getD j 0 ≤ D then (D - (accumCols rowCols nv ys).getD j 0) * lo.getD j 0 else 0) =
      sumList (List.range nv) (fun j => if colVal rowCols ys j ≤ D then (D - colVal rowCols ys j) * lo.getD j 0 else 0) := by
    apply sumList_congr; intro j hj; rw [getD_accumCols rowCols nv ys j (List.mem_range.mp hj)]
  rw [hcols_l, hcols_r] at hstrict
  have h1 : sumList ys (fun rw => rw.2 * (getChunk rowCols 32 rw.1 (0, [])).1) ≤
      sumList (List.range nv) (fun j => colVal rowCols ys j * x j) := by
    have hstep : sumList ys (fun rw => rw.2 * (getChunk rowCols 32 rw.1 (0, [])).1) ≤
        sumList ys (fun rw => rw.2 * sumList (List.range nv) (fun j => (getChunk rowCols 32 rw.1 (0, [])).2.getD j 0 * x j)) := by
      apply sumList_le; intro rw hrw
      exact Nat.mul_le_mul_left rw.2 (hrows rw.1 (hys_lt rw hrw))
    have hsw : sumList ys (fun rw => rw.2 * sumList (List.range nv) (fun j => (getChunk rowCols 32 rw.1 (0, [])).2.getD j 0 * x j)) =
        sumList (List.range nv) (fun j => colVal rowCols ys j * x j) := by
      have ha : sumList ys (fun rw => rw.2 * sumList (List.range nv) (fun j => (getChunk rowCols 32 rw.1 (0, [])).2.getD j 0 * x j)) =
          sumList ys (fun rw => sumList (List.range nv) (fun j => (rw.2 * (getChunk rowCols 32 rw.1 (0, [])).2.getD j 0) * x j)) := by
        apply sumList_congr; intro rw _
        rw [sumList_mul_left]; apply sumList_congr; intro j _; rw [Nat.mul_assoc]
      rw [ha, sumList_comm]
      apply sumList_congr; intro j _
      unfold colVal; rw [sumList_mul_right]
    omega
  have h2 : sumList (List.range nv) (fun j => colVal rowCols ys j * x j) +
      sumList (List.range nv) (fun j => if colVal rowCols ys j ≤ D then (D - colVal rowCols ys j) * lo.getD j 0 else 0) ≤
      D * sumList (List.range nv) x +
      sumList (List.range nv) (fun j => if D < colVal rowCols ys j then (colVal rowCols ys j - D) * hi.getD j 0 else 0) := by
    rw [sumList_mul_left, ← sumList_add, ← sumList_add]
    apply sumList_le; intro j hj
    have hjlt : j < nv := List.mem_range.mp hj
    have ⟨hlo, hhi⟩ := hbounds j hjlt
    let cj := colVal rowCols ys j
    change cj * x j + (if cj ≤ D then (D - cj) * lo.getD j 0 else 0) ≤
      D * x j + (if D < cj then (cj - D) * hi.getD j 0 else 0)
    by_cases hle : cj ≤ D
    · have hnot : ¬ (D < cj) := by omega
      simp only [hle, hnot, ↓reduceIte]
      have hmul : (D - cj) * lo.getD j 0 ≤ (D - cj) * x j := Nat.mul_le_mul_left _ hlo
      have hadd : cj * x j + (D - cj) * x j = D * x j := by rw [← Nat.add_mul]; congr 1; omega
      omega
    · have hgt : D < cj := by omega
      simp only [hle, hgt, ↓reduceIte]
      have hmul : (cj - D) * x j ≤ (cj - D) * hi.getD j 0 := Nat.mul_le_mul_left _ hhi
      have hadd : D * x j + (cj - D) * x j = cj * x j := by rw [← Nat.add_mul]; congr 1; omega
      omega
  have h3 : D * sumList (List.range nv) x ≤ D * sLim := Nat.mul_le_mul_left D hsum
  omega

theorem checkTree_unsat (nv sLim nr : Nat) (rowCols : List (List (Nat × List Nat))) (x : Nat → Nat)
    (hsum : sumList (List.range nv) x ≤ sLim)
    (hrows : ∀ r, r < nr →
      (getChunk rowCols 32 r (0, [])).1 ≤ sumList (List.range nv) (fun j => (getChunk rowCols 32 r (0, [])).2.getD j 0 * x j)) :
    ∀ (t : FTree) (lo hi : List Nat),
      lo.length = nv → hi.length = nv →
      (∀ j, j < nv → lo.getD j 0 ≤ x j ∧ x j ≤ hi.getD j 0) →
      checkTree nv sLim nr rowCols lo hi t = true → False
  | FTree.leaf D ys, lo, hi, _, _, hb, hchk =>
    checkLeaf_unsat nv sLim nr rowCols x lo hi D ys hsum hb hrows hchk
  | FTree.branch j sp l r, lo, hi, hloL, hhiL, hb, hchk => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hj, hl⟩, hr⟩ := hchk
    by_cases hle : x j ≤ sp
    · refine checkTree_unsat nv sLim nr rowCols x hsum hrows l lo (setAt hi j sp) hloL (by rw [length_setAt, hhiL]) ?_ hl
      intro k hk
      by_cases heq : k = j
      · subst heq; refine ⟨(hb k hk).1, ?_⟩; rw [getD_setAt_eq hi k sp (by omega)]; exact hle
      · rw [getD_setAt_ne hi j k sp heq]; exact hb k hk
    · refine checkTree_unsat nv sLim nr rowCols x hsum hrows r (setAt lo j (sp + 1)) hi (by rw [length_setAt, hloL]) hhiL ?_ hr
      intro k hk
      by_cases heq : k = j
      · subst heq; refine ⟨?_, (hb k hk).2⟩; rw [getD_setAt_eq lo k (sp + 1) (by omega)]; omega
      · rw [getD_setAt_ne lo j k (sp + 1) heq]; exact hb k hk

/-! ### 8. Row representation and Orbit-Elimination Bridge (`kill_orbit_of_check`) -/

structure OrbitRow where
  kind : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  rhs : Nat
  refIdx : Nat
  refG : Nat

def rowCoeff5 (row : OrbitRow) (w : Nat) : Nat :=
  if row.kind == 1 then
    if dot5Fast w row.c1 then 1 else 0
  else if row.kind == 2 || row.kind == 3 then
    if dot5Fast w row.c1 || dot5Fast w row.c2 then 1 else 0
  else
    let p1 := dot5Fast w row.c1
    let p2 := dot5Fast w row.c2
    let p3 := dot5Fast w row.c3
    (if p1 then 1 else 0) + (if p2 then 1 else 0) + (if p3 then 1 else 0) -
      (if p1 && p2 && p3 then 1 else 0)

def lb1For (a : Nat) : Nat := if irred5List.contains a then 10 else 6

def match2D (sa sb a b : Nat) : Bool :=
  let sc := sa ^^^ sb
  (a == sa && b == sb) || (a == sb && b == sa) ||
  (a == sa && b == sc) || (a == sc && b == sa) ||
  (a == sb && b == sc) || (a == sc && b == sb)

def matchK3 (s1 s2 s3 a1 a2 a3 : Nat) : Bool :=
  (a1 == s1 && a2 == s2 && a3 == s3) || (a1 == s1 && a2 == s3 && a3 == s2) ||
  (a1 == s2 && a2 == s1 && a3 == s3) || (a1 == s2 && a2 == s3 && a3 == s1) ||
  (a1 == s3 && a2 == s1 && a3 == s2) || (a1 == s3 && a2 == s2 && a3 == s1)

def checkOrbitRow (b0 b1 b2 b3 b4 : Nat) (ok2D : List (Nat × Nat × Nat))
    (okK3Chunks : List (List (Nat × Nat × Nat))) (row : OrbitRow) : Bool :=
  let a1 := comb5 b0 b1 b2 b3 b4 row.c1
  if row.kind == 1 then
    (0 < a1) && (a1 < 64) && (row.rhs ≤ lb1For a1)
  else if row.kind == 2 then
    let a2 := comb5 b0 b1 b2 b3 b4 row.c2
    let a3 := a1 ^^^ a2
    (0 < a1) && (a1 < 64) && (0 < a2) && (a2 < 64) && (0 < a3) && (a3 < 64) &&
    (row.rhs ≤ (lb1For a1 + lb1For a2 + lb1For a3 + 1) / 2)
  else if row.kind == 3 then
    let a2 := comb5 b0 b1 b2 b3 b4 row.c2
    (row.refIdx < ok2D.length) && (row.refG < 6) &&
    let e := ok2D.getD row.refIdx (0, 0, 0)
    (e.2.2 == row.rhs) && match2D (s3A row.refG e.1) (s3A row.refG e.2.1) a1 a2
  else if row.kind == 4 then
    let a2 := comb5 b0 b1 b2 b3 b4 row.c2
    let a3 := comb5 b0 b1 b2 b3 b4 row.c3
    let ci := row.refIdx / 50
    let oi := row.refIdx % 50
    (row.rhs ≤ 18) && (row.refG < 6) &&
    (ci < okK3Chunks.length) && (oi < (okK3Chunks.getD ci []).length) &&
    let e := (okK3Chunks.getD ci []).getD oi (0, 0, 0)
    matchK3 (s3A row.refG e.1) (s3A row.refG e.2.1) (s3A row.refG e.2.2) a1 a2 a3
  else false

theorem active2_eq_xor {r : Nat} (u : Fin r → Fin 6 → Bool) (a b : Nat) :
    active2 u a (a ^^^ b) = active2 u a b ∧ active2 u b (a ^^^ b) = active2 u a b ∧ active2 u b a = active2 u a b := by
  have hxor : ∀ t : Fin r, dot (u t) (vec6 (a ^^^ b)) = (dot (u t) (vec6 a) ^^ dot (u t) (vec6 b)) := by
    intro t; have := dot6_xor_right (mask6 (u t)) a b; unfold dot6 at this; rwa [vec6_mask6] at this
  refine ⟨?_, ?_, ?_⟩
  · unfold active2; apply List.filter_congr; intro t _; rw [hxor t]; cases dot (u t) (vec6 a) <;> cases dot (u t) (vec6 b) <;> rfl
  · unfold active2; apply List.filter_congr; intro t _; rw [hxor t]; cases dot (u t) (vec6 a) <;> cases dot (u t) (vec6 b) <;> rfl
  · unfold active2; apply List.filter_congr; intro t _; exact Bool.or_comm _ _

theorem k3Term_perm (v : Fin 6 → Bool) (a b c : Nat) :
    k3Term v a c b = k3Term v a b c ∧ k3Term v b a c = k3Term v a b c ∧
    k3Term v b c a = k3Term v a b c ∧ k3Term v c a b = k3Term v a b c ∧
    k3Term v c b a = k3Term v a b c := by
  unfold k3Term
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (cases dot v (vec6 a) <;> cases dot v (vec6 b) <;> cases dot v (vec6 c) <;> rfl)

theorem orbitRow_holds {u v : Fin 16 → Fin 6 → Bool} {w : Fin 16 → Fin 11 → Bool}
    (h : IsScheme3 (P 6) 16 u v w) (b0 b1 b2 b3 b4 : Nat)
    (ok2D : List (Nat × Nat × Nat)) (okK3Chunks : List (List (Nat × Nat × Nat)))
    (hok2D : ∀ e ∈ ok2D,
      ∀ (u' v' : Fin 16 → Fin 6 → Bool) (w' : Fin 16 → Fin 11 → Bool),
        IsScheme3 (P 6) 16 u' v' w' → e.2.2 ≤ (active2 u' e.1 e.2.1).length)
    (hokK3 : ∀ ch ∈ okK3Chunks, ∀ e ∈ ch,
      ∀ (u' v' : Fin 16 → Fin 6 → Bool) (w' : Fin 16 → Fin 11 → Bool),
        IsScheme3 (P 6) 16 u' v' w' → 18 ≤ sumList (List.finRange 16) (fun t => k3Term (u' t) e.1 e.2.1 e.2.2))
    (row : OrbitRow) (hchk : checkOrbitRow b0 b1 b2 b3 b4 ok2D okK3Chunks row = true) :
    row.rhs ≤ sumList (List.finRange 16) (fun t => rowCoeff5 row (proj5 b0 b1 b2 b3 b4 (mask6 (u t)))) := by
  have h1d : ∀ a : Nat, 0 < a → a < 64 → lb1For a ≤ (active u (vec6 a)).length := by
    intro a ha0 ha64
    unfold lb1For
    cases hc : irred5List.contains a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact P6_slice_rank_ge h a ha0 ha64
    · simp only [↓reduceIte]
      have hmem : a ∈ irred5List := List.elem_iff.mp hc
      exact P6_irred5_active_ge10 h a hmem
  have hdot : ∀ (t : Fin 16) (c : Nat),
      dot5Fast (proj5 b0 b1 b2 b3 b4 (mask6 (u t))) c = dot (u t) (vec6 (comb5 b0 b1 b2 b3 b4 c)) := by
    intro t c; rw [← dot6_comb5]; unfold dot6; rw [vec6_mask6]
  unfold checkOrbitRow at hchk
  by_cases hk1 : row.kind == 1
  · simp only [hk1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨ha0, ha64⟩, hrhs⟩ := hchk
    have hge := h1d _ ha0 ha64
    have hsum : sumList (List.finRange 16) (fun t => rowCoeff5 row (proj5 b0 b1 b2 b3 b4 (mask6 (u t)))) =
        (active u (vec6 (comb5 b0 b1 b2 b3 b4 row.c1))).length := by
      unfold active; rw [length_filter_eq_sumList]; apply sumList_congr; intro t _
      unfold rowCoeff5; simp only [hk1, ↓reduceIte, hdot]
    omega
  · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hk2 : row.kind == 2
    · simp only [hk2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨⟨ha1_0, ha1_64⟩, ha2_0⟩, ha2_64⟩, ha3_0⟩, ha3_64⟩, hrhs⟩ := hchk
      have hge := P6_2d_alg u _ _ _ _ _ (h1d _ ha1_0 ha1_64) (h1d _ ha2_0 ha2_64) (h1d _ ha3_0 ha3_64)
      have hsum : sumList (List.finRange 16) (fun t => rowCoeff5 row (proj5 b0 b1 b2 b3 b4 (mask6 (u t)))) =
          (active2 u (comb5 b0 b1 b2 b3 b4 row.c1) (comb5 b0 b1 b2 b3 b4 row.c2)).length := by
        unfold active2; rw [length_filter_eq_sumList]; apply sumList_congr; intro t _
        unfold rowCoeff5; simp only [hk1, hk2, Bool.false_eq_true, ↓reduceIte, Bool.true_or, hdot]
      omega
    · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk3 : row.kind == 3
      · simp only [hk3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨hidx, hg6⟩, ⟨hrhs_eq, hcases⟩⟩ := hchk
        have he_mem : ok2D.getD row.refIdx (0, 0, 0) ∈ ok2D := by
          have hget : ok2D.getD row.refIdx (0, 0, 0) = ok2D[row.refIdx]'hidx := by simp [List.getD_eq_getElem?_getD, hidx]
          rw [hget]; exact List.getElem_mem hidx
        let e := ok2D.getD row.refIdx (0, 0, 0)
        have hgs := P6_2d_cut_s3 e.1 e.2.1 e.2.2 (hok2D e he_mem) ⟨row.refG, hg6⟩ h
        have hsum : sumList (List.finRange 16) (fun t => rowCoeff5 row (proj5 b0 b1 b2 b3 b4 (mask6 (u t)))) =
            (active2 u (comb5 b0 b1 b2 b3 b4 row.c1) (comb5 b0 b1 b2 b3 b4 row.c2)).length := by
          unfold active2; rw [length_filter_eq_sumList]; apply sumList_congr; intro t _
          unfold rowCoeff5; simp only [hk1, hk2, hk3, Bool.false_eq_true, ↓reduceIte, Bool.false_or, hdot]
        rw [hsum, ← hrhs_eq]
        have hperm := active2_eq_xor u (s3A row.refG e.1) (s3A row.refG e.2.1)
        unfold match2D at hcases
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcases
        rcases hcases with (((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · rw [h1, h2]; exact hgs
        · rw [h1, h2, hperm.2.2]; exact hgs
        · rw [h1, h2, hperm.1]; exact hgs
        · rw [h1, h2, (active2_eq_xor u _ _).2.2, hperm.1]; exact hgs
        · rw [h1, h2, hperm.2.1]; exact hgs
        · rw [h1, h2, (active2_eq_xor u _ _).2.2, hperm.2.1]; exact hgs
      · simp only [hk3, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hk4 : row.kind == 4
        · simp only [hk4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
          obtain ⟨⟨⟨⟨hrhs, hg6⟩, hci⟩, hoi⟩, hcases⟩ := hchk
          let ch := okK3Chunks.getD (row.refIdx / 50) []
          have hch_mem : ch ∈ okK3Chunks := by
            have hget : ch = okK3Chunks[row.refIdx / 50]'hci := by
              simp [ch, List.getD_eq_getElem?_getD, hci]
            rw [hget]; exact List.getElem_mem hci
          have hoi' : row.refIdx % 50 < ch.length := hoi
          have he_mem : ch.getD (row.refIdx % 50) (0, 0, 0) ∈ ch := by
            have hget : ch.getD (row.refIdx % 50) (0, 0, 0) = ch[row.refIdx % 50]'hoi' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoi']; rfl
            rw [hget]; exact List.getElem_mem hoi'
          let e := ch.getD (row.refIdx % 50) (0, 0, 0)
          have hgs := P6_k3_cut_s3 e.1 e.2.1 e.2.2 (hokK3 _ hch_mem e he_mem) ⟨row.refG, hg6⟩ h
          have hsum : sumList (List.finRange 16) (fun t => rowCoeff5 row (proj5 b0 b1 b2 b3 b4 (mask6 (u t)))) =
              sumList (List.finRange 16) (fun t => k3Term (u t) (comb5 b0 b1 b2 b3 b4 row.c1)
                (comb5 b0 b1 b2 b3 b4 row.c2) (comb5 b0 b1 b2 b3 b4 row.c3)) := by
            apply sumList_congr; intro t _
            unfold rowCoeff5 k3Term
            simp only [hk1, hk2, hk3, Bool.false_eq_true, ↓reduceIte, Bool.false_or, hdot]
          rw [hsum]
          have hgoal : 18 ≤ sumList (List.finRange 16) (fun t => k3Term (u t) (comb5 b0 b1 b2 b3 b4 row.c1)
              (comb5 b0 b1 b2 b3 b4 row.c2) (comb5 b0 b1 b2 b3 b4 row.c3)) := by
            unfold matchK3 at hcases
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcases
            rcases hcases with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
            · rw [h1, h2, h3]; exact hgs
            · rw [h1, h2, h3]; rw [sumList_congr (fun t _ => (k3Term_perm (u t) _ _ _).1)]; exact hgs
            · rw [h1, h2, h3]; rw [sumList_congr (fun t _ => (k3Term_perm (u t) _ _ _).2.1)]; exact hgs
            · rw [h1, h2, h3]; rw [sumList_congr (fun t _ => (k3Term_perm (u t) _ _ _).2.2.1)]; exact hgs
            · rw [h1, h2, h3]; rw [sumList_congr (fun t _ => (k3Term_perm (u t) _ _ _).2.2.2.1)]; exact hgs
            · rw [h1, h2, h3]; rw [sumList_congr (fun t _ => (k3Term_perm (u t) _ _ _).2.2.2.2)]; exact hgs
          omega
        · simp only [hk4, Bool.false_eq_true, ↓reduceIte] at hchk

def buildRowColsChunks (aliveW : List Nat) (rowChunks : List (List OrbitRow)) : List (List (Nat × List Nat)) :=
  rowChunks.map (fun ch => ch.map (fun row => (row.rhs, aliveW.map (fun w => rowCoeff5 row w))))

def checkOrbitStep (u0 b0 b1 b2 b3 b4 : Nat) (killed : Nat → Bool)
    (aliveW : List Nat) (ok2D : List (Nat × Nat × Nat))
    (okK3Chunks : List (List (Nat × Nat × Nat)))
    (nr : Nat) (rowChunks : List (List OrbitRow)) (tree : FTree) : Bool :=
  (proj5 b0 b1 b2 b3 b4 u0 == 0) &&
  aliveW.Nodup &&
  aliveW.all (fun w => 0 < w && w < 32) &&
  (List.range 63).all (fun i =>
    let x := i + 1
    let w := proj5 b0 b1 b2 b3 b4 x
    (w == 0) || aliveW.contains w || killed x) &&
  (List.range nr).all (fun r => (r / 32 < rowChunks.length) && (r % 32 < (rowChunks.getD (r / 32) []).length)) &&
  rowChunks.all (fun ch => ch.all (checkOrbitRow b0 b1 b2 b3 b4 ok2D okK3Chunks)) &&
  let nv := aliveW.length
  let rowCols := buildRowColsChunks aliveW rowChunks
  checkTree nv 15 nr rowCols (List.replicate nv 0) (List.replicate nv 15) tree

theorem rowCoeff5_zero (row : OrbitRow) : rowCoeff5 row 0 = 0 := by
  have hd : ∀ c, dot5Fast 0 c = false := fun c => by unfold dot5Fast; simp
  unfold rowCoeff5
  by_cases h1 : row.kind == 1
  · simp [h1, hd]
  · by_cases h2 : (row.kind == 2 || row.kind == 3) = true
    · simp [h1, h2, hd]
    · simp [h1, h2, hd]

theorem nodup_getElem_inj {α : Type} : ∀ (l : List α), l.Nodup →
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: xs, hnd, 0, 0, _, _, _ => rfl
  | a :: xs, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    have hm : a ∈ xs := by
      have h1 : a = xs[j]'(by simpa using hj) := heq
      rw [h1]; exact List.getElem_mem _
    exact absurd hm hnd.1
  | a :: xs, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    have hm : a ∈ xs := by
      have h1 : xs[i]'(by simpa using hi) = a := heq
      rw [← h1]; exact List.getElem_mem _
    exact absurd hm hnd.1
  | a :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    have := nodup_getElem_inj xs hnd.2 i j (by simpa using hi) (by simpa using hj) heq
    omega

theorem sumList_cnt_eq (b0 b1 b2 b3 b4 : Nat) (u : Fin 16 → Fin 6 → Bool) (aliveW : List Nat)
    (hnd : aliveW.Nodup) (hpos : ∀ w ∈ aliveW, 0 < w)
    (hkilled : ∀ x : Nat, 0 < x → x < 64 → proj5 b0 b1 b2 b3 b4 x ≠ 0 →
      proj5 b0 b1 b2 b3 b4 x ∉ aliveW → ∀ t : Fin 16, mask6 (u t) ≠ x)
    (f : Nat → Nat) (hf0 : f 0 = 0) :
    sumList (List.finRange 16) (fun t => f (proj5 b0 b1 b2 b3 b4 (mask6 (u t)))) =
      sumList (List.range aliveW.length) (fun j =>
        f (aliveW.getD j 0) * ((List.finRange 16).filter (fun t => proj5 b0 b1 b2 b3 b4 (mask6 (u t)) == aliveW.getD j 0)).length) := by
  have hrhs : sumList (List.range aliveW.length) (fun j =>
        f (aliveW.getD j 0) * ((List.finRange 16).filter (fun t => proj5 b0 b1 b2 b3 b4 (mask6 (u t)) == aliveW.getD j 0)).length) =
      sumList (List.finRange 16) (fun t =>
        sumList (List.range aliveW.length) (fun j =>
          if proj5 b0 b1 b2 b3 b4 (mask6 (u t)) == aliveW.getD j 0 then f (aliveW.getD j 0) else 0)) := by
    rw [sumList_comm]
    apply sumList_congr; intro j _
    rw [sumList_mul_ite]
  rw [hrhs]
  apply sumList_congr; intro t _
  by_cases hw0 : proj5 b0 b1 b2 b3 b4 (mask6 (u t)) = 0
  · rw [hw0, hf0]
    have hzero : sumList (List.range aliveW.length) (fun j => if 0 == aliveW.getD j 0 then f (aliveW.getD j 0) else 0) = 0 := by
      have : sumList (List.range aliveW.length) (fun j => if 0 == aliveW.getD j 0 then f (aliveW.getD j 0) else 0) =
          sumList (List.range aliveW.length) (fun _ => 0) := by
        apply sumList_congr; intro j hj
        have hjlt : j < aliveW.length := List.mem_range.mp hj
        have hget : aliveW.getD j 0 = aliveW[j]'hjlt := by simp [List.getD_eq_getElem?_getD, hjlt]
        have hgt0 := hpos _ (hget ▸ List.getElem_mem hjlt)
        have hne : (0 == aliveW.getD j 0) = false := by
          cases h : (0 == aliveW.getD j 0)
          · rfl
          · have := beq_iff_eq.mp h; omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [this, sumList_const]; simp
    exact hzero.symm
  · have hmt_pos : 0 < mask6 (u t) := by
      by_cases hz : mask6 (u t) = 0
      · exfalso; apply hw0; rw [hz]; exact proj5_zero b0 b1 b2 b3 b4
      · omega
    have hmem : proj5 b0 b1 b2 b3 b4 (mask6 (u t)) ∈ aliveW := by
      refine Classical.byContradiction (fun hnot => ?_)
      exact hkilled (mask6 (u t)) hmt_pos (mask6_lt (u t)) hw0 hnot t rfl
    obtain ⟨j0, hj0lt, hj0eq⟩ := List.getElem_of_mem hmem
    have hget0 : aliveW.getD j0 0 = proj5 b0 b1 b2 b3 b4 (mask6 (u t)) := by
      simp [List.getD_eq_getElem?_getD, hj0lt, hj0eq]
    have hp : (List.range aliveW.length).Perm (j0 :: (List.range aliveW.length).erase j0) :=
      List.perm_cons_erase (List.mem_range.mpr hj0lt)
    rw [sumList_perm hp, sumList, hget0]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hrest : sumList ((List.range aliveW.length).erase j0)
        (fun j => if proj5 b0 b1 b2 b3 b4 (mask6 (u t)) == aliveW.getD j 0 then f (aliveW.getD j 0) else 0) = 0 := by
      have : sumList ((List.range aliveW.length).erase j0)
          (fun j => if proj5 b0 b1 b2 b3 b4 (mask6 (u t)) == aliveW.getD j 0 then f (aliveW.getD j 0) else 0) =
          sumList ((List.range aliveW.length).erase j0) (fun _ => 0) := by
        apply sumList_congr; intro j hj
        have hne : j ≠ j0 := fun e => List.Nodup.not_mem_erase List.nodup_range (e ▸ hj)
        have hjlt : j < aliveW.length := List.mem_range.mp (List.mem_of_mem_erase hj)
        have hgetj : aliveW.getD j 0 = aliveW[j]'hjlt := by simp [List.getD_eq_getElem?_getD, hjlt]
        have hneqw : proj5 b0 b1 b2 b3 b4 (mask6 (u t)) ≠ aliveW.getD j 0 := by
          intro heq; rw [hgetj, ← hj0eq] at heq
          exact hne (nodup_getElem_inj aliveW hnd j0 j hj0lt hjlt heq).symm
        have hbf : (proj5 b0 b1 b2 b3 b4 (mask6 (u t)) == aliveW.getD j 0) = false := by
          cases h : (proj5 b0 b1 b2 b3 b4 (mask6 (u t)) == aliveW.getD j 0)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hneqw
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [this, sumList_const]; simp
    rw [hrest]; omega

theorem kill_orbit_of_check (u0 b0 b1 b2 b3 b4 : Nat) (killed : Nat → Bool)
    (aliveW : List Nat) (ok2D : List (Nat × Nat × Nat))
    (okK3Chunks : List (List (Nat × Nat × Nat)))
    (nr : Nat) (rowChunks : List (List OrbitRow)) (tree : FTree)
    (hok2D : ∀ e ∈ ok2D,
      ∀ (u' v' : Fin 16 → Fin 6 → Bool) (w' : Fin 16 → Fin 11 → Bool),
        IsScheme3 (P 6) 16 u' v' w' → e.2.2 ≤ (active2 u' e.1 e.2.1).length)
    (hokK3 : ∀ ch ∈ okK3Chunks, ∀ e ∈ ch,
      ∀ (u' v' : Fin 16 → Fin 6 → Bool) (w' : Fin 16 → Fin 11 → Bool),
        IsScheme3 (P 6) 16 u' v' w' → 18 ≤ sumList (List.finRange 16) (fun t => k3Term (u' t) e.1 e.2.1 e.2.2))
    (hprev : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed (mask6 (u t)) = false)
    (hchk : checkOrbitStep u0 b0 b1 b2 b3 b4 killed aliveW ok2D okK3Chunks nr rowChunks tree = true) :
    (∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ u0) := by
  simp only [checkOrbitStep, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hu0_z, hnd⟩, hpos_b⟩, hcov⟩, hr_b⟩, hrows_ok⟩, htree_ok⟩ := hchk
  intro u v w hs t0
  have hkill_not : ∀ x : Nat, 0 < x → x < 64 → proj5 b0 b1 b2 b3 b4 x ≠ 0 →
      proj5 b0 b1 b2 b3 b4 x ∉ aliveW → ∀ t : Fin 16, mask6 (u t) ≠ x := by
    intro x hx0 hx64 hw0 hnot t heq
    have hc := hcov (x - 1) (List.mem_range.mpr (by omega))
    have hxe : x - 1 + 1 = x := by omega
    simp only [hxe, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with (h1 | h2) | h3
    · exact hw0 h1
    · exact hnot (List.elem_iff.mp h2)
    · have hf := hprev u v w hs t; rw [heq, h3] at hf; exact Bool.noConfusion hf
  have hpos : ∀ w0 ∈ aliveW, 0 < w0 := fun w0 hw0 => (hpos_b w0 hw0).1
  let cnt : Nat → Nat := fun j =>
    ((List.finRange 16).filter (fun t => proj5 b0 b1 b2 b3 b4 (mask6 (u t)) == aliveW.getD j 0)).length
  have hrefute : proj5 b0 b1 b2 b3 b4 (mask6 (u t0)) = 0 → False := by
    intro hp0
    have hsum15 : sumList (List.range aliveW.length) cnt ≤ 15 := by
      have htot := sumList_cnt_eq b0 b1 b2 b3 b4 u aliveW hnd hpos hkill_not (fun z => if z == 0 then 0 else 1) (by simp)
      have hlhs : sumList (List.finRange 16) (fun t => if (proj5 b0 b1 b2 b3 b4 (mask6 (u t)) == 0) then 0 else 1) ≤ 15 := by
        have hp : (List.finRange 16).Perm (t0 :: (List.finRange 16).erase t0) :=
          List.perm_cons_erase (List.mem_finRange t0)
        rw [sumList_perm hp, sumList, hp0]
        simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]
        have hle1 : sumList ((List.finRange 16).erase t0) (fun t => if (proj5 b0 b1 b2 b3 b4 (mask6 (u t)) == 0) then 0 else 1) ≤
            sumList ((List.finRange 16).erase t0) (fun _ => 1) := by
          apply sumList_le; intro t _; split <;> omega
        rw [sumList_const] at hle1
        have hlen := List.length_erase_of_mem (List.mem_finRange t0)
        simp only [List.length_finRange] at hlen; omega
      have hrhs_eq : sumList (List.range aliveW.length) (fun j =>
            (if aliveW.getD j 0 == 0 then 0 else 1) * cnt j) = sumList (List.range aliveW.length) cnt := by
        apply sumList_congr; intro j hj
        have hjlt : j < aliveW.length := List.mem_range.mp hj
        have hget : aliveW.getD j 0 = aliveW[j]'hjlt := by simp [List.getD_eq_getElem?_getD, hjlt]
        have hgt0 := hpos _ (hget ▸ List.getElem_mem hjlt)
        have hne : (aliveW.getD j 0 == 0) = false := by
          cases h : (aliveW.getD j 0 == 0)
          · rfl
          · have := beq_iff_eq.mp h; omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
      change _ = sumList (List.range aliveW.length) (fun j => (if aliveW.getD j 0 == 0 then 0 else 1) * cnt j) at htot
      omega
    have hrow_ineq : ∀ r, r < nr →
        (getChunk (buildRowColsChunks aliveW rowChunks) 32 r (0, [])).1 ≤
          sumList (List.range aliveW.length) (fun j => (getChunk (buildRowColsChunks aliveW rowChunks) 32 r (0, [])).2.getD j 0 * cnt j) := by
      intro r hr
      have ⟨hci, hoi⟩ := hr_b r (List.mem_range.mpr hr)
      let ch := rowChunks[r / 32]'hci
      have hch_eq : rowChunks.getD (r / 32) [] = ch := by simp [List.getD_eq_getElem?_getD, hci, ch]
      rw [hch_eq] at hoi
      let row := ch[r % 32]'hoi
      have hgetR : getChunk (buildRowColsChunks aliveW rowChunks) 32 r (0, []) =
          (row.rhs, aliveW.map (fun w0 => rowCoeff5 row w0)) := by
        unfold getChunk buildRowColsChunks
        have h1 : (rowChunks.map (fun c => c.map (fun r0 => (r0.rhs, aliveW.map (fun w0 => rowCoeff5 r0 w0))))).getD (r / 32) [] =
            ch.map (fun r0 => (r0.rhs, aliveW.map (fun w0 => rowCoeff5 r0 w0))) := by
          simp [List.getD_eq_getElem?_getD, hci, ch]
        rw [h1]
        simp [List.getD_eq_getElem?_getD, hoi, row]
      rw [hgetR]
      have hrow_chk : checkOrbitRow b0 b1 b2 b3 b4 ok2D okK3Chunks row = true :=
        hrows_ok ch (List.getElem_mem hci) row (List.getElem_mem hoi)
      have hhold := orbitRow_holds hs b0 b1 b2 b3 b4 ok2D okK3Chunks hok2D hokK3 row hrow_chk
      have hcnt := sumList_cnt_eq b0 b1 b2 b3 b4 u aliveW hnd hpos hkill_not (rowCoeff5 row) (rowCoeff5_zero row)
      rw [hcnt] at hhold
      have heq : sumList (List.range aliveW.length) (fun j => (aliveW.map (fun w0 => rowCoeff5 row w0)).getD j 0 * cnt j) =
          sumList (List.range aliveW.length) (fun j => rowCoeff5 row (aliveW.getD j 0) * cnt j) := by
        apply sumList_congr; intro j hj
        have hjlt : j < aliveW.length := List.mem_range.mp hj
        simp [List.getD_eq_getElem?_getD, hjlt]
      rw [heq]; exact hhold
    refine checkTree_unsat aliveW.length 15 nr (buildRowColsChunks aliveW rowChunks) cnt hsum15 hrow_ineq
      tree (List.replicate aliveW.length 0) (List.replicate aliveW.length 15)
      (by simp) (by simp) ?_ htree_ok
    intro j hj
    have hlo0 : (List.replicate aliveW.length 0).getD j 0 = 0 := by simp [List.getD_eq_getElem?_getD, hj]
    have hhi15 : (List.replicate aliveW.length 15).getD j 0 = 15 := by simp [List.getD_eq_getElem?_getD, hj]
    rw [hlo0, hhi15]
    refine ⟨Nat.zero_le _, ?_⟩
    have hle_sum : cnt j ≤ sumList (List.range aliveW.length) cnt := by
      have hp := List.perm_cons_erase (List.mem_range.mpr hj)
      rw [sumList_perm hp, sumList]; omega
    omega
  refine ⟨fun h0 => hrefute (by rw [h0]; exact proj5_zero b0 b1 b2 b3 b4), fun hu => hrefute (by rw [hu]; exact hu0_z)⟩

/-- Lift `m_{u0} = 0` to the entire `S_3`-orbit of `u0`! -/
theorem kill_s3_orbit (u0 : Nat)
    (hkill : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ u0) :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, (List.range 6).any (fun g => s3U g (mask6 (u t)) == u0) = false := by
  intro u v w hs t
  cases h : (List.range 6).any (fun g => s3U g (mask6 (u t)) == u0)
  · rfl
  · exfalso
    obtain ⟨g, hg⟩ := s3U_in_orbit u0 (mask6 (u t)) h
    have hneq := hkill _ _ _ (IsScheme3_P6_s3 hs g.val) t
    rw [mask6_s3ApplyU] at hneq
    exact hneq hg

/-- Pad any rank-`r` scheme (`r ≤ R`) with zero terms to a rank-`R` scheme! -/
theorem IsScheme3_pad {na nb nc r R : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) (hle : r ≤ R) :
    ∃ (u' : Fin R → Fin na → Bool) (v' : Fin R → Fin nb → Bool) (w' : Fin R → Fin nc → Bool),
      IsScheme3 T R u' v' w' := by
  let u' : Fin R → Fin na → Bool := fun t i => if ht : t.val < r then u ⟨t.val, ht⟩ i else false
  let v' : Fin R → Fin nb → Bool := fun t j => if ht : t.val < r then v ⟨t.val, ht⟩ j else false
  let w' : Fin R → Fin nc → Bool := fun t k => if ht : t.val < r then w ⟨t.val, ht⟩ k else false
  refine ⟨u', v', w', ?_⟩
  intro i j k
  rw [← h i j k]
  let emb : Fin r → Fin R := fun t => ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩
  have hemb_inj : ∀ a ∈ List.finRange r, ∀ b ∈ List.finRange r, emb a = emb b → a = b :=
    fun _ _ _ _ heq => Fin.ext (by have := congrArg Fin.val heq; simpa [emb] using this)
  let L1 : List (Fin R) := (List.finRange r).map emb
  let L2 : List (Fin R) := (List.finRange R).filter (fun t => decide (r ≤ t.val))
  have hL1_nd : L1.Nodup := nodup_map_of_inj_on emb (List.finRange r) hemb_inj (List.nodup_finRange r)
  have hL1_len : L1.length = r := by simp [L1]
  have hfilt_len : ((List.finRange R).filter (fun t : Fin R => decide (t.val < r))).length = r := by
    have hsub1 : L1 ⊆ (List.finRange R).filter (fun t : Fin R => decide (t.val < r)) := by
      intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [emb, t.isLt]⟩
    have hsub2 : (List.finRange R).filter (fun t : Fin R => decide (t.val < r)) ⊆ L1 := by
      intro x hx
      have hxlt := of_decide_eq_true (List.mem_filter.mp hx).2
      exact List.mem_map.mpr ⟨⟨x.val, hxlt⟩, List.mem_finRange _, by simp [emb]⟩
    have h1 := hL1_nd.length_le_of_subset hsub1
    have hndF : ((List.finRange R).filter (fun t : Fin R => decide (t.val < r))).Nodup :=
      (List.nodup_finRange R).filter _
    have h2 := hndF.length_le_of_subset hsub2
    omega
  have hsplit : (List.finRange R).Perm (L1 ++ L2) := by
    apply perm_of_nodup_subset_eq_length
    · exact List.nodup_finRange R
    · rw [List.nodup_append]
      refine ⟨hL1_nd, (List.nodup_finRange R).filter _, ?_⟩
      intro a ha b hb heq; subst heq
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
      have hge := of_decide_eq_true (List.mem_filter.mp hb).2
      have hlt := t.isLt
      simp only [emb] at hge; omega
    · intro t _
      rw [List.mem_append]
      by_cases ht : t.val < r
      · left; exact List.mem_map.mpr ⟨⟨t.val, ht⟩, List.mem_finRange _, by simp [emb]⟩
      · right; exact List.mem_filter.mpr ⟨List.mem_finRange t, by simp; omega⟩
    · simp only [List.length_finRange, List.length_append, hL1_len]
      have hsp := length_filter_split (List.finRange R) (fun t : Fin R => decide (t.val < r))
      simp only [List.length_finRange] at hsp
      have hge_eq : L2 = (List.finRange R).filter (fun t : Fin R => !decide (t.val < r)) := by
        unfold L2; apply List.filter_congr; intro t _
        by_cases ht : t.val < r <;> simp [ht] <;> omega
      rw [hge_eq]; omega
  rw [lx_perm hsplit]
  have lx_app : ∀ (l1 l2 : List (Fin R)) (f : Fin R → Bool), lx (l1 ++ l2) f = (lx l1 f ^^ lx l2 f) := by
    intro l1 l2 f; induction l1 with
    | nil => simp [lx]
    | cons a xs ih => simp [lx, ih]
  rw [lx_app]
  have hzero : lx L2 (fun t => u' t i && v' t j && w' t k) = false := by
    rw [lx_congr (g := fun _ => false), lx_false]
    intro t ht
    have hge := of_decide_eq_true (List.mem_filter.mp ht).2
    have hnot : ¬ (t.val < r) := by omega
    simp [u', hnot]
  rw [hzero, Bool.xor_false]
  have lx_mp : ∀ (l : List (Fin r)) (g : Fin r → Fin R) (f : Fin R → Bool),
      lx (l.map g) f = lx l (fun t => f (g t)) := by
    intro l g f; induction l with
    | nil => rfl
    | cons a xs ih => simp [lx, ih]
  rw [lx_mp]
  apply lx_congr; intro t _
  simp [u', v', w', emb, t.isLt]

end P6Kernel

#print axioms P6Kernel.P6_2d_cut_of_check
#print axioms P6Kernel.P6_k3_cut_of_check
#print axioms P6Kernel.kill_orbit_of_check
#print axioms P6Kernel.kill_s3_orbit
#print axioms P6Kernel.IsScheme3_pad
