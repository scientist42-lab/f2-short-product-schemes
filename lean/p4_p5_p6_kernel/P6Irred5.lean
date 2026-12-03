import Meaning
import P4Kernel
import P5Kernel

/-!
# Stage 1 of Pure Lean-4-Kernel Proof of P6 >= 17 (`P6Irred5`)

- ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms, ZERO Mathlib.
- Proves the three core structural lemmas for any rank-16 scheme of `P 6`:
  1. `P6_slice_rank_ge`: for every nonzero `a in 1..63`, `6 <= (active u (vec6 a)).length`.
  2. `P6_irred5_active_ge10`: for every irreducible deg-5 polynomial `f in {37, 41, 47, 55, 59, 61}`,
     `10 <= (active u (vec6 f)).length`.
  3. `P6_k3_cut`: for any triple `(a1, a2, a3)` with `Im(T_{a1}) ∩ Im(T_{a2}) ∩ Im(T_{a3}) = {0}`
     (certified by 11 dual rows `Y` + explicit 11x11 F2 inverse `Yinv`),
     `18 <= sum_t (p1(t) + p2(t) + p3(t) - p1(t)*p2(t)*p3(t))`.
-/

open Meaning P4Kernel P5Kernel

namespace P6Kernel

/-! ### 1. Basic F2^6 bitmask helpers -/

def vec6 (m : Nat) : Fin 6 → Bool := fun i => m.testBit i.val

def mask6 (v : Fin 6 → Bool) : Nat :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) +
  (if v 3 then 8 else 0) + (if v 4 then 16 else 0) + (if v 5 then 32 else 0)

theorem vec6_mask6 (v : Fin 6 → Bool) : vec6 (mask6 v) = v := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp [vec6, mask6]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> cases v 5 <;> decide

theorem mask6_lt (v : Fin 6 → Bool) : mask6 v < 64 := by
  unfold mask6
  cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> cases v 5 <;> decide

def dot6 (x y : Nat) : Bool := dot (vec6 x) (vec6 y)

theorem dot6_comm (x y : Nat) : dot6 x y = dot6 y x := by
  unfold dot6 dot; apply lx_congr; intro i _; exact Bool.and_comm _ _

theorem dot6_xor_right (x y z : Nat) : dot6 x (y ^^^ z) = (dot6 x y ^^ dot6 x z) := by
  unfold dot6 dot vec6; rw [← lx_xor]; apply lx_congr; intro i _
  rw [Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> cases z.testBit i.val <;> rfl

theorem nonzero_vec6 (m : Nat) (hpos : 0 < m) (hlt : m < 64) : ∃ i : Fin 6, vec6 m i = true := by
  have hall : ∀ x : Fin 64, 0 < x.val → ∃ i : Fin 6, x.val.testBit i.val = true := by decide
  exact hall ⟨m, hlt⟩ hpos

theorem P6_slice_rank_ge {r : Nat} {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) (a : Nat) (ha0 : 0 < a) (ha64 : a < 64) :
    6 ≤ (active u (vec6 a)).length :=
  poly_slice_rank_ge h (vec6 a) (nonzero_vec6 a ha0 ha64)

theorem slice_linear_b {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → Bool)
    (a : Fin na → Bool) (b : Fin nb → Bool) (k : Fin nc) :
    slice T a b k = lx (List.finRange nb) (fun j => b j && slice T a (basisVec nb j) k) := by
  unfold slice basisVec
  have step : ∀ j : Fin nb,
      (b j && lx (List.finRange na) (fun i => lx (List.finRange nb) (fun j' => a i && decide (j' = j) && T i j' k))) =
      lx (List.finRange na) (fun i => a i && b j && T i j k) := by
    intro j
    rw [lx_and_left]
    apply lx_congr; intro i _
    rw [lx_finRange_singleton j]
    · simp; cases b j <;> cases a i <;> cases T i j k <;> rfl
    · intro j' hj'; simp [hj']
  rw [lx_congr (fun j _ => step j), lx_comm]

theorem poly_slice_inj {n : Nat} (a : Fin n → Bool) (ha : ∃ i, a i = true)
    (c : Fin n → Bool) (hz : ∀ k : Fin (2 * n - 1), slice (P n) a c k = false) :
    ∀ j : Fin n, c j = false := by
  intro j
  cases hj : c j with
  | false => rfl
  | true =>
    obtain ⟨k0, _, hak0, hamin⟩ := findMinBool_spec n a ha
    obtain ⟨l0, _, hcl0, hcmin⟩ := findMinBool_spec n c ⟨j, hj⟩
    have hk_lt : k0.val + l0.val < 2 * n - 1 := by have := k0.isLt; have := l0.isLt; omega
    have hval := hz ⟨k0.val + l0.val, hk_lt⟩
    rw [slice_linear_b] at hval
    rw [lx_finRange_singleton l0] at hval
    · rw [hcl0, slice_P_basis] at hval
      have hcond : l0.val ≤ k0.val + l0.val ∧ (k0.val + l0.val) - l0.val < n := by have := k0.isLt; omega
      rw [dite_eq_left hcond, Bool.true_and] at hval
      have heq : (⟨(k0.val + l0.val) - l0.val, hcond.2⟩ : Fin n) = k0 := by apply Fin.ext; simp
      rw [heq, hak0] at hval; exact Bool.noConfusion hval
    · intro l hl
      by_cases hlt : l.val < l0.val
      · rw [hcmin l hlt]; rfl
      · have hgt : l0.val < l.val := by have hne : l.val ≠ l0.val := fun e => hl (Fin.ext e); omega
        rw [slice_P_basis]
        by_cases hcnd : l.val ≤ k0.val + l0.val ∧ (k0.val + l0.val) - l.val < n
        · rw [dite_eq_left hcnd]
          have hlt2 : (k0.val + l0.val) - l.val < k0.val := by omega
          rw [hamin ⟨(k0.val + l0.val) - l.val, hcnd.2⟩ hlt2, Bool.and_false]
        · rw [dite_eq_right hcnd, Bool.and_false]

/-! ### 2. Quotient projection mod irreducible deg-5 polynomial f in F2[x] -/

def irred5List : List Nat := [37, 41, 47, 55, 59, 61]

def remPoly5 (f : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let r := 2 * remPoly5 f k
    if 32 ≤ r then r ^^^ f else r

def projF (f : Nat) (w : Fin 11 → Bool) : Fin 5 → Bool :=
  fun q => lx (List.finRange 11) (fun k => w k && (remPoly5 f k.val).testBit q.val)

theorem projF_lx {α : Type} (f : Nat) (l : List α) (g : α → Fin 11 → Bool) (q : Fin 5) :
    projF f (fun k => lx l (fun a => g a k)) q = lx l (fun a => projF f (g a) q) := by
  unfold projF
  have step : ∀ k : Fin 11,
      (lx l (fun a => g a k) && (remPoly5 f k.val).testBit q.val) =
      lx l (fun a => g a k && (remPoly5 f k.val).testBit q.val) := fun k => lx_and_right _ l _
  rw [lx_congr (fun k _ => step k), lx_comm]

theorem dot_projF (f : Nat) (w : Fin 11 → Bool) (ell : Nat) :
    dot5 (mask5 (projF f w)) ell =
      lx (List.finRange 11) (fun k => w k && dot5 (remPoly5 f k.val) ell) := by
  unfold dot5 dot; rw [vec5_mask5]; unfold projF vec5
  have step1 : ∀ q : Fin 5,
      (lx (List.finRange 11) (fun k => w k && (remPoly5 f k.val).testBit q.val) && ell.testBit q.val) =
      lx (List.finRange 11) (fun k => w k && ((remPoly5 f k.val).testBit q.val && ell.testBit q.val)) := by
    intro q; rw [lx_and_right]; apply lx_congr; intro k _
    cases w k <;> cases (remPoly5 f k.val).testBit q.val <;> cases ell.testBit q.val <;> rfl
  rw [lx_congr (fun q _ => step1 q), lx_comm]
  apply lx_congr; intro k _; rw [← lx_and_left]

theorem projF_slice_f_basis_zero :
    ∀ f ∈ irred5List, ∀ (j : Fin 6) (q : Fin 5),
      projF f (slice (P 6) (vec6 f) (basisVec 6 j)) q = false := by
  decide

theorem projF_slice_f_zero (f : Nat) (hf : f ∈ irred5List) (b : Fin 6 → Bool) (q : Fin 5) :
    projF f (slice (P 6) (vec6 f) b) q = false := by
  have hlin : slice (P 6) (vec6 f) b = fun k => lx (List.finRange 6) (fun j => b j && slice (P 6) (vec6 f) (basisVec 6 j) k) := by
    funext k; exact slice_linear_b (P 6) (vec6 f) b k
  rw [hlin, projF_lx]
  rw [lx_congr (g := fun _ => false), lx_false]
  intro j _
  unfold projF
  dsimp only
  have hstep : ∀ k : Fin 11, (b j && slice (P 6) (vec6 f) (basisVec 6 j) k && (remPoly5 f k.val).testBit q.val) =
      (b j && (slice (P 6) (vec6 f) (basisVec 6 j) k && (remPoly5 f k.val).testBit q.val)) := by
    intro k; exact Bool.and_assoc _ _ _
  rw [lx_congr (fun k _ => hstep k), ← lx_and_left]
  have hz := projF_slice_f_basis_zero f hf j q
  unfold projF at hz
  rw [hz, Bool.and_false]

theorem hankel_mod_irred5_full_rank :
    ∀ f ∈ irred5List, ∀ ell : Fin 32, 0 < ell.val →
      ∀ c : Fin 32, 0 < c.val →
        ∃ j : Fin 5,
          lx (List.finRange 5) (fun i => c.val.testBit i.val && dot5 (remPoly5 f (i.val + j.val)) ell.val) = true := by
  decide

theorem slice_P6_basis_projF (f : Nat) (i j : Fin 5) (ell : Nat) :
    dot5 (mask5 (projF f (slice (P 6) (basisVec 6 ⟨i.val, by omega⟩) (basisVec 6 ⟨j.val, by omega⟩)))) ell =
      dot5 (remPoly5 f (i.val + j.val)) ell := by
  rw [dot_projF]
  have hk_lt : i.val + j.val < 11 := by have := i.isLt; have := j.isLt; omega
  let k0 : Fin 11 := ⟨i.val + j.val, hk_lt⟩
  rw [lx_finRange_singleton k0]
  · have hs : slice (P 6) (basisVec 6 ⟨i.val, by omega⟩) (basisVec 6 ⟨j.val, by omega⟩) k0 = true := by
      rw [slice_P_basis]
      have hcond : j.val ≤ k0.val ∧ k0.val - j.val < 6 := by simp [k0]; have := i.isLt; omega
      rw [dite_eq_left hcond]; simp [basisVec, k0]
    rw [hs, Bool.true_and]
  · intro k hk
    have hs : slice (P 6) (basisVec 6 ⟨i.val, by omega⟩) (basisVec 6 ⟨j.val, by omega⟩) k = false := by
      rw [slice_P_basis]
      by_cases hcond : j.val ≤ k.val ∧ k.val - j.val < 6
      · rw [dite_eq_left hcond]
        have hne : k.val - j.val ≠ i.val := by intro heq; apply hk; apply Fin.ext; simp [k0]; omega
        simp [basisVec, Fin.ext_iff, hne]
      · rw [dite_eq_right hcond]
    rw [hs, Bool.false_and]

theorem mod_irred5_weight_ge5 {r : Nat} {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) (f : Nat) (hf : f ∈ irred5List)
    (inQ : Fin r → Bool) (ell : Nat) (hell0 : 0 < ell) (hell32 : ell < 32)
    (hQ : ∀ t : Fin r, inQ t = false → dot5 (mask5 (projF f (w t))) ell = false) :
    5 ≤ (((List.finRange r).filter inQ).filter (fun t => dot5 (mask5 (projF f (w t))) ell)).length := by
  let Q1 := ((List.finRange r).filter inQ).filter (fun t => dot5 (mask5 (projF f (w t))) ell)
  let N : Fin 5 → Fin r → Bool := fun i t => u t ⟨i.val, by omega⟩
  let ws : Fin r → Fin 5 → Bool := fun t j => v t ⟨j.val, by omega⟩
  let y : Fin 5 → Fin 5 → Bool := fun i j => dot5 (remPoly5 f (i.val + j.val)) ell
  refine rank_le Q1 ws N y ?_ ?_
  · intro i j
    have hs := slice_P6_basis_projF f i j ell
    have hs2 : ∀ k : Fin 11,
        slice (P 6) (basisVec 6 ⟨i.val, by omega⟩) (basisVec 6 ⟨j.val, by omega⟩) k =
        lx (List.finRange r) (fun t => u t ⟨i.val, by omega⟩ && v t ⟨j.val, by omega⟩ && w t k) := by
      intro k; rw [slice_scheme h]; apply lx_congr; intro t _
      have hd1 : dot (u t) (basisVec 6 ⟨i.val, by omega⟩) = u t ⟨i.val, by omega⟩ := by
        unfold dot basisVec; rw [lx_finRange_singleton ⟨i.val, by omega⟩]
        · simp
        · intro a ha; simp [ha]
      have hd2 : dot (v t) (basisVec 6 ⟨j.val, by omega⟩) = v t ⟨j.val, by omega⟩ := by
        unfold dot basisVec; rw [lx_finRange_singleton ⟨j.val, by omega⟩]
        · simp
        · intro a ha; simp [ha]
      rw [hd1, hd2]
    have hproj : dot5 (mask5 (projF f (slice (P 6) (basisVec 6 ⟨i.val, by omega⟩) (basisVec 6 ⟨j.val, by omega⟩)))) ell =
        lx (List.finRange r) (fun t => (u t ⟨i.val, by omega⟩ && v t ⟨j.val, by omega⟩) && dot5 (mask5 (projF f (w t))) ell) := by
      rw [dot_projF]
      have step : ∀ k : Fin 11,
          (slice (P 6) (basisVec 6 ⟨i.val, by omega⟩) (basisVec 6 ⟨j.val, by omega⟩) k && dot5 (remPoly5 f k.val) ell) =
          lx (List.finRange r) (fun t => (u t ⟨i.val, by omega⟩ && v t ⟨j.val, by omega⟩) && (w t k && dot5 (remPoly5 f k.val) ell)) := by
        intro k; rw [hs2 k, lx_and_right]; apply lx_congr; intro t _
        cases u t ⟨i.val, by omega⟩ <;> cases v t ⟨j.val, by omega⟩ <;> cases w t k <;> cases dot5 (remPoly5 f k.val) ell <;> rfl
      rw [lx_congr (fun k _ => step k), lx_comm]
      apply lx_congr; intro t _; rw [← lx_and_left, ← dot_projF]
    change dot5 (remPoly5 f (i.val + j.val)) ell = _
    rw [← hs, hproj]
    have hfilt : Q1 = (List.finRange r).filter (fun t => inQ t && dot5 (mask5 (projF f (w t))) ell) := by
      simp only [Q1, List.filter_filter]
      apply List.filter_congr; intro t _; exact Bool.and_comm _ _
    rw [hfilt, ← lx_filter]
    apply lx_congr; intro t _
    cases hq : inQ t
    · have hz := hQ t hq; simp [hz]
    · simp only [Bool.true_and, N, ws]
      cases u t ⟨i.val, by omega⟩ <;> cases v t ⟨j.val, by omega⟩ <;> cases dot5 (mask5 (projF f (w t))) ell <;> rfl
  · intro c ⟨l0, hl0⟩
    let cm := mask5 c
    have hcm_lt : cm < 32 := mask5_lt c
    have hcm_pos : 0 < cm := by
      by_cases h0 : 0 < cm
      · exact h0
      · exfalso
        have hze : cm = 0 := by omega
        have := congrFun (vec5_mask5 c) l0
        change vec5 cm l0 = c l0 at this
        rw [hze] at this; simp [vec5] at this; rw [this] at hl0; exact Bool.noConfusion hl0
    obtain ⟨j, hj⟩ := hankel_mod_irred5_full_rank f hf ⟨ell, hell32⟩ hell0 ⟨cm, hcm_lt⟩ hcm_pos
    refine ⟨j, ?_⟩; rw [← hj]; apply lx_congr; intro i _
    have := congrFun (vec5_mask5 c) i; simp only [vec5] at this; rw [this]

/-! ### 3. Finite Walsh-Hadamard orthogonality on F2^5 (pure Nat arithmetic!) -/

theorem xor_lt32 (a b : Nat) (ha : a < 32) (hb : b < 32) : (a ^^^ b) < 32 := by
  have hall : ∀ x y : Fin 32, (x.val ^^^ y.val) < 32 := by decide
  exact hall ⟨a, ha⟩ ⟨b, hb⟩

theorem dot5_range32_zero : ((List.range 32).filter (fun l => !dot5 0 l)).length = 32 := by decide

theorem dot5_range32_nz (x : Nat) (hx0 : 0 < x) (hx32 : x < 32) :
    ((List.range 32).filter (fun l => !dot5 x l)).length = 16 := by
  have hall : ∀ y : Fin 32, 0 < y.val → ((List.range 32).filter (fun l => !dot5 y.val l)).length = 16 := by decide
  exact hall ⟨x, hx32⟩ hx0

theorem half_hits_of_xor_closed (S : List Nat) (hnd : S.Nodup)
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, (x ^^^ y) ∈ S)
    (a : Nat) (x0 : Nat) (hx0 : x0 ∈ S) (hdot : dot5 x0 a = true) :
    2 * (S.filter (fun x => dot5 x a)).length = S.length := by
  let S1 := S.filter (fun x => dot5 x a)
  let S0 := S.filter (fun x => !dot5 x a)
  have hsplit := length_filter_split S (fun x => dot5 x a)
  have hinj : ∀ x ∈ S1, ∀ y ∈ S1, (x ^^^ x0) = (y ^^^ x0) → x = y := by
    intro x _ y _ heq
    have h1 := congrArg (fun z => z ^^^ x0) heq
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1
  have hmap1 : S1.map (fun x => x ^^^ x0) ⊆ S0 := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have ⟨hxS, hxd⟩ := List.mem_filter.mp hx
    apply List.mem_filter.mpr; refine ⟨hclosed x hxS x0 hx0, ?_⟩
    rw [dot5_xor_left, hxd, hdot]; rfl
  have hle1 : S1.length ≤ S0.length := by
    have hnd1 := nodup_map_of_inj_on (fun x => x ^^^ x0) S1 hinj (hnd.filter _)
    simpa using hnd1.length_le_of_subset hmap1
  have hinj0 : ∀ x ∈ S0, ∀ y ∈ S0, (x ^^^ x0) = (y ^^^ x0) → x = y := by
    intro x _ y _ heq
    have h1 := congrArg (fun z => z ^^^ x0) heq
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1
  have hmap0 : S0.map (fun x => x ^^^ x0) ⊆ S1 := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have ⟨hxS, hxd⟩ := List.mem_filter.mp hx
    have hxd' : dot5 x a = false := by simpa using hxd
    apply List.mem_filter.mpr; refine ⟨hclosed x hxS x0 hx0, ?_⟩
    rw [dot5_xor_left, hxd', hdot]; rfl
  have hle0 : S0.length ≤ S1.length := by
    have hnd0 := nodup_map_of_inj_on (fun x => x ^^^ x0) S0 hinj0 (hnd.filter _)
    simpa using hnd0.length_le_of_subset hmap0
  change S1.length + S0.length = S.length at hsplit
  change 2 * S1.length = S.length
  omega

theorem subspace5_orth_mul (Im : List Nat) (hnd : Im.Nodup) (h0 : 0 ∈ Im)
    (hlt : ∀ x ∈ Im, x < 32) (hclosed : ∀ x ∈ Im, ∀ y ∈ Im, (x ^^^ y) ∈ Im) :
    let K := (List.range 32).filter (fun l => Im.all (fun x => !dot5 x l))
    Im.length * K.length = 32 := by
  intro K
  have lhs_eq : 2 * sumList (List.range 32) (fun l => (Im.filter (fun x => !dot5 x l)).length) =
      (32 + K.length) * Im.length := by
    have h2 : ∀ l : List Nat, ∀ f : Nat → Nat, 2 * sumList l f = sumList l (fun z => 2 * f z) := by
      intro l f; induction l with
      | nil => simp [sumList]
      | cons a xs ih => simp only [sumList]; omega
    rw [h2, sumList_filter_split (List.range 32) (fun l => Im.all (fun x => !dot5 x l))]
    have hpart1 : sumList K (fun l => 2 * (Im.filter (fun x => !dot5 x l)).length) =
        K.length * (2 * Im.length) := by
      rw [sumList_congr (g := fun _ => 2 * Im.length), sumList_const]
      intro l hl; have hall := (List.mem_filter.mp hl).2
      have hf : Im.filter (fun x => !dot5 x l) = Im := by
        rw [List.filter_eq_self]; intro x hx; exact List.all_eq_true.mp hall x hx
      rw [hf]
    have hpart2 : sumList ((List.range 32).filter (fun l => !Im.all (fun x => !dot5 x l)))
        (fun l => 2 * (Im.filter (fun x => !dot5 x l)).length) =
        ((List.range 32).filter (fun l => !Im.all (fun x => !dot5 x l))).length * Im.length := by
      rw [sumList_congr (g := fun _ => Im.length), sumList_const]
      intro l hl; have hna := (List.mem_filter.mp hl).2
      have hex : ∃ x ∈ Im, dot5 x l = true := by
        refine Classical.byContradiction (fun hno => ?_)
        have hall : Im.all (fun x => !dot5 x l) = true := by
          rw [List.all_eq_true]; intro x hx
          cases hd : dot5 x l
          · rfl
          · exact absurd ⟨x, hx, hd⟩ hno
        rw [hall] at hna; exact Bool.noConfusion hna
      obtain ⟨x0, hx0, hdot⟩ := hex
      have hhalf := half_hits_of_xor_closed Im hnd hclosed l x0 hx0 hdot
      have hsp := length_filter_split Im (fun x => dot5 x l)
      omega
    have hKsplit := length_filter_split (List.range 32) (fun l => Im.all (fun x => !dot5 x l))
    simp only [List.length_range] at hKsplit
    change K.length + ((List.range 32).filter (fun l => !Im.all (fun x => !dot5 x l))).length = 32 at hKsplit
    have hKsub : ((List.range 32).filter (fun l => !Im.all (fun x => !dot5 x l))).length = 32 - K.length := by omega
    change sumList K _ + sumList ((List.range 32).filter (fun l => !Im.all (fun x => !dot5 x l))) _ = _
    rw [hpart1, hpart2, hKsub]
    calc K.length * (2 * Im.length) + (32 - K.length) * Im.length
        = (2 * K.length + (32 - K.length)) * Im.length := by
          rw [Nat.add_mul, Nat.mul_assoc]; congr 1; rw [Nat.mul_left_comm]
      _ = (32 + K.length) * Im.length := by congr 1; omega
  have rhs_eq : 2 * sumList (List.range 32) (fun l => (Im.filter (fun x => !dot5 x l)).length) =
      32 + 32 * Im.length := by
    have hswap : sumList (List.range 32) (fun l => (Im.filter (fun x => !dot5 x l)).length) =
        sumList Im (fun x => ((List.range 32).filter (fun l => !dot5 x l)).length) := by
      have ha : sumList (List.range 32) (fun l => (Im.filter (fun x => !dot5 x l)).length) =
          sumList (List.range 32) (fun l => sumList Im (fun x => if !dot5 x l then 1 else 0)) := by
        apply sumList_congr; intro l _; exact length_filter_eq_sumList Im _
      have hb : sumList Im (fun x => ((List.range 32).filter (fun l => !dot5 x l)).length) =
          sumList Im (fun x => sumList (List.range 32) (fun l => if !dot5 x l then 1 else 0)) := by
        apply sumList_congr; intro x _; exact length_filter_eq_sumList (List.range 32) _
      rw [ha, hb, sumList_comm]
    rw [hswap]
    have hp : Im.Perm (0 :: Im.erase 0) := List.perm_cons_erase h0
    rw [sumList_perm hp, sumList, dot5_range32_zero]
    have hrest : sumList (Im.erase 0) (fun x => ((List.range 32).filter (fun l => !dot5 x l)).length) =
        (Im.erase 0).length * 16 := by
      rw [sumList_congr (g := fun _ => 16), sumList_const]
      intro x hx
      have hne : x ≠ 0 := fun heq => List.Nodup.not_mem_erase hnd (heq ▸ hx)
      exact dot5_range32_nz x (by omega) (hlt x (List.mem_of_mem_erase hx))
    rw [hrest]
    have hlen := List.length_erase_of_mem h0
    have hpos := List.length_pos_of_mem h0
    omega
  rw [lhs_eq] at rhs_eq; rw [Nat.add_mul] at rhs_eq
  have : K.length * Im.length = 32 := by omega
  rw [Nat.mul_comm]; exact this

/-! ### 4. Image span of projF on S_f and `P6_irred5_active_ge10` -/

def span5 : List Nat → List Nat
  | [] => [0]
  | v :: vs =>
    let sp := span5 vs
    sp ++ (sp.map (fun x => x ^^^ v)).filter (fun y => !(y ∈ sp))

theorem span5_mem_zero : ∀ vs : List Nat, 0 ∈ span5 vs
  | [] => by simp [span5]
  | v :: vs => by simp [span5, span5_mem_zero vs]

theorem span5_nodup : ∀ vs : List Nat, (span5 vs).Nodup
  | [] => by simp [span5]
  | v :: vs => by
    simp only [span5]; rw [List.nodup_append]; have ih := span5_nodup vs
    refine ⟨ih, ?_, ?_⟩
    · exact (nodup_map_of_inj_on (fun x => x ^^^ v) _ (fun x _ y _ heq => by
        have h1 := congrArg (fun z => z ^^^ v) heq
        simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1) ih).filter _
    · intro a ha b hb heq; subst heq; have hnot := (List.mem_filter.mp hb).2; simp [ha] at hnot

theorem span5_lt32 : ∀ vs : List Nat, (∀ v ∈ vs, v < 32) → ∀ x ∈ span5 vs, x < 32
  | [], _, x, hx => by simp [span5] at hx; subst hx; decide
  | v :: vs, hv, x, hx => by
    simp only [span5, List.mem_append, List.mem_filter, List.mem_map] at hx
    rcases hx with hx | ⟨⟨y, hy, rfl⟩, _⟩
    · exact span5_lt32 vs (fun u hu => hv u (by simp [hu])) x hx
    · exact xor_lt32 y v (span5_lt32 vs (fun u hu => hv u (by simp [hu])) y hy) (hv v (by simp))

theorem span5_closed : ∀ vs : List Nat, ∀ x ∈ span5 vs, ∀ y ∈ span5 vs, (x ^^^ y) ∈ span5 vs
  | [], x, hx, y, hy => by simp [span5] at hx hy; subst hx; subst hy; simp [span5]
  | v :: vs, x, hx, y, hy => by
    have ih := span5_closed vs
    have hmem : ∀ z, (z ∈ span5 vs ∨ ∃ a ∈ span5 vs, z = a ^^^ v) → z ∈ span5 (v :: vs) := by
      intro z hz; simp only [span5, List.mem_append, List.mem_filter, List.mem_map]
      rcases hz with h1 | ⟨a, ha, rfl⟩
      · exact Or.inl h1
      · by_cases h2 : (a ^^^ v) ∈ span5 vs
        · exact Or.inl h2
        · exact Or.inr ⟨⟨a, ha, rfl⟩, by simp [h2]⟩
    have hdec : ∀ z ∈ span5 (v :: vs), z ∈ span5 vs ∨ ∃ a ∈ span5 vs, z = a ^^^ v := by
      intro z hz; simp only [span5, List.mem_append, List.mem_filter, List.mem_map] at hz
      rcases hz with h1 | ⟨⟨a, ha, rfl⟩, _⟩
      · exact Or.inl h1
      · exact Or.inr ⟨a, ha, rfl⟩
    rcases hdec x hx with hx1 | ⟨a, ha, rfl⟩ <;> rcases hdec y hy with hy1 | ⟨b, hb, rfl⟩
    · exact hmem _ (Or.inl (ih x hx1 y hy1))
    · apply hmem; right; refine ⟨x ^^^ b, ih x hx1 b hb, ?_⟩; rw [Nat.xor_assoc]
    · apply hmem; right; refine ⟨a ^^^ y, ih a ha y hy1, ?_⟩
      rw [Nat.xor_assoc, Nat.xor_comm v y, ← Nat.xor_assoc]
    · apply hmem; left
      have : (a ^^^ v) ^^^ (b ^^^ v) = a ^^^ b := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc v b v, Nat.xor_comm v b, Nat.xor_assoc b v v, Nat.xor_self, Nat.xor_zero]
      rw [this]; exact ih a ha b hb

theorem span5_mem_gen : ∀ (vs : List Nat), ∀ v ∈ vs, v ∈ span5 vs
  | [], _, h => by simp at h
  | v :: vs, x, hx => by
    simp only [List.mem_cons] at hx; simp only [span5, List.mem_append, List.mem_filter, List.mem_map]
    rcases hx with rfl | hx'
    · by_cases h0 : x ∈ span5 vs
      · exact Or.inl h0
      · exact Or.inr ⟨⟨0, span5_mem_zero vs, by simp⟩, by simp [h0]⟩
    · exact Or.inl (span5_mem_gen vs x hx')

def xorSel : List Bool → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, v :: vs => (if b then v else 0) ^^^ xorSel bs vs

theorem xorSel_zipXor : ∀ (bs1 bs2 : List Bool) (vs : List Nat),
    bs1.length = vs.length → bs2.length = vs.length →
    xorSel (List.zipWith xor bs1 bs2) vs = xorSel bs1 vs ^^^ xorSel bs2 vs
  | [], [], [], _, _ => rfl
  | b1 :: bs1, b2 :: bs2, v :: vs, h1, h2 => by
    have ih := xorSel_zipXor bs1 bs2 vs (by simpa using h1) (by simpa using h2)
    simp only [List.zipWith_cons_cons, xorSel, ih]
    cases b1 <;> cases b2 <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
    · rw [← Nat.xor_assoc, Nat.xor_comm v (xorSel bs1 vs), Nat.xor_assoc]
    · rw [← Nat.xor_assoc]
    · apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
      cases v.testBit i <;> cases (xorSel bs1 vs).testBit i <;> cases (xorSel bs2 vs).testBit i <;> rfl
  | [], _, _ :: _, h1, _ => by simp at h1
  | _, [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _, [], h1, _ => by simp at h1

theorem span5_eq_xorSel : ∀ (vs : List Nat) (x : Nat),
    x ∈ span5 vs ↔ ∃ bs : List Bool, bs.length = vs.length ∧ x = xorSel bs vs
  | [], x => by
    constructor
    · intro hx; simp [span5] at hx; subst hx; exact ⟨[], rfl, rfl⟩
    · rintro ⟨bs, hlen, rfl⟩; cases bs <;> simp [span5, xorSel] at hlen ⊢
  | v :: vs, x => by
    have ih := span5_eq_xorSel vs
    constructor
    · intro hx; simp only [span5, List.mem_append, List.mem_filter, List.mem_map] at hx
      rcases hx with h1 | ⟨⟨y, hy, rfl⟩, _⟩
      · obtain ⟨bs, hlen, rfl⟩ := (ih x).mp h1
        exact ⟨false :: bs, by simp [hlen], by simp [xorSel]⟩
      · obtain ⟨bs, hlen, rfl⟩ := (ih y).mp hy
        exact ⟨true :: bs, by simp [hlen], by simp [xorSel, Nat.xor_comm]⟩
    · rintro ⟨bs, hlen, rfl⟩
      cases bs with
      | nil => simp at hlen
      | cons b bs' =>
        have hy : xorSel bs' vs ∈ span5 vs := (ih _).mpr ⟨bs', by simpa using hlen, rfl⟩
        cases b
        · simp only [xorSel, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]; simp [span5, hy]
        · simp only [xorSel, ↓reduceIte]
          exact span5_closed (v :: vs) v (span5_mem_gen _ v (by simp)) _ (by simp [span5, hy])

theorem xorSel_eq_lx {α : Type} (l : List α) (g : α → Bool) (val : α → Nat) :
    xorSel (l.map g) (l.map val) = xorList (l.map (fun t => if g t then val t else 0)) := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, xorSel, xorList, ih]

theorem dot5_xorSel_projF {r : Nat} (f : Nat) (S : List (Fin r)) (w : Fin r → Fin 11 → Bool)
    (g : Fin r → Bool) (q : Fin 5) :
    (xorSel (S.map g) (S.map (fun t => mask5 (projF f (w t))))).testBit q.val =
      projF f (fun k => lx S (fun t => g t && w t k)) q := by
  induction S with
  | nil =>
    simp only [List.map_nil, xorSel, Nat.zero_testBit, lx]
    unfold projF; rw [lx_congr (g := fun _ => false), lx_false]; intro k _; rfl
  | cons t ts ih =>
    simp only [List.map_cons, xorSel, Nat.testBit_xor, ih]
    have hsplit : projF f (fun k => lx (t :: ts) (fun x => g x && w x k)) q =
        (projF f (fun k => g t && w t k) q ^^ projF f (fun k => lx ts (fun x => g x && w x k)) q) := by
      unfold projF; rw [← lx_xor]; apply lx_congr; intro k _
      simp only [lx]; cases g t <;> cases w t k <;> cases lx ts (fun x => g x && w x k) <;>
        cases (remPoly5 f k.val).testBit q.val <;> rfl
    rw [hsplit]; congr 1
    cases hgt : g t
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
      unfold projF; rw [lx_congr (g := fun _ => false), lx_false]; intro k _; rfl
    · simp only [↓reduceIte, Bool.true_and]
      have := congrFun (vec5_mask5 (projF f (w t))) q; simpa [vec5] using this

theorem zipWith_xor_eq_map {α : Type} (l : List α) (g1 g2 : α → Bool) :
    List.zipWith xor (l.map g1) (l.map g2) = l.map (fun t => g1 t ^^ g2 t) := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp [ih]

/-- Fiber counting: `64 * |Im| <= 2 ^ |S_f|`, since `ker(projF)` contains the 64 distinct
    coefficient vectors `(v_t . b)_{t in S_f}` for `b in F2^6`. -/
theorem irred5_span_bound {r : Nat} {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) (f : Nat) (hf : f ∈ irred5List) :
    let Sf := active u (vec6 f)
    let Im := span5 (Sf.map (fun t => mask5 (projF f (w t))))
    64 * Im.length ≤ 2 ^ Sf.length := by
  intro Sf Im
  have hf_pos : 0 < f := by
    simp only [irred5List, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hf_lt : f < 64 := by
    simp only [irred5List, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let vs := Sf.map (fun t => mask5 (projF f (w t)))
  -- For each b in range 64, the vector `kb b := Sf.map (fun t => dot (v t) (vec6 b))` has xorSel = 0!
  let kb : Nat → List Bool := fun b => Sf.map (fun t => dot (v t) (vec6 b))
  have hkb_len : ∀ b, (kb b).length = Sf.length := fun b => by simp [kb]
  have hkb_zero : ∀ b, xorSel (kb b) vs = 0 := by
    intro b
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < 5
    · have := dot5_xorSel_projF f Sf w (fun t => dot (v t) (vec6 b)) ⟨i, hi⟩
      change (xorSel (kb b) vs).testBit i = false
      rw [this]
      have hsc : (fun k => lx Sf (fun t => dot (v t) (vec6 b) && w t k)) = slice (P 6) (vec6 f) (vec6 b) := by
        funext k; exact (slice_active h (vec6 f) (vec6 b) k).symm
      rw [hsc, projF_slice_f_zero f hf (vec6 b) ⟨i, hi⟩]
    · have hlt : xorSel (kb b) vs < 32 := by
        have hmem : xorSel (kb b) vs ∈ Im := (span5_eq_xorSel vs _).mpr ⟨kb b, by simp [kb, vs], rfl⟩
        exact span5_lt32 vs (fun x hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact mask5_lt _) _ hmem
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)))
  have hkb_inj : ∀ b1 ∈ List.range 64, ∀ b2 ∈ List.range 64, kb b1 = kb b2 → b1 = b2 := by
    intro b1 hb1 b2 hb2 heq
    have hb1' := List.mem_range.mp hb1; have hb2' := List.mem_range.mp hb2
    have hsame : ∀ t ∈ Sf, dot (v t) (vec6 b1) = dot (v t) (vec6 b2) := List.map_inj_left.mp heq
    have hzero_slice : ∀ k : Fin 11, slice (P 6) (vec6 f) (vec6 (b1 ^^^ b2)) k = false := by
      intro k; rw [slice_active h]
      rw [lx_congr (g := fun _ => false), lx_false]
      intro t ht
      have hd : dot (v t) (vec6 (b1 ^^^ b2)) = (dot (v t) (vec6 b1) ^^ dot (v t) (vec6 b2)) := by
        unfold dot vec6; rw [← lx_xor]; apply lx_congr; intro j _
        rw [Nat.testBit_xor]; cases v t j <;> cases b1.testBit j.val <;> cases b2.testBit j.val <;> rfl
      rw [hd, hsame t ht, Bool.xor_self, Bool.false_and]
    have hvecz := poly_slice_inj (vec6 f) (nonzero_vec6 f hf_pos hf_lt) (vec6 (b1 ^^^ b2)) hzero_slice
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 6
    · have := hvecz ⟨i, hi⟩; simp only [vec6, Nat.testBit_xor] at this
      cases h1 : b1.testBit i <;> cases h2 : b2.testBit i <;> simp_all
    · have p : 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb1' p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb2' p)]
  -- Pick a representative bool list `rep x` of length Sf.length for each x in Im via Classical.choose
  have hrep : ∀ x ∈ Im, ∃ bs : List Bool, bs.length = Sf.length ∧ xorSel bs vs = x := by
    intro x hx; obtain ⟨bs, hl, he⟩ := (span5_eq_xorSel vs x).mp hx
    exact ⟨bs, by simpa [vs] using hl, he.symm⟩
  let rep : Nat → List Bool := fun x =>
    if hx : x ∈ Im then Classical.choose (hrep x hx) else List.replicate Sf.length false
  have hrep_len : ∀ x ∈ Im, (rep x).length = Sf.length := fun x hx => by
    simp only [rep, dite_eq_left hx]; exact (Classical.choose_spec (hrep x hx)).1
  have hrep_val : ∀ x ∈ Im, xorSel (rep x) vs = x := fun x hx => by
    simp only [rep, dite_eq_left hx]; exact (Classical.choose_spec (hrep x hx)).2
  -- Build flatMap over Im of 64 distinct bool lists each in allBools Sf.length!
  let fiber : Nat → List (List Bool) := fun x => (List.range 64).map (fun b => List.zipWith xor (rep x) (kb b))
  have hfib_len : ∀ x ∈ Im, (fiber x).length = 64 := fun x _ => by simp [fiber]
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
  rw [length_flatMap_const Im fiber 64 hfib_len, length_allBools] at hle
  rw [Nat.mul_comm]; exact hle

/-- MAIN STAGE-1 THEOREM: In any rank-16 scheme of `P 6`, every irreducible degree-5
    polynomial `f ∈ {37, 41, 47, 55, 59, 61}` has at least 10 active products! -/
theorem P6_irred5_active_ge10 {u v : Fin 16 → Fin 6 → Bool} {w : Fin 16 → Fin 11 → Bool}
    (h : IsScheme3 (P 6) 16 u v w) (f : Nat) (hf : f ∈ irred5List) :
    10 ≤ (active u (vec6 f)).length := by
  have hf_pos : 0 < f := by
    simp only [irred5List, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hf_lt : f < 64 := by
    simp only [irred5List, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hge6 : 6 ≤ (active u (vec6 f)).length := P6_slice_rank_ge h f hf_pos hf_lt
  refine Classical.byContradiction (fun hlt10 => ?_)
  let Sf := active u (vec6 f)
  let inMin : Fin 16 → Bool := fun t => !dot (u t) (vec6 f)
  let Min := (List.finRange 16).filter inMin
  have hsplit := length_filter_split (List.finRange 16) (fun t => dot (u t) (vec6 f))
  simp only [List.length_finRange] at hsplit
  change Sf.length + Min.length = 16 at hsplit
  have hMin_len : Min.length = 16 - Sf.length := by omega
  let vs := Sf.map (fun t => mask5 (projF f (w t)))
  let Im := span5 vs
  let K := (List.range 32).filter (fun l => Im.all (fun x => !dot5 x l))
  have hmul : Im.length * K.length = 32 :=
    subspace5_orth_mul Im (span5_nodup vs) (span5_mem_zero vs)
      (span5_lt32 vs (fun x hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact mask5_lt _))
      (span5_closed vs)
  have hfib : 64 * Im.length ≤ 2 ^ Sf.length := irred5_span_bound h f hf
  -- For every ell in K \ {0}, at least 5 terms in Min hit ell!
  have hK_ge5 : ∀ ell ∈ K, 0 < ell →
      5 ≤ (Min.filter (fun t => dot5 (mask5 (projF f (w t))) ell)).length := by
    intro ell hell hell0
    have hell32 : ell < 32 := List.mem_range.mp (List.mem_filter.mp hell).1
    have hall := (List.mem_filter.mp hell).2
    apply mod_irred5_weight_ge5 h f hf inMin ell hell0 hell32
    intro t ht
    have htSf : t ∈ Sf := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [inMin] at ht; exact ht⟩
    have hmem_vs : mask5 (projF f (w t)) ∈ vs := List.mem_map.mpr ⟨t, htSf, rfl⟩
    have hmem_Im : mask5 (projF f (w t)) ∈ Im := span5_mem_gen vs _ hmem_vs
    have hneg := List.all_eq_true.mp hall _ hmem_Im
    simpa using hneg
  -- Case Delta = 0 (|Sf| = 6 => |Min| = 10, |Im| = 1, |K| = 32 => P5Kernel.no_code_12_5_5!)
  by_cases h6 : Sf.length = 6
  · have hIm1 : Im.length ≤ 1 := by
      have : 2 ^ Sf.length = 64 := by rw [h6]
      omega
    have hK32 : K.length = 32 := by
      have hpos : 0 < Im.length := List.length_pos_of_mem (span5_mem_zero vs)
      have hIm_eq : Im.length = 1 := by omega
      rw [hIm_eq] at hmul; omega
    have hK_all : ∀ ell, ell < 32 → ell ∈ K := by
      intro ell hell32
      have hperm : K.Perm (List.range 32) :=
        perm_of_nodup_subset_eq_length K (List.range 32) (List.nodup_range.filter _) List.nodup_range
          (fun x hx => (List.mem_filter.mp hx).1) (by simp [hK32])
      exact hperm.mem_iff.mpr (List.mem_range.mpr hell32)
    -- Embed Min (length 10) into Fin 12 -> Nat (padding indices 10, 11 with 0) and invoke P5Kernel.no_code_12_5_5!
    have hMin10 : Min.length = 10 := by omega
    let cw : Fin 12 → Nat := fun i =>
      if hi : i.val < 10 then mask5 (projF f (w (Min[i.val]'(by omega)))) else 0
    apply no_code_12_5_5 cw
    · intro i; unfold cw; split
      · exact mask5_lt _
      · decide
    · intro a ha0 ha32
      have h5 := hK_ge5 a (hK_all a ha32) ha0
      -- Show filter length on Fin 12 >= filter length on Min!
      have hge : (Min.filter (fun t => dot5 (mask5 (projF f (w t))) a)).length ≤
          ((List.finRange 12).filter (fun i => dot5 (cw i) a)).length := by
        have hmap : Min = (List.finRange 10).map (fun i => Min[i.val]'(by omega)) := by
          apply List.ext_getElem
          · simp [hMin10]
          · intro k hk1 hk2; simp
        have h1 : (Min.filter (fun t => dot5 (mask5 (projF f (w t))) a)).length =
            sumList (List.finRange 10) (fun i => if dot5 (cw ⟨i.val, by omega⟩) a then 1 else 0) := by
          rw [length_filter_eq_sumList]
          have hm2 := congrArg (fun l => sumList l (fun t => if dot5 (mask5 (projF f (w t))) a then 1 else 0)) hmap
          rw [hm2, sumList_map]
          apply sumList_congr; intro i _; simp [cw, i.isLt]
        rw [h1, length_filter_eq_sumList]
        have hsplit12 : (List.finRange 12).Perm
            ((List.finRange 10).map (fun i => (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Fin 12)) ++ [⟨10, by decide⟩, ⟨11, by decide⟩]) := by
          decide
        rw [sumList_perm hsplit12, sumList_append, sumList_map]
        omega
      omega
  · -- Cases Delta in {1, 2, 3}: |Sf| in {7, 8, 9} => Plotkin double counting on K!
    have hK_nd : K.Nodup := List.nodup_range.filter _
    have hK_0 : 0 ∈ K := by
      apply List.mem_filter.mpr; refine ⟨by decide, ?_⟩
      rw [List.all_eq_true]; intro x _; rw [dot5_zero_right]; rfl
    have hK_closed : ∀ x ∈ K, ∀ y ∈ K, (x ^^^ y) ∈ K := by
      intro x hx y hy
      have hxlt : x < 32 := List.mem_range.mp (List.mem_filter.mp hx).1
      have hylt : y < 32 := List.mem_range.mp (List.mem_filter.mp hy).1
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (xor_lt32 x y hxlt hylt), ?_⟩
      rw [List.all_eq_true]; intro z hz
      have h1 : dot5 z x = false := by simpa using List.all_eq_true.mp (List.mem_filter.mp hx).2 z hz
      have h2 : dot5 z y = false := by simpa using List.all_eq_true.mp (List.mem_filter.mp hy).2 z hz
      rw [dot5_xor_right, h1, h2]; rfl
    -- Double count 2 * sum_{ell in K} |{t in Min : dot5 (proj t) ell}|
    have h_lb : 2 * 5 * (K.length - 1) ≤
        2 * sumList K (fun ell => (Min.filter (fun t => dot5 (mask5 (projF f (w t))) ell)).length) := by
      have hp : K.Perm (0 :: K.erase 0) := List.perm_cons_erase hK_0
      rw [sumList_perm hp, sumList]
      have hrest : (K.erase 0).length * 5 ≤
          sumList (K.erase 0) (fun ell => (Min.filter (fun t => dot5 (mask5 (projF f (w t))) ell)).length) := by
        rw [← sumList_const]
        apply sumList_le; intro ell hell
        have hne : ell ≠ 0 := fun heq => List.Nodup.not_mem_erase hK_nd (heq ▸ hell)
        exact hK_ge5 ell (List.mem_of_mem_erase hell) (by omega)
      have hlen := List.length_erase_of_mem hK_0
      omega
    have h_ub : 2 * sumList K (fun ell => (Min.filter (fun t => dot5 (mask5 (projF f (w t))) ell)).length) ≤
        Min.length * K.length := by
      have hswap : sumList K (fun ell => (Min.filter (fun t => dot5 (mask5 (projF f (w t))) ell)).length) =
          sumList Min (fun t => (K.filter (fun ell => dot5 (mask5 (projF f (w t))) ell)).length) := by
        have ha : sumList K (fun ell => (Min.filter (fun t => dot5 (mask5 (projF f (w t))) ell)).length) =
            sumList K (fun ell => sumList Min (fun t => if dot5 (mask5 (projF f (w t))) ell then 1 else 0)) := by
          apply sumList_congr; intro ell _; exact length_filter_eq_sumList Min _
        have hb : sumList Min (fun t => (K.filter (fun ell => dot5 (mask5 (projF f (w t))) ell)).length) =
            sumList Min (fun t => sumList K (fun ell => if dot5 (mask5 (projF f (w t))) ell then 1 else 0)) := by
          apply sumList_congr; intro t _; exact length_filter_eq_sumList K _
        rw [ha, hb, sumList_comm]
      rw [hswap]
      have h2 : ∀ l : List (Fin 16), ∀ g : Fin 16 → Nat, 2 * sumList l g = sumList l (fun t => 2 * g t) := by
        intro l g; induction l with
        | nil => simp [sumList]
        | cons a xs ih => simp only [sumList]; omega
      rw [h2]
      calc sumList Min (fun t => 2 * (K.filter (fun ell => dot5 (mask5 (projF f (w t))) ell)).length)
          ≤ sumList Min (fun _ => K.length) := by
            apply sumList_le; intro t _
            by_cases hex : ∃ ell0 ∈ K, dot5 ell0 (mask5 (projF f (w t))) = true
            · obtain ⟨ell0, hell0, hdot⟩ := hex
              have hhalf := half_hits_of_xor_closed K hK_nd hK_closed (mask5 (projF f (w t))) ell0 hell0 hdot
              have hcongr : K.filter (fun ell => dot5 (mask5 (projF f (w t))) ell) =
                  K.filter (fun ell => dot5 ell (mask5 (projF f (w t)))) := by
                apply List.filter_congr; intro ell _; exact dot5_comm _ _
              rw [hcongr, hhalf]; exact Nat.le_refl _
            · have hnil : K.filter (fun ell => dot5 (mask5 (projF f (w t))) ell) = [] := by
                rw [List.filter_eq_nil_iff]; intro ell hell
                cases hd : dot5 (mask5 (projF f (w t))) ell
                · intro hfalse; exact Bool.noConfusion hfalse
                · rw [dot5_comm] at hd; exact absurd ⟨ell, hell, hd⟩ hex
              rw [hnil]; simp
        _ = Min.length * K.length := sumList_const Min K.length
    -- Now Sf.length in {7, 8, 9} => Im.length <= 2, 4, 8 => K.length >= 16, 8, 4!
    have hSf_ge6 : 6 ≤ Sf.length := hge6
    have hSf_lt10 : Sf.length < 10 := Nat.lt_of_not_le hlt10
    have hSf_cases : Sf.length = 7 ∨ Sf.length = 8 ∨ Sf.length = 9 := by omega
    rcases hSf_cases with h7 | h8 | h9
    · have : 2 ^ Sf.length = 128 := by rw [h7]
      have : Im.length ≤ 2 := by omega
      have hK16 : K.length ≥ 16 := by
        have hpos : 0 < Im.length := List.length_pos_of_mem (span5_mem_zero vs)
        rcases (show Im.length = 1 ∨ Im.length = 2 by omega) with h1 | h2 <;> simp_all <;> omega
      have hMin9 : Min.length = 9 := by omega
      rw [hMin9] at h_ub; omega
    · have : 2 ^ Sf.length = 256 := by rw [h8]
      have : Im.length ≤ 4 := by omega
      have hK8 : K.length ≥ 8 := by
        have hpos : 0 < Im.length := List.length_pos_of_mem (span5_mem_zero vs)
        rcases (show Im.length = 1 ∨ Im.length = 2 ∨ Im.length = 3 ∨ Im.length = 4 by omega) with h1|h2|h3|h4 <;> simp_all <;> omega
      have hMin8 : Min.length = 8 := by omega
      rw [hMin8] at h_ub; omega
    · have : 2 ^ Sf.length = 512 := by rw [h9]
      have : Im.length ≤ 8 := by omega
      have hK4 : K.length ≥ 4 := by
        have hpos : 0 < Im.length := List.length_pos_of_mem (span5_mem_zero vs)
        rcases (show Im.length = 1 ∨ Im.length = 2 ∨ Im.length = 3 ∨ Im.length = 4 ∨ Im.length = 5 ∨ Im.length = 6 ∨ Im.length = 7 ∨ Im.length = 8 by omega) with h1|h2|h3|h4|h5|h6|h7|h8 <;> simp_all <;> omega
      have hMin7 : Min.length = 7 := by omega
      rw [hMin7] at h_ub; omega

/-! ### 5. Universal `k = 3` dim-0 image-intersection cut (`P6_k3_cut`) -/

def pick3 (a1 a2 a3 : Nat) (idx : Fin 3) : Nat :=
  match idx with
  | ⟨0, _⟩ => a1
  | ⟨1, _⟩ => a2
  | ⟨2, _⟩ => a3

theorem P6_k3_cut {r : Nat} {u v : Fin r → Fin 6 → Bool} {w : Fin r → Fin 11 → Bool}
    (h : IsScheme3 (P 6) r u v w) (a1 a2 a3 : Nat)
    (ha1 : 0 < a1 ∧ a1 < 64) (ha2 : 0 < a2 ∧ a2 < 64) (ha3 : 0 < a3 ∧ a3 < 64)
    (Y : Fin 11 → Fin 11 → Bool) (src : Fin 11 → Fin 3) (Yinv : Fin 11 → Fin 11 → Bool)
    (horth : ∀ p : Fin 11, ∀ j : Fin 6,
      dot (Y p) (slice (P 6) (vec6 (pick3 a1 a2 a3 (src p))) (basisVec 6 j)) = false)
    (hinv : ∀ k q : Fin 11,
      lx (List.finRange 11) (fun p => Yinv k p && Y p q) = decide (k = q)) :
    18 ≤ sumList (List.finRange r) (fun t =>
      let p1 := dot (u t) (vec6 a1)
      let p2 := dot (u t) (vec6 a2)
      let p3 := dot (u t) (vec6 a3)
      (if p1 then 1 else 0) + (if p2 then 1 else 0) + (if p3 then 1 else 0) -
        (if p1 && p2 && p3 then 1 else 0)) := by
  let D1 := (List.finRange r).filter (fun t => dot (u t) (vec6 a1) && !(dot (u t) (vec6 a2) && dot (u t) (vec6 a3)))
  let D2 := (List.finRange r).filter (fun t => dot (u t) (vec6 a2) && !(dot (u t) (vec6 a1) && dot (u t) (vec6 a3)))
  let D3 := (List.finRange r).filter (fun t => dot (u t) (vec6 a3) && !(dot (u t) (vec6 a1) && dot (u t) (vec6 a2)))
  let I  := (List.finRange r).filter (fun t => dot (u t) (vec6 a1) && dot (u t) (vec6 a2) && dot (u t) (vec6 a3))
  have hlen_eq : D1.length + D2.length + D3.length + I.length + I.length =
      sumList (List.finRange r) (fun t =>
        let p1 := dot (u t) (vec6 a1); let p2 := dot (u t) (vec6 a2); let p3 := dot (u t) (vec6 a3)
        (if p1 then 1 else 0) + (if p2 then 1 else 0) + (if p3 then 1 else 0) -
          (if p1 && p2 && p3 then 1 else 0)) := by
    simp only [D1, D2, D3, I, length_filter_eq_sumList, ← sumList_add]
    apply sumList_congr; intro t _
    cases dot (u t) (vec6 a1) <;> cases dot (u t) (vec6 a2) <;> cases dot (u t) (vec6 a3) <;> rfl
  let b1 : Nat → Fin 6 → Bool := fun x => vec6 (x % 64)
  let b2 : Nat → Fin 6 → Bool := fun x => vec6 ((x / 64) % 64)
  let b3 : Nat → Fin 6 → Bool := fun x => vec6 (x / 4096)
  let psi : Nat → List Bool := fun x =>
    D1.map (fun t => dot (v t) (b1 x)) ++
    D2.map (fun t => dot (v t) (b2 x)) ++
    D3.map (fun t => dot (v t) (b3 x)) ++
    I.map (fun t => dot (v t) (b1 x) ^^ dot (v t) (b2 x)) ++
    I.map (fun t => dot (v t) (b1 x) ^^ dot (v t) (b3 x))
  have hpsi_len : ∀ x, (psi x).length = D1.length + D2.length + D3.length + I.length + I.length := by
    intro x; simp only [psi, List.length_append, List.length_map]
  have hpsi_inj : ∀ x ∈ List.range (2 ^ 18), ∀ y ∈ List.range (2 ^ 18), psi x = psi y → x = y := by
    intro x hx y hy heq
    have hx' := List.mem_range.mp hx; have hy' := List.mem_range.mp hy
    -- Extract equality of all 5 segments via List.append_inj
    have h4 := List.append_inj heq (by simp)
    have h3 := List.append_inj h4.1 (by simp)
    have h2 := List.append_inj h3.1 (by simp)
    have h1 := List.append_inj h2.1 (by simp)
    have hd1 : ∀ t ∈ D1, dot (v t) (b1 x) = dot (v t) (b1 y) := List.map_inj_left.mp h1.1
    have hd2 : ∀ t ∈ D2, dot (v t) (b2 x) = dot (v t) (b2 y) := List.map_inj_left.mp h1.2
    have hd3 : ∀ t ∈ D3, dot (v t) (b3 x) = dot (v t) (b3 y) := List.map_inj_left.mp h2.2
    have hi12 : ∀ t ∈ I, (dot (v t) (b1 x) ^^ dot (v t) (b2 x)) = (dot (v t) (b1 y) ^^ dot (v t) (b2 y)) :=
      List.map_inj_left.mp h3.2
    have hi13 : ∀ t ∈ I, (dot (v t) (b1 x) ^^ dot (v t) (b3 x)) = (dot (v t) (b1 y) ^^ dot (v t) (b3 y)) :=
      List.map_inj_left.mp h4.2
    let c1 : Fin 6 → Bool := xorVec (b1 x) (b1 y)
    let c2 : Fin 6 → Bool := xorVec (b2 x) (b2 y)
    let c3 : Fin 6 → Bool := xorVec (b3 x) (b3 y)
    have hc1_d1 : ∀ t ∈ D1, dot (v t) c1 = false := fun t ht => by
      simp only [c1, dot_xorVec, hd1 t ht, Bool.xor_self]
    have hc2_d2 : ∀ t ∈ D2, dot (v t) c2 = false := fun t ht => by
      simp only [c2, dot_xorVec, hd2 t ht, Bool.xor_self]
    have hc3_d3 : ∀ t ∈ D3, dot (v t) c3 = false := fun t ht => by
      simp only [c3, dot_xorVec, hd3 t ht, Bool.xor_self]
    have hci12 : ∀ t ∈ I, dot (v t) c1 = dot (v t) c2 := fun t ht => by
      have h' := hi12 t ht; simp only [c1, c2, dot_xorVec]; revert h'
      cases dot (v t) (b1 x) <;> cases dot (v t) (b2 x) <;> cases dot (v t) (b1 y) <;> cases dot (v t) (b2 y) <;> decide
    have hci13 : ∀ t ∈ I, dot (v t) c1 = dot (v t) c3 := fun t ht => by
      have h' := hi13 t ht; simp only [c1, c3, dot_xorVec]; revert h'
      cases dot (v t) (b1 x) <;> cases dot (v t) (b3 x) <;> cases dot (v t) (b1 y) <;> cases dot (v t) (b3 y) <;> decide
    -- Show slice(a1, c1) = slice(a2, c2) = slice(a3, c3) = lx I (fun t => dot (v t) c1 && w t ·)
    have hs1 : ∀ k : Fin 11, slice (P 6) (vec6 a1) c1 k = lx I (fun t => dot (v t) c1 && w t k) := by
      intro k; rw [slice_scheme h]
      simp only [I, ← lx_filter]; apply lx_congr; intro t _
      by_cases h1t : dot (u t) (vec6 a1) = true
      · by_cases h23 : (dot (u t) (vec6 a2) && dot (u t) (vec6 a3)) = true
        · have ⟨h2t, h3t⟩ := Bool.and_eq_true_iff.mp h23
          simp [h1t, h2t, h3t]
        · have htD1 : t ∈ D1 := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [h1t, h23]⟩
          have hz := hc1_d1 t htD1
          have h23f : (dot (u t) (vec6 a2) && dot (u t) (vec6 a3)) = false := by simpa using h23
          simp only [h1t, Bool.true_and, hz, Bool.false_and]
          cases dot (u t) (vec6 a2) <;> cases dot (u t) (vec6 a3) <;> simp_all
      · have h1f : dot (u t) (vec6 a1) = false := by simpa using h1t
        simp [h1f]
    have hs2 : ∀ k : Fin 11, slice (P 6) (vec6 a2) c2 k = lx I (fun t => dot (v t) c1 && w t k) := by
      intro k
      have hmid : slice (P 6) (vec6 a2) c2 k = lx I (fun t => dot (v t) c2 && w t k) := by
        rw [slice_scheme h]; simp only [I, ← lx_filter]; apply lx_congr; intro t _
        by_cases h2t : dot (u t) (vec6 a2) = true
        · by_cases h13 : (dot (u t) (vec6 a1) && dot (u t) (vec6 a3)) = true
          · have ⟨h1t, h3t⟩ := Bool.and_eq_true_iff.mp h13
            simp [h1t, h2t, h3t]
          · have htD2 : t ∈ D2 := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [h2t, h13]⟩
            have hz := hc2_d2 t htD2
            simp only [h2t, Bool.true_and, hz, Bool.false_and]
            cases dot (u t) (vec6 a1) <;> cases dot (u t) (vec6 a3) <;> simp_all
        · have h2f : dot (u t) (vec6 a2) = false := by simpa using h2t
          simp [h2f]
      rw [hmid]; apply lx_congr; intro t ht; rw [hci12 t ht]
    have hs3 : ∀ k : Fin 11, slice (P 6) (vec6 a3) c3 k = lx I (fun t => dot (v t) c1 && w t k) := by
      intro k
      have hmid : slice (P 6) (vec6 a3) c3 k = lx I (fun t => dot (v t) c3 && w t k) := by
        rw [slice_scheme h]; simp only [I, ← lx_filter]; apply lx_congr; intro t _
        by_cases h3t : dot (u t) (vec6 a3) = true
        · by_cases h12 : (dot (u t) (vec6 a1) && dot (u t) (vec6 a2)) = true
          · have ⟨h1t, h2t⟩ := Bool.and_eq_true_iff.mp h12
            simp [h1t, h2t, h3t]
          · have htD3 : t ∈ D3 := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [h3t, h12]⟩
            have hz := hc3_d3 t htD3
            simp only [h3t, Bool.true_and, hz, Bool.false_and]
            cases dot (u t) (vec6 a1) <;> cases dot (u t) (vec6 a2) <;> simp_all
        · have h3f : dot (u t) (vec6 a3) = false := by simpa using h3t
          simp [h3f]
      rw [hmid]; apply lx_congr; intro t ht; rw [hci13 t ht]
    let z : Fin 11 → Bool := fun k => lx I (fun t => dot (v t) c1 && w t k)
    have hYz : ∀ p : Fin 11, dot (Y p) z = false := by
      intro p
      have hsrc : ∀ (a : Nat) (c : Fin 6 → Bool), (∀ k, slice (P 6) (vec6 a) c k = z k) →
          (∀ j : Fin 6, dot (Y p) (slice (P 6) (vec6 a) (basisVec 6 j)) = false) → dot (Y p) z = false := by
        intro a c hsc h0
        unfold dot
        have hstep : ∀ k : Fin 11, (Y p k && z k) =
            lx (List.finRange 6) (fun j => c j && (Y p k && slice (P 6) (vec6 a) (basisVec 6 j) k)) := by
          intro k; rw [← hsc k, slice_linear_b, lx_and_left]
          apply lx_congr; intro j _
          cases Y p k <;> cases c j <;> cases slice (P 6) (vec6 a) (basisVec 6 j) k <;> rfl
        rw [lx_congr (fun k _ => hstep k), lx_comm]
        rw [lx_congr (g := fun _ => false), lx_false]
        intro j _; rw [← lx_and_left]; have := h0 j; unfold dot at this; rw [this, Bool.and_false]
      match hsp : src p with
      | ⟨0, _⟩ => exact hsrc a1 c1 hs1 (fun j => by have := horth p j; rwa [hsp, pick3] at this)
      | ⟨1, _⟩ => exact hsrc a2 c2 hs2 (fun j => by have := horth p j; rwa [hsp, pick3] at this)
      | ⟨2, _⟩ => exact hsrc a3 c3 hs3 (fun j => by have := horth p j; rwa [hsp, pick3] at this)
    have hz0 : ∀ k : Fin 11, z k = false := by
      intro k
      have h1 : lx (List.finRange 11) (fun p => Yinv k p && dot (Y p) z) = false := by
        rw [lx_congr (g := fun _ => false), lx_false]; intro p _; rw [hYz p, Bool.and_false]
      have h2 : lx (List.finRange 11) (fun p => Yinv k p && dot (Y p) z) = z k := by
        unfold dot
        have st1 : ∀ p : Fin 11, (Yinv k p && lx (List.finRange 11) (fun q => Y p q && z q)) =
            lx (List.finRange 11) (fun q => (Yinv k p && Y p q) && z q) := by
          intro p; rw [lx_and_left]; apply lx_congr; intro q _
          cases Yinv k p <;> cases Y p q <;> cases z q <;> rfl
        rw [lx_congr (fun p _ => st1 p), lx_comm]
        have st2 : ∀ q : Fin 11, lx (List.finRange 11) (fun p => (Yinv k p && Y p q) && z q) =
            (decide (k = q) && z q) := by
          intro q; rw [← lx_and_right, hinv k q]
        rw [lx_congr (fun q _ => st2 q), lx_finRange_singleton k]
        · simp
        · intro q hq; have hne : k ≠ q := fun e => hq e.symm; simp [hne]
      rw [h2] at h1; exact h1
    have hc1z := poly_slice_inj (vec6 a1) (nonzero_vec6 a1 ha1.1 ha1.2) c1 (fun k => (hs1 k).trans (hz0 k))
    have hc2z := poly_slice_inj (vec6 a2) (nonzero_vec6 a2 ha2.1 ha2.2) c2 (fun k => (hs2 k).trans (hz0 k))
    have hc3z := poly_slice_inj (vec6 a3) (nonzero_vec6 a3 ha3.1 ha3.2) c3 (fun k => (hs3 k).trans (hz0 k))
    have hb1_eq : x % 64 = y % 64 := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 6
      · have := hc1z ⟨i, hi⟩; simp only [c1, xorVec, b1, vec6] at this
        cases h1 : (x % 64).testBit i <;> cases h2 : (y % 64).testBit i <;> simp_all
      · have p : 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt x (by decide)) p),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt y (by decide)) p)]
    have hb2_eq : (x / 64) % 64 = (y / 64) % 64 := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 6
      · have := hc2z ⟨i, hi⟩; simp only [c2, xorVec, b2, vec6] at this
        cases h1 : ((x / 64) % 64).testBit i <;> cases h2 : ((y / 64) % 64).testBit i <;> simp_all
      · have p : 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt (x / 64) (by decide)) p),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt (y / 64) (by decide)) p)]
    have hb3_eq : x / 4096 = y / 4096 := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 6
      · have := hc3z ⟨i, hi⟩; simp only [c3, xorVec, b3, vec6] at this
        cases h1 : (x / 4096).testBit i <;> cases h2 : (y / 4096).testBit i <;> simp_all
      · have p : 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)
        have hx3 : x / 4096 < 64 := by omega
        have hy3 : y / 4096 < 64 := by omega
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx3 p),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy3 p)]
    omega
  have hnd : ((List.range (2 ^ 18)).map psi).Nodup :=
    nodup_map_of_inj_on psi _ hpsi_inj List.nodup_range
  have hsub : (List.range (2 ^ 18)).map psi ⊆ allBools (D1.length + D2.length + D3.length + I.length + I.length) := by
    intro l hl; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    have := mem_allBools (psi x); rwa [hpsi_len x] at this
  have hle := hnd.length_le_of_subset hsub
  simp only [List.length_map, List.length_range, length_allBools] at hle
  rw [← hlen_eq]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

end P6Kernel

#print axioms P6Kernel.P6_irred5_active_ge10
#print axioms P6Kernel.P6_k3_cut
