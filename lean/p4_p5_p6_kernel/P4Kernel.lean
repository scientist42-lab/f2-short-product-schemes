import Meaning

/-!
# Pure Lean-4-Kernel Proof of P4 >= 9 (`P4_no_scheme_8`)

- ZERO `native_decide` (only kernel reduction / `decide` on tiny finite checks).
- ZERO `sorry`, ZERO custom axioms, ZERO Mathlib.
- Uses `Meaning.IsScheme3` and `IsScheme` verbatim from `Meaning.lean`.
- Proof structure:
  1. Universal 1D polynomial slice rank lemma `poly_slice_rank_ge`: for every `n >= 1`
     and every nonzero `a : Fin n -> Bool`, `n <= (active u a).length` (triangularity at lowest set bit).
  2. Parity identity on 2D planes `<a, b>`:
     `2 * (active2 u a b).length = |active u a| + |active u b| + |active u (a xor b)| >= 12`,
     hence `6 <= (active2 u a b).length` for all 35 2D planes of F2^4.
  3. Generic O(d^3) independence certificate lemma `indep_of_inv`:
     an explicit `d x d` F2 inverse `Y * inv = I_d` certifies linear independence without `allBools d`.
  4. 16 explicit 7x7 F2 inverse certificates prove `7 <= (active2 u a b).length` on all 16 rank-7 planes.
  5. Double counting over the 35 planes:
     `226 = 16 * 7 + 19 * 6 <= sum_{E in planes35} |active2 u E| = sum_{t : Fin 8} hits(u t) <= 8 * 28 = 224`.
-/

open Meaning

namespace P4Kernel

/-- Full product of two degree-<n polynomials over F2 (verbatim from Cell4.lean). -/
def P (n : Nat) : Fin n → Fin n → Fin (2 * n - 1) → Bool :=
  fun i j k => decide (i.val + j.val = k.val)

/-! ### Self-contained finite Nat sums (version-independent) -/

def sumList {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumList xs f

theorem sumList_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumList_le {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumList]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, List.length_cons, ih, Nat.succ_mul]; omega

theorem sumList_comm {α β : Type} (l : List α) (l' : List β) (g : α → β → Nat) :
    sumList l (fun x => sumList l' (fun y => g x y)) =
    sumList l' (fun y => sumList l (fun x => g x y)) := by
  induction l with
  | nil =>
    simp only [sumList]
    induction l' with
    | nil => rfl
    | cons y ys ih' => simp only [sumList, ← ih']
  | cons x xs ih =>
    simp only [sumList, ih, sumList_add]

theorem length_filter_eq_sumList {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = sumList l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, sumList, ih] <;> omega

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

/-! ### Helper for singleton XOR sums on `List.finRange` -/

theorem lx_finRange_singleton {d : Nat} (l0 : Fin d) (f : Fin d → Bool)
    (hzero : ∀ l : Fin d, l ≠ l0 → f l = false) :
    lx (List.finRange d) f = f l0 := by
  have hmem : l0 ∈ List.finRange d := List.mem_finRange l0
  rw [lx_erase hmem]
  have hnd : (List.finRange d).Nodup := List.nodup_finRange d
  have hrest : lx ((List.finRange d).erase l0) f = false := by
    rw [lx_congr (g := fun _ => false), lx_false]
    intro l hl
    have hne : l ≠ l0 := by
      intro heq
      rw [heq] at hl
      exact List.Nodup.not_mem_erase hnd hl
    exact hzero l hne
  rw [hrest, Bool.xor_false]

/-! ### 1. Universal 1D slice rank bound for P_n (any n >= 1) -/

/-- Minimum index `i : Fin n` where `f i = true`, given existence. -/
def findMinBool : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, f =>
    if f ⟨0, Nat.zero_lt_succ n⟩ then some ⟨0, Nat.zero_lt_succ n⟩
    else (findMinBool n (fun i => f i.succ)).map Fin.succ

theorem findMinBool_spec : ∀ (n : Nat) (f : Fin n → Bool),
    (∃ i, f i = true) → ∃ m, findMinBool n f = some m ∧ f m = true ∧ ∀ j : Fin n, j.val < m.val → f j = false
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, ⟨i, hi⟩ => by
    unfold findMinBool
    cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ with
    | true =>
      refine ⟨⟨0, Nat.zero_lt_succ n⟩, by simp, h0, ?_⟩
      intro j hj; simp at hj
    | false =>
      have hex : ∃ i' : Fin n, f i'.succ = true := by
        cases i using Fin.cases with
        | zero => simp_all
        | succ i' => exact ⟨i', hi⟩
      obtain ⟨m', hm', hfm', hmin'⟩ := findMinBool_spec n (fun i => f i.succ) hex
      refine ⟨m'.succ, by simp [hm'], hfm', ?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact h0
      | succ j' => exact hmin' j' (by simp [Fin.val_succ] at hj; omega)

def basisVec (n : Nat) (l : Fin n) : Fin n → Bool := fun j => decide (j = l)

theorem slice_P_basis (n : Nat) (a : Fin n → Bool) (l : Fin n) (k : Fin (2 * n - 1)) :
    slice (P n) a (basisVec n l) k =
      if h : l.val ≤ k.val ∧ k.val - l.val < n then a ⟨k.val - l.val, h.2⟩ else false := by
  unfold slice P basisVec
  have inner : ∀ i : Fin n,
      lx (List.finRange n) (fun j => a i && decide (j = l) && decide (i.val + j.val = k.val)) =
      (a i && decide (i.val + l.val = k.val)) := by
    intro i
    rw [lx_finRange_singleton l]
    · simp
    · intro j hj; simp [hj]
  rw [lx_congr (fun i _ => inner i)]
  by_cases h : l.val ≤ k.val ∧ k.val - l.val < n
  · rw [dite_eq_left h]
    let i0 : Fin n := ⟨k.val - l.val, h.2⟩
    rw [lx_finRange_singleton i0]
    · have : i0.val + l.val = k.val := by simp [i0]; omega
      simp [this]; rfl
    · intro i hi
      have : i.val + l.val ≠ k.val := by
        intro heq; apply hi; apply Fin.ext; simp [i0]; omega
      simp [this]
  · rw [dite_eq_right h]
    rw [lx_congr (g := fun _ => false), lx_false]
    intro i _
    have : i.val + l.val ≠ k.val := by
      intro heq; apply h; exact ⟨by omega, by have := i.isLt; omega⟩
    simp [this]

/-- Universal 1D slice lower bound: for every n >= 1 and nonzero a, at least n terms are active on a. -/
theorem poly_slice_rank_ge {n r : Nat} {u v : Fin r → Fin n → Bool} {w : Fin r → Fin (2 * n - 1) → Bool}
    (h : IsScheme3 (P n) r u v w) (a : Fin n → Bool) (ha : ∃ i, a i = true) :
    n ≤ (active u a).length := by
  obtain ⟨k0, _, hak0, hamin⟩ := findMinBool_spec n a ha
  apply weight_bound h a (basisVec n)
  intro c hc
  obtain ⟨l0, _, hcl0, hcmin⟩ := findMinBool_spec n c hc
  have hk_lt : k0.val + l0.val < 2 * n - 1 := by
    have := k0.isLt; have := l0.isLt; omega
  refine ⟨⟨k0.val + l0.val, hk_lt⟩, ?_⟩
  rw [lx_finRange_singleton l0]
  · rw [hcl0, slice_P_basis]
    have hcond : l0.val ≤ k0.val + l0.val ∧ (k0.val + l0.val) - l0.val < n := by
      have := k0.isLt; omega
    rw [dite_eq_left hcond, Bool.true_and]
    have heq : (⟨(k0.val + l0.val) - l0.val, hcond.2⟩ : Fin n) = k0 := by
      apply Fin.ext; simp
    rw [heq]; exact hak0
  · intro l hl
    by_cases hlt : l.val < l0.val
    · rw [hcmin l hlt]; rfl
    · have hgt : l0.val < l.val := by
        have hne : l.val ≠ l0.val := fun e => hl (Fin.ext e)
        omega
      rw [slice_P_basis]
      by_cases hcnd : l.val ≤ k0.val + l0.val ∧ (k0.val + l0.val) - l.val < n
      · rw [dite_eq_left hcnd]
        have hlt2 : (k0.val + l0.val) - l.val < k0.val := by omega
        rw [hamin ⟨(k0.val + l0.val) - l.val, hcnd.2⟩ hlt2, Bool.and_false]
      · rw [dite_eq_right hcnd, Bool.and_false]

/-! ### 2. O(d^3) independence certificate via explicit F2 inverse -/

theorem indep_of_inv {d m : Nat} (y : Fin d → Fin m → Bool)
    (cols : Fin d → Fin m) (inv : Fin d → Fin d → Bool)
    (hinv : ∀ p q : Fin d, lx (List.finRange d) (fun r => y p (cols r) && inv r q) = decide (p = q)) :
    ∀ c : Fin d → Bool, (∃ l, c l = true) →
      ∃ k, lx (List.finRange d) (fun l => c l && y l k) = true := by
  intro c ⟨l0, hl0⟩
  by_cases hex : ∃ k, lx (List.finRange d) (fun l => c l && y l k) = true
  · exact hex
  · exfalso
    have hall : ∀ k, lx (List.finRange d) (fun l => c l && y l k) = false := by
      intro k
      cases hv : lx (List.finRange d) (fun l => c l && y l k)
      · rfl
      · exact absurd ⟨k, hv⟩ hex
    have lhs_false : lx (List.finRange d)
        (fun r => lx (List.finRange d) (fun l => c l && y l (cols r)) && inv r l0) = false := by
      rw [lx_congr (g := fun _ => false), lx_false]
      intro r _; rw [hall (cols r)]; rfl
    have lhs_eq : lx (List.finRange d)
        (fun r => lx (List.finRange d) (fun l => c l && y l (cols r)) && inv r l0) = c l0 := by
      have step1 : ∀ r : Fin d,
          (lx (List.finRange d) (fun l => c l && y l (cols r)) && inv r l0) =
          lx (List.finRange d) (fun l => c l && (y l (cols r) && inv r l0)) := by
        intro r
        rw [lx_and_right]
        apply lx_congr; intro l _
        cases c l <;> cases y l (cols r) <;> cases inv r l0 <;> rfl
      rw [lx_congr (fun r _ => step1 r), lx_comm]
      have step2 : ∀ l : Fin d,
          lx (List.finRange d) (fun r => c l && (y l (cols r) && inv r l0)) =
          (c l && decide (l = l0)) := by
        intro l; rw [← lx_and_left, hinv l l0]
      rw [lx_congr (fun l _ => step2 l), lx_finRange_singleton l0]
      · simp
      · intro l hl; simp [hl]
    rw [lhs_eq, hl0] at lhs_false
    exact Bool.noConfusion lhs_false

/-! ### 3. 2D plane active count, parity identity, and rank-7 certificate lemma -/

def active2 {na r : Nat} (u : Fin r → Fin na → Bool) (a b : Fin na → Bool) : List (Fin r) :=
  (List.finRange r).filter (fun t => dot (u t) a || dot (u t) b)

def xorVec {n : Nat} (a b : Fin n → Bool) : Fin n → Bool := fun i => a i ^^ b i

theorem dot_xorVec {n : Nat} (x a b : Fin n → Bool) :
    dot x (xorVec a b) = (dot x a ^^ dot x b) := by
  unfold dot xorVec
  rw [← lx_xor]
  apply lx_congr; intro i _
  cases x i <;> cases a i <;> cases b i <;> rfl

theorem two_mul_active2 {na r : Nat} (u : Fin r → Fin na → Bool) (a b : Fin na → Bool) :
    2 * (active2 u a b).length =
      (active u a).length + (active u b).length + (active u (xorVec a b)).length := by
  unfold active2 active
  simp only [length_filter_eq_sumList]
  have h2 : ∀ l : List (Fin r), ∀ f : Fin r → Nat, 2 * sumList l f = sumList l (fun t => 2 * f t) := by
    intro l f; induction l with
    | nil => simp [sumList]
    | cons x xs ih => simp only [sumList]; omega
  rw [h2, ← sumList_add, ← sumList_add]
  apply sumList_congr; intro t _
  rw [dot_xorVec]
  cases dot (u t) a <;> cases dot (u t) b <;> rfl

theorem slice_active2 {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) (a b : Fin na → Bool) (useB : Bool) (y : Fin nb → Bool) (k : Fin nc) :
    slice T (if useB then b else a) y k =
      lx (active2 u a b) (fun t => (dot (u t) (if useB then b else a) && dot (v t) y) && w t k) := by
  rw [slice_scheme h, active2, ← lx_filter]
  apply lx_congr; intro t _
  cases useB <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    cases dot (u t) a <;> cases dot (u t) b <;> cases dot (v t) y <;> cases w t k <;> rfl

theorem active2_rank_le {na nb nc r d : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) (a b : Fin na → Bool)
    (useB : Fin d → Bool) (ys : Fin d → Fin nb → Bool)
    (cols : Fin d → Fin nc) (inv : Fin d → Fin d → Bool)
    (hinv : ∀ p q : Fin d,
      lx (List.finRange d) (fun s => slice T (if useB p then b else a) (ys p) (cols s) && inv s q) = decide (p = q)) :
    d ≤ (active2 u a b).length := by
  refine rank_le (active2 u a b) w
    (fun l t => dot (u t) (if useB l then b else a) && dot (v t) (ys l))
    (fun l => slice T (if useB l then b else a) (ys l))
    (fun l k => slice_active2 h a b (useB l) (ys l) k) ?_
  exact indep_of_inv (fun l => slice T (if useB l then b else a) (ys l)) cols inv hinv

/-! ### 4. Concrete F2^4 bitmask encoding & 16 rank-7 certificates -/

def vec4 (m : Nat) : Fin 4 → Bool := fun i => m.testBit i.val

def mask4 (v : Fin 4 → Bool) : Nat :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) + (if v 3 then 8 else 0)

theorem vec4_mask4 (v : Fin 4 → Bool) : vec4 (mask4 v) = v := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp [vec4, mask4]; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> decide

theorem mask4_lt (v : Fin 4 → Bool) : mask4 v < 16 := by
  unfold mask4; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> decide

theorem xorVec_vec4 (a b : Nat) :
    xorVec (vec4 a) (vec4 b) = vec4 (a ^^^ b) := by
  funext i
  simp [xorVec, vec4, Nat.testBit_xor]



def rk6Planes : List (Nat × Nat) :=
  [(1, 2), (1, 4), (1, 6), (2, 4), (2, 5), (2, 8), (2, 12), (3, 4), (3, 5), (3, 9), (3, 12), (4, 8), (4, 10), (5, 9), (5, 10), (6, 8), (6, 9), (6, 10), (7, 9)]

/-- Certificate tuple: `(a, b, useB_list, j_list, inv_row_masks)` for each of the 16 rank-7 planes. -/
def rk7Certs : List (Nat × Nat × List Bool × List Nat × List Nat) := [
  (1, 8, [false, false, false, false, true, true, true], [0, 1, 2, 3, 1, 2, 3], [1, 2, 4, 8, 16, 32, 64]),
  (1, 10, [false, false, false, false, true, true, true], [0, 1, 2, 3, 1, 2, 3], [1, 2, 4, 8, 20, 40, 84]),
  (1, 12, [false, false, false, false, true, true, true], [0, 1, 2, 3, 1, 2, 3], [1, 2, 4, 8, 24, 56, 120]),
  (1, 14, [false, false, false, false, true, true, true], [0, 1, 2, 3, 1, 2, 3], [1, 2, 4, 8, 28, 52, 104]),
  (2, 9, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 2, 3], [20, 1, 2, 4, 8, 34, 68]),
  (2, 13, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 2, 3], [22, 1, 2, 4, 8, 42, 110]),
  (3, 8, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 2, 3], [23, 22, 20, 16, 24, 32, 64]),
  (3, 13, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 2, 3], [20, 21, 23, 19, 27, 44, 127]),
  (4, 9, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 1, 3], [18, 36, 1, 2, 4, 8, 66]),
  (4, 11, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 1, 3], [55, 37, 1, 2, 4, 8, 70]),
  (5, 8, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 1, 3], [37, 18, 36, 16, 32, 24, 64]),
  (5, 11, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 1, 3], [18, 36, 19, 38, 23, 46, 113]),
  (6, 11, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 1, 3], [19, 38, 39, 37, 33, 41, 68]),
  (7, 8, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 1, 3], [19, 38, 52, 16, 32, 56, 64]),
  (7, 10, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 1, 3], [39, 52, 18, 36, 50, 30, 114]),
  (7, 11, [false, false, false, false, true, true, true], [0, 1, 2, 3, 0, 1, 3], [52, 19, 38, 55, 21, 42, 98])
]

def rk7Planes : List (Nat × Nat) := rk7Certs.map (fun c => (c.1, c.2.1))

def planes35 : List (Nat × Nat) := rk7Planes ++ rk6Planes

def sliceP4Bit (m : Nat) (j : Nat) (k : Nat) : Bool :=
  (m <<< j).testBit k

theorem slice_P4_eq_bit (m : Nat) (hm : m < 16) (j : Fin 4) (k : Fin 7) :
    slice (P 4) (vec4 m) (basisVec 4 j) k = sliceP4Bit m j.val k.val := by
  rw [slice_P_basis]
  unfold sliceP4Bit vec4
  by_cases h : j.val ≤ k.val ∧ k.val - j.val < 4
  · rw [dite_eq_left h, Nat.testBit_shiftLeft]
    have hge : j.val ≤ k.val := h.1
    simp [hge]
  · rw [dite_eq_right h, Nat.testBit_shiftLeft]
    by_cases hge : j.val ≤ k.val
    · simp only [hge, decide_true, Bool.true_and]
      have h4 : 4 ≤ k.val - j.val := by omega
      have hp : 16 ≤ 2 ^ (k.val - j.val) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h4
        simpa using this
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hp)).symm
    · simp [hge]

def checkCert (cert : Nat × Nat × List Bool × List Nat × List Nat) : Bool :=
  let (a, b, useB, js, inv) := cert
  decide (a < 16) && decide (b < 16) &&
  (List.finRange 7).all (fun p =>
    (js.getD p.val 0 < 4) &&
    (List.finRange 7).all (fun q =>
      lx (List.finRange 7) (fun s =>
        let m := if useB.getD p.val false then b else a
        sliceP4Bit m (js.getD p.val 0) s.val && (inv.getD s.val 0).testBit q.val) == decide (p = q)))

theorem all_rk7Certs_valid : rk7Certs.all checkCert = true := by decide

theorem cert_implies_ge7 {r : Nat} {u v : Fin r → Fin 4 → Bool} {w : Fin r → Fin 7 → Bool}
    (h : IsScheme3 (P 4) r u v w) (cert : Nat × Nat × List Bool × List Nat × List Nat)
    (hc : checkCert cert = true) :
    7 ≤ (active2 u (vec4 cert.1) (vec4 cert.2.1)).length := by
  rcases cert with ⟨a, b, useB, js, inv⟩
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨ha, hb⟩, hrows⟩
  have hjs : ∀ p : Fin 7, js.getD p.val 0 < 4 := fun p => (hrows p (List.mem_finRange p)).1
  apply active2_rank_le h (vec4 a) (vec4 b)
    (fun p => useB.getD p.val false)
    (fun p => basisVec 4 ⟨js.getD p.val 0, hjs p⟩)
    (fun s => s)
    (fun s q => (inv.getD s.val 0).testBit q.val)
  intro p q
  have hrow := (hrows p (List.mem_finRange p)).2 q (List.mem_finRange q)
  rw [← hrow]
  apply lx_congr; intro s _
  cases useB.getD p.val false <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [slice_P4_eq_bit a ha ⟨js.getD p.val 0, hjs p⟩ s]
  · rw [slice_P4_eq_bit b hb ⟨js.getD p.val 0, hjs p⟩ s]

def checkPlaneValid (e : Nat × Nat) : Bool :=
  decide (0 < e.1) && decide (e.1 < 16) &&
  decide (0 < e.2) && decide (e.2 < 16) &&
  decide (0 < (e.1 ^^^ e.2))

theorem all_rk6Planes_valid : rk6Planes.all checkPlaneValid = true := by decide

theorem nonzero_vec4 (m : Nat) (hpos : 0 < m) (hlt : m < 16) : ∃ i : Fin 4, vec4 m i = true := by
  have : ∃ i : Fin 4, m.testBit i.val = true := by
    revert m
    have hall : ∀ m : Fin 16, 0 < m.val → ∃ i : Fin 4, m.val.testBit i.val = true := by decide
    intro m hpos hlt
    exact hall ⟨m, hlt⟩ hpos
  exact this

theorem plane_ge6 {r : Nat} {u v : Fin r → Fin 4 → Bool} {w : Fin r → Fin 7 → Bool}
    (h : IsScheme3 (P 4) r u v w) (e : Nat × Nat) (he : checkPlaneValid e = true) :
    6 ≤ (active2 u (vec4 e.1) (vec4 e.2)).length := by
  simp only [checkPlaneValid, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨ha0, ha16⟩, hb0⟩, hb16⟩, hxor0⟩
  have h1 := poly_slice_rank_ge h (vec4 e.1) (nonzero_vec4 e.1 ha0 ha16)
  have h2 := poly_slice_rank_ge h (vec4 e.2) (nonzero_vec4 e.2 hb0 hb16)
  have hxor16 : (e.1 ^^^ e.2) < 16 := by
    have : ∀ a b : Fin 16, (a.val ^^^ b.val) < 16 := by decide
    exact this ⟨e.1, ha16⟩ ⟨e.2, hb16⟩
  have h3 := poly_slice_rank_ge h (vec4 (e.1 ^^^ e.2)) (nonzero_vec4 (e.1 ^^^ e.2) hxor0 hxor16)
  have htw := two_mul_active2 u (vec4 e.1) (vec4 e.2)
  rw [xorVec_vec4 e.1 e.2] at htw
  omega

/-- Each vector `m < 16` activates at most 28 of the 35 planes. -/
theorem hit_bound_all : ∀ m : Fin 16,
    (planes35.filter (fun e => dot (vec4 m.val) (vec4 e.1) || dot (vec4 m.val) (vec4 e.2))).length ≤ 28 := by
  decide

theorem rk7Planes_len : rk7Planes.length = 16 := by decide
theorem rk6Planes_len : rk6Planes.length = 19 := by decide

theorem sum_rk7_ge {{r : Nat}} {{u v : Fin r → Fin 4 → Bool}} {{w : Fin r → Fin 7 → Bool}}
    (h : IsScheme3 (P 4) r u v w) :
    16 * 7 ≤ sumList rk7Planes (fun e => (active2 u (vec4 e.1) (vec4 e.2)).length) := by
  have h1 : sumList rk7Certs (fun _ => 7) ≤
      sumList rk7Certs (fun c => (active2 u (vec4 c.1) (vec4 c.2.1)).length) := by
    apply sumList_le
    intro c hc
    exact cert_implies_ge7 h c (List.all_eq_true.mp all_rk7Certs_valid c hc)
  have hmap : ∀ (l : List (Nat × Nat × List Bool × List Nat × List Nat)) (f : Nat × Nat → Nat),
      sumList (l.map (fun c => (c.1, c.2.1))) f = sumList l (fun c => f (c.1, c.2.1)) := by
    intro l f; induction l with
    | nil => rfl
    | cons x xs ih => simp [sumList, ih]
  rw [sumList_const] at h1
  unfold rk7Planes
  rw [hmap]
  have hlen : rk7Certs.length = 16 := by decide
  rw [hlen] at h1
  exact h1

theorem sum_rk6_ge {{r : Nat}} {{u v : Fin r → Fin 4 → Bool}} {{w : Fin r → Fin 7 → Bool}}
    (h : IsScheme3 (P 4) r u v w) :
    19 * 6 ≤ sumList rk6Planes (fun e => (active2 u (vec4 e.1) (vec4 e.2)).length) := by
  have h1 : sumList rk6Planes (fun _ => 6) ≤
      sumList rk6Planes (fun e => (active2 u (vec4 e.1) (vec4 e.2)).length) := by
    apply sumList_le
    intro e he
    exact plane_ge6 h e (List.all_eq_true.mp all_rk6Planes_valid e he)
  rw [sumList_const, rk6Planes_len] at h1
  exact h1

theorem sum_planes35_le {{r : Nat}} (u : Fin r → Fin 4 → Bool) :
    sumList planes35 (fun e => (active2 u (vec4 e.1) (vec4 e.2)).length) ≤ r * 28 := by
  have h1 : sumList planes35 (fun e => (active2 u (vec4 e.1) (vec4 e.2)).length) =
      sumList (List.finRange r) (fun t =>
        sumList planes35 (fun e => if dot (u t) (vec4 e.1) || dot (u t) (vec4 e.2) then 1 else 0)) := by
    rw [← sumList_comm]
    apply sumList_congr; intro e _
    unfold active2
    rw [length_filter_eq_sumList]
  rw [h1]
  have h2 : sumList (List.finRange r) (fun t =>
      sumList planes35 (fun e => if dot (u t) (vec4 e.1) || dot (u t) (vec4 e.2) then 1 else 0)) ≤
      sumList (List.finRange r) (fun _ => 28) := by
    apply sumList_le; intro t _
    rw [← length_filter_eq_sumList, ← vec4_mask4 (u t)]
    exact hit_bound_all ⟨mask4 (u t), mask4_lt (u t)⟩
  rw [sumList_const, List.length_finRange] at h2
  exact h2

/-- Main theorem: no bilinear F2-scheme of rank 8 computes P_4 (IsScheme3). -/
theorem P4_no_scheme_8 (u v : Fin 8 → Fin 4 → Bool) (w : Fin 8 → Fin 7 → Bool) :
    ¬ IsScheme3 (P 4) 8 u v w := by
  intro h
  have hlo1 := sum_rk7_ge h
  have hlo2 := sum_rk6_ge h
  have hhi := sum_planes35_le u
  unfold planes35 at hhi
  rw [sumList_append] at hhi
  omega

/-- Equivalent theorem for `IsScheme` (exact signature of Probe.lean / Meaning.lean). -/
theorem P4_no_scheme_8_fixed (u v : Fin 8 → Fin 4 → Bool) (w : Fin 8 → Fin 7 → Bool) :
    ¬ IsScheme (P 4) 8 u v w := by
  intro h
  exact P4_no_scheme_8 u v w ((isScheme_iff (P 4) 8 u v w).mp h)

end P4Kernel

#print axioms P4Kernel.P4_no_scheme_8
#print axioms P4Kernel.P4_no_scheme_8_fixed

