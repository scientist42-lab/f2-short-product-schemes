/-! Route B: meaning of the implied constraints (R) and (F) of enc.py, generic in the sizes and the tensor.
Definitions `tT` and `IsScheme` are copied verbatim from Probe.lean. No Mathlib. -/

/-- Truncated product T_n over F2: output k of (a*b mod x^n) contains a_i b_j iff i + j = k. -/
def tT (n : Nat) (i j k : Fin n) : Bool := decide (i.val + j.val = k.val)

/-- A scheme of length r for a tensor with n x n inputs and m outputs over F2. -/
def IsScheme {n m : Nat} (T : Fin n → Fin n → Fin m → Bool) (r : Nat)
    (u v : Fin r → Fin n → Bool) (w : Fin r → Fin m → Bool) : Prop :=
  ∀ i j k, (List.finRange r).foldl (fun acc t => acc ^^ (u t i && v t j && w t k)) false = T i j k

namespace Meaning

/-! ### XOR sums over lists -/

/-- XOR (sum over F2) of `f a` over the list. -/
def lx {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | a :: l, f => f a ^^ lx l f

theorem foldl_eq_lx {α : Type} (f : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun acc t => acc ^^ f t) b = (b ^^ lx l f) := by
  induction l generalizing b with
  | nil => simp [lx]
  | cons a l ih => simp only [List.foldl_cons, ih, lx]; cases b <;> cases f a <;> cases lx l f <;> rfl

theorem lx_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    lx l f = lx l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lx]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem lx_xor {α : Type} (l : List α) (f g : α → Bool) :
    lx l (fun a => f a ^^ g a) = (lx l f ^^ lx l g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lx, ih]; cases f a <;> cases g a <;> cases lx l f <;> cases lx l g <;> rfl

theorem lx_and_left {α : Type} (b : Bool) (l : List α) (f : α → Bool) :
    (b && lx l f) = lx l (fun a => b && f a) := by
  induction l with
  | nil => simp [lx]
  | cons a l ih => simp only [lx, ← ih]; cases b <;> cases f a <;> cases lx l f <;> rfl

theorem lx_and_right {α : Type} (b : Bool) (l : List α) (f : α → Bool) :
    (lx l f && b) = lx l (fun a => f a && b) := by
  simp only [Bool.and_comm _ b]; exact lx_and_left b l f

theorem lx_false {α : Type} (l : List α) : lx l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lx, ih]

theorem lx_comm {α β : Type} (l : List α) (l' : List β) (g : α → β → Bool) :
    lx l (fun a => lx l' (fun b => g a b)) = lx l' (fun b => lx l (fun a => g a b)) := by
  induction l with
  | nil => simp [lx, lx_false]
  | cons a l ih => simp only [lx, ih, lx_xor]

theorem lx_perm {α : Type} {l l' : List α} (h : l.Perm l') (f : α → Bool) : lx l f = lx l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [lx, ih]
  | swap a b l => simp only [lx]; cases f a <;> cases f b <;> cases lx l f <;> rfl
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem lx_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Bool) :
    lx l (fun a => p a && f a) = lx (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a = true
    · simp [lx, List.filter_cons, h, ih]
    · have : p a = false := by simpa using h
      simp [lx, List.filter_cons, this, ih]

theorem lx_erase {α : Type} [DecidableEq α] {l : List α} {t : α} (ht : t ∈ l) (f : α → Bool) :
    lx l f = (f t ^^ lx (l.erase t) f) := by
  have := lx_perm (List.perm_cons_erase ht) f
  simpa [lx] using this

/-! ### Slices -/

/-- Scalar product over F2. -/
def dot {n : Nat} (x y : Fin n → Bool) : Bool := lx (List.finRange n) (fun i => x i && y i)

/-- Scheme for a tensor with three independent sizes. -/
def IsScheme3 {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → Bool) (r : Nat)
    (u : Fin r → Fin na → Bool) (v : Fin r → Fin nb → Bool) (w : Fin r → Fin nc → Bool) : Prop :=
  ∀ i j k, lx (List.finRange r) (fun t => u t i && v t j && w t k) = T i j k

theorem isScheme_iff {n m : Nat} (T : Fin n → Fin n → Fin m → Bool) (r : Nat)
    (u v : Fin r → Fin n → Bool) (w : Fin r → Fin m → Bool) :
    IsScheme T r u v w ↔ IsScheme3 T r u v w := by
  unfold IsScheme IsScheme3
  simp only [foldl_eq_lx, Bool.false_xor]

/-- The slice `L_a(b)_k = sum_{i,j} a_i b_j T(i,j,k)`. -/
def slice {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → Bool) (a : Fin na → Bool)
    (b : Fin nb → Bool) : Fin nc → Bool :=
  fun k => lx (List.finRange na) (fun i => lx (List.finRange nb) (fun j => a i && b j && T i j k))

theorem lx_mul2 {α β : Type} (l : List α) (l' : List β) (f : α → Bool) (g : β → Bool) :
    (lx l f && lx l' g) = lx l (fun i => lx l' (fun j => f i && g j)) := by
  rw [lx_and_right]; apply lx_congr; intro i _; rw [lx_and_left]

theorem slice_scheme {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) (a : Fin na → Bool) (b : Fin nb → Bool) (k : Fin nc) :
    slice T a b k = lx (List.finRange r) (fun t => dot (u t) a && dot (v t) b && w t k) := by
  unfold slice
  have step1 : ∀ i j, (a i && b j && T i j k)
      = lx (List.finRange r) (fun t => a i && b j && (u t i && v t j && w t k)) := by
    intro i j; rw [← h i j k, lx_and_left]
  have e1 : lx (List.finRange na) (fun i => lx (List.finRange nb) (fun j => a i && b j && T i j k))
      = lx (List.finRange na) (fun i => lx (List.finRange r) (fun t => lx (List.finRange nb)
          (fun j => a i && b j && (u t i && v t j && w t k)))) := by
    apply lx_congr; intro i _
    simp only [step1]
    exact lx_comm (List.finRange nb) (List.finRange r) _
  rw [e1, lx_comm (List.finRange na) (List.finRange r)]
  apply lx_congr; intro t _
  unfold dot
  rw [lx_mul2, lx_and_right]
  apply lx_congr; intro i _
  rw [lx_and_right]
  apply lx_congr; intro j _
  cases a i <;> cases b j <;> cases u t i <;> cases v t j <;> cases w t k <;> rfl

/-! ### Counting lemma: d independent vectors in the span of |S| vectors force d <= |S| -/

/-- All Bool lists of length s. -/
def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | s + 1 => (allBools s).map (List.cons true) ++ (allBools s).map (List.cons false)

theorem length_allBools (s : Nat) : (allBools s).length = 2 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [allBools, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem mem_allBools : ∀ (l : List Bool), l ∈ allBools l.length
  | [] => by simp [allBools]
  | b :: l => by
    have ih := mem_allBools l
    cases b <;> simp [allBools, ih]

theorem nodup_map_of_inj_on {α β : Type} (f : α → β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, h, hn => by
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_of_inj_on f l (fun x hx y hy => h x (by simp [hx]) y (by simp [hy])) hn.2⟩
    rintro ⟨x, hx, hfx⟩
    exact hn.1 (by have := h x (by simp [hx]) a (by simp) hfx; rw [this] at hx; exact hx)

/-- Coefficient vector encoded in a natural number. -/
def cvec (d : Nat) (c : Nat) : Fin d → Bool := fun l => c.testBit l.val

theorem rank_le {m r d : Nat} (S : List (Fin r)) (ws : Fin r → Fin m → Bool)
    (N : Fin d → Fin r → Bool) (y : Fin d → Fin m → Bool)
    (hy : ∀ l k, y l k = lx S (fun t => N l t && ws t k))
    (hind : ∀ c : Fin d → Bool, (∃ l, c l = true) → ∃ k, lx (List.finRange d) (fun l => c l && y l k) = true) :
    d ≤ S.length := by
  -- signature of a coefficient vector on the terms of S
  let sig : (Fin d → Bool) → Fin r → Bool := fun c t => lx (List.finRange d) (fun l => c l && N l t)
  have key : ∀ c k, lx (List.finRange d) (fun l => c l && y l k) = lx S (fun t => sig c t && ws t k) := by
    intro c k
    have : ∀ l, (c l && y l k) = lx S (fun t => c l && (N l t && ws t k)) := by
      intro l; rw [hy, lx_and_left]
    simp only [this]
    rw [lx_comm]
    apply lx_congr; intro t _
    simp only [sig]
    rw [lx_and_right]
    apply lx_congr; intro l _
    cases c l <;> cases N l t <;> cases ws t k <;> rfl
  have sig_xor : ∀ c c' t, sig (fun l => xor (c l) (c' l)) t = xor (sig c t) (sig c' t) := by
    intro c c' t
    simp only [sig, ← lx_xor]
    apply lx_congr; intro l _
    cases c l <;> cases c' l <;> cases N l t <;> rfl
  -- a vector whose signature vanishes on S is zero
  have kernel_zero : ∀ c : Fin d → Bool, (∀ t ∈ S, sig c t = false) → ∀ l, c l = false := by
    intro c hc l
    cases hl : c l with
    | false => rfl
    | true =>
    obtain ⟨k, hk⟩ := hind c ⟨l, hl⟩
    rw [key, lx_congr (g := fun _ => false)] at hk
    · rw [lx_false] at hk; exact absurd hk (by decide)
    · intro t ht; rw [hc t ht]; rfl
  refine Nat.le_of_not_lt ?_
  intro hlt
  let sg : Nat → List Bool := fun c => S.map (fun t => sig (cvec d c) t)
  have inj : ∀ c ∈ List.range (2 ^ d), ∀ c' ∈ List.range (2 ^ d), sg c = sg c' → c = c' := by
    intro c hc c' hc' he
    have hc := List.mem_range.mp hc
    have hc' := List.mem_range.mp hc'
    have he' : ∀ t ∈ S, sig (cvec d c) t = sig (cvec d c') t := List.map_inj_left.mp he
    have z : ∀ l, cvec d (c ^^^ c') l = false := by
      apply kernel_zero
      intro t ht
      have : cvec d (c ^^^ c') = fun l => xor (cvec d c l) (cvec d c' l) := by
        funext l; simp [cvec, Nat.testBit_xor]
      rw [this, sig_xor, he' t ht]; simp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < d
    · have := z ⟨i, hi⟩
      simp only [cvec, Nat.testBit_xor] at this
      cases h1 : c.testBit i <;> cases h2 : c'.testBit i <;> simp_all
    · have hd : d ≤ i := Nat.le_of_not_lt hi
      have p : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hd
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc p),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc' p)]
  have nd : ((List.range (2 ^ d)).map sg).Nodup := by
    exact nodup_map_of_inj_on sg _ inj List.nodup_range
  have sub : (List.range (2 ^ d)).map sg ⊆ allBools S.length := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    have := mem_allBools (sg c)
    simpa [sg] using this
  have := nd.length_le_of_subset sub
  simp only [List.length_map, List.length_range, length_allBools] at this
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  exact absurd hlt (Nat.not_lt_of_le this)

/-! ### (R') and (F) on the u side -/

/-- Terms active on input `a`: those with `u_t . a = 1`. -/
def active {na r : Nat} (u : Fin r → Fin na → Bool) (a : Fin na → Bool) : List (Fin r) :=
  (List.finRange r).filter (fun t => dot (u t) a)

/-- The slice image of `b` is a sum of the `w_t` over active terms, weighted by `v_t . b`. -/
theorem slice_active {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) (a : Fin na → Bool) (b : Fin nb → Bool) (k : Fin nc) :
    slice T a b k = lx (active u a) (fun t => dot (v t) b && w t k) := by
  rw [slice_scheme h, active, ← lx_filter]
  apply lx_congr; intro t _
  cases dot (u t) a <;> cases dot (v t) b <;> cases w t k <;> rfl

/-- (R'): if `d` slice images `L_a(b_l)` are linearly independent over F2, at least `d` terms are
active on `a`. Independence is the finite check `hind`: no nonzero 0/1 combination vanishes. -/
theorem weight_bound {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) (a : Fin na → Bool) {d : Nat} (bs : Fin d → Fin nb → Bool)
    (hind : ∀ c : Fin d → Bool, (∃ l, c l = true) →
      ∃ k, lx (List.finRange d) (fun l => c l && slice T a (bs l) k) = true) :
    d ≤ (active u a).length :=
  rank_le (active u a) w (fun l t => dot (v t) (bs l)) (fun l => slice T a (bs l))
    (fun l k => slice_active h a (bs l) k) hind

/-- (F): if exactly `d` terms are active, every active `v_t` vanishes on the kernel of `L_a`. -/
theorem forcing {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) (a : Fin na → Bool) {d : Nat} (bs : Fin d → Fin nb → Bool)
    (hind : ∀ c : Fin d → Bool, (∃ l, c l = true) →
      ∃ k, lx (List.finRange d) (fun l => c l && slice T a (bs l) k) = true)
    (hcount : (active u a).length = d)
    (y : Fin nb → Bool) (hy : ∀ k, slice T a y k = false) :
    ∀ t ∈ active u a, dot (v t) y = false := by
  intro t0 ht0
  cases hv : dot (v t0) y with
  | false => rfl
  | true =>
  exfalso
  let S := active u a
  let S' := S.erase t0
  have hlen : S'.length + 1 = d := by
    show (S.erase t0).length + 1 = d
    have h3 : (S.erase t0).length = S.length - 1 := List.length_erase_of_mem ht0
    have h1 : 0 < S.length := List.length_pos_of_mem ht0
    have h2 : S.length = d := hcount
    omega
  -- w_{t0} is a combination of the other active w_t
  have wrel : ∀ k, w t0 k = lx S' (fun t => dot (v t) y && w t k) := by
    intro k
    have e := hy k
    rw [slice_active h a y k, lx_erase ht0, hv] at e
    simp only [Bool.true_and] at e
    revert e
    cases w t0 k <;> cases lx S' (fun t => dot (v t) y && w t k) <;> simp
  -- so each image lies in the span of the w_t, t in S'
  have hy' : ∀ l k, slice T a (bs l) k
      = lx S' (fun t => (xor (dot (v t) (bs l)) (dot (v t0) (bs l) && dot (v t) y)) && w t k) := by
    intro l k
    rw [slice_active h a (bs l) k, lx_erase ht0, wrel k]
    have : ∀ t, ((xor (dot (v t) (bs l)) (dot (v t0) (bs l) && dot (v t) y)) && w t k)
        = xor (dot (v t) (bs l) && w t k) (dot (v t0) (bs l) && (dot (v t) y && w t k)) := by
      intro t; cases dot (v t) (bs l) <;> cases dot (v t0) (bs l) <;> cases dot (v t) y <;> cases w t k <;> rfl
    simp only [this]
    rw [lx_xor, ← lx_and_left]
    cases dot (v t0) (bs l) <;> cases w t0 k <;> cases lx S' (fun t => dot (v t) (bs l) && w t k) <;>
      cases lx S' (fun t => dot (v t) y && w t k) <;> rfl
  have := rank_le S' w (fun l t => xor (dot (v t) (bs l)) (dot (v t0) (bs l) && dot (v t) y))
    (fun l => slice T a (bs l)) hy' hind
  omega

/-! ### The other sides, by permuting the three axes -/

theorem IsScheme3.swap12 {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) : IsScheme3 (fun j i k => T i j k) r v u w := by
  intro j i k
  change _ = T i j k
  rw [← h i j k]
  apply lx_congr; intro t _
  cases u t i <;> cases v t j <;> cases w t k <;> rfl

theorem IsScheme3.swap23 {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) : IsScheme3 (fun i k j => T i j k) r u w v := by
  intro i k j
  change _ = T i j k
  rw [← h i j k]
  apply lx_congr; intro t _
  cases u t i <;> cases v t j <;> cases w t k <;> rfl

/-- (R') on the v side: slices `sum_j b_j T(., j, .)`. -/
theorem weight_bound_v {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) (b : Fin nb → Bool) {d : Nat} (as : Fin d → Fin na → Bool)
    (hind : ∀ c : Fin d → Bool, (∃ l, c l = true) →
      ∃ k, lx (List.finRange d) (fun l => c l && slice (fun j i k => T i j k) b (as l) k) = true) :
    d ≤ (active v b).length :=
  weight_bound h.swap12 b as hind

/-- (R') on the w side: slices `sum_k c_k T(., ., k)`, mapping an a-input to a b-output. -/
theorem weight_bound_w {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) (c : Fin nc → Bool) {d : Nat} (as : Fin d → Fin na → Bool)
    (hind : ∀ e : Fin d → Bool, (∃ l, e l = true) →
      ∃ j, lx (List.finRange d) (fun l => e l && slice (fun k i j => T i j k) c (as l) j) = true) :
    d ≤ (active w c).length :=
  weight_bound (h.swap23.swap12) c as hind

/-- (F), second half, u side: every active `w_t` vanishes on the kernel of the transposed slice
(the functionals `z` on the outputs with `z . L_a(b) = 0` for all `b`), so `w_t` lies in the image of
`L_a`. Needs independence of `d` images of the transposed slice (row rank = column rank is not
proved here; for concrete data it is a finite check). -/
theorem forcing_w {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w) (a : Fin na → Bool) {d : Nat} (cs : Fin d → Fin nc → Bool)
    (hind : ∀ e : Fin d → Bool, (∃ l, e l = true) →
      ∃ j, lx (List.finRange d) (fun l => e l && slice (fun i k j => T i j k) a (cs l) j) = true)
    (hcount : (active u a).length = d)
    (z : Fin nc → Bool) (hz : ∀ j, slice (fun i k j => T i j k) a z j = false) :
    ∀ t ∈ active u a, dot (w t) z = false :=
  forcing h.swap23 a cs hind hcount z hz

/-! ### Statements for the fixed shape `IsScheme` (n inputs each, m outputs) -/

theorem weight_bound_fixed {n m r : Nat} {T : Fin n → Fin n → Fin m → Bool}
    {u v : Fin r → Fin n → Bool} {w : Fin r → Fin m → Bool}
    (h : IsScheme T r u v w) (a : Fin n → Bool) {d : Nat} (bs : Fin d → Fin n → Bool)
    (hind : ∀ c : Fin d → Bool, (∃ l, c l = true) →
      ∃ k, lx (List.finRange d) (fun l => c l && slice T a (bs l) k) = true) :
    d ≤ (active u a).length :=
  Meaning.weight_bound ((isScheme_iff _ _ _ _ _).mp h) a bs hind

theorem forcing_fixed {n m r : Nat} {T : Fin n → Fin n → Fin m → Bool}
    {u v : Fin r → Fin n → Bool} {w : Fin r → Fin m → Bool}
    (h : IsScheme T r u v w) (a : Fin n → Bool) {d : Nat} (bs : Fin d → Fin n → Bool)
    (hind : ∀ c : Fin d → Bool, (∃ l, c l = true) →
      ∃ k, lx (List.finRange d) (fun l => c l && slice T a (bs l) k) = true)
    (hcount : (active u a).length = d) (y : Fin n → Bool) (hy : ∀ k, slice T a y k = false) :
    ∀ t ∈ active u a, dot (v t) y = false :=
  Meaning.forcing ((isScheme_iff _ _ _ _ _).mp h) a bs hind hcount y hy

/-! ### A decidable form of the independence hypothesis, for concrete data -/

/-- Boolean check that `y_1..y_d` are independent: every nonzero 0/1 combination is nonzero. -/
def indepCheck (d m : Nat) (y : Fin d → Fin m → Bool) : Bool :=
  (allBools d).all fun cl => cl.all (fun b => b == false) ||
    (List.finRange m).any (fun k => lx (List.finRange d) (fun l => cl.getD l.val false && y l k))

theorem indep_of_check {d m : Nat} {y : Fin d → Fin m → Bool} (h : indepCheck d m y = true) :
    ∀ c : Fin d → Bool, (∃ l, c l = true) → ∃ k, lx (List.finRange d) (fun l => c l && y l k) = true := by
  intro c ⟨l0, hl0⟩
  have hmem : List.ofFn c ∈ allBools d := by simpa using mem_allBools (List.ofFn c)
  have h1 := List.all_eq_true.mp h _ hmem
  have hget : ∀ l : Fin d, (List.ofFn c).getD l.val false = c l := by intro l; simp
  simp only [Bool.or_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | ⟨k, _, hk⟩
  · exfalso
    have := h1 (c l0) (List.mem_ofFn.mpr ⟨l0, rfl⟩)
    rw [hl0] at this; exact absurd this (by decide)
  · refine ⟨k, ?_⟩
    rw [← hk]; apply lx_congr; intro l _; rw [hget]

end Meaning

#print axioms Meaning.slice_scheme
#print axioms Meaning.rank_le
#print axioms Meaning.weight_bound
#print axioms Meaning.forcing
#print axioms Meaning.weight_bound_v
#print axioms Meaning.weight_bound_w
#print axioms Meaning.forcing_w
#print axioms Meaning.weight_bound_fixed
#print axioms Meaning.forcing_fixed
#print axioms Meaning.indep_of_check
