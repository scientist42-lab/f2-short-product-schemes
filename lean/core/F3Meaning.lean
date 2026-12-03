import Spec

/-!
# General Bilinear-Rank Core over F_3 (`core/F3Meaning.lean`)

Zero-Mathlib, pure Lean-4-kernel foundation for F_3 tensors:
- `F3` arithmetic (`f3Add`, `f3Mul`, `f3Neg`, `sumF3`) and algebraic laws
- `dotF3`, `sliceF3`, `activeF3`, `active2F3`
- Exact 2D-plane counting identity over F_3:
    `3 * |active2F3 u a1 a2| = |activeF3 u a1| + |activeF3 u a2| + |activeF3 u (a1 + a2)| + |activeF3 u (a1 + 2*a2)|`
- Counting rank bound `rank_le_F3` (3^d <= 3^|S| => d <= |S|)
- Right-inverse independence certificate `indep_of_right_inv_F3` (O(d^2 * m) in kernel!)
- General linear tensor transformation & automorphism invariance (`IsScheme3F3_transform`, `IsScheme3F3_of_aut`)
-/

namespace F2Schemata

/-! ### Basic F_3 ring laws (pure kernel `decide` on `Fin 3`, zero Mathlib) -/

def f3Zero : F3 := ⟨0, by decide⟩
def f3One  : F3 := ⟨1, by decide⟩
def f3Two  : F3 := ⟨2, by decide⟩
def f3Neg (a : F3) : F3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem f3Add_comm : ∀ a b : F3, f3Add a b = f3Add b a := by decide
theorem f3Add_assoc : ∀ a b c : F3, f3Add (f3Add a b) c = f3Add a (f3Add b c) := by decide
theorem f3Add_zero_left : ∀ a : F3, f3Add f3Zero a = a := by decide
theorem f3Add_zero_right : ∀ a : F3, f3Add a f3Zero = a := by decide
theorem f3Mul_comm : ∀ a b : F3, f3Mul a b = f3Mul b a := by decide
theorem f3Mul_assoc : ∀ a b c : F3, f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c) := by decide
theorem f3Mul_zero_left : ∀ a : F3, f3Mul f3Zero a = f3Zero := by decide
theorem f3Mul_zero_right : ∀ a : F3, f3Mul a f3Zero = f3Zero := by decide
theorem f3Mul_one_left : ∀ a : F3, f3Mul f3One a = a := by decide
theorem f3Mul_one_right : ∀ a : F3, f3Mul a f3One = a := by decide
theorem f3Mul_add_left : ∀ a b c : F3, f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by decide
theorem f3Mul_add_right : ∀ a b c : F3, f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by decide
theorem f3Add_neg_self : ∀ a : F3, f3Add a (f3Neg a) = f3Zero := by decide
theorem f3Add_four : ∀ x1 x2 y1 y2 : F3,
    f3Add (f3Add x1 x2) (f3Add y1 y2) = f3Add (f3Add x1 y1) (f3Add x2 y2) := by decide
theorem f3Mul_five : ∀ xa xb xu xv xw : F3,
    f3Mul (f3Mul xa xb) (f3Mul (f3Mul xu xv) xw) =
    f3Mul (f3Mul (f3Mul xu xa) (f3Mul xv xb)) xw := by decide
theorem f3Mul_six : ∀ xa xb xc xu xv xw : F3,
    f3Mul (f3Mul (f3Mul xa xb) xc) (f3Mul (f3Mul xu xv) xw) =
    f3Mul (f3Mul (f3Mul xa xu) (f3Mul xb xv)) (f3Mul xc xw) := by decide
theorem f3Mul_sub_helper : ∀ x x' n : F3,
    f3Mul (f3Add x (f3Neg x')) n = f3Add (f3Mul x n) (f3Mul f3Two (f3Mul x' n)) := by decide
theorem f3Mul_two_eq_neg : ∀ s : F3, f3Mul f3Two s = f3Neg s := by decide
theorem f3_eq_of_add_neg : ∀ a b : F3, f3Add a (f3Neg b) = f3Zero → a = b := by decide
theorem f3_eq_zero_of_bne_false : ∀ x : F3, (x != f3Zero) = false → x = f3Zero := by decide

theorem f3_cases {P : F3 → Prop} (h0 : P f3Zero) (h1 : P f3One) (h2 : P f3Two) : ∀ x : F3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-! ### `sumF3` algebra over lists -/

theorem sumF3_congr {α : Type} {l : List α} {f g : α → F3} (h : ∀ a ∈ l, f a = g a) :
    sumF3 l f = sumF3 l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumF3]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sumF3_zero {α : Type} (l : List α) : sumF3 l (fun _ => f3Zero) = f3Zero := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumF3, ih, f3Add_zero_left]

theorem sumF3_add {α : Type} (l : List α) (f g : α → F3) :
    sumF3 l (fun a => f3Add (f a) (g a)) = f3Add (sumF3 l f) (sumF3 l g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumF3, ih]
    exact f3Add_four (f a) (g a) (sumF3 l f) (sumF3 l g)

theorem sumF3_mul_left {α : Type} (c : F3) (l : List α) (f : α → F3) :
    f3Mul c (sumF3 l f) = sumF3 l (fun a => f3Mul c (f a)) := by
  induction l with
  | nil => exact f3Mul_zero_right c
  | cons a l ih => simp only [sumF3, f3Mul_add_left, ih]

theorem sumF3_mul_right {α : Type} (c : F3) (l : List α) (f : α → F3) :
    f3Mul (sumF3 l f) c = sumF3 l (fun a => f3Mul (f a) c) := by
  rw [f3Mul_comm, sumF3_mul_left]
  apply sumF3_congr; intro a _; exact f3Mul_comm c (f a)

theorem sumF3_comm {α β : Type} (l : List α) (l' : List β) (g : α → β → F3) :
    sumF3 l (fun a => sumF3 l' (fun b => g a b)) = sumF3 l' (fun b => sumF3 l (fun a => g a b)) := by
  induction l with
  | nil =>
    change f3Zero = sumF3 l' (fun _ => f3Zero)
    exact (sumF3_zero l').symm
  | cons a l ih => simp only [sumF3, ih, sumF3_add]

theorem sumF3_mul2 {α β : Type} (l : List α) (l' : List β) (f : α → F3) (g : β → F3) :
    f3Mul (sumF3 l f) (sumF3 l' g) = sumF3 l (fun i => sumF3 l' (fun j => f3Mul (f i) (g j))) := by
  rw [sumF3_mul_right]
  apply sumF3_congr; intro i _
  rw [sumF3_mul_left]

theorem sumF3_filter_nz {α : Type} (l : List α) (p : α → Bool) (f : α → F3)
    (hz : ∀ a ∈ l, p a = false → f a = f3Zero) :
    sumF3 l f = sumF3 (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ihl := ih (fun x hx => hz x (by simp [hx]))
    cases hp : p a with
    | true => simp [sumF3, hp, ihl]
    | false =>
      have hfa := hz a (by simp) hp
      simp [sumF3, hp, hfa, f3Add_zero_left, ihl]

/-! ### Vectors, dot products, slices, and active sets over F_3 -/

def dotF3 {n : Nat} (x y : Fin n → F3) : F3 :=
  sumF3 (List.finRange n) (fun i => f3Mul (x i) (y i))

def sliceF3 {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → F3)
    (a : Fin na → F3) (b : Fin nb → F3) : Fin nc → F3 :=
  fun k => sumF3 (List.finRange na) (fun i =>
    sumF3 (List.finRange nb) (fun j => f3Mul (f3Mul (a i) (b j)) (T i j k)))

def activeF3 {na r : Nat} (u : Fin r → Fin na → F3) (a : Fin na → F3) : List (Fin r) :=
  (List.finRange r).filter (fun t => dotF3 (u t) a != f3Zero)

def active2F3 {na r : Nat} (u : Fin r → Fin na → F3) (a1 a2 : Fin na → F3) : List (Fin r) :=
  (List.finRange r).filter (fun t => (dotF3 (u t) a1 != f3Zero) || (dotF3 (u t) a2 != f3Zero))

theorem sliceF3_scheme {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin na → F3} {v : Fin r → Fin nb → F3} {w : Fin r → Fin nc → F3}
    (h : IsScheme3F3 T r u v w) (a : Fin na → F3) (b : Fin nb → F3) (k : Fin nc) :
    sliceF3 T a b k = sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (dotF3 (u t) a) (dotF3 (v t) b)) (w t k)) := by
  unfold sliceF3
  have step1 : ∀ i j,
      f3Mul (f3Mul (a i) (b j)) (T i j k) =
      sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (f3Mul (u t i) (a i)) (f3Mul (v t j) (b j))) (w t k)) := by
    intro i j
    rw [← h i j k, sumF3_mul_left]
    apply sumF3_congr; intro t _
    exact f3Mul_five (a i) (b j) (u t i) (v t j) (w t k)
  simp only [step1]
  have swap1 : ∀ i,
      sumF3 (List.finRange nb) (fun j => sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (f3Mul (u t i) (a i)) (f3Mul (v t j) (b j))) (w t k))) =
      sumF3 (List.finRange r) (fun t => sumF3 (List.finRange nb) (fun j => f3Mul (f3Mul (f3Mul (u t i) (a i)) (f3Mul (v t j) (b j))) (w t k))) :=
    fun i => sumF3_comm (List.finRange nb) (List.finRange r) _
  simp only [swap1]
  rw [sumF3_comm (List.finRange na) (List.finRange r)]
  apply sumF3_congr; intro t _
  unfold dotF3
  rw [sumF3_mul2, sumF3_mul_right]
  apply sumF3_congr; intro i _
  rw [sumF3_mul_right]

theorem sliceF3_active {na nb nc r : Nat} {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin na → F3} {v : Fin r → Fin nb → F3} {w : Fin r → Fin nc → F3}
    (h : IsScheme3F3 T r u v w) (a : Fin na → F3) (b : Fin nb → F3) (k : Fin nc) :
    sliceF3 T a b k = sumF3 (activeF3 u a) (fun t => f3Mul (f3Mul (dotF3 (u t) a) (dotF3 (v t) b)) (w t k)) := by
  rw [sliceF3_scheme h, activeF3]
  apply sumF3_filter_nz
  intro t _ hzero
  have hdot := f3_eq_zero_of_bne_false _ hzero
  rw [hdot, f3Mul_zero_left, f3Mul_zero_left]

/-! ### Counting lemma over F_3: d linearly independent vectors in span of |S| vectors force d <= |S| -/

def allF3 : Nat → List (List F3)
  | 0 => [[]]
  | s + 1 =>
    (allF3 s).map (List.cons f3Zero) ++
    (allF3 s).map (List.cons f3One) ++
    (allF3 s).map (List.cons f3Two)

theorem length_allF3 (s : Nat) : (allF3 s).length = 3 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [allF3, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allF3 : ∀ (l : List F3), l ∈ allF3 l.length
  | [] => by simp [allF3]
  | ⟨0, _⟩ :: l => by have ih := mem_allF3 l; simp [allF3, f3Zero, ih]
  | ⟨1, _⟩ :: l => by have ih := mem_allF3 l; simp [allF3, f3One, ih]
  | ⟨2, _⟩ :: l => by have ih := mem_allF3 l; simp [allF3, f3Two, ih]

theorem nodup_map_of_inj_on_F3 {α β : Type} (f : α → β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, h, hn => by
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_of_inj_on_F3 f l (fun x hx y hy => h x (by simp [hx]) y (by simp [hy])) hn.2⟩
    rintro ⟨x, hx, hfx⟩
    exact hn.1 (by have := h x (by simp [hx]) a (by simp) hfx; rw [this] at hx; exact hx)

/-- Base-3 digit vector of a Nat. -/
def cvec3 (d : Nat) (c : Nat) : Fin d → F3 :=
  fun l => ⟨(c / 3 ^ l.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem eq_of_cvec3_eq : ∀ (d c c' : Nat), c < 3 ^ d → c' < 3 ^ d →
    (∀ l : Fin d, cvec3 d c l = cvec3 d c' l) → c = c'
  | 0, c, c', hc, hc', _ => by simp at hc hc'; omega
  | d + 1, c, c', hc, hc', heq => by
    have h0 : c % 3 = c' % 3 := by
      have := congrArg Fin.val (heq ⟨0, Nat.zero_lt_succ d⟩)
      simpa [cvec3] using this
    have hd : c / 3 = c' / 3 := by
      apply eq_of_cvec3_eq d (c / 3) (c' / 3)
      · rw [Nat.pow_succ] at hc; omega
      · rw [Nat.pow_succ] at hc'; omega
      · intro l
        have := congrArg Fin.val (heq ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩)
        apply Fin.ext
        simpa [cvec3, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm] using this
    omega

theorem pow3_le_iff {a b : Nat} : 3 ^ a ≤ 3 ^ b ↔ a ≤ b :=
  Nat.pow_le_pow_iff_right (by decide : 1 < 3)

theorem rank_le_F3 {m r d : Nat} (S : List (Fin r)) (ws : Fin r → Fin m → F3)
    (N : Fin d → Fin r → F3) (y : Fin d → Fin m → F3)
    (hy : ∀ l k, y l k = sumF3 S (fun t => f3Mul (N l t) (ws t k)))
    (hind : ∀ c : Fin d → F3, (∃ l, c l ≠ f3Zero) →
      ∃ k, sumF3 (List.finRange d) (fun l => f3Mul (c l) (y l k)) ≠ f3Zero) :
    d ≤ S.length := by
  let sig : (Fin d → F3) → Fin r → F3 := fun c t => sumF3 (List.finRange d) (fun l => f3Mul (c l) (N l t))
  have key : ∀ c k, sumF3 (List.finRange d) (fun l => f3Mul (c l) (y l k)) =
      sumF3 S (fun t => f3Mul (sig c t) (ws t k)) := by
    intro c k
    have : ∀ l, f3Mul (c l) (y l k) = sumF3 S (fun t => f3Mul (f3Mul (c l) (N l t)) (ws t k)) := by
      intro l; rw [hy, sumF3_mul_left]
      apply sumF3_congr; intro t _; exact (f3Mul_assoc _ _ _).symm
    simp only [this]
    rw [sumF3_comm]
    apply sumF3_congr; intro t _
    simp only [sig, sumF3_mul_right]
  have sig_sub : ∀ c c' t,
      sig (fun l => f3Add (c l) (f3Neg (c' l))) t = f3Add (sig c t) (f3Neg (sig c' t)) := by
    intro c c' t
    simp only [sig]
    have hmul : ∀ l, f3Mul (f3Add (c l) (f3Neg (c' l))) (N l t) =
        f3Add (f3Mul (c l) (N l t)) (f3Mul f3Two (f3Mul (c' l) (N l t))) :=
      fun l => f3Mul_sub_helper (c l) (c' l) (N l t)
    simp only [hmul, sumF3_add]
    rw [← sumF3_mul_left, f3Mul_two_eq_neg]
  have kernel_zero : ∀ c : Fin d → F3, (∀ t ∈ S, sig c t = f3Zero) → ∀ l, c l = f3Zero := by
    intro c hc l
    by_cases hl : c l = f3Zero
    · exact hl
    · exfalso
      obtain ⟨k, hk⟩ := hind c ⟨l, hl⟩
      rw [key, sumF3_congr (g := fun _ => f3Zero)] at hk
      · rw [sumF3_zero] at hk; exact hk rfl
      · intro t ht; rw [hc t ht, f3Mul_zero_left]
  refine Nat.le_of_not_lt ?_
  intro hlt
  let sg : Nat → List F3 := fun c => S.map (fun t => sig (cvec3 d c) t)
  have inj : ∀ c ∈ List.range (3 ^ d), ∀ c' ∈ List.range (3 ^ d), sg c = sg c' → c = c' := by
    intro c hc c' hc' he
    have hc := List.mem_range.mp hc
    have hc' := List.mem_range.mp hc'
    have he' : ∀ t ∈ S, sig (cvec3 d c) t = sig (cvec3 d c') t := List.map_inj_left.mp he
    have hz : ∀ l, f3Add (cvec3 d c l) (f3Neg (cvec3 d c' l)) = f3Zero := by
      apply kernel_zero
      intro t ht
      rw [sig_sub, he' t ht, f3Add_neg_self]
    exact eq_of_cvec3_eq d c c' hc hc' (fun l => f3_eq_of_add_neg _ _ (hz l))
  have nd : ((List.range (3 ^ d)).map sg).Nodup :=
    nodup_map_of_inj_on_F3 sg _ inj List.nodup_range
  have sub : (List.range (3 ^ d)).map sg ⊆ allF3 S.length := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    simpa [sg] using mem_allF3 (sg c)
  have hlen := nd.length_le_of_subset sub
  simp only [List.length_map, List.length_range, length_allF3] at hlen
  have := pow3_le_iff.mp hlen
  omega

/-- O(d^2 * m) right-inverse independence certificate over F_3:
    if `M * R^T = I_d (mod 3)`, then the `d` rows `y` are linearly independent over F_3. -/
theorem indep_of_right_inv_F3 {d m : Nat} (y : Fin d → Fin m → F3) (R : Fin d → Fin m → F3)
    (hinv : ∀ l l' : Fin d,
      sumF3 (List.finRange m) (fun k => f3Mul (y l k) (R l' k)) = if l = l' then f3One else f3Zero) :
    ∀ c : Fin d → F3, (∃ l, c l ≠ f3Zero) →
      ∃ k, sumF3 (List.finRange d) (fun l => f3Mul (c l) (y l k)) ≠ f3Zero := by
  intro c ⟨l0, hl0⟩
  apply Classical.byContradiction
  intro hall
  have hzero : ∀ k : Fin m, sumF3 (List.finRange d) (fun l => f3Mul (c l) (y l k)) = f3Zero := by
    intro k
    apply Classical.byContradiction
    intro hne
    exact hall ⟨k, hne⟩
  have hsum0 : sumF3 (List.finRange m) (fun k =>
      f3Mul (sumF3 (List.finRange d) (fun l => f3Mul (c l) (y l k))) (R l0 k)) = f3Zero := by
    rw [sumF3_congr (g := fun _ => f3Zero)]
    · exact sumF3_zero _
    · intro k _; rw [hzero k, f3Mul_zero_left]
  have hsum1 : sumF3 (List.finRange m) (fun k =>
      f3Mul (sumF3 (List.finRange d) (fun l => f3Mul (c l) (y l k))) (R l0 k)) = c l0 := by
    have step : ∀ k,
        f3Mul (sumF3 (List.finRange d) (fun l => f3Mul (c l) (y l k))) (R l0 k) =
        sumF3 (List.finRange d) (fun l => f3Mul (c l) (f3Mul (y l k) (R l0 k))) := by
      intro k
      rw [sumF3_mul_right]
      apply sumF3_congr; intro l _; exact f3Mul_assoc _ _ _
    simp only [step]
    rw [sumF3_comm]
    have hinner : ∀ l : Fin d,
        sumF3 (List.finRange m) (fun k => f3Mul (c l) (f3Mul (y l k) (R l0 k))) =
        if l = l0 then c l0 else f3Zero := by
      intro l
      rw [← sumF3_mul_left, hinv l l0]
      split
      · subst_vars; exact f3Mul_one_right _
      · exact f3Mul_zero_right _
    rw [sumF3_congr (fun l _ => hinner l)]
    have hdelta : ∀ (ls : List (Fin d)), ls.Nodup → l0 ∈ ls →
        sumF3 ls (fun l => if l = l0 then c l0 else f3Zero) = c l0 := by
      intro ls hnd hmem
      induction ls with
      | nil => cases hmem
      | cons a ls ih =>
        rw [List.nodup_cons] at hnd
        simp only [sumF3]
        by_cases ha : a = l0
        · subst ha
          have hrest : sumF3 ls (fun l => if l = a then c a else f3Zero) = f3Zero := by
            rw [sumF3_congr (g := fun _ => f3Zero)]
            · exact sumF3_zero _
            · intro l hl; have : l ≠ a := fun h => hnd.1 (h ▸ hl); simp [this]
          simp [hrest, f3Add_zero_right]
        · have hmem' : l0 ∈ ls := by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact absurd rfl ha
            · exact h
          simp [ha, f3Add_zero_left, ih hnd.2 hmem']
    exact hdelta (List.finRange d) (List.nodup_finRange d) (List.mem_finRange l0)
  rw [hsum1] at hsum0
  exact hl0 hsum0

/-! ### Exact 2D-plane counting identity over F_3 -/

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem f3_plane_point_count : ∀ x y : F3,
    3 * b2n ((x != f3Zero) || (y != f3Zero)) =
      b2n (x != f3Zero) +
      b2n (y != f3Zero) +
      b2n (f3Add x y != f3Zero) +
      b2n (f3Add x (f3Mul f3Two y) != f3Zero) := by
  decide

theorem active2F3_triple_count {na r : Nat} (u : Fin r → Fin na → F3) (a1 a2 : Fin na → F3) :
    3 * (active2F3 u a1 a2).length =
      (activeF3 u a1).length +
      (activeF3 u a2).length +
      (activeF3 u (fun i => f3Add (a1 i) (a2 i))).length +
      (activeF3 u (fun i => f3Add (a1 i) (f3Mul f3Two (a2 i)))).length := by
  have hdot_add : ∀ t : Fin r,
      dotF3 (u t) (fun i => f3Add (a1 i) (a2 i)) = f3Add (dotF3 (u t) a1) (dotF3 (u t) a2) := by
    intro t; unfold dotF3
    rw [← sumF3_add]
    apply sumF3_congr; intro i _; exact f3Mul_add_left _ _ _
  have hdot_sub : ∀ t : Fin r,
      dotF3 (u t) (fun i => f3Add (a1 i) (f3Mul f3Two (a2 i))) =
        f3Add (dotF3 (u t) a1) (f3Mul f3Two (dotF3 (u t) a2)) := by
    intro t; unfold dotF3
    rw [sumF3_mul_left, ← sumF3_add]
    apply sumF3_congr; intro i _
    rw [f3Mul_add_left, ← f3Mul_assoc, f3Mul_comm (u t i) f3Two, f3Mul_assoc]
  have hgen : ∀ (ls : List (Fin r)),
      3 * (ls.filter (fun t => (dotF3 (u t) a1 != f3Zero) || (dotF3 (u t) a2 != f3Zero))).length =
        (ls.filter (fun t => dotF3 (u t) a1 != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) a2 != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (fun i => f3Add (a1 i) (a2 i)) != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (fun i => f3Add (a1 i) (f3Mul f3Two (a2 i))) != f3Zero)).length := by
    intro ls
    induction ls with
    | nil => rfl
    | cons t ls ih =>
      have hpt := f3_plane_point_count (dotF3 (u t) a1) (dotF3 (u t) a2)
      simp only [List.filter_cons, hdot_add t, hdot_sub t]
      unfold b2n at hpt
      split <;> split <;> split <;> split <;> split <;> simp_all <;> omega
  exact hgen (List.finRange r)

/-! ### General linear mode transformation & automorphism invariance over F_3 -/

def matVecF3 {m n : Nat} (M : Fin m → Fin n → F3) (x : Fin n → F3) : Fin m → F3 :=
  fun i => sumF3 (List.finRange n) (fun p => f3Mul (M i p) (x p))

def transformTensorF3 {na nb nc na' nb' nc' : Nat}
    (T : Fin na → Fin nb → Fin nc → F3)
    (A : Fin na' → Fin na → F3)
    (B : Fin nb' → Fin nb → F3)
    (C : Fin nc' → Fin nc → F3) :
    Fin na' → Fin nb' → Fin nc' → F3 :=
  fun i' j' k' =>
    sumF3 (List.finRange na) (fun i =>
      sumF3 (List.finRange nb) (fun j =>
        sumF3 (List.finRange nc) (fun k =>
          f3Mul (f3Mul (f3Mul (A i' i) (B j' j)) (C k' k)) (T i j k))))

theorem IsScheme3F3_transform {na nb nc na' nb' nc' r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin na → F3} {v : Fin r → Fin nb → F3} {w : Fin r → Fin nc → F3}
    (h : IsScheme3F3 T r u v w)
    (A : Fin na' → Fin na → F3)
    (B : Fin nb' → Fin nb → F3)
    (C : Fin nc' → Fin nc → F3) :
    IsScheme3F3 (transformTensorF3 T A B C) r
      (fun t => matVecF3 A (u t)) (fun t => matVecF3 B (v t)) (fun t => matVecF3 C (w t)) := by
  intro i' j' k'
  unfold transformTensorF3 matVecF3
  have h1 : ∀ i j k,
      f3Mul (f3Mul (f3Mul (A i' i) (B j' j)) (C k' k)) (T i j k) =
      sumF3 (List.finRange r) (fun t =>
        f3Mul (f3Mul (f3Mul (A i' i) (u t i)) (f3Mul (B j' j) (v t j))) (f3Mul (C k' k) (w t k))) := by
    intro i j k
    rw [← h i j k, sumF3_mul_left]
    apply sumF3_congr; intro t _
    exact f3Mul_six (A i' i) (B j' j) (C k' k) (u t i) (v t j) (w t k)
  simp only [h1]
  have swap1 : ∀ i j,
      sumF3 (List.finRange nc) (fun k => sumF3 (List.finRange r) (fun t =>
        f3Mul (f3Mul (f3Mul (A i' i) (u t i)) (f3Mul (B j' j) (v t j))) (f3Mul (C k' k) (w t k)))) =
      sumF3 (List.finRange r) (fun t => sumF3 (List.finRange nc) (fun k =>
        f3Mul (f3Mul (f3Mul (A i' i) (u t i)) (f3Mul (B j' j) (v t j))) (f3Mul (C k' k) (w t k)))) :=
    fun i j => sumF3_comm (List.finRange nc) (List.finRange r) _
  simp only [swap1]
  have swap2 : ∀ i,
      sumF3 (List.finRange nb) (fun j => sumF3 (List.finRange r) (fun t => sumF3 (List.finRange nc) (fun k =>
        f3Mul (f3Mul (f3Mul (A i' i) (u t i)) (f3Mul (B j' j) (v t j))) (f3Mul (C k' k) (w t k))))) =
      sumF3 (List.finRange r) (fun t => sumF3 (List.finRange nb) (fun j => sumF3 (List.finRange nc) (fun k =>
        f3Mul (f3Mul (f3Mul (A i' i) (u t i)) (f3Mul (B j' j) (v t j))) (f3Mul (C k' k) (w t k))))) :=
    fun i => sumF3_comm (List.finRange nb) (List.finRange r) _
  simp only [swap2]
  rw [sumF3_comm (List.finRange na) (List.finRange r)]
  apply sumF3_congr; intro t _
  rw [sumF3_mul2, sumF3_mul_right]
  apply sumF3_congr; intro i _
  rw [sumF3_mul_right]
  apply sumF3_congr; intro j _
  rw [sumF3_mul_left]

theorem IsScheme3F3_of_aut {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin na → F3} {v : Fin r → Fin nb → F3} {w : Fin r → Fin nc → F3}
    (h : IsScheme3F3 T r u v w)
    (A : Fin na → Fin na → F3) (B : Fin nb → Fin nb → F3) (C : Fin nc → Fin nc → F3)
    (haut : ∀ i j k, transformTensorF3 T A B C i j k = T i j k) :
    IsScheme3F3 T r (fun t => matVecF3 A (u t)) (fun t => matVecF3 B (v t)) (fun t => matVecF3 C (w t)) := by
  intro i j k
  rw [← haut i j k]
  exact IsScheme3F3_transform h A B C i j k

end F2Schemata

#print axioms F2Schemata.rank_le_F3
#print axioms F2Schemata.indep_of_right_inv_F3
#print axioms F2Schemata.active2F3_triple_count
#print axioms F2Schemata.IsScheme3F3_of_aut
