import Meaning
import P4Kernel

/-!
# Pure Lean-4-Kernel Proof of P5 >= 13 (`P5_no_scheme_12`)

- ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms, ZERO Mathlib.
- Uses `Meaning.IsScheme3` / `IsScheme` verbatim from `Meaning.lean` and the universal
  1D polynomial slice lower bound `P4Kernel.poly_slice_rank_ge` from `P4Kernel.lean`.
- Modular pure-algebraic proof of the non-existence of a binary linear `[12, 5, 5]_2` code:
  1. `parity_ext_exists_wt6`: parity extension yields 13 vectors with all weights even >= 6 and some `w(a0) = 6`.
  2. `perfect_code7_weights`: Hamming ball packing (`16 * 8 = 128`) on `Hsub p0` forces exact weight distribution
     `{0: 1, 3: 7, 4: 7, 7: 1}` for the 7-coordinate residual code `C0`.
  3. `parseval_classes_even`: Parseval on the affine coset `b ^^^ E3` (`w1(b ^^^ e) = 3`) forces the
     6 functionals in `S1` to pair up into 3 pairs `{f1, f1, f2, f2, f3, f3}` on `E3`.
  4. `three_pairs_contradiction`: Pigeonhole on `F : E3 -> {0..7}` produces either a nonzero `e in E3`
     with `w1(e) = 0` (`w(e) = 4 < 6`) or `w1(e) = 6` (`w(e ^^^ a0) = 4 < 6`).
-/

open Meaning P4Kernel

namespace P5Kernel

/-! ### 1. Basic F2^5, list, and integer-sum helpers -/

def vec5 (m : Nat) : Fin 5 → Bool := fun i => m.testBit i.val

def mask5 (v : Fin 5 → Bool) : Nat :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) +
  (if v 3 then 8 else 0) + (if v 4 then 16 else 0)

theorem vec5_mask5 (v : Fin 5 → Bool) : vec5 (mask5 v) = v := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
    simp [vec5, mask5]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> decide

theorem mask5_lt (v : Fin 5 → Bool) : mask5 v < 32 := by
  unfold mask5
  cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> decide

def dot5 (x y : Nat) : Bool := dot (vec5 x) (vec5 y)

theorem dot5_comm (x y : Nat) : dot5 x y = dot5 y x := by
  unfold dot5 dot
  apply lx_congr; intro i _; exact Bool.and_comm _ _

theorem dot5_xor_left (x y z : Nat) : dot5 (x ^^^ y) z = (dot5 x z ^^ dot5 y z) := by
  unfold dot5 dot vec5
  rw [← lx_xor]
  apply lx_congr; intro i _
  rw [Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> cases z.testBit i.val <;> rfl

theorem dot5_xor_right (x y z : Nat) : dot5 x (y ^^^ z) = (dot5 x y ^^ dot5 x z) := by
  rw [dot5_comm, dot5_xor_left, dot5_comm y x, dot5_comm z x]

theorem dot5_zero_right (x : Nat) : dot5 x 0 = false := by
  unfold dot5 dot vec5
  rw [lx_congr (g := fun _ => false), lx_false]
  intro i _; simp

theorem nonzero_vec5 (m : Nat) (hpos : 0 < m) (hlt : m < 32) : ∃ i : Fin 5, vec5 m i = true := by
  have hall : ∀ x : Fin 32, 0 < x.val → ∃ i : Fin 5, x.val.testBit i.val = true := by decide
  exact hall ⟨m, hlt⟩ hpos

def xorList : List Nat → Nat
  | [] => 0
  | x :: xs => x ^^^ xorList xs

theorem xorList_lt32 : ∀ l : List Nat, (∀ x ∈ l, x < 32) → xorList l < 32
  | [], _ => by decide
  | x :: xs, h => by
    have hx : x < 32 := h x (by simp)
    have hxs : xorList xs < 32 := xorList_lt32 xs (fun y hy => h y (by simp [hy]))
    have hbin : ∀ a b : Fin 32, (a.val ^^^ b.val) < 32 := by decide
    exact hbin ⟨x, hx⟩ ⟨xorList xs, hxs⟩

theorem dot5_xorList (l : List Nat) (a : Nat) :
    dot5 (xorList l) a = lx l (fun x => dot5 x a) := by
  induction l with
  | nil => simp only [xorList, lx]; rw [dot5_comm, dot5_zero_right]
  | cons x xs ih => simp only [xorList, lx, dot5_xor_left, ih]

theorem lx_eq_parity {α : Type} (l : List α) (p : α → Bool) :
    lx l p = decide ((l.filter p).length % 2 = 1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x
    · simp only [lx, List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, ih]
    · simp only [lx, List.filter_cons, hp, ↓reduceIte, List.length_cons, Bool.true_xor, ih]
      cases hmod : decide ((List.filter p xs).length % 2 = 1)
      · have hne : (List.filter p xs).length % 2 ≠ 1 := by simpa using hmod
        have h1 : ((List.filter p xs).length + 1) % 2 = 1 := by omega
        simp [h1]
      · have heq : (List.filter p xs).length % 2 = 1 := by simpa using hmod
        have h0 : ((List.filter p xs).length + 1) % 2 ≠ 1 := by omega
        simp [h0]

theorem length_filter_split {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega

theorem sumList_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Nat) :
    sumList l1 f = sumList l2 f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumList, ih]
  | swap _ _ _ => simp only [sumList]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem sumList_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumList l f = sumList (l.filter p) f + sumList (l.filter (fun x => !p x)) f := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp, sumList] <;> omega

theorem sumList_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    sumList (l.flatMap g) f = sumList l (fun x => sumList (g x) f) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons, sumList_append, sumList, ih]

theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumList (l.map g) f = sumList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, sumList, ih]

theorem sumList_mul_ite {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    sumList l (fun a => if p a then c else 0) = c * (l.filter p).length := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    cases hp : p x
    · simp only [sumList, hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons, Nat.zero_add, ih]
    · simp only [sumList, hp, ↓reduceIte, List.filter_cons, List.length_cons, ih, Nat.mul_succ]
      omega

theorem sumList_if_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumList l (fun a => if p a then f a else 0) = sumList (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x
    · simp only [sumList, hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons, Nat.zero_add, ih]
    · simp only [sumList, hp, ↓reduceIte, List.filter_cons, ih]

theorem all_congr_bool {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem perm_of_nodup_subset_eq_length {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length = l2.length → l1.Perm l2
  | [], l2, _, _, _, hlen => by
    cases l2 with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | x :: xs, l2, hnd1, hnd2, hsub, hlen => by
    rw [List.nodup_cons] at hnd1
    have hx2 : x ∈ l2 := hsub x (by simp)
    have hperm2 : l2.Perm (x :: l2.erase x) := List.perm_cons_erase hx2
    have hnd2' : (l2.erase x).Nodup := hnd2.erase x
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hy2 : y ∈ l2 := hsub y (by simp [hy])
      have hne : y ≠ x := fun heq => hnd1.1 (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr hy2
    have hlen' : xs.length = (l2.erase x).length := by
      have he : (l2.erase x).length = l2.length - 1 := List.length_erase_of_mem hx2
      have hpos : 0 < l2.length := List.length_pos_of_mem hx2
      simp only [List.length_cons] at hlen; omega
    exact ((perm_of_nodup_subset_eq_length xs (l2.erase x) hnd1.2 hnd2' hsub' hlen').cons x).trans hperm2.symm

theorem nodup_flatMap_of_disjoint {α β : Type} :
    ∀ (l : List α) (g : α → List β),
      l.Nodup →
      (∀ x ∈ l, (g x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ g x → z ∉ g y) →
      (l.flatMap g).Nodup
  | [], _, _, _, _ => by simp
  | x :: xs, g, hnd, hgn, hdisj => by
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hgn x (by simp),
      nodup_flatMap_of_disjoint xs g hnd.2
        (fun y hy => hgn y (by simp [hy]))
        (fun y hy w hw hne z => hdisj y (by simp [hy]) w (by simp [hw]) hne z), ?_⟩
    intro z hzx z2 hz2 heq
    subst heq
    rw [List.mem_flatMap] at hz2
    obtain ⟨y, hy, hzy⟩ := hz2
    have hne : x ≠ y := fun h => hnd.1 (h ▸ hy)
    exact hdisj x (by simp) y (by simp [hy]) hne z hzx hzy

theorem length_flatMap_const {α β : Type} (l : List α) (g : α → List β) (k : Nat)
    (hk : ∀ x ∈ l, (g x).length = k) :
    (l.flatMap g).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hk x (by simp), ih (fun y hy => hk y (by simp [hy])), Nat.succ_mul]
    omega

theorem length_filter_eq_one_of_mem_nodup {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l) :
    (l.filter (fun x => x == a)).length = 1 := by
  have hp : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
  rw [length_filter_eq_sumList, sumList_perm hp, ← length_filter_eq_sumList]
  simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
  have hnil : (l.erase a).filter (fun x => x == a) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    have hne : x ≠ a := fun h => List.Nodup.not_mem_erase hnd (h ▸ hx)
    simp [hne]
  rw [hnil]; rfl

/-! ### 2. 7-bit codeword encoding, Hamming balls, and F2^5 subspace H(p0) -/

def maskBools : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * maskBools bs

def popN : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (if x.testBit k then 1 else 0) + popN k x

def pop7 (x : Nat) : Nat := popN 7 x

theorem maskBools_lt : ∀ bs : List Bool, maskBools bs < 2 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have ih := maskBools_lt bs
    simp only [maskBools, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem maskBools_testBit : ∀ (bs : List Bool) (i : Nat),
    (maskBools bs).testBit i = bs.getD i false
  | [], _ => by simp [maskBools]
  | b :: bs, 0 => by
    simp only [maskBools, Nat.testBit_zero, List.getD_cons_zero]
    cases b <;> simp <;> omega
  | b :: bs, i + 1 => by
    simp only [maskBools, Nat.testBit_succ, List.getD_cons_succ]
    have hdiv : ((if b then 1 else 0) + 2 * maskBools bs) / 2 = maskBools bs := by
      cases b <;> simp <;> omega
    rw [hdiv, maskBools_testBit bs i]

theorem maskBools_xor : ∀ (bs1 bs2 : List Bool), bs1.length = bs2.length →
    maskBools (List.zipWith xor bs1 bs2) = maskBools bs1 ^^^ maskBools bs2
  | [], [], _ => rfl
  | b1 :: bs1, b2 :: bs2, hlen => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, maskBools_testBit, maskBools_testBit, maskBools_testBit]
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.zipWith_cons_cons, List.getD_cons_succ]
      have ih := maskBools_xor bs1 bs2 (by simpa using hlen)
      have := congrArg (fun n => n.testBit j) ih
      simpa [Nat.testBit_xor, maskBools_testBit] using this

theorem popN_xor_le : ∀ (k x y : Nat), popN k (x ^^^ y) ≤ popN k x + popN k y
  | 0, _, _ => by simp [popN]
  | k + 1, x, y => by
    have ih := popN_xor_le k x y
    simp only [popN, Nat.testBit_xor]
    cases x.testBit k <;> cases y.testBit k <;> simp <;> omega

theorem popN_maskBools : ∀ (n : Nat) (l : List Bool), l.length = n →
    popN n (maskBools l) = (l.filter id).length
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | m + 1, [], h => by simp at h
  | m + 1, b :: bs, h => by
    have hshift : ∀ (d x : Nat), popN (d + 1) x = (if x.testBit 0 then 1 else 0) + popN d (x / 2) := by
      intro d; induction d with
      | zero => intro x; simp [popN]
      | succ d' ihd =>
        intro x; simp only [popN, Nat.testBit_succ]
        have := ihd x; simp only [popN] at this; omega
    rw [hshift m (maskBools (b :: bs))]
    have h0 : (maskBools (b :: bs)).testBit 0 = b := by simpa using maskBools_testBit (b :: bs) 0
    have hd : maskBools (b :: bs) / 2 = maskBools bs := by
      simp only [maskBools]; cases b <;> simp <;> omega
    rw [h0, hd, popN_maskBools m bs (by simpa using h)]
    cases b <;> simp <;> omega

def ball7 (c : Nat) : List Nat :=
  c :: (List.range 7).map (fun j => c ^^^ (1 <<< j))

theorem ball7_len (c : Nat) : (ball7 c).length = 8 := by simp [ball7]
theorem ball7_nodup (c : Nat) (hc : c < 128) : (ball7 c).Nodup :=
  (by decide : ∀ x : Fin 128, (ball7 x.val).Nodup) ⟨c, hc⟩
theorem ball7_lt128 (c : Nat) (hc : c < 128) : ∀ x ∈ ball7 c, x < 128 :=
  (by decide : ∀ y : Fin 128, ∀ x ∈ ball7 y.val, x < 128) ⟨c, hc⟩
theorem ball7_dist_le1 (c : Nat) (hc : c < 128) : ∀ x ∈ ball7 c, pop7 (x ^^^ c) ≤ 1 :=
  (by decide : ∀ y : Fin 128, ∀ x ∈ ball7 y.val, pop7 (x ^^^ y.val) ≤ 1) ⟨c, hc⟩

theorem ball7_sum_wt2 (c : Nat) (hc : c < 128) :
    sumList (ball7 c) (fun x => if pop7 x == 2 then 1 else 0) =
      if pop7 c == 3 then 3
      else if pop7 c == 2 then 1
      else if pop7 c == 1 then 6
      else 0 :=
  (by decide : ∀ y : Fin 128,
    sumList (ball7 y.val) (fun x => if pop7 x == 2 then 1 else 0) =
      if pop7 y.val == 3 then 3
      else if pop7 y.val == 2 then 1
      else if pop7 y.val == 1 then 6
      else 0) ⟨c, hc⟩

theorem ball7_sum_wt3 (c : Nat) (hc : c < 128) :
    sumList (ball7 c) (fun x => if pop7 x == 3 then 1 else 0) =
      if pop7 c == 3 then 1
      else if pop7 c == 4 then 4
      else if pop7 c == 2 then 5
      else 0 :=
  (by decide : ∀ y : Fin 128,
    sumList (ball7 y.val) (fun x => if pop7 x == 3 then 1 else 0) =
      if pop7 y.val == 3 then 1
      else if pop7 y.val == 4 then 4
      else if pop7 y.val == 2 then 5
      else 0) ⟨c, hc⟩

theorem ball7_sum_bit (c : Nat) (hc : c < 128) (j : Fin 7) (hb : c.testBit j.val = false) :
    sumList (ball7 c) (fun x => if x.testBit j.val then 1 else 0) = 1 :=
  (by decide : ∀ y : Fin 128, ∀ k : Fin 7, y.val.testBit k.val = false →
    sumList (ball7 y.val) (fun x => if x.testBit k.val then 1 else 0) = 1) ⟨c, hc⟩ j hb

def sumPow2 : Nat → Nat → (Nat → Nat) → Nat
  | 0, lo, f => f lo
  | k + 1, lo, f => sumPow2 k lo f + sumPow2 k (lo + 2 ^ k) f

theorem sumList_range_add (a b : Nat) (f : Nat → Nat) :
    sumList (List.range (a + b)) f = sumList (List.range a) f + sumList (List.range b) (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumList]
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, sumList_append, ih, List.range_succ, sumList_append]
    simp only [sumList]; omega

theorem sumList_range_pow2 : ∀ (k lo : Nat) (f : Nat → Nat),
    sumList (List.range (2 ^ k)) (fun i => f (lo + i)) = sumPow2 k lo f
  | 0, lo, f => by simp [sumList, sumPow2]
  | k + 1, lo, f => by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2, sumList_range_add, sumList_range_pow2 k lo f]
    have hshift : sumList (List.range (2 ^ k)) (fun i => f (lo + (2 ^ k + i))) =
        sumList (List.range (2 ^ k)) (fun i => f ((lo + 2 ^ k) + i)) := by
      apply sumList_congr; intro i _; rw [Nat.add_assoc]
    rw [hshift, sumList_range_pow2 k (lo + 2 ^ k) f]; rfl

theorem range128_wt2 : sumList (List.range 128) (fun x => if pop7 x == 2 then 1 else 0) = 21 := by
  have h := sumList_range_pow2 7 0 (fun x => if pop7 x == 2 then 1 else 0)
  simp only [Nat.zero_add] at h
  change sumList (List.range 128) (fun x => if pop7 x == 2 then 1 else 0) = _ at h
  rw [h]; decide

theorem range128_wt3 : sumList (List.range 128) (fun x => if pop7 x == 3 then 1 else 0) = 35 := by
  have h := sumList_range_pow2 7 0 (fun x => if pop7 x == 3 then 1 else 0)
  simp only [Nat.zero_add] at h
  change sumList (List.range 128) (fun x => if pop7 x == 3 then 1 else 0) = _ at h
  rw [h]; decide

theorem range128_bit_val (jv : Nat) (hj : jv < 7) :
    sumList (List.range 128) (fun x => if x.testBit jv then 1 else 0) = 64 := by
  match jv, hj with
  | 0, _ =>
    have h := sumList_range_pow2 7 0 (fun x => if x.testBit 0 then 1 else 0)
    simp only [Nat.zero_add] at h
    change sumList (List.range 128) (fun x => if x.testBit 0 then 1 else 0) = _ at h
    rw [h]; decide
  | 1, _ =>
    have h := sumList_range_pow2 7 0 (fun x => if x.testBit 1 then 1 else 0)
    simp only [Nat.zero_add] at h
    change sumList (List.range 128) (fun x => if x.testBit 1 then 1 else 0) = _ at h
    rw [h]; decide
  | 2, _ =>
    have h := sumList_range_pow2 7 0 (fun x => if x.testBit 2 then 1 else 0)
    simp only [Nat.zero_add] at h
    change sumList (List.range 128) (fun x => if x.testBit 2 then 1 else 0) = _ at h
    rw [h]; decide
  | 3, _ =>
    have h := sumList_range_pow2 7 0 (fun x => if x.testBit 3 then 1 else 0)
    simp only [Nat.zero_add] at h
    change sumList (List.range 128) (fun x => if x.testBit 3 then 1 else 0) = _ at h
    rw [h]; decide
  | 4, _ =>
    have h := sumList_range_pow2 7 0 (fun x => if x.testBit 4 then 1 else 0)
    simp only [Nat.zero_add] at h
    change sumList (List.range 128) (fun x => if x.testBit 4 then 1 else 0) = _ at h
    rw [h]; decide
  | 5, _ =>
    have h := sumList_range_pow2 7 0 (fun x => if x.testBit 5 then 1 else 0)
    simp only [Nat.zero_add] at h
    change sumList (List.range 128) (fun x => if x.testBit 5 then 1 else 0) = _ at h
    rw [h]; decide
  | 6, _ =>
    have h := sumList_range_pow2 7 0 (fun x => if x.testBit 6 then 1 else 0)
    simp only [Nat.zero_add] at h
    change sumList (List.range 128) (fun x => if x.testBit 6 then 1 else 0) = _ at h
    rw [h]; decide

theorem range128_bit (j : Fin 7) :
    sumList (List.range 128) (fun x => if x.testBit j.val then 1 else 0) = 64 :=
  range128_bit_val j.val j.isLt

def Hsub (p0 : Nat) : List Nat := (List.range 32).filter (fun a => !a.testBit p0)

theorem Hsub_len : ∀ p0 : Fin 5, (Hsub p0.val).length = 16 := by decide
theorem Hsub_nodup : ∀ p0 : Fin 5, (Hsub p0.val).Nodup := by decide
theorem Hsub_mem_zero : ∀ p0 : Fin 5, 0 ∈ Hsub p0.val := by decide
theorem Hsub_lt32 : ∀ p0 : Fin 5, ∀ x ∈ Hsub p0.val, x < 32 := by decide
theorem Hsub_xor_closed : ∀ p0 : Fin 5, ∀ x ∈ Hsub p0.val, ∀ y ∈ Hsub p0.val, (x ^^^ y) ∈ Hsub p0.val := by decide
theorem Hsub_xor_a0_valid : ∀ (a0 : Fin 32) (p0 : Fin 5), a0.val.testBit p0.val = true →
    ∀ x ∈ Hsub p0.val, 0 < (x ^^^ a0.val) ∧ (x ^^^ a0.val) < 32 := by decide
theorem exists_bit_of_pos : ∀ a0 : Fin 32, 0 < a0.val → ∃ p0 : Fin 5, a0.val.testBit p0.val = true := by decide
theorem dot5_sum_range32_le : ∀ m : Fin 32,
    sumList (List.range 32) (fun a => if dot5 m.val a then 1 else 0) ≤ 16 := by decide
theorem dot5_sum_Hsub : ∀ (p0 : Fin 5) (m : Fin 32),
    (∃ x ∈ Hsub p0.val, dot5 m.val x = true) →
    sumList (Hsub p0.val) (fun a => if dot5 m.val a then 1 else 0) = 8 := by decide

/-! ### 3. Integer sums & Parseval identity on an 8-element affine coset -/

def sumInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumInt xs f

theorem sumInt_congr {α : Type} {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x = g x) :
    sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumInt, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumInt_zero {α : Type} (l : List α) : sumInt l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [sumInt, ih]

theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp only [sumInt, ih]; omega

theorem sumInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumInt (l1 ++ l2) f = sumInt l1 f + sumInt l2 f := by
  induction l1 with
  | nil => simp [sumInt]
  | cons _ xs ih => simp only [List.cons_append, sumInt, ih]; omega

theorem sumInt_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    c * sumInt l f = sumInt l (fun x => c * f x) := by
  induction l with
  | nil => simp [sumInt]
  | cons _ _ ih => simp only [sumInt, Int.mul_add, ih]

theorem sumInt_mul_right {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt l f * c = sumInt l (fun x => f x * c) := by
  induction l with
  | nil => simp [sumInt]
  | cons _ _ ih => simp only [sumInt, Int.add_mul, ih]

theorem sumInt_const {α : Type} (l : List α) (c : Int) :
    sumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt]
  | cons _ xs ih =>
    simp only [sumInt, List.length_cons, ih]
    have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]; omega

theorem sumInt_comm {α β : Type} (l : List α) (l' : List β) (g : α → β → Int) :
    sumInt l (fun x => sumInt l' (fun y => g x y)) =
    sumInt l' (fun y => sumInt l (fun x => g x y)) := by
  induction l with
  | nil =>
    simp only [sumInt]
    induction l' with
    | nil => rfl
    | cons _ _ ih' => simp only [sumInt, ← ih']; rfl
  | cons _ _ ih => simp only [sumInt, ih, sumInt_add]

theorem sumInt_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Int) :
    sumInt l1 f = sumInt l2 f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumInt, ih]
  | swap _ _ _ => simp only [sumInt]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem sumInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumInt (l.map g) f = sumInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [sumInt, ih]

theorem sumInt_neg {α : Type} (l : List α) (f : α → Int) :
    sumInt l (fun x => -(f x)) = -(sumInt l f) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [sumInt, ih]; omega

def sgn (b : Bool) : Int := if b then 1 else -1

theorem sgn_xor (b1 b2 : Bool) : sgn (b1 ^^ b2) = -(sgn b1 * sgn b2) := by
  cases b1 <;> cases b2 <;> decide

theorem sumInt_sgn_eq {α : Type} (l : List α) (p : α → Bool) :
    sumInt l (fun t => sgn (p t)) = 2 * ((l.filter p).length : Int) - (l.length : Int) := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt, List.length_cons]
    rw [ih]
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, sgn]
      omega
    · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, sgn]
      omega

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem balanced_on_subspace (E3 : List Nat) (hnd : E3.Nodup)
    (hclosed : ∀ x ∈ E3, ∀ y ∈ E3, (x ^^^ y) ∈ E3)
    (d e0 : Nat) (he0 : e0 ∈ E3) (hd : dot5 d e0 = true) :
    (E3.filter (fun e => dot5 d e)).length * 2 = E3.length := by
  have hmap_sub : ∀ x ∈ E3.map (fun e => e ^^^ e0), x ∈ E3 := by
    intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hclosed e he e0 he0
  have hmap_nd : (E3.map (fun e => e ^^^ e0)).Nodup := by
    apply nodup_map_of_inj_on _ E3 _ hnd
    intro x _ y _ heq
    have := congrArg (fun z => z ^^^ e0) heq
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
  have hperm : (E3.map (fun e => e ^^^ e0)).Perm E3 :=
    perm_of_nodup_subset_eq_length _ _ hmap_nd hnd hmap_sub (List.length_map ..)
  have h1 : (E3.filter (fun e => dot5 d e)).length = (E3.filter (fun e => !dot5 d e)).length := by
    have hp := sumList_perm hperm (fun e => if dot5 d e then 1 else 0)
    rw [sumList_map] at hp
    rw [length_filter_eq_sumList, length_filter_eq_sumList, ← hp]
    apply sumList_congr; intro e _
    rw [dot5_xor_right, hd]; cases dot5 d e <;> rfl
  have hsplit := length_filter_split E3 (fun e => dot5 d e)
  omega

theorem coset_hits_mod4 (E3 : List Nat) (hnd : E3.Nodup) (hlen : E3.length = 8)
    (hclosed : ∀ x ∈ E3, ∀ y ∈ E3, (x ^^^ y) ∈ E3) (b d : Nat) :
    (E3.filter (fun e => dot5 d (b ^^^ e))).length % 4 = 0 := by
  by_cases hex : ∃ e0 ∈ E3, dot5 d e0 = true
  · obtain ⟨e0, he0, hd⟩ := hex
    have hbal := balanced_on_subspace E3 hnd hclosed d e0 he0 hd
    have hsplit := length_filter_split E3 (fun e => dot5 d e)
    cases hdb : dot5 d b with
    | false =>
      have heq : E3.filter (fun e => dot5 d (b ^^^ e)) = E3.filter (fun e => dot5 d e) := by
        apply List.filter_congr; intro e _; rw [dot5_xor_right, hdb, Bool.false_xor]
      rw [heq]; omega
    | true =>
      have heq : E3.filter (fun e => dot5 d (b ^^^ e)) = E3.filter (fun e => !dot5 d e) := by
        apply List.filter_congr; intro e _; rw [dot5_xor_right, hdb, Bool.true_xor]
      rw [heq]; omega
  · have hall : ∀ e ∈ E3, dot5 d e = false := by
      intro e he; cases hv : dot5 d e
      · rfl
      · exact absurd ⟨e, he, hv⟩ hex
    cases hdb : dot5 d b with
    | false =>
      have h0 : E3.filter (fun e => dot5 d (b ^^^ e)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; rw [dot5_xor_right, hdb, hall e he]; decide
      rw [h0]; simp
    | true =>
      have h8 : E3.filter (fun e => dot5 d (b ^^^ e)) = E3 := by
        rw [List.filter_eq_self]; intro e he; rw [dot5_xor_right, hdb, hall e he]; decide
      rw [h8, hlen]

theorem coset_sgn_sum (E3 : List Nat) (hnd : E3.Nodup) (hlen : E3.length = 8)
    (hclosed : ∀ x ∈ E3, ∀ y ∈ E3, (x ^^^ y) ∈ E3) (b d1 d2 : Nat) :
    sumInt E3 (fun e => sgn (dot5 d1 (b ^^^ e)) * sgn (dot5 d2 (b ^^^ e))) =
      if (E3.all (fun e => dot5 d1 e == dot5 d2 e)) then
        8 * (sgn (dot5 d1 b) * sgn (dot5 d2 b))
      else 0 := by
  have hprod : ∀ e, sgn (dot5 d1 (b ^^^ e)) * sgn (dot5 d2 (b ^^^ e)) =
      -(sgn (dot5 (d1 ^^^ d2) (b ^^^ e))) := by
    intro e; rw [dot5_xor_left, sgn_xor]
    cases dot5 d1 (b ^^^ e) <;> cases dot5 d2 (b ^^^ e) <;> decide
  by_cases hall : E3.all (fun e => dot5 d1 e == dot5 d2 e) = true
  · simp only [hall, ↓reduceIte]
    have hconst : ∀ e ∈ E3, sgn (dot5 d1 (b ^^^ e)) * sgn (dot5 d2 (b ^^^ e)) =
        sgn (dot5 d1 b) * sgn (dot5 d2 b) := by
      intro e he
      have heq : dot5 d1 e = dot5 d2 e := by simpa using List.all_eq_true.mp hall e he
      rw [dot5_xor_right, dot5_xor_right, heq]
      cases dot5 d1 b <;> cases dot5 d2 b <;> cases dot5 d2 e <;> decide
    rw [sumInt_congr hconst, sumInt_const, hlen]; rfl
  · simp only [hall, Bool.false_eq_true, ↓reduceIte]
    have hex : ∃ e0 ∈ E3, dot5 (d1 ^^^ d2) e0 = true := by
      refine Classical.byContradiction (fun hno => ?_)
      apply hall; rw [List.all_eq_true]; intro e he
      cases h1 : dot5 d1 e <;> cases h2 : dot5 d2 e
      · rfl
      · exfalso; exact hno ⟨e, he, by rw [dot5_xor_left, h1, h2]; rfl⟩
      · exfalso; exact hno ⟨e, he, by rw [dot5_xor_left, h1, h2]; rfl⟩
      · rfl
    obtain ⟨e0, he0, hd⟩ := hex
    have hmap_sub : ∀ x ∈ E3.map (fun e => e ^^^ e0), x ∈ E3 := by
      intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hclosed e he e0 he0
    have hmap_nd : (E3.map (fun e => e ^^^ e0)).Nodup := by
      apply nodup_map_of_inj_on _ E3 _ hnd
      intro x _ y _ heq
      have := congrArg (fun z => z ^^^ e0) heq
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
    have hperm : (E3.map (fun e => e ^^^ e0)).Perm E3 :=
      perm_of_nodup_subset_eq_length _ _ hmap_nd hnd hmap_sub (List.length_map ..)
    let F : Nat → Int := fun e => sgn (dot5 d1 (b ^^^ e)) * sgn (dot5 d2 (b ^^^ e))
    have hneg : ∀ e, F (e ^^^ e0) = -(F e) := by
      intro e; simp only [F, hprod]
      have : b ^^^ (e ^^^ e0) = (b ^^^ e) ^^^ e0 := by rw [Nat.xor_assoc]
      rw [this, dot5_xor_right, hd]
      cases dot5 (d1 ^^^ d2) (b ^^^ e) <;> decide
    have hS : sumInt E3 F = -(sumInt E3 F) := by
      calc sumInt E3 F
          = sumInt (E3.map (fun e => e ^^^ e0)) F := (sumInt_perm hperm F).symm
        _ = sumInt E3 (fun e => F (e ^^^ e0)) := sumInt_map E3 _ F
        _ = sumInt E3 (fun e => -(F e)) := sumInt_congr (fun e _ => hneg e)
        _ = -(sumInt E3 F) := sumInt_neg E3 F
    have : sumInt E3 F = 0 := by omega
    exact this

/-! ### 4. Modular Lemma 1: Parity extension & existence of weight-6 slice -/

theorem parity_ext_exists_wt6 (U : Fin 12 → Nat) (hU : ∀ t, U t < 32)
    (hwt : ∀ a : Nat, 0 < a → a < 32 → 5 ≤ ((List.finRange 12).filter (fun t => dot5 (U t) a)).length) :
    ∃ L13 : List Nat, L13.length = 13 ∧ (∀ u ∈ L13, u < 32) ∧
      (∀ a, (L13.filter (fun u => dot5 u a)).length % 2 = 0) ∧
      (∀ a, 0 < a → a < 32 → 6 ≤ (L13.filter (fun u => dot5 u a)).length) ∧
      ∃ a0, 0 < a0 ∧ a0 < 32 ∧ (L13.filter (fun u => dot5 u a0)).length = 6 := by
  let L12 : List Nat := (List.finRange 12).map U
  let u12 : Nat := xorList L12
  let L13 : List Nat := u12 :: L12
  have hu12_lt : u12 < 32 := xorList_lt32 L12 (fun x hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact hU t)
  have hL13_lt : ∀ u ∈ L13, u < 32 := by
    intro u hu; simp only [L13, List.mem_cons] at hu
    rcases hu with rfl | hmem
    · exact hu12_lt
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hmem; exact hU t
  have hL12_wt : ∀ a, (L12.filter (fun u => dot5 u a)).length =
      ((List.finRange 12).filter (fun t => dot5 (U t) a)).length := by
    intro a; simp only [L12, List.filter_map, List.length_map]; rfl
  have hw_eq : ∀ a, (L13.filter (fun u => dot5 u a)).length =
      (L12.filter (fun u => dot5 u a)).length + (if dot5 u12 a then 1 else 0) := by
    intro a; simp only [L13, List.filter_cons]
    cases dot5 u12 a <;> simp <;> omega
  have hu12_dot : ∀ a, dot5 u12 a = decide ((L12.filter (fun u => dot5 u a)).length % 2 = 1) := by
    intro a; simp only [u12, dot5_xorList, lx_eq_parity]
  have hw_even : ∀ a, (L13.filter (fun u => dot5 u a)).length % 2 = 0 := by
    intro a; rw [hw_eq, hu12_dot]
    cases hmod : decide ((L12.filter (fun u => dot5 u a)).length % 2 = 1)
    · have : (L12.filter (fun u => dot5 u a)).length % 2 ≠ 1 := by simpa using hmod
      simp; omega
    · have : (L12.filter (fun u => dot5 u a)).length % 2 = 1 := by simpa using hmod
      simp; omega
  have hw_ge6 : ∀ a, 0 < a → a < 32 → 6 ≤ (L13.filter (fun u => dot5 u a)).length := by
    intro a ha0 ha32
    have h5 := hwt a ha0 ha32
    have heq := hw_eq a
    have hl12 := hL12_wt a
    have hev := hw_even a
    omega
  have hsum_le : sumList (List.range 32) (fun a => (L13.filter (fun u => dot5 u a)).length) ≤ 208 := by
    have h1 : sumList (List.range 32) (fun a => (L13.filter (fun u => dot5 u a)).length) =
        sumList L13 (fun u => sumList (List.range 32) (fun a => if dot5 u a then 1 else 0)) := by
      rw [← sumList_comm]; apply sumList_congr; intro a _; exact length_filter_eq_sumList L13 _
    rw [h1]
    have h2 : sumList L13 (fun u => sumList (List.range 32) (fun a => if dot5 u a then 1 else 0)) ≤
        sumList L13 (fun _ => 16) := by
      apply sumList_le; intro u hu; exact dot5_sum_range32_le ⟨u, hL13_lt u hu⟩
    rw [sumList_const] at h2
    have hlen : L13.length = 13 := by simp [L13, L12]
    omega
  have ha0_ex : ∃ a0, 0 < a0 ∧ a0 < 32 ∧ (L13.filter (fun u => dot5 u a0)).length = 6 := by
    refine Classical.byContradiction (fun hno => ?_)
    have hlb : sumList (List.range 32) (fun a => if a == 0 then 0 else 8) ≤
        sumList (List.range 32) (fun a => (L13.filter (fun u => dot5 u a)).length) := by
      apply sumList_le; intro a ha
      by_cases hz : a = 0
      · simp [hz]
      · simp only [beq_iff_eq, hz, ↓reduceIte]
        have halt : a < 32 := List.mem_range.mp ha
        have h6 := hw_ge6 a (by omega) halt
        have hev := hw_even a
        have hne6 : (L13.filter (fun u => dot5 u a)).length ≠ 6 := fun h => hno ⟨a, by omega, halt, h⟩
        omega
    have h248 : sumList (List.range 32) (fun a => if a == 0 then 0 else 8) = 248 := by decide
    omega
  exact ⟨L13, by simp [L13, L12], hL13_lt, hw_even, hw_ge6, ha0_ex⟩

/-! ### 5. Modular Lemma 2: Exact weight distribution of the residual `[7, 4, 3]_2` code -/

theorem perfect_code7_weights (p0 : Fin 5) (S0 : List Nat) (hS0_len : S0.length = 7)
    (hS0_lt : ∀ u ∈ S0, u < 32)
    (hw0_ge3 : ∀ a ∈ Hsub p0.val, a ≠ 0 → 3 ≤ (S0.filter (fun u => dot5 u a)).length) :
    let H := Hsub p0.val
    let w0 := fun a => (S0.filter (fun u => dot5 u a)).length
    (H.filter (fun a => w0 a == 3)).length = 7 ∧
    (H.filter (fun a => w0 a == 4)).length = 7 ∧
    ∃ b ∈ H, w0 b = 7 ∧ (∀ a ∈ H, a = 0 ∨ w0 a = 3 ∨ w0 a = 4 ∨ a = b) := by
  let H := Hsub p0.val
  let w0 : Nat → Nat := fun a => (S0.filter (fun u => dot5 u a)).length
  have hw0_zero : w0 0 = 0 := by
    simp only [w0]; rw [List.filter_eq_nil_iff.mpr (fun u _ => by rw [dot5_zero_right]; decide)]; rfl
  let code0 : Nat → Nat := fun a => maskBools (S0.map (fun u => dot5 u a))
  have hcode0_lt : ∀ a, code0 a < 128 := by
    intro a; have := maskBools_lt (S0.map (fun u => dot5 u a)); simp only [List.length_map, hS0_len] at this; exact this
  have hcode0_pop : ∀ a, pop7 (code0 a) = w0 a := by
    intro a; simp only [pop7, code0, w0]
    rw [popN_maskBools 7 _ (by simp [hS0_len])]
    have hfm : ∀ (l : List Nat) (p : Nat → Bool), ((l.map p).filter id).length = (l.filter p).length := by
      intro l p; induction l with
      | nil => rfl
      | cons x xs ih => cases hp : p x <;> simp [hp, ih]
    exact hfm S0 (fun u => dot5 u a)
  have hcode0_xor : ∀ x y, code0 (x ^^^ y) = code0 x ^^^ code0 y := by
    intro x y; simp only [code0]; rw [← maskBools_xor _ _ (by simp)]; congr 1
    have hzw : ∀ (l : List Nat) (f g : Nat → Bool),
        l.map (fun u => f u ^^ g u) = List.zipWith xor (l.map f) (l.map g) := by
      intro l f g; induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]
    rw [← hzw]; apply List.map_congr_left; intro u _; exact dot5_xor_right u x y
  let allBalls : List Nat := H.flatMap (fun a => ball7 (code0 a))
  have hall_nd : allBalls.Nodup := by
    apply nodup_flatMap_of_disjoint H (fun a => ball7 (code0 a)) (Hsub_nodup p0)
    · intro a _; exact ball7_nodup (code0 a) (hcode0_lt a)
    · intro x hx y hy hne z hzx hzy
      have hd1 := ball7_dist_le1 (code0 x) (hcode0_lt x) z hzx
      have hd2 := ball7_dist_le1 (code0 y) (hcode0_lt y) z hzy
      have hxeq : code0 (x ^^^ y) = (z ^^^ code0 x) ^^^ (z ^^^ code0 y) := by
        rw [hcode0_xor]; apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor]
        cases z.testBit i <;> cases (code0 x).testBit i <;> cases (code0 y).testBit i <;> rfl
      have htri : pop7 (code0 (x ^^^ y)) ≤ pop7 (z ^^^ code0 x) + pop7 (z ^^^ code0 y) := by
        rw [hxeq]; exact popN_xor_le 7 _ _
      have hxy0 : (x ^^^ y) ≠ 0 := by
        intro hz; apply hne
        have := congrArg (fun v => v ^^^ y) hz
        simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
      have hge3 : 3 ≤ w0 (x ^^^ y) := hw0_ge3 (x ^^^ y) (Hsub_xor_closed p0 x hx y hy) hxy0
      rw [hcode0_pop] at htri; omega
  have hall_sub : ∀ x ∈ allBalls, x ∈ List.range 128 := by
    intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨a, _, hxa⟩ := hx
    exact List.mem_range.mpr (ball7_lt128 (code0 a) (hcode0_lt a) x hxa)
  have hall_perm : allBalls.Perm (List.range 128) :=
    perm_of_nodup_subset_eq_length allBalls (List.range 128) hall_nd List.nodup_range hall_sub
      (by rw [length_flatMap_const H _ 8 (fun a _ => ball7_len (code0 a)), Hsub_len p0, List.length_range])
  have hw0_cases : ∀ a ∈ H, w0 a = 0 ∨ 3 ≤ w0 a := fun a ha =>
    if h0 : a = 0 then Or.inl (h0 ▸ hw0_zero) else Or.inr (hw0_ge3 a ha h0)
  let n3 := (H.filter (fun a => w0 a == 3)).length
  let n4 := (H.filter (fun a => w0 a == 4)).length
  have hn3 : n3 = 7 := by
    have hp := sumList_perm hall_perm (fun x => if pop7 x == 2 then 1 else 0)
    rw [range128_wt2, sumList_flatMap] at hp
    have hsim : sumList H (fun a => sumList (ball7 (code0 a)) (fun x => if pop7 x == 2 then 1 else 0)) =
        sumList H (fun a => if w0 a == 3 then 3 else 0) := by
      apply sumList_congr; intro a ha
      rw [ball7_sum_wt2 (code0 a) (hcode0_lt a), hcode0_pop]
      rcases hw0_cases a ha with h0 | h3
      · simp [h0]
      · have h1 : w0 a ≠ 1 := by omega
        have h2 : w0 a ≠ 2 := by omega
        by_cases h3e : w0 a = 3 <;> simp [h3e, h1, h2]
    rw [hsim, sumList_mul_ite] at hp; change 3 * n3 = 21 at hp; omega
  have hn4 : n4 = 7 := by
    have hp := sumList_perm hall_perm (fun x => if pop7 x == 3 then 1 else 0)
    rw [range128_wt3, sumList_flatMap] at hp
    have hsim : sumList H (fun a => sumList (ball7 (code0 a)) (fun x => if pop7 x == 3 then 1 else 0)) =
        sumList H (fun a => (if w0 a == 3 then 1 else 0) + (if w0 a == 4 then 4 else 0)) := by
      apply sumList_congr; intro a ha
      rw [ball7_sum_wt3 (code0 a) (hcode0_lt a), hcode0_pop]
      rcases hw0_cases a ha with h0 | h3
      · simp [h0]
      · have h2 : w0 a ≠ 2 := by omega
        by_cases h3e : w0 a = 3
        · simp [h3e]
        · by_cases h4e : w0 a = 4 <;> simp [h3e, h4e, h2]
    rw [hsim, sumList_add, sumList_mul_ite, sumList_mul_ite] at hp
    change 1 * n3 + 4 * n4 = 35 at hp; omega
  have hS0_nz : ∀ j : Fin 7, ∃ a ∈ H, (code0 a).testBit j.val = true := by
    intro j; refine Classical.byContradiction (fun hno => ?_)
    have hall0 : ∀ a ∈ H, (code0 a).testBit j.val = false := by
      intro a ha; cases hv : (code0 a).testBit j.val
      · rfl
      · exact absurd ⟨a, ha, hv⟩ hno
    have hp := sumList_perm hall_perm (fun x => if x.testBit j.val then 1 else 0)
    rw [range128_bit j, sumList_flatMap] at hp
    have h16 : sumList H (fun a => sumList (ball7 (code0 a)) (fun x => if x.testBit j.val then 1 else 0)) =
        sumList H (fun _ => 1) := by
      apply sumList_congr; intro a ha; exact ball7_sum_bit (code0 a) (hcode0_lt a) j (hall0 a ha)
    rw [h16, sumList_const, Hsub_len p0] at hp; omega
  have hsum_w0 : sumList H w0 = 56 := by
    have h1 : sumList H w0 = sumList S0 (fun u => sumList H (fun a => if dot5 u a then 1 else 0)) := by
      rw [← sumList_comm]; apply sumList_congr; intro a _; exact length_filter_eq_sumList S0 _
    rw [h1]
    have h2 : sumList S0 (fun u => sumList H (fun a => if dot5 u a then 1 else 0)) = sumList S0 (fun _ => 8) := by
      apply sumList_congr; intro u hu
      apply dot5_sum_Hsub p0 ⟨u, hS0_lt u hu⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hu
      obtain ⟨a, ha, hbit⟩ := hS0_nz ⟨j, by omega⟩
      refine ⟨a, ha, ?_⟩
      simp only [code0, maskBools_testBit] at hbit
      have hget : (S0.map (fun v => dot5 v a)).getD j false = dot5 S0[j] a := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; simp
      rw [hget, hj_eq] at hbit; exact hbit
    rw [h2, sumList_const, hS0_len]
  let Hrem := H.filter (fun a => a != 0 && w0 a != 3 && w0 a != 4)
  have h0_cnt : (H.filter (fun a => a == 0)).length = 1 :=
    length_filter_eq_one_of_mem_nodup H (Hsub_nodup p0) 0 (Hsub_mem_zero p0)
  have hHrem_len : Hrem.length = 1 := by
    have htot : sumList H (fun a =>
        (if a == 0 then 1 else 0) + (if w0 a == 3 then 1 else 0) + (if w0 a == 4 then 1 else 0) +
        (if a != 0 && w0 a != 3 && w0 a != 4 then 1 else 0)) = H.length := by
      rw [← Nat.mul_one H.length, ← sumList_const H 1]; apply sumList_congr; intro a _
      by_cases h0 : a = 0
      · subst h0; simp [hw0_zero]
      · by_cases h3 : w0 a = 3
        · simp [h0, h3]
        · by_cases h4 : w0 a = 4 <;> simp [h0, h3, h4]
    rw [sumList_add, sumList_add, sumList_add] at htot
    simp only [← length_filter_eq_sumList] at htot
    change (H.filter (fun a => a == 0)).length + n3 + n4 + Hrem.length = H.length at htot
    have hHlen : H.length = 16 := Hsub_len p0
    omega
  obtain ⟨b, hb_eq⟩ : ∃ b, Hrem = [b] := by
    cases hr : Hrem with
    | nil => simp [hr] at hHrem_len
    | cons x xs => cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons _ _ => simp [hr] at hHrem_len
  have hb_mem : b ∈ H := (List.mem_filter.mp (hb_eq ▸ by simp : b ∈ Hrem)).1
  have hb_w0 : w0 b = 7 := by
    have hpart : sumList H w0 =
        sumList H (fun a =>
          (if w0 a == 3 then 3 else 0) + (if w0 a == 4 then 4 else 0) +
          (if a != 0 && w0 a != 3 && w0 a != 4 then w0 a else 0)) := by
      apply sumList_congr; intro a _
      by_cases h0 : a = 0
      · subst h0; simp [hw0_zero]
      · by_cases h3 : w0 a = 3
        · simp [h3]
        · by_cases h4 : w0 a = 4 <;> simp [h0, h3, h4]
    rw [sumList_add, sumList_add, sumList_mul_ite, sumList_mul_ite, sumList_if_filter] at hpart
    change sumList H w0 = 3 * n3 + 4 * n4 + sumList Hrem w0 at hpart
    rw [hb_eq] at hpart; simp only [sumList] at hpart; omega
  have hclass : ∀ a ∈ H, a = 0 ∨ w0 a = 3 ∨ w0 a = 4 ∨ a = b := by
    intro a ha
    by_cases h0 : a = 0
    · exact Or.inl h0
    · by_cases h3 : w0 a = 3
      · exact Or.inr (Or.inl h3)
      · by_cases h4 : w0 a = 4
        · exact Or.inr (Or.inr (Or.inl h4))
        · right; right; right
          have hmem : a ∈ Hrem := List.mem_filter.mpr ⟨ha, by simp [h0, h3, h4]⟩
          rw [hb_eq] at hmem; simpa using hmem
  exact ⟨hn3, hn4, b, hb_mem, hb_w0, hclass⟩

/-! ### 6. Modular Lemma 3: Parseval on `b ^^^ E3` pairs up `S1` into 3 pairs on `E3` -/

theorem equiv_quad_form_nonneg {α : Type} (eqv : α → α → Bool) (val : α → Int)
    (hrefl : ∀ x, eqv x x = true)
    (hsym : ∀ x y, eqv x y = eqv y x)
    (htrans : ∀ x y z, eqv x y = true → eqv y z = true → eqv x z = true) :
    ∀ n : Nat, ∀ L : List α, L.length ≤ n →
      0 ≤ sumInt L (fun x => sumInt L (fun y => if eqv x y then val x * val y else 0)) ∧
      (sumInt L (fun x => sumInt L (fun y => if eqv x y then val x * val y else 0)) = 0 →
        ∀ x0 ∈ L, sumInt (L.filter (eqv x0)) val = 0) := by
  have hsplit_perm : ∀ (xs : List α) (p : α → Bool), xs.Perm (xs.filter p ++ xs.filter (fun x => !p x)) := by
    intro xs p; induction xs with
    | nil => exact List.Perm.nil
    | cons x xs ihx =>
      cases hpx : p x <;> simp only [List.filter_cons, hpx, Bool.not_false, Bool.not_true, ↓reduceIte]
      · exact (ihx.cons x).trans List.perm_middle.symm
      · exact ihx.cons x
  have hsplit : ∀ (L : List α) (x0 : α),
      sumInt L (fun x => sumInt L (fun y => if eqv x y then val x * val y else 0)) =
      sumInt (L.filter (eqv x0)) val * sumInt (L.filter (eqv x0)) val +
      sumInt (L.filter (fun x => !eqv x0 x)) (fun x =>
        sumInt (L.filter (fun y => !eqv x0 y)) (fun y => if eqv x y then val x * val y else 0)) := by
    intro L x0
    let C := L.filter (eqv x0)
    let R := L.filter (fun x => !eqv x0 x)
    have hp := hsplit_perm L (eqv x0)
    rw [sumInt_perm hp, sumInt_append]
    have hinner : ∀ x, sumInt L (fun y => if eqv x y then val x * val y else 0) =
        sumInt C (fun y => if eqv x y then val x * val y else 0) +
        sumInt R (fun y => if eqv x y then val x * val y else 0) :=
      fun x => by rw [sumInt_perm hp, sumInt_append]
    rw [sumInt_congr (fun x _ => hinner x), sumInt_congr (fun x _ => hinner x), sumInt_add, sumInt_add]
    have hCR : sumInt C (fun x => sumInt R (fun y => if eqv x y then val x * val y else 0)) = 0 := by
      rw [sumInt_congr (g := fun _ => 0), sumInt_zero]; intro x hx
      rw [sumInt_congr (g := fun _ => 0), sumInt_zero]; intro y hy
      have h1 : eqv x0 x = true := (List.mem_filter.mp hx).2
      have h2 : eqv x0 y = false := by simpa using (List.mem_filter.mp hy).2
      have h12 : eqv x y = false := by
        cases hv : eqv x y
        · rfl
        · exact absurd (htrans x0 x y h1 hv) (by rw [h2]; decide)
      simp [h12]
    have hRC : sumInt R (fun x => sumInt C (fun y => if eqv x y then val x * val y else 0)) = 0 := by
      rw [sumInt_congr (g := fun _ => 0), sumInt_zero]; intro x hx
      rw [sumInt_congr (g := fun _ => 0), sumInt_zero]; intro y hy
      have h1 : eqv x0 x = false := by simpa using (List.mem_filter.mp hx).2
      have h2 : eqv x0 y = true := (List.mem_filter.mp hy).2
      have h12 : eqv x y = false := by
        cases hv : eqv x y
        · rfl
        · rw [hsym] at hv; exact absurd (htrans x0 y x h2 hv) (by rw [h1]; decide)
      simp [h12]
    have hCC : sumInt C (fun x => sumInt C (fun y => if eqv x y then val x * val y else 0)) =
        sumInt C val * sumInt C val := by
      rw [sumInt_mul_right]; apply sumInt_congr; intro x hx
      rw [sumInt_mul_left]; apply sumInt_congr; intro y hy
      have h1 : eqv x0 x = true := (List.mem_filter.mp hx).2
      have h2 : eqv x0 y = true := (List.mem_filter.mp hy).2
      rw [hsym] at h1; simp [htrans x x0 y h1 h2]
    rw [hCR, hRC, hCC]; dsimp only [C, R]; omega
  intro n
  induction n with
  | zero =>
    intro L hL; cases L with
    | nil => exact ⟨by simp [sumInt], fun _ _ h => by simp at h⟩
    | cons _ _ => simp at hL
  | succ m ih =>
    intro L hL
    cases L with
    | nil => exact ⟨by simp [sumInt], fun _ _ h => by simp at h⟩
    | cons hd tl =>
      have hhd : hd ∈ hd :: tl := by simp
      have hR_le : ((hd :: tl).filter (fun x => !eqv hd x)).length ≤ m := by
        have h1 := length_filter_split (hd :: tl) (eqv hd)
        have hpos : 0 < ((hd :: tl).filter (eqv hd)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hhd, hrefl hd⟩)
        omega
      have hR_nn := (ih ((hd :: tl).filter (fun x => !eqv hd x)) hR_le).1
      have hsq_hd : 0 ≤ sumInt ((hd :: tl).filter (eqv hd)) val * sumInt ((hd :: tl).filter (eqv hd)) val :=
        int_sq_nonneg _
      have htot_nn : 0 ≤ sumInt (hd :: tl) (fun x => sumInt (hd :: tl) (fun y => if eqv x y then val x * val y else 0)) := by
        rw [hsplit (hd :: tl) hd]; omega
      refine ⟨htot_nn, ?_⟩
      intro hzero x0 hx0
      have hR0_le : ((hd :: tl).filter (fun x => !eqv x0 x)).length ≤ m := by
        have h1 := length_filter_split (hd :: tl) (eqv x0)
        have hpos : 0 < ((hd :: tl).filter (eqv x0)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hx0, hrefl x0⟩)
        omega
      have hR0_nn := (ih ((hd :: tl).filter (fun x => !eqv x0 x)) hR0_le).1
      have hsq0 : sumInt ((hd :: tl).filter (eqv x0)) val * sumInt ((hd :: tl).filter (eqv x0)) val = 0 := by
        have hsp := hsplit (hd :: tl) x0
        have hnn := int_sq_nonneg (sumInt ((hd :: tl).filter (eqv x0)) val)
        omega
      rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h

theorem extract_even_pair {α : Type} [DecidableEq α] (eqv : α → α → Bool)
    (hrefl : ∀ x, eqv x x = true)
    (hsym : ∀ x y, eqv x y = eqv y x)
    (htrans : ∀ x y z, eqv x y = true → eqv y z = true → eqv x z = true)
    (L : List α) (hev : ∀ x ∈ L, (L.filter (eqv x)).length % 2 = 0) (hpos : 0 < L.length) :
    ∃ x1 x2 : α, ∃ L' : List α,
      L.Perm (x1 :: x2 :: L') ∧ eqv x1 x2 = true ∧
      (∀ x ∈ L', (L'.filter (eqv x)).length % 2 = 0) := by
  cases L with
  | nil => simp at hpos
  | cons x1 rest =>
    have hc := hev x1 (by simp)
    simp only [List.filter_cons, hrefl x1, ↓reduceIte, List.length_cons] at hc
    have hrest_pos : 0 < (rest.filter (eqv x1)).length := by omega
    have hx2_ex : ∃ x2 ∈ rest, eqv x1 x2 = true := by
      cases hf : rest.filter (eqv x1) with
      | nil => simp [hf] at hrest_pos
      | cons x2 _ =>
        have hm : x2 ∈ rest.filter (eqv x1) := by rw [hf]; simp
        exact ⟨x2, (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2⟩
    obtain ⟨x2, hx2, h12⟩ := hx2_ex
    let L' := rest.erase x2
    have hperm : (x1 :: rest).Perm (x1 :: x2 :: L') := (List.perm_cons_erase hx2).cons x1
    refine ⟨x1, x2, L', hperm, h12, ?_⟩
    intro x hx
    have hev_x := hev x (List.mem_cons_of_mem x1 (List.mem_of_mem_erase hx))
    have hpeq : ((x1 :: rest).filter (eqv x)).length = ((x1 :: x2 :: L').filter (eqv x)).length := by
      rw [length_filter_eq_sumList, length_filter_eq_sumList]; exact sumList_perm hperm _
    rw [hpeq] at hev_x
    have hsame : eqv x x1 = eqv x x2 := by
      cases hv1 : eqv x x1
      · cases hv2 : eqv x x2
        · rfl
        · rw [hsym] at h12; exact absurd (htrans x x2 x1 hv2 h12) (by rw [hv1]; decide)
      · exact (htrans x x1 x2 hv1 h12).symm
    cases hv : eqv x x2
    · have hv1 : eqv x x1 = false := by rw [hsame, hv]
      simp only [List.filter_cons, hv1, hv, Bool.false_eq_true, ↓reduceIte] at hev_x
      exact hev_x
    · have hv1 : eqv x x1 = true := by rw [hsame, hv]
      simp only [List.filter_cons, hv1, hv, ↓reduceIte, List.length_cons] at hev_x
      omega

theorem parseval_pairs_S1 (E3 : List Nat) (hnd : E3.Nodup) (hlen : E3.length = 8)
    (hclosed : ∀ x ∈ E3, ∀ y ∈ E3, (x ^^^ y) ∈ E3) (b : Nat)
    (S1 : List Nat) (hS1_len : S1.length = 6)
    (hw1_3 : ∀ e ∈ E3, (S1.filter (fun u => dot5 u (b ^^^ e))).length = 3) :
    ∃ f1 f2 f3 : Nat, ∀ e ∈ E3,
      (S1.filter (fun u => dot5 u e)).length =
        2 * ((if dot5 f1 e then 1 else 0) + (if dot5 f2 e then 1 else 0) + (if dot5 f3 e then 1 else 0)) := by
  let sameSig : Nat → Nat → Bool := fun u1 u2 => E3.all (fun e => dot5 u1 e == dot5 u2 e)
  have hrefl : ∀ u, sameSig u u = true := fun u => by simp only [sameSig, List.all_eq_true]; intro e _; simp
  have hsym : ∀ u1 u2, sameSig u1 u2 = sameSig u2 u1 := fun u1 u2 => by
    simp only [sameSig]; apply all_congr_bool; intro e _; cases dot5 u1 e <;> cases dot5 u2 e <;> rfl
  have htrans : ∀ u1 u2 u3, sameSig u1 u2 = true → sameSig u2 u3 = true → sameSig u1 u3 = true := by
    intro u1 u2 u3 h12 h23
    simp only [sameSig, List.all_eq_true, beq_iff_eq] at h12 h23 ⊢
    intro e he; rw [h12 e he, h23 e he]
  have hsgn0 : ∀ e ∈ E3, sumInt S1 (fun u => sgn (dot5 u (b ^^^ e))) = 0 := by
    intro e he; rw [sumInt_sgn_eq, hw1_3 e he, hS1_len]; decide
  have hpars : sumInt S1 (fun u1 => sumInt S1 (fun u2 =>
      if sameSig u1 u2 then 8 * (sgn (dot5 u1 b) * sgn (dot5 u2 b)) else 0)) = 0 := by
    have h0 : sumInt E3 (fun e =>
        sumInt S1 (fun u1 => sgn (dot5 u1 (b ^^^ e))) *
        sumInt S1 (fun u2 => sgn (dot5 u2 (b ^^^ e)))) = 0 := by
      rw [sumInt_congr (g := fun _ => 0) (fun e he => by rw [hsgn0 e he]; simp), sumInt_zero]
    have hexp : ∀ e,
        sumInt S1 (fun u1 => sgn (dot5 u1 (b ^^^ e))) *
        sumInt S1 (fun u2 => sgn (dot5 u2 (b ^^^ e))) =
        sumInt S1 (fun u1 => sumInt S1 (fun u2 =>
          sgn (dot5 u1 (b ^^^ e)) * sgn (dot5 u2 (b ^^^ e)))) := by
      intro e; rw [sumInt_mul_right]; apply sumInt_congr; intro u1 _; exact sumInt_mul_left _ _ _
    rw [sumInt_congr (fun e _ => hexp e), sumInt_comm] at h0
    have hswap : sumInt S1 (fun u1 => sumInt E3 (fun e => sumInt S1 (fun u2 =>
        sgn (dot5 u1 (b ^^^ e)) * sgn (dot5 u2 (b ^^^ e))))) =
      sumInt S1 (fun u1 => sumInt S1 (fun u2 => sumInt E3 (fun e =>
        sgn (dot5 u1 (b ^^^ e)) * sgn (dot5 u2 (b ^^^ e))))) := by
      apply sumInt_congr; intro u1 _; exact sumInt_comm E3 S1 _
    rw [hswap] at h0
    have heq_s : sumInt S1 (fun u1 => sumInt S1 (fun u2 =>
        if sameSig u1 u2 then 8 * (sgn (dot5 u1 b) * sgn (dot5 u2 b)) else 0)) =
      sumInt S1 (fun u1 => sumInt S1 (fun u2 => sumInt E3 (fun e =>
        sgn (dot5 u1 (b ^^^ e)) * sgn (dot5 u2 (b ^^^ e))))) := by
      apply sumInt_congr; intro u1 _; apply sumInt_congr; intro u2 _
      exact (coset_sgn_sum E3 hnd hlen hclosed b u1 u2).symm
    rw [heq_s, h0]
  have hpars_div8 : sumInt S1 (fun u1 => sumInt S1 (fun u2 =>
      if sameSig u1 u2 then sgn (dot5 u1 b) * sgn (dot5 u2 b) else 0)) = 0 := by
    have h8 : 8 * sumInt S1 (fun u1 => sumInt S1 (fun u2 =>
        if sameSig u1 u2 then sgn (dot5 u1 b) * sgn (dot5 u2 b) else 0)) =
      sumInt S1 (fun u1 => sumInt S1 (fun u2 =>
        if sameSig u1 u2 then 8 * (sgn (dot5 u1 b) * sgn (dot5 u2 b)) else 0)) := by
      rw [sumInt_mul_left]; apply sumInt_congr; intro u1 _
      rw [sumInt_mul_left]; apply sumInt_congr; intro u2 _; split <;> simp
    omega
  have heven : ∀ u0 ∈ S1, (S1.filter (sameSig u0)).length % 2 = 0 := by
    intro u0 hu0
    have hbal := (equiv_quad_form_nonneg sameSig (fun u => sgn (dot5 u b))
      hrefl hsym htrans S1.length S1 (Nat.le_refl _)).2 hpars_div8 u0 hu0
    rw [sumInt_sgn_eq] at hbal; omega
  obtain ⟨u1, u2, L1, hp1, hs12, hev1⟩ := extract_even_pair sameSig hrefl hsym htrans S1 heven (by omega)
  have hL1 : L1.length = 4 := by have := hp1.length_eq; simp at this; omega
  obtain ⟨u3, u4, L2, hp2, hs34, hev2⟩ := extract_even_pair sameSig hrefl hsym htrans L1 hev1 (by omega)
  have hL2 : L2.length = 2 := by have := hp2.length_eq; simp at this; omega
  obtain ⟨u5, u6, L3, hp3, hs56, _⟩ := extract_even_pair sameSig hrefl hsym htrans L2 hev2 (by omega)
  have hL3 : L3 = [] := by
    have := hp3.length_eq; simp at this
    cases L3 with
    | nil => rfl
    | cons _ _ => simp at this; omega
  subst hL3
  have hS1_p : S1.Perm [u1, u2, u3, u4, u5, u6] :=
    hp1.trans (((hp2.trans ((hp3.cons u4).cons u3)).cons u2).cons u1)
  refine ⟨u1, u3, u5, ?_⟩
  intro e he
  have h12 : dot5 u1 e = dot5 u2 e := by simpa using List.all_eq_true.mp hs12 e he
  have h34 : dot5 u3 e = dot5 u4 e := by simpa using List.all_eq_true.mp hs34 e he
  have h56 : dot5 u5 e = dot5 u6 e := by simpa using List.all_eq_true.mp hs56 e he
  rw [length_filter_eq_sumList, sumList_perm hS1_p]
  simp only [sumList, ← h12, ← h34, ← h56]; omega

/-! ### 7. Modular Lemma 4: Pigeonhole `E3 -> {0..7}` contradiction -/

theorem three_pairs_contradiction (E3 : List Nat) (hnd : E3.Nodup) (hlen : E3.length = 8)
    (hclosed : ∀ x ∈ E3, ∀ y ∈ E3, (x ^^^ y) ∈ E3) (f1 f2 f3 : Nat)
    (hno0 : ∀ e ∈ E3, e ≠ 0 → dot5 f1 e = true ∨ dot5 f2 e = true ∨ dot5 f3 e = true)
    (hno7 : ∀ e ∈ E3, e ≠ 0 → ¬(dot5 f1 e = true ∧ dot5 f2 e = true ∧ dot5 f3 e = true)) :
    False := by
  let F : Nat → Nat := fun e =>
    (if dot5 f1 e then 1 else 0) + (if dot5 f2 e then 2 else 0) + (if dot5 f3 e then 4 else 0)
  have hF_lt : ∀ e, F e < 8 := by
    intro e; simp only [F]; cases dot5 f1 e <;> cases dot5 f2 e <;> cases dot5 f3 e <;> decide
  have hF_xor : ∀ x y, F (x ^^^ y) = F x ^^^ F y := by
    intro x y; simp only [F, dot5_xor_right]
    cases dot5 f1 x <;> cases dot5 f1 y <;> cases dot5 f2 x <;> cases dot5 f2 y <;>
      cases dot5 f3 x <;> cases dot5 f3 y <;> decide
  have hF_inj : ∀ x ∈ E3, ∀ y ∈ E3, F x = F y → x = y := by
    intro x hx y hy heq
    refine Classical.byContradiction (fun hne => ?_)
    have hxyE := hclosed x hx y hy
    have hxy0 : (x ^^^ y) ≠ 0 := by
      intro hz; apply hne
      have := congrArg (fun v => v ^^^ y) hz
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
    have hF0 : F (x ^^^ y) = 0 := by rw [hF_xor, heq, Nat.xor_self]
    have hdisj := hno0 (x ^^^ y) hxyE hxy0
    simp only [F] at hF0
    cases h1 : dot5 f1 (x ^^^ y) <;> cases h2 : dot5 f2 (x ^^^ y) <;> cases h3 : dot5 f3 (x ^^^ y) <;>
      simp_all
  have hmap_nd : (E3.map F).Nodup := nodup_map_of_inj_on F E3 hF_inj hnd
  have hmap_sub : ∀ v ∈ E3.map F, v ∈ List.range 8 := by
    intro v hv; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv; exact List.mem_range.mpr (hF_lt e)
  have hmap_perm : (E3.map F).Perm (List.range 8) :=
    perm_of_nodup_subset_eq_length _ _ hmap_nd List.nodup_range hmap_sub (by simp [hlen])
  have h7 : 7 ∈ E3.map F := hmap_perm.mem_iff.mpr (by decide)
  obtain ⟨e7, he7, hFe7⟩ := List.mem_map.mp h7
  have he7_ne0 : e7 ≠ 0 := by
    intro h0; subst h0; simp only [F, dot5_zero_right] at hFe7; simp at hFe7
  have hbad := hno7 e7 he7 he7_ne0
  simp only [F] at hFe7
  cases h1 : dot5 f1 e7 <;> cases h2 : dot5 f2 e7 <;> cases h3 : dot5 f3 e7 <;> simp_all

/-! ### 8. Glue Lemmas 1–4 into `no_code_12_5_5` and `P5_no_scheme_12` -/

theorem no_code_12_5_5 (U : Fin 12 → Nat) (hU : ∀ t, U t < 32)
    (hwt : ∀ a : Nat, 0 < a → a < 32 → 5 ≤ ((List.finRange 12).filter (fun t => dot5 (U t) a)).length) :
    False := by
  obtain ⟨L13, hL13_len, hL13_lt, hw_even, hw_ge6, a0, ha0_pos, ha0_lt, hwa0⟩ :=
    parity_ext_exists_wt6 U hU hwt
  let S1 := L13.filter (fun u => dot5 u a0)
  let S0 := L13.filter (fun u => !dot5 u a0)
  have hS1_len : S1.length = 6 := hwa0
  have hS0_len : S0.length = 7 := by
    have hs := length_filter_split L13 (fun u => dot5 u a0)
    change S1.length + S0.length = L13.length at hs; omega
  obtain ⟨p0, hp0⟩ := exists_bit_of_pos ⟨a0, ha0_lt⟩ ha0_pos
  let H := Hsub p0.val
  let w0 := fun a => (S0.filter (fun u => dot5 u a)).length
  let w1 := fun a => (S1.filter (fun u => dot5 u a)).length
  have hw_split : ∀ a, (L13.filter (fun u => dot5 u a)).length = w0 a + w1 a := by
    intro a; simp only [w0, w1, S0, S1, length_filter_eq_sumList]
    have := sumList_filter_split L13 (fun u => dot5 u a0) (fun u => if dot5 u a then 1 else 0)
    omega
  have hw_shift : ∀ a, (L13.filter (fun u => dot5 u (a ^^^ a0))).length = w0 a + (6 - w1 a) := by
    intro a
    have h1 := hw_split (a ^^^ a0)
    have h0eq : w0 (a ^^^ a0) = w0 a := by
      simp only [w0]; congr 1; apply List.filter_congr; intro u hu
      have hu0 : dot5 u a0 = false := by simpa using (List.mem_filter.mp hu).2
      rw [dot5_xor_right, hu0, Bool.xor_false]
    have h1eq : w1 (a ^^^ a0) = 6 - w1 a := by
      have hs := length_filter_split S1 (fun u => dot5 u a)
      have hc : (S1.filter (fun u => dot5 u (a ^^^ a0))).length =
          (S1.filter (fun u => !dot5 u a)).length := by
        congr 1; apply List.filter_congr; intro u hu
        have hu1 : dot5 u a0 = true := (List.mem_filter.mp hu).2
        rw [dot5_xor_right, hu1, Bool.xor_true]
      change w1 (a ^^^ a0) = _ at hc; change w1 a + _ = S1.length at hs; omega
    omega
  have hw0_ge3 : ∀ a ∈ H, a ≠ 0 → 3 ≤ w0 a := by
    intro a ha hne
    have hwa := hw_ge6 a (by omega) (Hsub_lt32 p0 a ha)
    have ⟨hxp, hxl⟩ := Hsub_xor_a0_valid ⟨a0, ha0_lt⟩ p0 hp0 a ha
    have hwx := hw_ge6 (a ^^^ a0) hxp hxl
    have hs1 := hw_split a; have hs2 := hw_shift a
    have hw1_le : w1 a ≤ 6 := by
      have := List.length_filter_le (fun u => dot5 u a) S1; change w1 a ≤ S1.length at this; omega
    omega
  have hS0_lt : ∀ u ∈ S0, u < 32 := fun u hu => hL13_lt u (List.mem_filter.mp hu).1
  obtain ⟨_, hn4_raw, b, hb_mem_raw, hb_w0_raw, hclass_raw⟩ := perfect_code7_weights p0 S0 hS0_len hS0_lt hw0_ge3
  have hn4 : (H.filter (fun a => w0 a == 4)).length = 7 := hn4_raw
  have hb_mem : b ∈ H := hb_mem_raw
  have hb_w0 : w0 b = 7 := hb_w0_raw
  have hclass : ∀ a ∈ H, a = 0 ∨ w0 a = 3 ∨ w0 a = 4 ∨ a = b := hclass_raw
  have hw0_zero : w0 0 = 0 := by
    simp only [w0]; rw [List.filter_eq_nil_iff.mpr (fun u _ => by rw [dot5_zero_right]; decide)]; rfl
  let E3 := H.filter (fun a => w0 a % 2 == 0)
  have hE3_nd : E3.Nodup := (Hsub_nodup p0).filter _
  have hE3_mem : ∀ a ∈ E3, a = 0 ∨ w0 a = 4 := by
    intro a ha; have ⟨haH, hev⟩ := List.mem_filter.mp ha; simp only [beq_iff_eq] at hev
    rcases hclass a haH with h0 | h3 | h4 | rfl
    · exact Or.inl h0
    · omega
    · exact Or.inr h4
    · omega
  have hE3_len : E3.length = 8 := by
    have h0_mem : 0 ∈ E3 := List.mem_filter.mpr ⟨Hsub_mem_zero p0, by simp [hw0_zero]⟩
    have hsplit := length_filter_split E3 (fun a => a == 0)
    have h1 := length_filter_eq_one_of_mem_nodup E3 hE3_nd 0 h0_mem
    have h2 : (E3.filter (fun a => !(a == 0))).length = (H.filter (fun a => w0 a == 4)).length := by
      congr 1; simp only [E3, List.filter_filter]; apply List.filter_congr; intro a ha
      rcases hclass a ha with rfl | h3 | h4 | rfl
      · simp [hw0_zero]
      · simp [h3]
      · have hne0 : a ≠ 0 := fun h => by rw [h, hw0_zero] at h4; omega
        simp [h4, hne0]
      · simp [hb_w0]
    omega
  have hw0_par : ∀ x y, w0 (x ^^^ y) % 2 = (w0 x + w0 y) % 2 := by
    intro x y
    have hpar : ∀ a, decide (w0 a % 2 = 1) = lx S0 (fun u => dot5 u a) := fun a =>
      (lx_eq_parity S0 (fun u => dot5 u a)).symm
    have hlx : lx S0 (fun u => dot5 u (x ^^^ y)) =
        (lx S0 (fun u => dot5 u x) ^^ lx S0 (fun u => dot5 u y)) := by
      rw [← lx_xor]; apply lx_congr; intro u _; exact dot5_xor_right u x y
    have hdec : decide (w0 (x ^^^ y) % 2 = 1) = (decide (w0 x % 2 = 1) ^^ decide (w0 y % 2 = 1)) := by
      rw [hpar, hpar, hpar, hlx]
    cases hx : decide (w0 x % 2 = 1) <;> cases hy : decide (w0 y % 2 = 1)
    · have h1 : w0 x % 2 ≠ 1 := by simpa using hx
      have h2 : w0 y % 2 ≠ 1 := by simpa using hy
      have h3 : w0 (x ^^^ y) % 2 ≠ 1 := by rw [hx, hy] at hdec; simpa using hdec
      omega
    · have h1 : w0 x % 2 ≠ 1 := by simpa using hx
      have h2 : w0 y % 2 = 1 := by simpa using hy
      have h3 : w0 (x ^^^ y) % 2 = 1 := by rw [hx, hy] at hdec; simpa using hdec
      omega
    · have h1 : w0 x % 2 = 1 := by simpa using hx
      have h2 : w0 y % 2 ≠ 1 := by simpa using hy
      have h3 : w0 (x ^^^ y) % 2 = 1 := by rw [hx, hy] at hdec; simpa using hdec
      omega
    · have h1 : w0 x % 2 = 1 := by simpa using hx
      have h2 : w0 y % 2 = 1 := by simpa using hy
      have h3 : w0 (x ^^^ y) % 2 ≠ 1 := by rw [hx, hy] at hdec; simpa using hdec
      omega
  have hE3_closed : ∀ x ∈ E3, ∀ y ∈ E3, (x ^^^ y) ∈ E3 := by
    intro x hx y hy
    have ⟨hxH, hxe⟩ := List.mem_filter.mp hx
    have ⟨hyH, hye⟩ := List.mem_filter.mp hy
    simp only [beq_iff_eq] at hxe hye
    apply List.mem_filter.mpr
    exact ⟨Hsub_xor_closed p0 x hxH y hyH, by simp only [beq_iff_eq, hw0_par]; omega⟩
  have hw1_nz : ∀ e ∈ E3, e ≠ 0 → w1 (b ^^^ e) = 3 := by
    intro e he hne
    have ⟨heH, hee⟩ := List.mem_filter.mp he; simp only [beq_iff_eq] at hee
    have hbeH : (b ^^^ e) ∈ H := Hsub_xor_closed p0 b hb_mem e heH
    have hodd : w0 (b ^^^ e) % 2 = 1 := by rw [hw0_par, hb_w0]; omega
    have hne_b : (b ^^^ e) ≠ b := by
      intro heq; apply hne
      have h1 := congrArg (fun v => b ^^^ v) heq
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
      exact h1
    have hw0_3 : w0 (b ^^^ e) = 3 := by
      rcases hclass (b ^^^ e) hbeH with h0 | h3 | h4 | hbe
      · rw [h0, hw0_zero] at hodd; omega
      · exact h3
      · omega
      · exact absurd hbe hne_b
    have hne0 : (b ^^^ e) ≠ 0 := fun h0 => by rw [h0, hw0_zero] at hw0_3; omega
    have hwa := hw_ge6 (b ^^^ e) (by omega) (Hsub_lt32 p0 (b ^^^ e) hbeH)
    have ⟨hxp, hxl⟩ := Hsub_xor_a0_valid ⟨a0, ha0_lt⟩ p0 hp0 (b ^^^ e) hbeH
    have hwx := hw_ge6 ((b ^^^ e) ^^^ a0) hxp hxl
    have hs1 := hw_split (b ^^^ e); have hs2 := hw_shift (b ^^^ e); omega
  have hw1_b : w1 b = 3 := by
    have hmod4 : sumList E3 (fun e => w1 (b ^^^ e)) % 4 = 0 := by
      have h1 : sumList E3 (fun e => w1 (b ^^^ e)) =
          sumList S1 (fun u => (E3.filter (fun e => dot5 u (b ^^^ e))).length) := by
        have ha : sumList E3 (fun e => w1 (b ^^^ e)) =
            sumList E3 (fun e => sumList S1 (fun u => if dot5 u (b ^^^ e) then 1 else 0)) := by
          apply sumList_congr; intro e _; exact length_filter_eq_sumList S1 _
        have hb : sumList S1 (fun u => (E3.filter (fun e => dot5 u (b ^^^ e))).length) =
            sumList S1 (fun u => sumList E3 (fun e => if dot5 u (b ^^^ e) then 1 else 0)) := by
          apply sumList_congr; intro u _; exact length_filter_eq_sumList E3 _
        rw [ha, hb, sumList_comm]
      rw [h1]
      have hdiv : ∀ (l : List Nat) (f : Nat → Nat), (∀ u ∈ l, f u % 4 = 0) → sumList l f % 4 = 0 := by
        intro l f hf; induction l with
        | nil => simp [sumList]
        | cons x xs ih =>
          simp only [sumList]
          have hfx := hf x (by simp); have hxs := ih (fun y hy => hf y (by simp [hy])); omega
      exact hdiv S1 _ (fun u _ => coset_hits_mod4 E3 hE3_nd hE3_len hE3_closed b u)
    have h0_mem : 0 ∈ E3 := List.mem_filter.mpr ⟨Hsub_mem_zero p0, by simp [hw0_zero]⟩
    have hp : E3.Perm (0 :: E3.erase 0) := List.perm_cons_erase h0_mem
    have hval : sumList E3 (fun e => w1 (b ^^^ e)) = w1 b + 21 := by
      rw [sumList_perm hp, sumList, Nat.xor_zero]
      have hrest : sumList (E3.erase 0) (fun e => w1 (b ^^^ e)) = sumList (E3.erase 0) (fun _ => 3) := by
        apply sumList_congr; intro e he
        exact hw1_nz e (List.mem_of_mem_erase he) (fun h => List.Nodup.not_mem_erase hE3_nd (h ▸ he))
      rw [hrest, sumList_const]
      have := List.length_erase_of_mem h0_mem; omega
    have hw1_le : w1 b ≤ 6 := by
      have := List.length_filter_le (fun u => dot5 u b) S1; change w1 b ≤ S1.length at this; omega
    have hev := hw_even b; have hsp := hw_split b; omega
  have hw1_all : ∀ e ∈ E3, w1 (b ^^^ e) = 3 := fun e he =>
    if h0 : e = 0 then by rw [h0, Nat.xor_zero]; exact hw1_b else hw1_nz e he h0
  obtain ⟨f1, f2, f3, hf_eq⟩ := parseval_pairs_S1 E3 hE3_nd hE3_len hE3_closed b S1 hS1_len hw1_all
  refine three_pairs_contradiction E3 hE3_nd hE3_len hE3_closed f1 f2 f3 ?_ ?_
  · intro e he hne
    have heH : e ∈ H := (List.mem_filter.mp he).1
    have hw0_4 : w0 e = 4 := (hE3_mem e he).resolve_left hne
    have hwe := hw_ge6 e (by omega) (Hsub_lt32 p0 e heH)
    have hsp := hw_split e
    have hfe : w1 e = 2 * ((if dot5 f1 e then 1 else 0) + (if dot5 f2 e then 1 else 0) + (if dot5 f3 e then 1 else 0)) := hf_eq e he
    cases h1 : dot5 f1 e <;> cases h2 : dot5 f2 e <;> cases h3 : dot5 f3 e <;> simp_all <;> omega
  · intro e he hne ⟨h1, h2, h3⟩
    have heH : e ∈ H := (List.mem_filter.mp he).1
    have hw0_4 : w0 e = 4 := (hE3_mem e he).resolve_left hne
    have ⟨hxp, hxl⟩ := Hsub_xor_a0_valid ⟨a0, ha0_lt⟩ p0 hp0 e heH
    have hwx := hw_ge6 (e ^^^ a0) hxp hxl
    have hsh := hw_shift e
    have hfe : w1 e = 2 * ((if dot5 f1 e then 1 else 0) + (if dot5 f2 e then 1 else 0) + (if dot5 f3 e then 1 else 0)) := hf_eq e he
    simp only [h1, h2, h3, ↓reduceIte] at hfe; omega

/-- Main theorem: no bilinear F2-scheme of rank 12 computes P_5 (IsScheme3). -/
theorem P5_no_scheme_12 (u v : Fin 12 → Fin 5 → Bool) (w : Fin 12 → Fin 9 → Bool) :
    ¬ IsScheme3 (P 5) 12 u v w := by
  intro h
  apply no_code_12_5_5 (fun t => mask5 (u t)) (fun t => mask5_lt (u t))
  intro a ha0 ha32
  have hlb := poly_slice_rank_ge h (vec5 a) (nonzero_vec5 a ha0 ha32)
  have heq : ((List.finRange 12).filter (fun t => dot5 (mask5 (u t)) a)).length =
      (active u (vec5 a)).length := by
    unfold active; congr 1; apply List.filter_congr; intro t _
    simp only [dot5, vec5_mask5]
  omega

/-- Equivalent theorem for `IsScheme` (exact signature of Probe.lean / Meaning.lean). -/
theorem P5_no_scheme_12_fixed (u v : Fin 12 → Fin 5 → Bool) (w : Fin 12 → Fin 9 → Bool) :
    ¬ IsScheme (P 5) 12 u v w := by
  intro h
  exact P5_no_scheme_12 u v w ((isScheme_iff (P 5) 12 u v w).mp h)

end P5Kernel

#print axioms P5Kernel.P5_no_scheme_12
#print axioms P5Kernel.P5_no_scheme_12_fixed
