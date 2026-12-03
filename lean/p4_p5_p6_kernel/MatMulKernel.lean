import Meaning
import Spec
import CoreLemmas
import F3Meaning
import BilinearGeneralizations

/-!
# Pure Lean-4-Kernel Matrix Multiplication Exact Rank Theorems & Witnesses (`MatMulKernel.lean`)

Zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`.
Axioms strictly subset of `[propext, Classical.choice, Quot.sound]`.

Proves:
1. Unified F_2 lower bound (`MatMul22_f2_lower_bound`):
   `IsScheme3 (MatMulF2 2 2 p) r u v w → 27 * p ≤ 8 * r`,
   yielding `MatMul222_no_scheme_6`, `MatMul223_no_scheme_10`, and `MatMul224_no_scheme_13`.
2. F_3 `⟨2,2,2⟩_3` lower bound (`F3_MatMul222_no_scheme_6`):
   Via 10 `GL_2(F_3)` automorphisms (`80` nonzero vectors reduced to `H1`/`H2`),
   `active2F3_triple_count` (`H2` pigeonhole `16 ≤ 15`), and a 6-leaf Farkas B&B tree (`H1`).
3. Verified upper-bound sharpness witnesses & 1-bit / 1-trit bug-injection negative controls
   for `MatMul222_r7`, `F3_MatMul222_r7`, `MatMul223_r11`, `MatMul224_r14`, `MatMul233_r15`,
   `MatMul333_r23`, and `F3_MatMul333_r23`.
4. Combined exact-rank corollaries (`MatMul222_exact_rank_7`, `F3_MatMul222_exact_rank_7`,
   `MatMul223_exact_rank_11`, `MatMul224_exact_rank_14`).
-/

open Meaning F2Schemata

namespace MatMulKernel

/-! ## Part I: Unified F_2 Matrix Multiplication Lower Bound (`27 * p ≤ 8 * r`) -/

/-! ## 1. Basic `lx` and `dot` lemmas -/

theorem lx_nil {α : Type} (f : α → Bool) : lx [] f = false := rfl

theorem lx_cons {α : Type} (a : α) (l : List α) (f : α → Bool) :
    lx (a :: l) f = (f a ^^ lx l f) := rfl

theorem lx_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Bool) :
    lx l1 f = lx l2 f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [lx_cons, lx_cons, ih]
  | swap x y l =>
    rw [lx_cons, lx_cons, lx_cons, lx_cons, ← Bool.xor_assoc, ← Bool.xor_assoc, Bool.xor_comm (f y) (f x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem lx_ext {α : Type} (l : List α) (f g : α → Bool) (h : ∀ x ∈ l, f x = g x) :
    lx l f = lx l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [lx_cons, lx_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem lx_eq_false {α : Type} (l : List α) (f : α → Bool) (h : ∀ x ∈ l, f x = false) :
    lx l f = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [lx_cons, h a (List.mem_cons_self ..), Bool.false_xor, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem lx_xor {α : Type} (l : List α) (f g : α → Bool) :
    lx l (fun x => f x ^^ g x) = (lx l f ^^ lx l g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [lx_cons, lx_cons, lx_cons, ih]
    cases f a <;> cases g a <;> cases lx l f <;> cases lx l g <;> rfl

theorem lx_and_const {α : Type} (l : List α) (c : Bool) (f : α → Bool) :
    lx l (fun x => c && f x) = (c && lx l f) := by
  cases c
  · simp only [Bool.false_and]
    exact lx_eq_false l _ (fun _ _ => rfl)
  · simp only [Bool.true_and]

theorem lx_and_const_right {α : Type} (l : List α) (f : α → Bool) (c : Bool) :
    lx l (fun x => f x && c) = (lx l f && c) := by
  cases c
  · simp only [Bool.and_false]
    exact lx_eq_false l _ (fun _ _ => rfl)
  · simp only [Bool.and_true]

theorem lx_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Bool) :
    lx l1 (fun a => lx l2 (fun b => f a b)) = lx l2 (fun b => lx l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    rw [lx_nil]
    symm
    exact lx_eq_false l2 _ (fun _ _ => rfl)
  | cons a l ih =>
    rw [lx_cons, ih, ← lx_xor]
    apply lx_ext
    intro b _
    rw [lx_cons]

theorem lx_single {α : Type} [DecidableEq α] (l : List α) (hnod : l.Nodup) (x0 : α) (hx : x0 ∈ l)
    (f : α → Bool) (hzero : ∀ x ∈ l, x ≠ x0 → f x = false) :
    lx l f = f x0 := by
  have hp : l.Perm (x0 :: l.erase x0) := List.perm_cons_erase hx
  rw [lx_perm hp, lx_cons]
  have hrem : lx (l.erase x0) f = false := by
    apply lx_eq_false
    intro y hy
    have hne : y ≠ x0 := by
      intro heq
      subst heq
      exact hnod.not_mem_erase hy
    exact hzero y (List.mem_of_mem_erase hy) hne
  rw [hrem, Bool.xor_false]

theorem lx_map {α β : Type} (l : List α) (g : α → β) (f : β → Bool) :
    lx (l.map g) f = lx l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, lx_cons, lx_cons, ih]

theorem dot_xor {n : Nat} (a b c : Fin n → Bool) :
    dot a (fun i => b i ^^ c i) = (dot a b ^^ dot a c) := by
  unfold dot
  rw [← lx_xor]
  apply lx_ext
  intro i _
  dsimp only
  cases a i <;> cases b i <;> cases c i <;> rfl

theorem dot_zero {n : Nat} (a : Fin n → Bool) :
    dot a (fun _ => false) = false := by
  unfold dot
  exact lx_eq_false _ _ (fun i _ => Bool.and_false (a i))

theorem list_eq_map_finRange {α : Type} (l : List α) :
    l = (List.finRange l.length).map (fun idx => l.get idx) := by
  apply List.ext_get
  · simp [List.length_map, List.length_finRange]
  · intro i h1 h2
    simp

theorem map_zero_sum {α : Type} (l : List α) (f : α → Nat) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-! ## 2. Bitvector <-> Nat (< 2^n) via `Nat.testBit` -/

def bitsToNat : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat (fun i => f i.succ)

def natToBits (n : Nat) (x : Nat) : Fin n → Bool :=
  fun i => Nat.testBit x i.val

theorem bitsToNat_lt : {n : Nat} → (f : Fin n → Bool) → bitsToNat f < 2 ^ n
  | 0, _ => by simp [bitsToNat]
  | n + 1, f => by
    have ih := bitsToNat_lt (fun i => f i.succ)
    dsimp [bitsToNat]
    cases f 0 <;> simp [Nat.pow_succ] <;> omega

theorem testBit_bitsToNat_lt : {n : Nat} → (f : Fin n → Bool) → ∀ (i : Fin n),
    Nat.testBit (bitsToNat f) i.val = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    refine Fin.cases ?h0 ?hs i
    · dsimp [bitsToNat]
      rw [Nat.testBit_zero]
      cases f 0 <;> simp
    · intro j
      dsimp [bitsToNat]
      have hd : ((if f 0 then 1 else 0) + 2 * bitsToNat (fun k => f k.succ)) / 2 =
          bitsToNat (fun k => f k.succ) := by
        cases f 0 <;> simp <;> omega
      rw [Nat.testBit_succ, hd]
      exact testBit_bitsToNat_lt (fun k => f k.succ) j

theorem bitsToNat_natToBits : {n x : Nat} → x < 2 ^ n → bitsToNat (natToBits n x) = x
  | 0, x, hx => by simp at hx; subst hx; rfl
  | n + 1, x, hx => by
    have hx2 : x / 2 < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
    have ih := bitsToNat_natToBits hx2
    have hsucc : (fun i : Fin n => natToBits (n + 1) x i.succ) = natToBits n (x / 2) := by
      funext i
      simp [natToBits, Nat.testBit_succ]
    dsimp [bitsToNat]
    rw [hsucc, ih]
    have h0 : natToBits (n + 1) x 0 = decide (x % 2 = 1) := by
      simp [natToBits, Nat.testBit_zero]
    rw [h0]
    cases Nat.mod_two_eq_zero_or_one x with
    | inl h => simp [h]; omega
    | inr h => simp [h]; omega

theorem natToBits_zero (n : Nat) : natToBits n 0 = fun _ => false := by
  funext i
  simp [natToBits]

theorem natToBits_xor (n a b : Nat) :
    natToBits n (a ^^^ b) = fun i => natToBits n a i ^^ natToBits n b i := by
  funext i
  simp [natToBits, Nat.testBit_xor]

theorem xor_lt_two_pow : {n a b : Nat} → a < 2 ^ n → b < 2 ^ n → a ^^^ b < 2 ^ n
  | 0, a, b, ha, hb => by simp at ha hb; subst ha; subst hb; simp
  | n + 1, a, b, ha, hb => by
    rw [Nat.pow_succ] at ha hb ⊢
    have ih := xor_lt_two_pow (n := n) (a := a / 2) (b := b / 2) (by omega) (by omega)
    have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := Nat.xor_div_two
    omega

/-! ## 3. Subgroups of `Fin (2^n)` and Product-Intersection Cardinality -/

def SubgroupN (n : Nat) (P : Nat → Bool) : Prop :=
  P 0 = true ∧ ∀ a b, a < 2 ^ n → b < 2 ^ n → P a = true → P b = true → P (a ^^^ b) = true

def cardN (n : Nat) (P : Nat → Bool) : Nat :=
  ((List.range (2 ^ n)).filter P).length

def sumSub (n : Nat) (A B : Nat → Bool) (z : Nat) : Bool :=
  (List.range (2 ^ n)).any (fun a => A a && B (z ^^^ a))

theorem length_filter_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : p a
    · simp [ha, ih, Nat.add_comm]
    · simp [ha, ih]

theorem length_filter_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (p : α → Bool) :
    (l1.filter p).length = (l2.filter p).length :=
  (hp.filter p).length_eq

theorem filter_eq_nil_of_false {α : Type} (l : List α) (p : α → Bool) (h : ∀ x ∈ l, p x = false) :
    l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    simp [ha, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem perm_sum_eq {l1 l2 : List Nat} (hp : l1.Perm l2) : l1.sum = l2.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnod, hinj => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj f l hnod.of_cons (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have hax : x = a := hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) hfx
    subst hax
    exact (List.nodup_cons.mp hnod).1 hx

theorem length_filter_bij (m : Nat) (f : Nat → Nat)
    (hf_lt : ∀ x < m, f x < m)
    (hf_inv : ∀ x < m, f (f x) = x)
    (p q : Nat → Bool)
    (hpq : ∀ x < m, p x = q (f x)) :
    ((List.range m).filter p).length = ((List.range m).filter q).length := by
  have hnod : (List.range m).Nodup := List.nodup_range
  have hmap_nod : ((List.range m).map f).Nodup := by
    apply nodup_map_of_inj f (List.range m) hnod
    intro x hx y hy hxy
    have hx' : x < m := List.mem_range.mp hx
    have hy' : y < m := List.mem_range.mp hy
    have := congrArg f hxy
    rw [hf_inv x hx', hf_inv y hy'] at this
    exact this
  have hperm : ((List.range m).map f).Perm (List.range m) := by
    refine (List.perm_ext_iff_of_nodup hmap_nod hnod).mpr ?_
    intro y
    constructor
    · intro hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact List.mem_range.mpr (hf_lt x (List.mem_range.mp hx))
    · intro hy
      have hy' : y < m := List.mem_range.mp hy
      exact List.mem_map.mpr ⟨f y, List.mem_range.mpr (hf_lt y hy'), hf_inv y hy'⟩
  have h1 : (List.range m).filter p = (List.range m).filter (q ∘ f) :=
    List.filter_congr (fun x hx => hpq x (List.mem_range.mp hx))
  have h2 : ((List.range m).filter (q ∘ f)).length = (((List.range m).map f).filter q).length := by
    rw [List.filter_map, List.length_map]
  rw [h1, h2]
  exact length_filter_perm hperm q

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

theorem sum_map_mul_const {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul]

theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem sum_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
    (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    induction l2 with
    | nil => rfl
    | cons b l2 ih2 => simp [ih2]
  | cons a l1 ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add]

theorem sumSub_mul_inter (n : Nat) (A B : Nat → Bool) (hA : SubgroupN n A) (hB : SubgroupN n B) :
    cardN n A * cardN n B = cardN n (sumSub n A B) * cardN n (fun x => A x && B x) := by
  let R := List.range (2 ^ n)
  let I := cardN n (fun x => A x && B x)
  have hfiber : ∀ z ∈ R,
      ((R.filter (fun a => A a && B (z ^^^ a))).length) =
      if sumSub n A B z then I else 0 := by
    intro z hz
    have hz_lt : z < 2 ^ n := List.mem_range.mp hz
    by_cases hsum : sumSub n A B z = true
    · simp only [hsum, ↓reduceIte, I, cardN]
      rcases List.any_eq_true.mp hsum with ⟨a0, ha0_mem, ha0_ok⟩
      have ha0_lt : a0 < 2 ^ n := List.mem_range.mp ha0_mem
      have hAa0 : A a0 = true := (Bool.and_eq_true ..).mp ha0_ok |>.1
      have hBa0 : B (z ^^^ a0) = true := (Bool.and_eq_true ..).mp ha0_ok |>.2
      apply length_filter_bij (2 ^ n) (fun y => y ^^^ a0)
      · intro y hy; exact xor_lt_two_pow hy ha0_lt
      · intro y _; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · intro y hy
        have hza0_lt : z ^^^ a0 < 2 ^ n := xor_lt_two_pow hz_lt ha0_lt
        have hya0_lt : y ^^^ a0 < 2 ^ n := xor_lt_two_pow hy ha0_lt
        have hA_iff : A y = A (y ^^^ a0) := by
          cases hAy : A y
          · cases hAya : A (y ^^^ a0)
            · rfl
            · exfalso
              have h1 := hA.2 (y ^^^ a0) a0 hya0_lt ha0_lt hAya hAa0
              rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
              rw [hAy] at h1; contradiction
          · exact (hA.2 y a0 hy ha0_lt hAy hAa0).symm
        have hB_iff : B (z ^^^ y) = B (y ^^^ a0) := by
          have hzx : z ^^^ y = (z ^^^ a0) ^^^ (y ^^^ a0) := by
            apply Nat.eq_of_testBit_eq
            intro i
            simp only [Nat.testBit_xor]
            cases z.testBit i <;> cases a0.testBit i <;> cases y.testBit i <;> rfl
          cases hBy : B (z ^^^ y)
          · cases hBya : B (y ^^^ a0)
            · rfl
            · exfalso
              have h1 := hB.2 (z ^^^ a0) (y ^^^ a0) hza0_lt hya0_lt hBa0 hBya
              rw [← hzx, hBy] at h1; contradiction
          · have hzy_lt : z ^^^ y < 2 ^ n := xor_lt_two_pow hz_lt hy
            have h1 := hB.2 (z ^^^ a0) (z ^^^ y) hza0_lt hzy_lt hBa0 hBy
            have hzx2 : (z ^^^ a0) ^^^ (z ^^^ y) = y ^^^ a0 := by
              apply Nat.eq_of_testBit_eq
              intro i
              simp only [Nat.testBit_xor]
              cases z.testBit i <;> cases a0.testBit i <;> cases y.testBit i <;> rfl
            rw [hzx2] at h1
            exact h1.symm
        rw [hA_iff, hB_iff]
    · have hsum_f : sumSub n A B z = false := Bool.eq_false_iff.mpr hsum
      simp only [hsum_f]
      have hnone : ∀ a ∈ R, (A a && B (z ^^^ a)) = false := by
        intro a ha
        cases hval : A a && B (z ^^^ a)
        · rfl
        · exfalso
          apply hsum
          exact List.any_eq_true.mpr ⟨a, ha, hval⟩
      rw [List.filter_congr (fun a ha => by rw [hnone a ha])]
      simp
  have hL : (R.map (fun a => (R.map (fun z => if A a && B (z ^^^ a) then 1 else 0)).sum)).sum =
      cardN n A * cardN n B := by
    have hinner : ∀ a ∈ R,
        (R.map (fun z => if A a && B (z ^^^ a) then 1 else 0)).sum =
        if A a then cardN n B else 0 := by
      intro a ha
      have ha_lt : a < 2 ^ n := List.mem_range.mp ha
      by_cases hAa : A a = true
      · simp only [hAa, Bool.true_and, ↓reduceIte, cardN, ← length_filter_eq_sum]
        apply length_filter_bij (2 ^ n) (fun z => z ^^^ a)
        · intro z hz; exact xor_lt_two_pow hz ha_lt
        · intro z _; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        · intro z _; rfl
      · have hAf : A a = false := Bool.eq_false_iff.mpr hAa
        simp only [hAf, Bool.false_and]
        exact map_zero_sum R _ (fun _ _ => rfl)
    rw [List.map_congr_left hinner]
    have hmul : (R.map (fun a => if A a then cardN n B else 0)).sum =
        (R.map (fun a => (if A a then 1 else 0) * cardN n B)).sum := by
      congr 1
      apply List.map_congr_left
      intro a _; cases A a <;> simp
    rw [hmul, sum_map_mul_const, ← length_filter_eq_sum]
    rfl
  have hR : (R.map (fun z => (R.map (fun a => if A a && B (z ^^^ a) then 1 else 0)).sum)).sum =
      cardN n (sumSub n A B) * I := by
    have hinner : ∀ z ∈ R,
        (R.map (fun a => if A a && B (z ^^^ a) then 1 else 0)).sum =
        if sumSub n A B z then I else 0 := by
      intro z hz
      rw [← length_filter_eq_sum]
      exact hfiber z hz
    rw [List.map_congr_left hinner]
    have hmul : (R.map (fun z => if sumSub n A B z then I else 0)).sum =
        (R.map (fun z => (if sumSub n A B z then 1 else 0) * I)).sum := by
      congr 1
      apply List.map_congr_left
      intro z _; cases sumSub n A B z <;> simp
    rw [hmul, sum_map_mul_const, ← length_filter_eq_sum]
    rfl
  rw [← hL, sum_swap, hR]

theorem list_length_filter_mono {α : Type} (l : List α) (A B : α → Bool)
    (h : ∀ x ∈ l, A x = true → B x = true) :
    (l.filter A).length ≤ (l.filter B).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    cases hA : A a <;> cases hB : B a <;> simp [hA, hB] at * <;> omega

theorem cardN_mono (n : Nat) (A B : Nat → Bool) (h : ∀ x < 2 ^ n, A x = true → B x = true) :
    cardN n A ≤ cardN n B :=
  list_length_filter_mono (List.range (2 ^ n)) A B (fun x hx => h x (List.mem_range.mp hx))

theorem nodup_sublist_length_le {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hnod : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a l1 ih =>
    have ha_mem : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hnod1 : l1.Nodup := hnod.of_cons
    have ha_notin : a ∉ l1 := (List.nodup_cons.mp hnod).1
    have hsub1 : ∀ x ∈ l1, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha_notin (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih (l2.erase a) hnod1 hsub1
    have hlen : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha_mem
    have hpos : 0 < l2.length := List.length_pos_of_mem ha_mem
    simp only [List.length_cons]
    omega

theorem cardN_surj_le (n m : Nat) (P : Nat → Bool) (f : Nat → Nat)
    (hsurj : ∀ x < 2 ^ n, P x = true → ∃ y < m, f y = x) :
    cardN n P ≤ m := by
  have hnod : ((List.range (2 ^ n)).filter P).Nodup :=
    List.nodup_range.filter P
  have hsub : ∀ x ∈ (List.range (2 ^ n)).filter P, x ∈ (List.range m).map f := by
    intro x hx
    rw [List.mem_filter] at hx
    rcases hsurj x (List.mem_range.mp hx.1) hx.2 with ⟨y, hy, rfl⟩
    exact List.mem_map.mpr ⟨y, List.mem_range.mpr hy, rfl⟩
  have hle := nodup_sublist_length_le _ _ hnod hsub
  simpa [cardN, List.length_map, List.length_range] using hle

theorem cardN_inj_ge (n m : Nat) (P : Nat → Bool) (f : Nat → Nat)
    (hlt : ∀ y < m, f y < 2 ^ n)
    (hmem : ∀ y < m, P (f y) = true)
    (hinj : ∀ y1 y2, y1 < m → y2 < m → f y1 = f y2 → y1 = y2) :
    m ≤ cardN n P := by
  have hnod : ((List.range m).map f).Nodup := by
    apply nodup_map_of_inj f (List.range m) List.nodup_range
    intro y1 hy1 y2 hy2 h
    exact hinj y1 y2 (List.mem_range.mp hy1) (List.mem_range.mp hy2) h
  have hsub : ∀ x ∈ (List.range m).map f, x ∈ (List.range (2 ^ n)).filter P := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy_lt : y < m := List.mem_range.mp hy
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hlt y hy_lt), hmem y hy_lt⟩
  have hle := nodup_sublist_length_le _ _ hnod hsub
  simpa [cardN, List.length_map, List.length_range] using hle

theorem two_pow_le_iff {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b :=
  Decidable.byContradiction fun hlt =>
    have hba : b < a := Nat.lt_of_not_le hlt
    have hlt2 : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) hba
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt2 h)

/-! ## 4. Jordan Pencil Lower Bound `rk(jordanPencil2 p) ≥ 3 * p` -/

def jordanPencil2 (p : Nat) : Fin 2 → Fin (2 * p) → Fin (2 * p) → Bool :=
  fun i j k =>
    (if i.val == 0 then ((finToPair j).1.val == 0 && (finToPair k).1.val == 1)
     else decide ((finToPair j).1 = (finToPair k).1)) &&
    decide ((finToPair j).2 = (finToPair k).2)

def JpMap (p : Nat) (b : Fin (2 * p) → Bool) (k : Fin (2 * p)) : Bool :=
  if (finToPair k).1.val == 1 then
    b (pairToFin ((0 : Fin 2), (finToPair k).2))
  else
    false

theorem dot_JpMap (p : Nat) (b : Fin (2 * p) → Bool) (k : Fin (2 * p)) :
    (lx (List.finRange (2 * p)) fun j => b j && jordanPencil2 p 0 j k) = JpMap p b k := by
  unfold jordanPencil2 JpMap
  have hc0 : ((0 : Fin 2).val == 0) = true := rfl
  simp only [hc0, ↓reduceIte]
  by_cases hk : (finToPair k).1.val == 1
  · simp only [hk, ↓reduceIte, Bool.and_true]
    let j0 : Fin (2 * p) := pairToFin ((0 : Fin 2), (finToPair k).2)
    have h0 : ∀ j ∈ List.finRange (2 * p), j ≠ j0 →
        (b j && ((finToPair j).1.val == 0 && decide ((finToPair j).2 = (finToPair k).2))) = false := by
      intro j _ hne
      cases hb : b j
      · rfl
      · simp only [Bool.true_and, Bool.and_eq_false_iff]
        by_cases h1 : (finToPair j).1.val == 0
        · by_cases h2 : (finToPair j).2 = (finToPair k).2
          · exfalso
            apply hne
            have hj1 : (finToPair j).1 = (0 : Fin 2) := Fin.ext (beq_iff_eq.mp h1)
            calc j = pairToFin (finToPair j) := (pairToFin_finToPair j).symm
                 _ = pairToFin ((0 : Fin 2), (finToPair k).2) := by
                     congr 1; exact Prod.ext hj1 h2
          · right; exact decide_eq_false h2
        · left; exact Bool.eq_false_iff.mpr h1
    rw [lx_single (List.finRange (2 * p)) (List.nodup_finRange _) j0 (List.mem_finRange _) _ h0]
    have hj0_p : finToPair j0 = ((0 : Fin 2), (finToPair k).2) := finToPair_pairToFin _ _
    simp [hj0_p]
    rfl
  · have hkf : ((finToPair k).1.val == 1) = false := Bool.eq_false_iff.mpr hk
    simp only [hkf]
    apply lx_eq_false
    intro j _
    simp only [Bool.false_and, Bool.and_false]

theorem dot_Id (p : Nat) (b : Fin (2 * p) → Bool) (k : Fin (2 * p)) :
    (lx (List.finRange (2 * p)) fun j => b j && jordanPencil2 p 1 j k) = b k := by
  unfold jordanPencil2
  have hc1 : ((1 : Fin 2).val == 0) = false := rfl
  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
  have h0 : ∀ j ∈ List.finRange (2 * p), j ≠ k →
      (b j && (decide ((finToPair j).1 = (finToPair k).1) && decide ((finToPair j).2 = (finToPair k).2))) = false := by
    intro j _ hne
    by_cases h1 : (finToPair j).1 = (finToPair k).1
    · by_cases h2 : (finToPair j).2 = (finToPair k).2
      · exfalso
        apply hne
        calc j = pairToFin (finToPair j) := (pairToFin_finToPair j).symm
             _ = pairToFin (finToPair k) := by congr 1; exact Prod.ext h1 h2
             _ = k := pairToFin_finToPair k
      · simp [decide_eq_false h2]
    · simp [decide_eq_false h1]
  rw [lx_single (List.finRange (2 * p)) (List.nodup_finRange _) k (List.mem_finRange _) _ h0]
  simp

def spanPred {r m : Nat} (S : List (Fin r)) (w : Fin r → Fin m → Bool) (x : Nat) : Bool :=
  (List.range (2 ^ S.length)).any fun mask =>
    decide (∀ k : Fin m, natToBits m x k =
      lx (List.finRange S.length) fun idx => Nat.testBit mask idx.val && w (S.get idx) k)

theorem spanPred_subgroup {r m : Nat} (S : List (Fin r)) (w : Fin r → Fin m → Bool) :
    SubgroupN m (spanPred S w) := by
  constructor
  · unfold spanPred
    refine List.any_eq_true.mpr ⟨0, List.mem_range.mpr (Nat.two_pow_pos S.length), ?_⟩
    rw [decide_eq_true_eq]
    intro k
    simp only [natToBits_zero, Nat.zero_testBit, Bool.false_and]
    symm
    exact lx_eq_false _ _ (fun _ _ => rfl)
  · intro a b _ _ ha hb
    unfold spanPred at ha hb ⊢
    rcases List.any_eq_true.mp ha with ⟨m1, hm1, h1⟩
    rcases List.any_eq_true.mp hb with ⟨m2, hm2, h2⟩
    rw [decide_eq_true_eq] at h1 h2
    refine List.any_eq_true.mpr ⟨m1 ^^^ m2, List.mem_range.mpr (xor_lt_two_pow (List.mem_range.mp hm1) (List.mem_range.mp hm2)), ?_⟩
    rw [decide_eq_true_eq]
    intro k
    rw [natToBits_xor]
    dsimp only
    rw [h1 k, h2 k, ← lx_xor]
    apply lx_ext
    intro idx _
    rw [Nat.testBit_xor]
    cases Nat.testBit m1 idx.val <;> cases Nat.testBit m2 idx.val <;> cases w (S.get idx) k <;> rfl

theorem spanPred_mem_of_coeff {r m : Nat} (S : List (Fin r)) (w : Fin r → Fin m → Bool)
    (c : Fin S.length → Bool) :
    spanPred S w (bitsToNat (fun k => lx (List.finRange S.length) fun idx => c idx && w (S.get idx) k)) = true := by
  unfold spanPred
  refine List.any_eq_true.mpr ⟨bitsToNat c, List.mem_range.mpr (bitsToNat_lt c), ?_⟩
  rw [decide_eq_true_eq]
  intro k
  dsimp only [natToBits]
  rw [testBit_bitsToNat_lt]
  apply lx_ext
  intro idx _
  rw [testBit_bitsToNat_lt]

theorem cardN_spanPred_le {r m : Nat} (S : List (Fin r)) (w : Fin r → Fin m → Bool) :
    cardN m (spanPred S w) ≤ 2 ^ S.length := by
  apply cardN_surj_le m (2 ^ S.length) (spanPred S w)
    (fun mask => bitsToNat (fun k => lx (List.finRange S.length) fun idx => Nat.testBit mask idx.val && w (S.get idx) k))
  intro x hx hmem
  unfold spanPred at hmem
  rcases List.any_eq_true.mp hmem with ⟨mask, hmask, hok⟩
  rw [decide_eq_true_eq] at hok
  refine ⟨mask, List.mem_range.mp hmask, ?_⟩
  have hfun : (fun k => lx (List.finRange S.length) fun idx => Nat.testBit mask idx.val && w (S.get idx) k) =
      natToBits m x := by
    funext k
    exact (hok k).symm
  rw [hfun, bitsToNat_natToBits hx]

def kerPred {r m : Nat} (S : List (Fin r)) (v : Fin r → Fin m → Bool) (x : Nat) : Bool :=
  decide (∀ idx : Fin S.length, dot (v (S.get idx)) (natToBits m x) = false)

theorem kerPred_subgroup {r m : Nat} (S : List (Fin r)) (v : Fin r → Fin m → Bool) :
    SubgroupN m (kerPred S v) := by
  constructor
  · unfold kerPred
    rw [decide_eq_true_eq]
    intro idx
    rw [natToBits_zero, dot_zero]
  · intro a b _ _ ha hb
    unfold kerPred at ha hb ⊢
    rw [decide_eq_true_eq] at ha hb ⊢
    intro idx
    rw [natToBits_xor, dot_xor, ha idx, hb idx]
    rfl

theorem cardN_kerPred_ge {r m : Nat} (S : List (Fin r)) (v : Fin r → Fin m → Bool) :
    2 ^ m ≤ 2 ^ S.length * cardN m (kerPred S v) := by
  let R := List.range (2 ^ m)
  let Y := List.range (2 ^ S.length)
  let eval : Nat → Nat := fun x => bitsToNat (fun idx : Fin S.length => dot (v (S.get idx)) (natToBits m x))
  have hfiber : ∀ y ∈ Y,
      (R.filter (fun x => decide (eval x = y))).length ≤ cardN m (kerPred S v) := by
    intro y _
    by_cases hne : ∃ x0 ∈ R, eval x0 = y
    · rcases hne with ⟨x0, hx0_mem, hx0_eq⟩
      have hx0_lt : x0 < 2 ^ m := List.mem_range.mp hx0_mem
      have heq_len : (R.filter (fun x => decide (eval x = y))).length = cardN m (kerPred S v) := by
        unfold cardN
        apply length_filter_bij (2 ^ m) (fun x => x ^^^ x0)
        · intro x hx; exact xor_lt_two_pow hx hx0_lt
        · intro x _; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        · intro x _
          have heval_x : eval x = y ↔ ∀ idx : Fin S.length, dot (v (S.get idx)) (natToBits m (x ^^^ x0)) = false := by
            constructor
            · intro hx_eq idx
              rw [natToBits_xor, dot_xor]
              have hb1 : dot (v (S.get idx)) (natToBits m x) = Nat.testBit y idx.val := by
                rw [← hx_eq]
                exact (testBit_bitsToNat_lt (fun idx => dot (v (S.get idx)) (natToBits m x)) idx).symm
              have hb2 : dot (v (S.get idx)) (natToBits m x0) = Nat.testBit y idx.val := by
                rw [← hx0_eq]
                exact (testBit_bitsToNat_lt (fun idx => dot (v (S.get idx)) (natToBits m x0)) idx).symm
              rw [hb1, hb2, Bool.xor_self]
            · intro h
              rw [← hx0_eq]
              dsimp [eval]
              congr 1
              funext idx
              have hx0_x : dot (v (S.get idx)) (natToBits m (x ^^^ x0)) = false := h idx
              rw [natToBits_xor, dot_xor] at hx0_x
              cases hdx : dot (v (S.get idx)) (natToBits m x) <;>
                cases hdx0 : dot (v (S.get idx)) (natToBits m x0) <;> simp_all
          unfold kerPred
          by_cases he : eval x = y
          · rw [decide_eq_true he, decide_eq_true (heval_x.mp he)]
          · rw [decide_eq_false he, decide_eq_false (fun h => he (heval_x.mpr h))]
      exact Nat.le_of_eq heq_len
    · have hnil : R.filter (fun x => decide (eval x = y)) = [] := by
        apply filter_eq_nil_of_false
        intro x hx
        exact decide_eq_false (fun heq => hne ⟨x, hx, heq⟩)
      rw [hnil, List.length_nil]
      exact Nat.zero_le _
  have hsum_eq : (Y.map (fun y => (R.filter (fun x => decide (eval x = y))).length)).sum = 2 ^ m := by
    have h1 : (Y.map (fun y => (R.filter (fun x => decide (eval x = y))).length)).sum =
        (Y.map (fun y => (R.map (fun x => if decide (eval x = y) then 1 else 0)).sum)).sum := by
      congr 1
      apply List.map_congr_left
      intro y _
      exact length_filter_eq_sum R _
    rw [h1, sum_swap]
    have hinner : ∀ x ∈ R, (Y.map (fun y => if decide (eval x = y) then 1 else 0)).sum = 1 := by
      intro x _
      have hev_lt : eval x < 2 ^ S.length := bitsToNat_lt _
      have hev_mem : eval x ∈ Y := List.mem_range.mpr hev_lt
      have hp : Y.Perm (eval x :: Y.erase (eval x)) := List.perm_cons_erase hev_mem
      rw [perm_sum_eq (hp.map _), List.map_cons, List.sum_cons, decide_eq_true rfl]
      have hrest : ((Y.erase (eval x)).map (fun y => if decide (eval x = y) then 1 else 0)).sum = 0 := by
        apply map_zero_sum
        intro y hy
        have hnod : Y.Nodup := List.nodup_range
        have hne : eval x ≠ y := by
          intro h
          subst h
          exact hnod.not_mem_erase hy
        simp [hne]
      rw [hrest]
      rfl
    rw [List.map_congr_left hinner]
    have hones : ∀ (l : List Nat), (l.map (fun _ => 1)).sum = l.length := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
    rw [hones, List.length_range]
  have hsum_le : (Y.map (fun y => (R.filter (fun x => decide (eval x = y))).length)).sum ≤
      (Y.map (fun _ => cardN m (kerPred S v))).sum := by
    clear hsum_eq
    have : ∀ (l : List Nat) (f g : Nat → Nat), (∀ y ∈ l, f y ≤ g y) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g h
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have := h a (List.mem_cons_self ..)
        have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        omega
    exact this Y _ _ hfiber
  have hconst : (Y.map (fun _ => cardN m (kerPred S v))).sum = 2 ^ S.length * cardN m (kerPred S v) := by
    rw [sum_map_const, List.length_range, Nat.mul_comm]
  omega

def imJpPred (p : Nat) (x : Nat) : Bool :=
  decide (∀ k : Fin (2 * p), (finToPair k).1.val == 0 → natToBits (2 * p) x k = false)

theorem imJpPred_subgroup (p : Nat) : SubgroupN (2 * p) (imJpPred p) := by
  constructor
  · unfold imJpPred
    rw [decide_eq_true_eq]
    intro k _
    simp [natToBits]
  · intro a b _ _ ha hb
    unfold imJpPred at ha hb ⊢
    rw [decide_eq_true_eq] at ha hb ⊢
    intro k hk
    rw [natToBits_xor]
    dsimp only
    rw [ha k hk, hb k hk]
    rfl

theorem imJpPred_JpMap (p : Nat) (b : Fin (2 * p) → Bool) :
    imJpPred p (bitsToNat (JpMap p b)) = true := by
  unfold imJpPred
  rw [decide_eq_true_eq]
  intro k hk
  dsimp only [natToBits]
  rw [testBit_bitsToNat_lt]
  unfold JpMap
  have hne1 : ((finToPair k).1.val == 1) = false := by
    have h0 : (finToPair k).1.val = 0 := beq_iff_eq.mp hk
    simp [h0]
  simp [hne1]

theorem imJpPred_iff (p : Nat) (x : Nat) (hx : x < 2 ^ (2 * p)) :
    imJpPred p x = true ↔ ∃ b : Fin (2 * p) → Bool, JpMap p b = natToBits (2 * p) x := by
  constructor
  · intro him
    unfold imJpPred at him
    rw [decide_eq_true_eq] at him
    let b : Fin (2 * p) → Bool := fun j =>
      if (finToPair j).1.val == 0 then
        natToBits (2 * p) x (pairToFin ((1 : Fin 2), (finToPair j).2))
      else false
    refine ⟨b, ?_⟩
    funext k
    unfold JpMap
    by_cases hk1 : (finToPair k).1.val == 1
    · simp only [hk1, ↓reduceIte]
      dsimp [b]
      rw [finToPair_pairToFin _ _]
      have h0true : ((0 : Fin 2).val == 0) = true := rfl
      simp only [h0true, ↓reduceIte]
      have hk_pair : k = pairToFin ((1 : Fin 2), (finToPair k).2) := by
        calc k = pairToFin (finToPair k) := (pairToFin_finToPair k).symm
             _ = pairToFin ((1 : Fin 2), (finToPair k).2) := by
                 congr 1; exact Prod.ext (Fin.ext (beq_iff_eq.mp hk1)) rfl
      rw [← hk_pair]
    · simp only [hk1]
      have h0 : (finToPair k).1.val == 0 := by
        have hlt : (finToPair k).1.val < 2 := (finToPair k).1.isLt
        have hne : (finToPair k).1.val ≠ 1 := fun h => hk1 (beq_iff_eq.mpr h)
        have heq : (finToPair k).1.val = 0 := by omega
        exact beq_iff_eq.mpr heq
      exact (him k h0).symm
  · rintro ⟨b, hb⟩
    have hx' : x = bitsToNat (JpMap p b) := by
      rw [hb, bitsToNat_natToBits hx]
    rw [hx']
    exact imJpPred_JpMap p b

theorem JpMap_of_imJp (p : Nat) (x : Nat) (him : imJpPred p x = true) :
    JpMap p (natToBits (2 * p) x) = fun _ => false := by
  unfold imJpPred at him
  rw [decide_eq_true_eq] at him
  funext k
  unfold JpMap
  by_cases hk1 : (finToPair k).1.val == 1
  · simp only [hk1, ↓reduceIte]
    apply him
    rw [finToPair_pairToFin _ _]
    rfl
  · simp [hk1]

theorem cardN_imJp_ge (p : Nat) : 2 ^ p ≤ cardN (2 * p) (imJpPred p) := by
  let f : Nat → Nat := fun y =>
    bitsToNat (fun k : Fin (2 * p) =>
      if (finToPair k).1.val == 1 then natToBits p y (finToPair k).2 else false)
  apply cardN_inj_ge (2 * p) (2 ^ p) (imJpPred p) f
  · intro y _; exact bitsToNat_lt _
  · intro y _
    unfold imJpPred
    rw [decide_eq_true_eq]
    intro k hk
    dsimp only [natToBits]
    rw [testBit_bitsToNat_lt]
    have h0 : (finToPair k).1.val = 0 := beq_iff_eq.mp hk
    simp [h0]
  · intro y1 y2 hy1 hy2 heq
    have hf_eq : ∀ (j : Fin p), natToBits p y1 j = natToBits p y2 j := by
      intro j
      let k : Fin (2 * p) := pairToFin ((1 : Fin 2), j)
      have h1 := testBit_bitsToNat_lt (fun k : Fin (2 * p) =>
        if (finToPair k).1.val == 1 then natToBits p y1 (finToPair k).2 else false) k
      have h2 := testBit_bitsToNat_lt (fun k : Fin (2 * p) =>
        if (finToPair k).1.val == 1 then natToBits p y2 (finToPair k).2 else false) k
      have hk_p : finToPair k = ((1 : Fin 2), j) := finToPair_pairToFin _ _
      have heq_bit : Nat.testBit (f y1) k.val = Nat.testBit (f y2) k.val := congrArg (fun z => Nat.testBit z k.val) heq
      dsimp [f] at heq_bit
      rw [h1, h2, hk_p] at heq_bit
      simpa using heq_bit
    have hbits : natToBits p y1 = natToBits p y2 := funext hf_eq
    have hy1_eq : y1 = bitsToNat (natToBits p y1) := (bitsToNat_natToBits hy1).symm
    have hy2_eq : bitsToNat (natToBits p y2) = y2 := bitsToNat_natToBits hy2
    rw [hy1_eq, hbits, hy2_eq]

theorem filter_partition_3 {α : Type} (l : List α) (p0 p1 ps : α → Bool)
    (hdisj01 : ∀ x, !(p0 x && p1 x) = true)
    (hdisj0s : ∀ x, !(p0 x && ps x) = true)
    (hdisj1s : ∀ x, !(p1 x && ps x) = true) :
    (l.filter p0).length + (l.filter p1).length + (l.filter ps).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have d01 := hdisj01 a
    have d0s := hdisj0s a
    have d1s := hdisj1s a
    cases hp0 : p0 a <;> cases hp1 : p1 a <;> cases hps : ps a <;>
      simp [hp0, hp1, hps] at * <;> omega

theorem jordanPencil2_rank_ge (p r : Nat)
    (u : Fin r → Fin 2 → Bool) (v w : Fin r → Fin (2 * p) → Bool)
    (h : IsScheme3 (jordanPencil2 p) r u v w) :
    3 * p ≤ r := by
  let U0 : List (Fin r) := (List.finRange r).filter fun t => u t 0 && !u t 1
  let U1 : List (Fin r) := (List.finRange r).filter fun t => !u t 0 && u t 1
  let Us : List (Fin r) := (List.finRange r).filter fun t => u t 0 && u t 1
  have htot : U0.length + U1.length + Us.length ≤ r := by
    have hle := filter_partition_3 (List.finRange r)
      (fun t => u t 0 && !u t 1) (fun t => !u t 0 && u t 1) (fun t => u t 0 && u t 1)
      (fun t => by cases u t 0 <;> cases u t 1 <;> rfl)
      (fun t => by cases u t 0 <;> cases u t 1 <;> rfl)
      (fun t => by cases u t 0 <;> cases u t 1 <;> rfl)
    simpa [List.length_finRange] using hle
  let W0 := spanPred U0 w
  let Ws := spanPred Us w
  let K1 := kerPred U1 v
  let A0 : (Fin (2 * p) → Bool) → Fin (2 * p) → Bool := fun b k => lx U0 fun t => dot (v t) b && w t k
  let A1 : (Fin (2 * p) → Bool) → Fin (2 * p) → Bool := fun b k => lx U1 fun t => dot (v t) b && w t k
  let As : (Fin (2 * p) → Bool) → Fin (2 * p) → Bool := fun b k => lx Us fun t => dot (v t) b && w t k
  have hA_mem : ∀ (S : List (Fin r)) (b : Fin (2 * p) → Bool),
      spanPred S w (bitsToNat (fun k => lx S fun t => dot (v t) b && w t k)) = true := by
    intro S b
    have hfun : (fun k => lx S fun t => dot (v t) b && w t k) =
        (fun k => lx (List.finRange S.length) fun idx => dot (v (S.get idx)) b && w (S.get idx) k) := by
      funext k
      have hmap : S = (List.finRange S.length).map (fun idx => S.get idx) := list_eq_map_finRange S
      calc lx S (fun t => dot (v t) b && w t k)
          = lx ((List.finRange S.length).map (fun idx => S.get idx)) (fun t => dot (v t) b && w t k) := by
            congr 1
        _ = lx (List.finRange S.length) (fun idx => dot (v (S.get idx)) b && w (S.get idx) k) :=
            lx_map ..
    rw [hfun]
    exact spanPred_mem_of_coeff S w (fun idx => dot (v (S.get idx)) b)
  have hA0_mem : ∀ b, W0 (bitsToNat (A0 b)) = true := fun b => hA_mem U0 b
  have hAs_mem : ∀ b, Ws (bitsToNat (As b)) = true := fun b => hA_mem Us b
  have hsplit_u0 : ∀ (l : List (Fin r)) (b : Fin (2 * p) → Bool) (k : Fin (2 * p)),
      (lx (l.filter fun t => u t 0 && !u t 1) (fun t => dot (v t) b && w t k) ^^
       lx (l.filter fun t => u t 0 && u t 1) (fun t => dot (v t) b && w t k)) =
      lx l (fun t => u t 0 && dot (v t) b && w t k) := by
    intro l b k
    induction l with
    | nil => simp [lx_nil]
    | cons t l ih =>
      cases h0 : u t 0 <;> cases h1 : u t 1
      · simp [h0, h1, lx_cons, ih]
      · simp [h0, h1, lx_cons, ih]
      · simp [h0, h1, lx_cons, ih]
      · simp [h0, h1, lx_cons]
        rw [Bool.xor_left_comm, ih]
  have hsplit_u1 : ∀ (l : List (Fin r)) (b : Fin (2 * p) → Bool) (k : Fin (2 * p)),
      (lx (l.filter fun t => !u t 0 && u t 1) (fun t => dot (v t) b && w t k) ^^
       lx (l.filter fun t => u t 0 && u t 1) (fun t => dot (v t) b && w t k)) =
      lx l (fun t => u t 1 && dot (v t) b && w t k) := by
    intro l b k
    induction l with
    | nil => simp [lx_nil]
    | cons t l ih =>
      cases h0 : u t 0 <;> cases h1 : u t 1
      · simp [h0, h1, lx_cons, ih]
      · simp [h0, h1, lx_cons, ih]
      · simp [h0, h1, lx_cons, ih]
      · simp [h0, h1, lx_cons]
        rw [Bool.xor_left_comm, ih]
  have hJp_split : ∀ (b : Fin (2 * p) → Bool) (k : Fin (2 * p)),
      (A0 b k ^^ As b k) = JpMap p b k := by
    intro b k
    dsimp [A0, As, U0, Us]
    rw [hsplit_u0]
    have hsum : (lx (List.finRange r) fun t => u t 0 && dot (v t) b && w t k) =
        lx (List.finRange (2 * p)) (fun j => b j && jordanPencil2 p 0 j k) := by
      have hlhs : (lx (List.finRange r) fun t => u t 0 && dot (v t) b && w t k) =
          lx (List.finRange r) (fun t => lx (List.finRange (2 * p)) (fun j => b j && (u t 0 && v t j && w t k))) := by
        apply lx_ext
        intro t _
        unfold dot
        rw [← lx_and_const, ← lx_and_const_right]
        apply lx_ext
        intro j _
        cases u t 0 <;> cases v t j <;> cases b j <;> cases w t k <;> rfl
      rw [hlhs, lx_swap]
      apply lx_ext
      intro j _
      rw [lx_and_const]
      congr 1
      exact h 0 j k
    rw [hsum, dot_JpMap]
  have hId_split : ∀ (b : Fin (2 * p) → Bool) (k : Fin (2 * p)),
      (A1 b k ^^ As b k) = b k := by
    intro b k
    dsimp [A1, As, U1, Us]
    rw [hsplit_u1]
    have hsum : (lx (List.finRange r) fun t => u t 1 && dot (v t) b && w t k) =
        lx (List.finRange (2 * p)) (fun j => b j && jordanPencil2 p 1 j k) := by
      have hlhs : (lx (List.finRange r) fun t => u t 1 && dot (v t) b && w t k) =
          lx (List.finRange r) (fun t => lx (List.finRange (2 * p)) (fun j => b j && (u t 1 && v t j && w t k))) := by
        apply lx_ext
        intro t _
        unfold dot
        rw [← lx_and_const, ← lx_and_const_right]
        apply lx_ext
        intro j _
        cases u t 1 <;> cases v t j <;> cases b j <;> cases w t k <;> rfl
      rw [hlhs, lx_swap]
      apply lx_ext
      intro j _
      rw [lx_and_const]
      congr 1
      exact h 1 j k
    rw [hsum, dot_Id]
  have hK1_eq_As : ∀ x, x < 2 ^ (2 * p) → K1 x = true → As (natToBits (2 * p) x) = natToBits (2 * p) x := by
    intro x _ hxK
    unfold K1 kerPred at hxK
    rw [decide_eq_true_eq] at hxK
    have hA1_0 : ∀ k, A1 (natToBits (2 * p) x) k = false := by
      intro k
      dsimp [A1]
      apply lx_eq_false
      intro t ht
      rcases List.mem_iff_get.mp ht with ⟨idx, rfl⟩
      rw [hxK idx]
      rfl
    funext k
    have hs := hId_split (natToBits (2 * p) x) k
    rw [hA1_0 k, Bool.false_xor] at hs
    exact hs
  have hK1_sub_Ws : ∀ x, x < 2 ^ (2 * p) → K1 x = true → Ws x = true := by
    intro x hx hxK
    have heq := hK1_eq_As x hx hxK
    have hmem := hAs_mem (natToBits (2 * p) x)
    rw [heq, bitsToNat_natToBits hx] at hmem
    exact hmem
  have hsum_sub : ∀ x, x < 2 ^ (2 * p) →
      sumSub (2 * p) (imJpPred p) K1 x = true → sumSub (2 * p) W0 Ws x = true := by
    intro x hx hsum
    unfold sumSub at hsum ⊢
    rcases List.any_eq_true.mp hsum with ⟨a, ha_mem, ha_ok⟩
    have ha_lt : a < 2 ^ (2 * p) := List.mem_range.mp ha_mem
    have ha_im : imJpPred p a = true := (Bool.and_eq_true ..).mp ha_ok |>.1
    have hxa_K1 : K1 (x ^^^ a) = true := (Bool.and_eq_true ..).mp ha_ok |>.2
    have hxa_lt : x ^^^ a < 2 ^ (2 * p) := xor_lt_two_pow hx ha_lt
    rcases (imJpPred_iff p a ha_lt).mp ha_im with ⟨b, hb_eq⟩
    let a0 := bitsToNat (A0 b)
    have ha0_lt : a0 < 2 ^ (2 * p) := bitsToNat_lt _
    have ha0_W0 : W0 a0 = true := hA0_mem b
    have hxa0_Ws : Ws (x ^^^ a0) = true := by
      have hAs_lt : bitsToNat (As b) < 2 ^ (2 * p) := bitsToNat_lt _
      have hWs_sg := spanPred_subgroup Us w
      have h1 : Ws (x ^^^ a) = true := hK1_sub_Ws (x ^^^ a) hxa_lt hxa_K1
      have h2 : Ws (bitsToNat (As b)) = true := hAs_mem b
      have hcomb := hWs_sg.2 (x ^^^ a) (bitsToNat (As b)) hxa_lt hAs_lt h1 h2
      have hxeq : (x ^^^ a) ^^^ bitsToNat (As b) = x ^^^ a0 := by
        have hbits : natToBits (2 * p) ((x ^^^ a) ^^^ bitsToNat (As b)) = natToBits (2 * p) (x ^^^ a0) := by
          funext k
          rw [natToBits_xor, natToBits_xor, natToBits_xor]
          dsimp only [natToBits]
          rw [testBit_bitsToNat_lt, testBit_bitsToNat_lt]
          have hja : natToBits (2 * p) a k = JpMap p b k := by rw [← hb_eq]
          dsimp only [natToBits] at hja
          rw [hja, ← hJp_split b k]
          cases Nat.testBit x k.val <;> cases A0 b k <;> cases As b k <;> rfl
        have hlt1 : (x ^^^ a) ^^^ bitsToNat (As b) < 2 ^ (2 * p) := xor_lt_two_pow hxa_lt hAs_lt
        have hlt2 : x ^^^ a0 < 2 ^ (2 * p) := xor_lt_two_pow hx ha0_lt
        calc (x ^^^ a) ^^^ bitsToNat (As b)
            = bitsToNat (natToBits (2 * p) ((x ^^^ a) ^^^ bitsToNat (As b))) := (bitsToNat_natToBits hlt1).symm
          _ = bitsToNat (natToBits (2 * p) (x ^^^ a0)) := by rw [hbits]
          _ = x ^^^ a0 := bitsToNat_natToBits hlt2
      rw [hxeq] at hcomb
      exact hcomb
    exact List.any_eq_true.mpr ⟨a0, List.mem_range.mpr ha0_lt, (Bool.and_eq_true ..).mpr ⟨ha0_W0, hxa0_Ws⟩⟩
  have hinter_sub : ∀ x, x < 2 ^ (2 * p) →
      (imJpPred p x && K1 x) = true → (W0 x && Ws x) = true := by
    intro x hx hboth
    have him : imJpPred p x = true := (Bool.and_eq_true ..).mp hboth |>.1
    have hK1 : K1 x = true := (Bool.and_eq_true ..).mp hboth |>.2
    have hWs : Ws x = true := hK1_sub_Ws x hx hK1
    have hJp0 : JpMap p (natToBits (2 * p) x) = fun _ => false := JpMap_of_imJp p x him
    have hAs_eq := hK1_eq_As x hx hK1
    have hA0_eq : A0 (natToBits (2 * p) x) = natToBits (2 * p) x := by
      funext k
      have hs := hJp_split (natToBits (2 * p) x) k
      have h0 : JpMap p (natToBits (2 * p) x) k = false := congrFun hJp0 k
      have hask : As (natToBits (2 * p) x) k = natToBits (2 * p) x k := congrFun hAs_eq k
      rw [h0, hask] at hs
      cases hA0k : A0 (natToBits (2 * p) x) k <;> cases hnk : natToBits (2 * p) x k <;> simp_all
    have hW0 : W0 x = true := by
      have hmem := hA0_mem (natToBits (2 * p) x)
      rw [hA0_eq, bitsToNat_natToBits hx] at hmem
      exact hmem
    exact (Bool.and_eq_true ..).mpr ⟨hW0, hWs⟩
  have h1 : 2 ^ p ≤ cardN (2 * p) (imJpPred p) := cardN_imJp_ge p
  have h2 : 2 ^ (2 * p) ≤ 2 ^ U1.length * cardN (2 * p) K1 := cardN_kerPred_ge U1 v
  have h3 : cardN (2 * p) (imJpPred p) * cardN (2 * p) K1 =
      cardN (2 * p) (sumSub (2 * p) (imJpPred p) K1) * cardN (2 * p) (fun x => imJpPred p x && K1 x) :=
    sumSub_mul_inter (2 * p) (imJpPred p) K1 (imJpPred_subgroup p) (kerPred_subgroup U1 v)
  have h4 : cardN (2 * p) (sumSub (2 * p) (imJpPred p) K1) ≤ cardN (2 * p) (sumSub (2 * p) W0 Ws) :=
    cardN_mono (2 * p) _ _ hsum_sub
  have h5 : cardN (2 * p) (fun x => imJpPred p x && K1 x) ≤ cardN (2 * p) (fun x => W0 x && Ws x) :=
    cardN_mono (2 * p) _ _ hinter_sub
  have h6 : cardN (2 * p) W0 * cardN (2 * p) Ws =
      cardN (2 * p) (sumSub (2 * p) W0 Ws) * cardN (2 * p) (fun x => W0 x && Ws x) :=
    sumSub_mul_inter (2 * p) W0 Ws (spanPred_subgroup U0 w) (spanPred_subgroup Us w)
  have h7 : cardN (2 * p) W0 ≤ 2 ^ U0.length := cardN_spanPred_le U0 w
  have h8 : cardN (2 * p) Ws ≤ 2 ^ Us.length := cardN_spanPred_le Us w
  have hpow : 2 ^ (3 * p) ≤ 2 ^ (U0.length + U1.length + Us.length) := by
    calc 2 ^ (3 * p)
        = 2 ^ p * 2 ^ (2 * p) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ cardN (2 * p) (imJpPred p) * (2 ^ U1.length * cardN (2 * p) K1) := Nat.mul_le_mul h1 h2
      _ = 2 ^ U1.length * (cardN (2 * p) (imJpPred p) * cardN (2 * p) K1) := by ac_rfl
      _ = 2 ^ U1.length * (cardN (2 * p) (sumSub (2 * p) (imJpPred p) K1) * cardN (2 * p) (fun x => imJpPred p x && K1 x)) := by rw [h3]
      _ ≤ 2 ^ U1.length * (cardN (2 * p) (sumSub (2 * p) W0 Ws) * cardN (2 * p) (fun x => W0 x && Ws x)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h5)
      _ = 2 ^ U1.length * (cardN (2 * p) W0 * cardN (2 * p) Ws) := by rw [← h6]
      _ ≤ 2 ^ U1.length * (2 ^ U0.length * 2 ^ Us.length) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h7 h8)
      _ = 2 ^ (U0.length + U1.length + Us.length) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hle := two_pow_le_iff hpow
  omega

/-! ## 5. Reduction from `(a, b, U, Q, P)` on `MatMulF2 2 2 p` to `jordanPencil2 p` -/

def active2Vec {r : Nat} (u : Fin r → Fin 4 → Bool) (a b : Fin 4 → Bool) : List (Fin r) :=
  (List.finRange r).filter fun t => dot (u t) a || dot (u t) b

def kronId {p : Nat} (M : Fin 2 → Fin 2 → Bool) (x' x : Fin (2 * p)) : Bool :=
  M (finToPair x').1 (finToPair x).1 && decide ((finToPair x').2 = (finToPair x).2)

def kronIdT {p : Nat} (M : Fin 2 → Fin 2 → Bool) (x' x : Fin (2 * p)) : Bool :=
  M (finToPair x).1 (finToPair x').1 && decide ((finToPair x').2 = (finToPair x).2)

def check2x2Pair (a b : Fin 4 → Bool) (U Q P : Fin 2 → Fin 2 → Bool) : Bool :=
  (List.finRange 2).all fun i' =>
  (List.finRange 2).all fun kc1 =>
  (List.finRange 2).all fun jb1 =>
    (lx (List.finRange 2) fun i =>
      lx (List.finRange 4) fun ia =>
        lx (List.finRange 2) fun jb2 =>
          (U i' i && (if i.val == 0 then a ia else b ia)) &&
          Q jb2 jb1 && P kc1 (@finToPair 2 2 ia).1 &&
          decide ((@finToPair 2 2 ia).2 = jb2)) ==
    (if i'.val == 0 then (jb1.val == 0 && kc1.val == 1) else decide (jb1 = kc1))

theorem MatMulF2_22_kron_reduce (p : Nat) (a b : Fin 4 → Bool) (U Q P : Fin 2 → Fin 2 → Bool)
    (hok : check2x2Pair a b U Q P = true) :
    transformTensor (MatMulF2 2 2 p)
      (fun i'' ia => lx (List.finRange 2) fun i => U i'' i && (if i.val == 0 then a ia else b ia))
      (kronIdT Q) (kronId P) = jordanPencil2 p := by
  have h2x2 : ∀ (i' kc1 jb1 : Fin 2),
      (lx (List.finRange 2) fun i =>
        lx (List.finRange 4) fun ia =>
          lx (List.finRange 2) fun jb2 =>
            (U i' i && (if i.val == 0 then a ia else b ia)) &&
            Q jb2 jb1 && P kc1 (@finToPair 2 2 ia).1 &&
            decide ((@finToPair 2 2 ia).2 = jb2)) =
      (if i'.val == 0 then (jb1.val == 0 && kc1.val == 1) else decide (jb1 = kc1)) := by
    intro i' kc1 jb1
    unfold check2x2Pair at hok
    rw [List.all_eq_true] at hok
    have h1 := hok i' (List.mem_finRange i')
    rw [List.all_eq_true] at h1
    have h2 := h1 kc1 (List.mem_finRange kc1)
    rw [List.all_eq_true] at h2
    have h3 := h2 jb1 (List.mem_finRange jb1)
    exact beq_iff_eq.mp h3
  have hdt : decide True = true := rfl
  funext i' j' k'
  unfold transformTensor MatMulF2 jordanPencil2 kronIdT kronId
  dsimp only [MatMulGen, fieldOpsF2]
  have hkc : ∀ (ia : Fin 4) (jb : Fin (2 * p)),
      (lx (List.finRange (2 * p)) fun kc =>
        (lx (List.finRange 2) fun i => U i' i && if i.val == 0 then a ia else b ia) &&
        (Q (finToPair jb).1 (finToPair j').1 && decide ((finToPair j').2 = (finToPair jb).2)) &&
        (P (finToPair k').1 (finToPair kc).1 && decide ((finToPair k').2 = (finToPair kc).2)) &&
        ((@finToPair 2 2 ia).1.val == (finToPair kc).1.val &&
         (@finToPair 2 2 ia).2.val == (finToPair jb).1.val &&
         (finToPair jb).2.val == (finToPair kc).2.val)) =
      ((lx (List.finRange 2) fun i => U i' i && if i.val == 0 then a ia else b ia) &&
       Q (finToPair jb).1 (finToPair j').1 &&
       P (finToPair k').1 (@finToPair 2 2 ia).1 &&
       decide ((@finToPair 2 2 ia).2 = (finToPair jb).1) &&
       decide ((finToPair j').2 = (finToPair k').2) &&
       decide ((finToPair jb).2 = (finToPair j').2)) := by
    intro ia jb
    by_cases hjk : (finToPair jb).2 = (finToPair j').2 ∧ (finToPair j').2 = (finToPair k').2
    · rcases hjk with ⟨hjbj, hjk⟩
      let kc0 : Fin (2 * p) := pairToFin ((@finToPair 2 2 ia).1, (finToPair k').2)
      have hzero : ∀ kc ∈ List.finRange (2 * p), kc ≠ kc0 →
          ((lx (List.finRange 2) fun i => U i' i && if i.val == 0 then a ia else b ia) &&
          (Q (finToPair jb).1 (finToPair j').1 && decide ((finToPair j').2 = (finToPair jb).2)) &&
          (P (finToPair k').1 (finToPair kc).1 && decide ((finToPair k').2 = (finToPair kc).2)) &&
          ((@finToPair 2 2 ia).1.val == (finToPair kc).1.val &&
           (@finToPair 2 2 ia).2.val == (finToPair jb).1.val &&
           (finToPair jb).2.val == (finToPair kc).2.val)) = false := by
        intro kc _ hne
        by_cases h1 : (@finToPair 2 2 ia).1 = (finToPair kc).1
        · by_cases h2 : (finToPair k').2 = (finToPair kc).2
          · exfalso
            apply hne
            calc kc = pairToFin (finToPair kc) := (pairToFin_finToPair kc).symm
                 _ = pairToFin ((@finToPair 2 2 ia).1, (finToPair k').2) := by
                     congr 1; exact Prod.ext h1.symm h2.symm
          · simp [decide_eq_false h2]
        · have hne1 : ((@finToPair 2 2 ia).1.val == (finToPair kc).1.val) = false :=
            beq_false_of_ne (fun hv => h1 (Fin.ext hv))
          simp [hne1]
      rw [lx_single (List.finRange (2 * p)) (List.nodup_finRange _) kc0 (List.mem_finRange _) _ hzero]
      have hkc0 : finToPair kc0 = ((@finToPair 2 2 ia).1, (finToPair k').2) := finToPair_pairToFin _ _
      have hjbkc_val : (finToPair jb).2 = (finToPair k').2 := hjbj.trans hjk
      have hbeq_ia : ((@finToPair 2 2 ia).2.val == (finToPair jb).1.val) =
          decide ((@finToPair 2 2 ia).2 = (finToPair jb).1) := by
        by_cases h : (@finToPair 2 2 ia).2 = (finToPair jb).1
        · simp [h]
        · have hnv : (@finToPair 2 2 ia).2.val ≠ (finToPair jb).1.val := fun hv => h (Fin.ext hv)
          simp [decide_eq_false h, beq_false_of_ne hnv]
      simp only [hkc0, hjbkc_val, hjk, hdt, Bool.and_true, beq_self_eq_true, Bool.true_and, hbeq_ia]
    · have hrhs : (decide ((finToPair j').2 = (finToPair k').2) && decide ((finToPair jb).2 = (finToPair j').2)) = false := by
        by_cases h1 : (finToPair jb).2 = (finToPair j').2
        · have h2 : (finToPair j').2 ≠ (finToPair k').2 := fun h => hjk ⟨h1, h⟩
          simp [decide_eq_false h2]
        · simp [decide_eq_false h1]
      have hrhs_full :
          ((lx (List.finRange 2) fun i => U i' i && if i.val == 0 then a ia else b ia) &&
           Q (finToPair jb).1 (finToPair j').1 &&
           P (finToPair k').1 (@finToPair 2 2 ia).1 &&
           decide ((@finToPair 2 2 ia).2 = (finToPair jb).1) &&
           decide ((finToPair j').2 = (finToPair k').2) &&
           decide ((finToPair jb).2 = (finToPair j').2)) = false := by
        rw [Bool.and_assoc _ (decide ((finToPair j').2 = (finToPair k').2)) _, hrhs, Bool.and_false]
      rw [hrhs_full]
      apply lx_eq_false
      intro kc _
      by_cases hjbj : (finToPair j').2 = (finToPair jb).2
      · by_cases hkc2 : (finToPair k').2 = (finToPair kc).2
        · by_cases hjbkc : (finToPair jb).2 = (finToPair kc).2
          · exfalso; apply hjk; exact ⟨hjbj.symm, hjbj.trans (hjbkc.trans hkc2.symm)⟩
          · have : ((finToPair jb).2.val == (finToPair kc).2.val) = false :=
              beq_false_of_ne (fun hv => hjbkc (Fin.ext hv))
            simp [this]
        · simp [decide_eq_false hkc2]
      · simp [decide_eq_false hjbj]
  have hjb : ∀ (ia : Fin 4),
      (lx (List.finRange (2 * p)) fun jb =>
        lx (List.finRange (2 * p)) fun kc =>
          (lx (List.finRange 2) fun i => U i' i && if i.val == 0 then a ia else b ia) &&
          (Q (finToPair jb).1 (finToPair j').1 && decide ((finToPair j').2 = (finToPair jb).2)) &&
          (P (finToPair k').1 (finToPair kc).1 && decide ((finToPair k').2 = (finToPair kc).2)) &&
          ((@finToPair 2 2 ia).1.val == (finToPair kc).1.val &&
           (@finToPair 2 2 ia).2.val == (finToPair jb).1.val &&
           (finToPair jb).2.val == (finToPair kc).2.val)) =
      ((lx (List.finRange 2) fun i =>
          lx (List.finRange 2) fun jb2 =>
            (U i' i && if i.val == 0 then a ia else b ia) &&
            Q jb2 (finToPair j').1 && P (finToPair k').1 (@finToPair 2 2 ia).1 &&
            decide ((@finToPair 2 2 ia).2 = jb2)) &&
       decide ((finToPair j').2 = (finToPair k').2)) := by
    intro ia
    rw [lx_ext _ _ _ (fun jb _ => hkc ia jb)]
    by_cases hjk : (finToPair j').2 = (finToPair k').2
    · simp only [decide_eq_true hjk, Bool.and_true]
      let jb0 : Fin (2 * p) := pairToFin ((@finToPair 2 2 ia).2, (finToPair j').2)
      have hzero : ∀ jb ∈ List.finRange (2 * p), jb ≠ jb0 →
          ((lx (List.finRange 2) fun i => U i' i && if i.val == 0 then a ia else b ia) &&
           Q (finToPair jb).1 (finToPair j').1 &&
           P (finToPair k').1 (@finToPair 2 2 ia).1 &&
           decide ((@finToPair 2 2 ia).2 = (finToPair jb).1) &&
           decide ((finToPair jb).2 = (finToPair j').2)) = false := by
        intro jb _ hne
        by_cases h1 : (@finToPair 2 2 ia).2 = (finToPair jb).1
        · by_cases h2 : (finToPair jb).2 = (finToPair j').2
          · exfalso
            apply hne
            calc jb = pairToFin (finToPair jb) := (pairToFin_finToPair jb).symm
                 _ = pairToFin ((@finToPair 2 2 ia).2, (finToPair j').2) := by
                     congr 1; exact Prod.ext h1.symm h2
          · simp [decide_eq_false h2]
        · simp [decide_eq_false h1]
      rw [lx_single (List.finRange (2 * p)) (List.nodup_finRange _) jb0 (List.mem_finRange _) _ hzero]
      have hjb0 : finToPair jb0 = ((@finToPair 2 2 ia).2, (finToPair j').2) := finToPair_pairToFin _ _
      simp only [hjb0, hjk, hdt, Bool.and_true]
      let jb_target := (@finToPair 2 2 ia).2
      have hfin2 : (lx (List.finRange 2) fun jb2 =>
          (lx (List.finRange 2) fun i => U i' i && if i.val == 0 then a ia else b ia) &&
          Q jb2 (finToPair j').1 && P (finToPair k').1 (@finToPair 2 2 ia).1 &&
          decide ((@finToPair 2 2 ia).2 = jb2)) =
          ((lx (List.finRange 2) fun i => U i' i && if i.val == 0 then a ia else b ia) &&
           Q jb_target (finToPair j').1 && P (finToPair k').1 (@finToPair 2 2 ia).1) := by
        rw [lx_single (List.finRange 2) (List.nodup_finRange _) jb_target (List.mem_finRange _)]
        · have hself : decide ((@finToPair 2 2 ia).2 = jb_target) = true := decide_eq_true rfl
          rw [hself]
          exact Bool.and_true _
        · intro jb2 _ hne
          rw [decide_eq_false (Ne.symm hne), Bool.and_false]
      rw [← hfin2, lx_swap]
      apply lx_ext
      intro jb2 _
      rw [← lx_and_const_right, ← lx_and_const_right, ← lx_and_const_right]
    · rw [decide_eq_false hjk, Bool.and_false]
      apply lx_eq_false
      intro jb _
      simp only [Bool.and_false, Bool.false_and]
  rw [lx_ext _ _ _ (fun ia _ => hjb ia)]
  rw [lx_and_const_right]
  have hswap1 : (lx (List.finRange 4) fun ia =>
      lx (List.finRange 2) fun i =>
        lx (List.finRange 2) fun jb2 =>
          (U i' i && if i.val == 0 then a ia else b ia) &&
          Q jb2 (finToPair j').1 && P (finToPair k').1 (@finToPair 2 2 ia).1 &&
          decide ((@finToPair 2 2 ia).2 = jb2)) =
      lx (List.finRange 2) fun i =>
        lx (List.finRange 4) fun ia =>
          lx (List.finRange 2) fun jb2 =>
            (U i' i && if i.val == 0 then a ia else b ia) &&
            Q jb2 (finToPair j').1 && P (finToPair k').1 (@finToPair 2 2 ia).1 &&
            decide ((@finToPair 2 2 ia).2 = jb2) := by
    exact lx_swap _ _ _
  rw [hswap1, h2x2 i' (finToPair k').1 (finToPair j').1]

theorem MatMulF2_22_pair_bound (p r : Nat)
    (u : Fin r → Fin 4 → Bool) (v w : Fin r → Fin (2 * p) → Bool)
    (h : IsScheme3 (MatMulF2 2 2 p) r u v w)
    (a b : Fin 4 → Bool) (U Q P : Fin 2 → Fin 2 → Bool)
    (hok : check2x2Pair a b U Q P = true) :
    3 * p ≤ (active2Vec u a b).length := by
  let A : Fin 2 → Fin 4 → Bool :=
    fun i'' ia => lx (List.finRange 2) fun i => U i'' i && (if i.val == 0 then a ia else b ia)
  have heq_t : transformTensor (MatMulF2 2 2 p) A (kronIdT Q) (kronId P) = jordanPencil2 p :=
    MatMulF2_22_kron_reduce p a b U Q P hok
  have htr : IsScheme3 (jordanPencil2 p) r
      (fun t => matVec A (u t))
      (fun t => matVec (kronIdT Q) (v t))
      (fun t => matVec (kronId P) (w t)) := by
    rw [← heq_t]
    exact IsScheme3_transform h A (kronIdT Q) (kronId P)
  let S := active2Vec u a b
  let idx : Fin S.length → Fin r := fun s => S.get s
  have hS_scheme : IsScheme3 (jordanPencil2 p) S.length
      (fun s => matVec A (u (idx s)))
      (fun s => matVec (kronIdT Q) (v (idx s)))
      (fun s => matVec (kronId P) (w (idx s))) := by
    intro i' j' k'
    have hnot : ∀ t : Fin r, t ∉ S →
        (matVec A (u t) i' && matVec (kronIdT Q) (v t) j' && matVec (kronId P) (w t) k') = false := by
      intro t ht
      have hna : dot (u t) a = false := by
        cases hda : dot (u t) a
        · rfl
        · exfalso
          apply ht
          exact List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hda]⟩
      have hnb : dot (u t) b = false := by
        cases hdb : dot (u t) b
        · rfl
        · exfalso
          apply ht
          exact List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hdb]⟩
      have h0 : matVec A (u t) i' = false := by
        unfold matVec
        dsimp [A]
        rw [lx_ext _ _ _ (fun ia _ => (lx_and_const_right _ _ _).symm), lx_swap]
        apply lx_eq_false
        intro i _
        by_cases hi0 : (i.val == 0) = true
        · have hterm : (lx (List.finRange 4) fun ia => (U i' i && if (i.val == 0) = true then a ia else b ia) && u t ia) =
              (U i' i && dot (u t) a) := by
            unfold dot
            rw [← lx_and_const]
            apply lx_ext
            intro ia _
            simp only [hi0, ↓reduceIte]
            cases U i' i <;> cases a ia <;> cases u t ia <;> rfl
          rw [hterm, hna, Bool.and_false]
        · have hi0f : (i.val == 0) = false := Bool.eq_false_iff.mpr hi0
          have hterm : (lx (List.finRange 4) fun ia => (U i' i && if (i.val == 0) = true then a ia else b ia) && u t ia) =
              (U i' i && dot (u t) b) := by
            unfold dot
            rw [← lx_and_const]
            apply lx_ext
            intro ia _
            simp only [hi0f]
            cases U i' i <;> cases b ia <;> cases u t ia <;> rfl
          rw [hterm, hnb, Bool.and_false]
      rw [h0, Bool.false_and, Bool.false_and]
    have hlhs : (lx (List.finRange S.length) fun s =>
        matVec A (u (idx s)) i' && matVec (kronIdT Q) (v (idx s)) j' && matVec (kronId P) (w (idx s)) k') =
        lx S (fun t => matVec A (u t) i' && matVec (kronIdT Q) (v t) j' && matVec (kronId P) (w t) k') := by
      let F : Fin r → Bool := fun t => matVec A (u t) i' && matVec (kronIdT Q) (v t) j' && matVec (kronId P) (w t) k'
      change lx (List.finRange S.length) (fun s => F (S.get s)) = lx S F
      rw [← lx_map (List.finRange S.length) (fun s => S.get s) F]
      congr 1
      exact (list_eq_map_finRange S).symm
    rw [hlhs]
    have hsplit_all : ∀ (l : List (Fin r)) (f : Fin r → Bool) (p : Fin r → Bool),
        (∀ t ∈ l, p t = false → f t = false) →
        lx (l.filter p) f = lx l f := by
      intro l f p hf
      induction l with
      | nil => rfl
      | cons t l ih =>
        have ih' := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        by_cases hp : p t = true
        · simp [hp, lx_cons, ih']
        · have hpf : p t = false := Bool.eq_false_iff.mpr hp
          simp [hpf, lx_cons, hf t (List.mem_cons_self ..) hpf, ih']
    have heq_r : lx S (fun t => matVec A (u t) i' && matVec (kronIdT Q) (v t) j' && matVec (kronId P) (w t) k') =
        lx (List.finRange r) (fun t => matVec A (u t) i' && matVec (kronIdT Q) (v t) j' && matVec (kronId P) (w t) k') := by
      apply hsplit_all
      intro t _ hpf
      apply hnot
      intro hmem
      have := (List.mem_filter.mp hmem).2
      rw [this] at hpf
      contradiction
    rw [heq_r]
    exact htr i' j' k'
  exact jordanPencil2_rank_ge p S.length _ _ _ hS_scheme

/-! ## 6. Concrete 9-pair Certificate and `27 * p ≤ 8 * r` -/

def maskToFin4 (m : Nat) : Fin 4 → Bool :=
  fun i => Nat.testBit m i.val

def listToMat2 (l : List Bool) : Fin 2 → Fin 2 → Bool :=
  fun i j => l.getD (2 * i.val + j.val) false

def cert9 : List (Nat × Nat × List Bool × List Bool × List Bool) :=
  [ (1,  6, [true,false,false,true],  [true,false,false,true],  [false,true,true,false])
  , (2,  9, [true,false,false,true],  [false,true,true,false],  [false,true,true,false])
  , (3, 13, [true,false,false,true],  [false,true,true,true],   [false,true,true,false])
  , (4,  9, [true,false,false,true],  [true,false,false,true],  [true,false,false,true])
  , (5, 11, [true,false,false,true],  [true,false,true,true],   [true,true,true,false])
  , (6,  8, [false,true,true,false],  [false,true,true,false],  [true,false,false,true])
  , (6,  9, [true,true,false,true],   [false,true,true,true],   [true,true,true,false])
  , (7, 10, [false,true,true,false],  [true,true,true,false],   [true,true,true,false])
  , (7, 11, [true,true,false,true],   [true,true,false,true],   [true,false,false,true])
  ]

theorem cert9_pairs_ok :
    cert9.all (fun e => check2x2Pair (maskToFin4 e.1) (maskToFin4 e.2.1)
      (listToMat2 e.2.2.1) (listToMat2 e.2.2.2.1) (listToMat2 e.2.2.2.2)) = true := by
  decide

theorem cert9_hits_le8 :
    (List.range 16).all (fun x =>
      ((cert9.filter fun e =>
        ((lx (List.finRange 4) fun i => Nat.testBit x i.val && maskToFin4 e.1 i) ||
         (lx (List.finRange 4) fun i => Nat.testBit x i.val && maskToFin4 e.2.1 i))).length ≤ 8)) = true := by
  decide

theorem sum_filter_le {α β : Type} (l1 : List α) (l2 : List β) (p : α → β → Bool) (k : Nat)
    (h : ∀ y ∈ l2, (l1.filter (fun x => p x y)).length ≤ k) :
    (l1.map (fun x => (l2.filter (fun y => p x y)).length)).sum ≤ k * l2.length := by
  have hswap : (l1.map (fun x => (l2.filter (fun y => p x y)).length)).sum =
      (l2.map (fun y => (l1.filter (fun x => p x y)).length)).sum := by
    have h1 : ∀ x, (l2.filter (fun y => p x y)).length = (l2.map (fun y => if p x y then 1 else 0)).sum :=
      fun x => length_filter_eq_sum l2 _
    have h2 : ∀ y, (l1.filter (fun x => p x y)).length = (l1.map (fun x => if p x y then 1 else 0)).sum :=
      fun y => length_filter_eq_sum l1 _
    calc (l1.map (fun x => (l2.filter (fun y => p x y)).length)).sum
        = (l1.map (fun x => (l2.map (fun y => if p x y then 1 else 0)).sum)).sum := by
          congr 1; exact List.map_congr_left (fun x _ => h1 x)
      _ = (l2.map (fun y => (l1.map (fun x => if p x y then 1 else 0)).sum)).sum :=
          sum_swap l1 l2 _
      _ = (l2.map (fun y => (l1.filter (fun x => p x y)).length)).sum := by
          congr 1; exact List.map_congr_left (fun y _ => (h2 y).symm)
  rw [hswap]
  have hle : (l2.map (fun y => (l1.filter (fun x => p x y)).length)).sum ≤
      (l2.map (fun _ => k)).sum := by
    clear hswap
    induction l2 with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      have hy := h y (List.mem_cons_self ..)
      have hys := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      omega
  have hconst : (l2.map (fun _ => k)).sum = k * l2.length := sum_map_const l2 k
  omega

theorem MatMul22_f2_lower_bound (p r : Nat)
    (u : Fin r → Fin 4 → Bool) (v w : Fin r → Fin (2 * p) → Bool)
    (h : IsScheme3 (MatMulF2 2 2 p) r u v w) :
    27 * p ≤ 8 * r := by
  have hpairs : ∀ e ∈ cert9,
      3 * p ≤ (active2Vec u (maskToFin4 e.1) (maskToFin4 e.2.1)).length := by
    intro e he
    have hok := cert9_pairs_ok
    rw [List.all_eq_true] at hok
    exact MatMulF2_22_pair_bound p r u v w h _ _ _ _ _ (hok e he)
  have hsum_ge : 27 * p ≤ (cert9.map (fun e => (active2Vec u (maskToFin4 e.1) (maskToFin4 e.2.1)).length)).sum := by
    have h9 : cert9.length = 9 := rfl
    have : ∀ (l : List (Nat × Nat × List Bool × List Bool × List Bool)),
        (∀ e ∈ l, 3 * p ≤ (active2Vec u (maskToFin4 e.1) (maskToFin4 e.2.1)).length) →
        (3 * p) * l.length ≤ (l.map (fun e => (active2Vec u (maskToFin4 e.1) (maskToFin4 e.2.1)).length)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons e l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
        have he := hl e (List.mem_cons_self ..)
        have hl' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        omega
    have := this cert9 hpairs
    rw [h9] at this
    omega
  have hsum_le : (cert9.map (fun e => (active2Vec u (maskToFin4 e.1) (maskToFin4 e.2.1)).length)).sum ≤ 8 * r := by
    have hhit : ∀ t ∈ List.finRange r,
        (cert9.filter fun e => dot (u t) (maskToFin4 e.1) || dot (u t) (maskToFin4 e.2.1)).length ≤ 8 := by
      intro t _
      let x := bitsToNat (u t)
      have hx_lt : x < 16 := bitsToNat_lt (u t)
      have hok := cert9_hits_le8
      rw [List.all_eq_true] at hok
      have hx_hit := decide_eq_true_eq.mp (hok x (List.mem_range.mpr hx_lt))
      have hut : ∀ m : Nat,
          (lx (List.finRange 4) fun i => Nat.testBit x i.val && maskToFin4 m i) = dot (u t) (maskToFin4 m) := by
        intro m
        unfold dot
        apply lx_ext
        intro i _
        rw [testBit_bitsToNat_lt]
      simpa [hut] using hx_hit
    have hle := sum_filter_le cert9 (List.finRange r)
      (fun e t => dot (u t) (maskToFin4 e.1) || dot (u t) (maskToFin4 e.2.1)) 8 hhit
    simpa [active2Vec, List.length_finRange] using hle
  omega

theorem MatMul222_no_scheme_6 :
    ∀ (u : Fin 6 → Fin 4 → Bool) (v w : Fin 6 → Fin 4 → Bool),
      ¬ IsScheme3 (MatMulF2 2 2 2) 6 u v w := by
  intro u v w h
  have hle := MatMul22_f2_lower_bound 2 6 u v w h
  omega

theorem MatMul223_no_scheme_10 :
    ∀ (u : Fin 10 → Fin 4 → Bool) (v w : Fin 10 → Fin 6 → Bool),
      ¬ IsScheme3 (MatMulF2 2 2 3) 10 u v w := by
  intro u v w h
  have hle := MatMul22_f2_lower_bound 3 10 u v w h
  omega

theorem MatMul224_no_scheme_13 :
    ∀ (u : Fin 13 → Fin 4 → Bool) (v w : Fin 13 → Fin 8 → Bool),
      ¬ IsScheme3 (MatMulF2 2 2 4) 13 u v w := by
  intro u v w h
  have hle := MatMul22_f2_lower_bound 4 13 u v w h
  omega

/-! ## Part II: F_3 `⟨2,2,2⟩_3` Lower Bound (`rk_{F_3}(⟨2,2,2⟩) ≥ 7`) -/

private def f3Neq (x y : F3) : Bool := x != y

private theorem f3Neq_iff_ne : ∀ (x y : F3), f3Neq x y = true ↔ x ≠ y := by decide

private def basisVecF3 (n : Nat) (i : Fin n) : Fin n → F3 :=
  fun j => if i = j then f3One else f3Zero

private def e00F3 : Fin 4 → F3 := fun i => if i.val == 0 then f3One else f3Zero
private def I2F3  : Fin 4 → F3 := fun i => if i.val == 0 || i.val == 3 then f3One else f3Zero

/-! ### Part 1: 10 elementary GL_2(F_3) automorphisms of MatMulF3 2 2 2 -/

private def genA0 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
  | 2 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private def genB0 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genC0 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
  | 2 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private def genA1 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3One
private def genB1 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genC1 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Two | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Two
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genA2 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3One
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genB2 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genC2 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Two | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Two | 2 => f3Zero | _ => f3One
private def genA3 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3Two | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Two | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genB3 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genC3 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3Two | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Two | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genA4 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Two | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3Two
private def genB4 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genC4 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Two | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3Two
private def genA5 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
private def genB5 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
  | 2 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private def genC5 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genA6 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3One | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3One
private def genB6 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Two | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Two
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genC6 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genA7 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3One
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genB7 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Two | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Two | 2 => f3Zero | _ => f3One
private def genC7 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genA8 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3Two | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Two | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genB8 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3Two | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Two | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genC8 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private def genA9 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Two | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3Two
private def genB9 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Two | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3Two
private def genC9 : Fin 4 → Fin 4 → F3 :=
fun r => match r.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 2 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One

private def genA (g : Fin 10) : Fin 4 → Fin 4 → F3 := match g.val with
  | 0 => genA0
  | 1 => genA1
  | 2 => genA2
  | 3 => genA3
  | 4 => genA4
  | 5 => genA5
  | 6 => genA6
  | 7 => genA7
  | 8 => genA8
  | _ => genA9
private def genB (g : Fin 10) : Fin 4 → Fin 4 → F3 := match g.val with
  | 0 => genB0
  | 1 => genB1
  | 2 => genB2
  | 3 => genB3
  | 4 => genB4
  | 5 => genB5
  | 6 => genB6
  | 7 => genB7
  | 8 => genB8
  | _ => genB9
private def genC (g : Fin 10) : Fin 4 → Fin 4 → F3 := match g.val with
  | 0 => genC0
  | 1 => genC1
  | 2 => genC2
  | 3 => genC3
  | 4 => genC4
  | 5 => genC5
  | 6 => genC6
  | 7 => genC7
  | 8 => genC8
  | _ => genC9

private theorem gen_aut (g : Fin 10) (i j k : Fin 4) :
    transformTensorF3 (MatMulF3 2 2 2) (genA g) (genB g) (genC g) i j k = MatMulF3 2 2 2 i j k := by
  have hall : (List.finRange 10).all (fun g =>
      (List.finRange 4).all fun i =>
      (List.finRange 4).all fun j =>
      (List.finRange 4).all fun k =>
        transformTensorF3 (MatMulF3 2 2 2) (genA g) (genB g) (genC g) i j k == MatMulF3 2 2 2 i j k) = true := by
    decide
  rw [List.all_eq_true] at hall
  have hg := hall g (List.mem_finRange g)
  rw [List.all_eq_true] at hg; have hi := hg i (List.mem_finRange i)
  rw [List.all_eq_true] at hi; have hj := hi j (List.mem_finRange j)
  rw [List.all_eq_true] at hj; have hk := hj k (List.mem_finRange k)
  exact beq_iff_eq.mp hk

private def applyGens {r : Nat} (gs : List (Fin 10))
    (u v w : Fin r → Fin 4 → F3) :
    (Fin r → Fin 4 → F3) × (Fin r → Fin 4 → F3) × (Fin r → Fin 4 → F3) :=
  match gs with
  | [] => (u, v, w)
  | g :: rest =>
    applyGens rest (fun t => matVecF3 (genA g) (u t))
                   (fun t => matVecF3 (genB g) (v t))
                   (fun t => matVecF3 (genC g) (w t))

private theorem IsScheme3F3_applyGens {r : Nat} (gs : List (Fin 10))
    {u v w : Fin r → Fin 4 → F3}
    (h : IsScheme3F3 (MatMulF3 2 2 2) r u v w) :
    let res := applyGens gs u v w
    IsScheme3F3 (MatMulF3 2 2 2) r res.1 res.2.1 res.2.2 := by
  induction gs generalizing u v w with
  | nil => exact h
  | cons g rest ih =>
    exact ih (IsScheme3F3_of_aut h (genA g) (genB g) (genC g) (gen_aut g))

private def applyGensVec (gs : List (Fin 10)) (x : Fin 4 → F3) : Fin 4 → F3 :=
  match gs with
  | [] => x
  | g :: rest => applyGensVec rest (matVecF3 (genA g) x)

private theorem applyGens_fst {r : Nat} (gs : List (Fin 10))
    (u v w : Fin r → Fin 4 → F3) (t : Fin r) :
    (applyGens gs u v w).1 t = applyGensVec gs (u t) := by
  induction gs generalizing u v w with
  | nil => rfl
  | cons g rest ih => exact ih _ _ _

private def codeVec4 (x : Fin 4 → F3) : Nat :=
  (x 0).val + 3 * (x 1).val + 9 * (x 2).val + 27 * (x 3).val

private def reducePath4 (x : Fin 4 → F3) : List (Fin 10) :=
  match codeVec4 x with
  | 1 => []
  | 2 => [⟨3, by decide⟩]
  | 3 => [⟨5, by decide⟩]
  | 4 => [⟨6, by decide⟩, ⟨6, by decide⟩]
  | 5 => [⟨3, by decide⟩, ⟨6, by decide⟩]
  | 6 => [⟨3, by decide⟩, ⟨5, by decide⟩]
  | 7 => [⟨6, by decide⟩]
  | 8 => [⟨7, by decide⟩, ⟨6, by decide⟩]
  | 9 => [⟨0, by decide⟩]
  | 10 => [⟨1, by decide⟩, ⟨1, by decide⟩]
  | 11 => [⟨0, by decide⟩, ⟨1, by decide⟩]
  | 12 => [⟨0, by decide⟩]
  | 13 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]
  | 14 => [⟨0, by decide⟩, ⟨1, by decide⟩]
  | 15 => [⟨0, by decide⟩, ⟨4, by decide⟩]
  | 16 => [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩]
  | 17 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩]
  | 18 => [⟨0, by decide⟩, ⟨3, by decide⟩]
  | 19 => [⟨1, by decide⟩]
  | 20 => [⟨2, by decide⟩, ⟨1, by decide⟩]
  | 21 => [⟨0, by decide⟩, ⟨3, by decide⟩]
  | 22 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]
  | 23 => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]
  | 24 => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  | 25 => [⟨1, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩]
  | 26 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  | 27 => [⟨0, by decide⟩, ⟨5, by decide⟩]
  | 28 => []
  | 29 => [⟨3, by decide⟩]
  | 30 => [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩]
  | 31 => [⟨2, by decide⟩, ⟨2, by decide⟩]
  | 32 => [⟨3, by decide⟩, ⟨2, by decide⟩]
  | 33 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩]
  | 34 => [⟨2, by decide⟩]
  | 35 => [⟨2, by decide⟩, ⟨3, by decide⟩]
  | 36 => [⟨0, by decide⟩, ⟨6, by decide⟩, ⟨6, by decide⟩]
  | 37 => [⟨1, by decide⟩, ⟨1, by decide⟩]
  | 38 => [⟨1, by decide⟩, ⟨3, by decide⟩]
  | 39 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩]
  | 40 => [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨6, by decide⟩]
  | 41 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩]
  | 42 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩]
  | 43 => [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]
  | 44 => [⟨1, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  | 45 => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]
  | 46 => [⟨1, by decide⟩]
  | 47 => [⟨3, by decide⟩, ⟨1, by decide⟩]
  | 48 => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]
  | 49 => [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩]
  | 50 => [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩]
  | 51 => [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]
  | 52 => [⟨1, by decide⟩, ⟨6, by decide⟩]
  | 53 => [⟨2, by decide⟩, ⟨1, by decide⟩]
  | 54 => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]
  | 55 => [⟨4, by decide⟩]
  | 56 => [⟨3, by decide⟩, ⟨4, by decide⟩]
  | 57 => [⟨1, by decide⟩, ⟨5, by decide⟩]
  | 58 => [⟨2, by decide⟩, ⟨4, by decide⟩]
  | 59 => [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  | 60 => [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩]
  | 61 => [⟨4, by decide⟩, ⟨2, by decide⟩]
  | 62 => [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]
  | 63 => [⟨0, by decide⟩, ⟨6, by decide⟩]
  | 64 => [⟨4, by decide⟩, ⟨1, by decide⟩]
  | 65 => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  | 66 => [⟨0, by decide⟩, ⟨2, by decide⟩]
  | 67 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]
  | 68 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩]
  | 69 => [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩]
  | 70 => [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩]
  | 71 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  | 72 => [⟨0, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  | 73 => [⟨1, by decide⟩, ⟨4, by decide⟩]
  | 74 => [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  | 75 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  | 76 => [⟨1, by decide⟩, ⟨6, by decide⟩, ⟨6, by decide⟩]
  | 77 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]
  | 78 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]
  | 79 => [⟨1, by decide⟩, ⟨2, by decide⟩]
  | 80 => [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩]
  | _ => []

private theorem reducePath4_ok (x : Fin 4 → F3) :
    (∃ i, x i ≠ f3Zero) →
    applyGensVec (reducePath4 x) x = e00F3 ∨ applyGensVec (reducePath4 x) x = I2F3 := by
  intro hx
  have hne : x ≠ fun _ => f3Zero := by
    intro heq
    obtain ⟨i, hi⟩ := hx
    exact hi (congrFun heq i)
  have hall : (List.finRange 81).all (fun c =>
      c.val == 0 ||
      let x0 : Fin 4 → F3 := fun i => ⟨(c.val / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩
      (List.finRange 4).all (fun i => applyGensVec (reducePath4 x0) x0 i == e00F3 i) ||
      (List.finRange 4).all (fun i => applyGensVec (reducePath4 x0) x0 i == I2F3 i)) = true := by
    decide
  have hcode : codeVec4 x < 81 := by
    have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt; have h3 := (x 3).isLt
    unfold codeVec4; omega
  have hnz : codeVec4 x ≠ 0 := by
    intro hc0
    apply hne; funext i
    have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt; have h3 := (x 3).isLt
    unfold codeVec4 at hc0
    simp only [f3Zero]
    match i with
    | ⟨0, _⟩ => apply Fin.ext; dsimp; omega
    | ⟨1, _⟩ => apply Fin.ext; dsimp; omega
    | ⟨2, _⟩ => apply Fin.ext; dsimp; omega
    | ⟨3, _⟩ => apply Fin.ext; dsimp; omega
  have hrecon : x = (fun i => ⟨(codeVec4 x / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩) := by
    funext i
    have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt; have h3 := (x 3).isLt
    unfold codeVec4
    match i with
    | ⟨0, _⟩ => apply Fin.ext; simp; omega
    | ⟨1, _⟩ => apply Fin.ext; simp; omega
    | ⟨2, _⟩ => apply Fin.ext; simp; omega
    | ⟨3, _⟩ => apply Fin.ext; simp; omega
  rw [List.all_eq_true] at hall
  have hc := hall ⟨codeVec4 x, hcode⟩ (List.mem_finRange _)
  have hcnz : (codeVec4 x == 0) = false := beq_false_of_ne hnz
  simp only [hcnz, Bool.false_or, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at hc
  rw [hrecon]
  rcases hc with he00 | hI2
  · left; funext i; exact he00 i (List.mem_finRange i)
  · right; funext i; exact hI2 i (List.mem_finRange i)


/-! ### Part 2: Kill rank-5 scheme on H2 (trace-0) via active2F3_triple_count! -/

private def h2_a1 : Fin 4 → F3 := fun i => match i.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Two
private def h2_a2 : Fin 4 → F3 := fun i => match i.val with | 0 => f3Zero | 1 => f3One | 2 => f3One | _ => f3Zero
private def h2_a3 : Fin 4 → F3 := fun i => f3Add (h2_a1 i) (h2_a2 i)
private def h2_a4 : Fin 4 → F3 := fun i => f3Add (h2_a1 i) (f3Mul f3Two (h2_a2 i))

private def h2_R1 : Fin 4 → Fin 4 → F3 :=
  fun l k => if l.val == k.val then (if l.val < 2 then f3One else f3Two) else f3Zero
private def h2_R2 : Fin 4 → Fin 4 → F3 :=
  fun l k => match l.val, k.val with
    | 0, 2 => f3One | 1, 3 => f3One | 2, 0 => f3One | 3, 1 => f3One | _, _ => f3Zero
private def h2_R3 : Fin 4 → Fin 4 → F3 :=
  fun l k => match l.val, k.val with
    | 0, 0 => f3Two | 0, 2 => f3Two | 1, 1 => f3Two | 1, 3 => f3Two
    | 2, 0 => f3Two | 2, 2 => f3One | 3, 1 => f3Two | 3, 3 => f3One | _, _ => f3Zero
private def h2_R4 : Fin 4 → Fin 4 → F3 :=
  fun l k => match l.val, k.val with
    | 0, 0 => f3Two | 0, 2 => f3One | 1, 1 => f3Two | 1, 3 => f3One
    | 2, 0 => f3One | 2, 2 => f3One | 3, 1 => f3One | 3, 3 => f3One | _, _ => f3Zero

private theorem h2_invs_ok :
    (∀ l l' : Fin 4, sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) h2_a1 (basisVecF3 4 l) k) (h2_R1 l' k)) = if l = l' then f3One else f3Zero) ∧
    (∀ l l' : Fin 4, sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) h2_a2 (basisVecF3 4 l) k) (h2_R2 l' k)) = if l = l' then f3One else f3Zero) ∧
    (∀ l l' : Fin 4, sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) h2_a3 (basisVecF3 4 l) k) (h2_R3 l' k)) = if l = l' then f3One else f3Zero) ∧
    (∀ l l' : Fin 4, sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) h2_a4 (basisVecF3 4 l) k) (h2_R4 l' k)) = if l = l' then f3One else f3Zero) := by
  decide

private theorem h2_rank_4_of_scheme {r : Nat} {u v w : Fin r → Fin 4 → F3}
    (h : IsScheme3F3 (MatMulF3 2 2 2) r u v w)
    (a : Fin 4 → F3) (R : Fin 4 → Fin 4 → F3)
    (hinv : ∀ l l' : Fin 4,
      sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) a (basisVecF3 4 l) k) (R l' k)) =
      if l = l' then f3One else f3Zero) :
    4 ≤ (activeF3 u a).length := by
  let N : Fin 4 → Fin r → F3 := fun l t => f3Mul (dotF3 (u t) a) (dotF3 (v t) (basisVecF3 4 l))
  let Y : Fin 4 → Fin 4 → F3 := fun l k => sliceF3 (MatMulF3 2 2 2) a (basisVecF3 4 l) k
  refine rank_le_F3 (activeF3 u a) w N Y ?_ (indep_of_right_inv_F3 Y R hinv)
  intro l k
  exact sliceF3_active h a (basisVecF3 4 l) k

private theorem length_filter_le {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    cases p a <;> simp <;> omega

private theorem kill_on_H2 {u v w : Fin 6 → Fin 4 → F3}
    (h : IsScheme3F3 (MatMulF3 2 2 2) 6 u v w)
    (hu0 : u 0 = I2F3 ∨ u 0 = fun _ => f3Zero) : False := by
  let u' : Fin 5 → Fin 4 → F3 := fun t => u ⟨t.val + 1, by omega⟩
  let v' : Fin 5 → Fin 4 → F3 := fun t => v ⟨t.val + 1, by omega⟩
  let w' : Fin 5 → Fin 4 → F3 := fun t => w ⟨t.val + 1, by omega⟩
  have hsub : ∀ a : Fin 4 → F3, dotF3 (u 0) a = f3Zero →
      ∀ b k, sliceF3 (MatMulF3 2 2 2) a b k =
        sumF3 (List.finRange 5) (fun t => f3Mul (f3Mul (dotF3 (u' t) a) (dotF3 (v' t) b)) (w' t k)) := by
    intro a ha b k
    rw [sliceF3_scheme h]
    have h6 : List.finRange 6 = (0 : Fin 6) :: (List.finRange 5).map (fun t => ⟨t.val + 1, by omega⟩) := by
      decide
    rw [h6, sumF3, ha, f3Mul_zero_left, f3Mul_zero_left, f3Add_zero_left]
    clear h6 ha
    induction (List.finRange 5) with
    | nil => rfl
    | cons t ts ih => simp [sumF3, u', v', w', ih]
  have hrank : ∀ (a : Fin 4 → F3) (R : Fin 4 → Fin 4 → F3), dotF3 (u 0) a = f3Zero →
      (∀ l l' : Fin 4, sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) a (basisVecF3 4 l) k) (R l' k)) = if l = l' then f3One else f3Zero) →
      4 ≤ (activeF3 u' a).length := by
    intro a R ha hinv
    let N : Fin 4 → Fin 5 → F3 := fun l t => f3Mul (dotF3 (u' t) a) (dotF3 (v' t) (basisVecF3 4 l))
    let Y : Fin 4 → Fin 4 → F3 := fun l k => sliceF3 (MatMulF3 2 2 2) a (basisVecF3 4 l) k
    refine rank_le_F3 (activeF3 u' a) w' N Y ?_ (indep_of_right_inv_F3 Y R hinv)
    intro l k
    dsimp only [Y]
    rw [hsub a ha (basisVecF3 4 l) k, activeF3]
    apply sumF3_filter_nz
    intro t _ hz
    have hdot := f3_eq_zero_of_bne_false _ hz
    rw [hdot, f3Mul_zero_left, f3Mul_zero_left]
  have hz0 : ∀ a, (dotF3 I2F3 a = f3Zero) → dotF3 (u 0) a = f3Zero := by
    intro a hI2
    rcases hu0 with hu | hu
    · rw [hu]; exact hI2
    · rw [hu]; unfold dotF3; rw [sumF3_congr (g := fun _ => f3Zero)]; exact sumF3_zero _; intro i _; exact f3Mul_zero_left _
  have hz1 : dotF3 (u 0) h2_a1 = f3Zero := hz0 h2_a1 (by decide)
  have hz2 : dotF3 (u 0) h2_a2 = f3Zero := hz0 h2_a2 (by decide)
  have hz3 : dotF3 (u 0) h2_a3 = f3Zero := hz0 h2_a3 (by decide)
  have hz4 : dotF3 (u 0) h2_a4 = f3Zero := hz0 h2_a4 (by decide)
  have r1 := hrank h2_a1 h2_R1 hz1 h2_invs_ok.1
  have r2 := hrank h2_a2 h2_R2 hz2 h2_invs_ok.2.1
  have r3 := hrank h2_a3 h2_R3 hz3 h2_invs_ok.2.2.1
  have r4 := hrank h2_a4 h2_R4 hz4 h2_invs_ok.2.2.2
  have htrip := active2F3_triple_count u' h2_a1 h2_a2
  change _ = (activeF3 u' h2_a1).length + (activeF3 u' h2_a2).length +
      (activeF3 u' h2_a3).length + (activeF3 u' h2_a4).length at htrip
  have hle : (active2F3 u' h2_a1 h2_a2).length ≤ 5 := by
    simpa [active2F3] using length_filter_le (List.finRange 5) _
  omega

/-! ### Part 3: Kill H1 (u 0 = e00F3) via 6-leaf Farkas B&B tree -/
private def h1Pt (idx : Fin 13) : Fin 4 → F3 := match idx.val with
  | 0 => fun i => match i.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
  | 1 => fun i => match i.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | 2 => fun i => match i.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3One
  | 3 => fun i => match i.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Two
  | 4 => fun i => match i.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
  | 5 => fun i => match i.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3One
  | 6 => fun i => match i.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Two
  | 7 => fun i => match i.val with | 0 => f3Zero | 1 => f3One | 2 => f3One | _ => f3Zero
  | 8 => fun i => match i.val with | 0 => f3Zero | 1 => f3One | 2 => f3One | _ => f3One
  | 9 => fun i => match i.val with | 0 => f3Zero | 1 => f3One | 2 => f3One | _ => f3Two
  | 10 => fun i => match i.val with | 0 => f3Zero | 1 => f3One | 2 => f3Two | _ => f3Zero
  | 11 => fun i => match i.val with | 0 => f3Zero | 1 => f3One | 2 => f3Two | _ => f3One
  | _ => fun i => match i.val with | 0 => f3Zero | 1 => f3One | 2 => f3Two | _ => f3Two

-- 13 1D point right-inverses for H1 (row-major MatMulF3 2 2 2):
private def h1_picks0 : Fin 2 → Fin 4 := fun k => match k.val with | 0 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
private def h1_R0 : Fin 2 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private theorem h1_inv0 : ∀ l l' : Fin 2,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨0, by decide⟩) (basisVecF3 4 (h1_picks0 l)) k) (h1_R0 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks1 : Fin 2 → Fin 4 := fun k => match k.val with | 0 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
private def h1_R1 : Fin 2 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private theorem h1_inv1 : ∀ l l' : Fin 2,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨1, by decide⟩) (basisVecF3 4 (h1_picks1 l)) k) (h1_R1 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks2 : Fin 2 → Fin 4 := fun k => match k.val with | 0 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
private def h1_R2 : Fin 2 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private theorem h1_inv2 : ∀ l l' : Fin 2,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨2, by decide⟩) (basisVecF3 4 (h1_picks2 l)) k) (h1_R2 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks3 : Fin 2 → Fin 4 := fun k => match k.val with | 0 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
private def h1_R3 : Fin 2 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
private theorem h1_inv3 : ∀ l l' : Fin 2,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨3, by decide⟩) (basisVecF3 4 (h1_picks3 l)) k) (h1_R3 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks4 : Fin 2 → Fin 4 := fun k => match k.val with | 0 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
private def h1_R4 : Fin 2 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private theorem h1_inv4 : ∀ l l' : Fin 2,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨4, by decide⟩) (basisVecF3 4 (h1_picks4 l)) k) (h1_R4 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks5 : Fin 2 → Fin 4 := fun k => match k.val with | 0 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
private def h1_R5 : Fin 2 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private theorem h1_inv5 : ∀ l l' : Fin 2,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨5, by decide⟩) (basisVecF3 4 (h1_picks5 l)) k) (h1_R5 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks6 : Fin 2 → Fin 4 := fun k => match k.val with | 0 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
private def h1_R6 : Fin 2 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private theorem h1_inv6 : ∀ l l' : Fin 2,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨6, by decide⟩) (basisVecF3 4 (h1_picks6 l)) k) (h1_R6 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks7 : Fin 4 → Fin 4 := fun k => match k.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
private def h1_R7 : Fin 4 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3One
  | 2 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private theorem h1_inv7 : ∀ l l' : Fin 4,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨7, by decide⟩) (basisVecF3 4 (h1_picks7 l)) k) (h1_R7 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks8 : Fin 4 → Fin 4 := fun k => match k.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
private def h1_R8 : Fin 4 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3Two | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Two | 2 => f3Zero | _ => f3One
  | 2 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private theorem h1_inv8 : ∀ l l' : Fin 4,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨8, by decide⟩) (basisVecF3 4 (h1_picks8 l)) k) (h1_R8 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks9 : Fin 4 → Fin 4 := fun k => match k.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
private def h1_R9 : Fin 4 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3One | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3One
  | 2 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private theorem h1_inv9 : ∀ l l' : Fin 4,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨9, by decide⟩) (basisVecF3 4 (h1_picks9 l)) k) (h1_R9 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks10 : Fin 4 → Fin 4 := fun k => match k.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
private def h1_R10 : Fin 4 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Two | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Zero | 2 => f3Zero | _ => f3Two
  | 2 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private theorem h1_inv10 : ∀ l l' : Fin 4,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨10, by decide⟩) (basisVecF3 4 (h1_picks10 l)) k) (h1_R10 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks11 : Fin 4 → Fin 4 := fun k => match k.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
private def h1_R11 : Fin 4 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Two | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Two
  | 2 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private theorem h1_inv11 : ∀ l l' : Fin 4,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨11, by decide⟩) (basisVecF3 4 (h1_picks11 l)) k) (h1_R11 l' k)) =
    if l = l' then f3One else f3Zero := by decide
private def h1_picks12 : Fin 4 → Fin 4 := fun k => match k.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
private def h1_R12 : Fin 4 → Fin 4 → F3 := fun k => match k.val with
  | 0 => fun c => match c.val with | 0 => f3Two | 1 => f3Zero | 2 => f3Two | _ => f3Zero
  | 1 => fun c => match c.val with | 0 => f3Zero | 1 => f3Two | 2 => f3Zero | _ => f3Two
  | 2 => fun c => match c.val with | 0 => f3One | 1 => f3Zero | 2 => f3Zero | _ => f3Zero
  | _ => fun c => match c.val with | 0 => f3Zero | 1 => f3One | 2 => f3Zero | _ => f3Zero
private theorem h1_inv12 : ∀ l l' : Fin 4,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt ⟨12, by decide⟩) (basisVecF3 4 (h1_picks12 l)) k) (h1_R12 l' k)) =
    if l = l' then f3One else f3Zero := by decide

-- Row 13: 2D B-rank on (pt[0], pt[1]) -> 4 <= (active2F3 u' pt0 pt1).length
private def h1_row13_a (l : Fin 4) : Fin 4 → F3 := if l.val < 2 then h1Pt ⟨0, by decide⟩ else h1Pt ⟨1, by decide⟩
private def h1_row13_c (l : Fin 4) : Fin 4 := ⟨(l.val % 2) + 2, by omega⟩
private def h1_row13_R : Fin 4 → Fin 4 → F3 := fun l j =>
  match l.val, j.val with
  | 0, 2 => f3One | 1, 3 => f3One | 2, 0 => f3One | 3, 1 => f3One | _, _ => f3Zero
private theorem h1_row13_inv : ∀ l l' : Fin 4,
    sumF3 (List.finRange 4) (fun j => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1_row13_a l) (basisVecF3 4 j) (h1_row13_c l)) (h1_row13_R l' j)) =
    if l = l' then f3One else f3Zero := by decide

-- Row 14: 2D C-rank on (pt[0], pt[4]) -> 4 <= (active2F3 u' pt0 pt4).length
private def h1_row14_a (l : Fin 4) : Fin 4 → F3 := if l.val < 2 then h1Pt ⟨0, by decide⟩ else h1Pt ⟨4, by decide⟩
private def h1_row14_b (l : Fin 4) : Fin 4 := ⟨(l.val % 2) + 2, by omega⟩
private def h1_row14_R : Fin 4 → Fin 4 → F3 := fun l k =>
  match l.val, k.val with
  | 0, 2 => f3One | 1, 3 => f3One | 2, 0 => f3One | 3, 1 => f3One | _, _ => f3Zero
private theorem h1_row14_inv : ∀ l l' : Fin 4,
    sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1_row14_a l) (basisVecF3 4 (h1_row14_b l)) k) (h1_row14_R l' k)) =
    if l = l' then f3One else f3Zero := by decide

-- Classify a term u'(t) : Fin 4 → F3 with u'(t) 0 arbitrary:
-- Map u'(t)[1..3] (if nonzero) to its unique projective representative in Fin 13!
private def h1TermCol (x : Fin 4 → F3) : Option (Fin 13) :=
  (List.finRange 13).find? fun idx =>
    let p := h1Pt idx
    (x 1 == p 1 && x 2 == p 2 && x 3 == p 3) ||
    (x 1 == f3Mul f3Two (p 1) && x 2 == f3Mul f3Two (p 2) && x 3 == f3Mul f3Two (p 3))

private def rowHitCol (r : Fin 15) (idx : Fin 13) : Nat :=
  let p := h1Pt idx
  if hr : r.val < 13 then
    if dotF3 p (h1Pt ⟨r.val, hr⟩) != f3Zero then 1 else 0
  else if r.val == 13 then
    if (dotF3 p (h1Pt ⟨0, by decide⟩) != f3Zero) || (dotF3 p (h1Pt ⟨1, by decide⟩) != f3Zero) then 1 else 0
  else
    if (dotF3 p (h1Pt ⟨0, by decide⟩) != f3Zero) || (dotF3 p (h1Pt ⟨4, by decide⟩) != f3Zero) then 1 else 0

private def termHitRow (r : Fin 15) (x : Fin 4 → F3) : Bool :=
  if hr : r.val < 13 then dotF3 x (h1Pt ⟨r.val, hr⟩) != f3Zero
  else if r.val == 13 then (dotF3 x (h1Pt ⟨0, by decide⟩) != f3Zero) || (dotF3 x (h1Pt ⟨1, by decide⟩) != f3Zero)
  else (dotF3 x (h1Pt ⟨0, by decide⟩) != f3Zero) || (dotF3 x (h1Pt ⟨4, by decide⟩) != f3Zero)

private theorem termHitRow_le_col (r : Fin 15) (x : Fin 4 → F3) :
    (if termHitRow r x then 1 else 0) ≤
    match h1TermCol x with | none => 0 | some idx => rowHitCol r idx := by
  have hall : ∀ (r : Fin 15) (a b c : F3),
      let x : Fin 4 → F3 := fun i => match i.val with | 0 => f3Zero | 1 => a | 2 => b | _ => c
      (if termHitRow r x then 1 else 0) ≤
      match h1TermCol x with | none => 0 | some idx => rowHitCol r idx := by
    decide
  have hspec := hall r (x 1) (x 2) (x 3)
  have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
  have hdot_eq : ∀ (y : Fin 4 → F3), y ⟨0, by decide⟩ = f3Zero →
      dotF3 x y = dotF3 (fun i => match i.val with | 0 => f3Zero | 1 => x 1 | 2 => x 2 | _ => x 3) y := by
    intro y hy0
    unfold dotF3
    rw [hfr4]
    simp only [sumF3, hy0, f3Mul_zero_right]
    rfl
  have hz : ∀ j : Fin 13, h1Pt j ⟨0, by decide⟩ = f3Zero := by decide
  have h1 : ∀ r', termHitRow r' x = termHitRow r' (fun i => match i.val with | 0 => f3Zero | 1 => x 1 | 2 => x 2 | _ => x 3) := by
    intro r'
    unfold termHitRow
    simp only [hdot_eq _ (hz _)]
  have h2 : h1TermCol x = h1TermCol (fun i => match i.val with | 0 => f3Zero | 1 => x 1 | 2 => x 2 | _ => x 3) := rfl
  rw [h1, h2]
  exact hspec

private def rowRHS (r : Fin 15) : Nat :=
  if r.val < 7 then 2 else 4

private inductive H1BTree
  | leaf (lim : Nat) (mults : List (Fin 15 × Nat))
  | branch (var : Fin 13) (left right : H1BTree)

private def h1Tree : H1BTree :=
  .branch ⟨2, by decide⟩
    (.branch ⟨0, by decide⟩
      (.branch ⟨3, by decide⟩
        (.branch ⟨5, by decide⟩
          (.leaf 90 [(⟨5, by decide⟩, 10), (⟨7, by decide⟩, 20), (⟨8, by decide⟩, 10), (⟨10, by decide⟩, 20), (⟨11, by decide⟩, 10), (⟨13, by decide⟩, 30), (⟨14, by decide⟩, 20)])
          (.leaf 40 [(⟨6, by decide⟩, 5), (⟨8, by decide⟩, 5), (⟨9, by decide⟩, 10), (⟨11, by decide⟩, 5), (⟨12, by decide⟩, 10), (⟨13, by decide⟩, 10), (⟨14, by decide⟩, 5)]))
        (.leaf 30 [(⟨2, by decide⟩, 10), (⟨8, by decide⟩, 10), (⟨12, by decide⟩, 10), (⟨14, by decide⟩, 10)]))
      (.leaf 40 [(⟨1, by decide⟩, 5), (⟨7, by decide⟩, 10), (⟨8, by decide⟩, 5), (⟨10, by decide⟩, 10), (⟨12, by decide⟩, 5), (⟨13, by decide⟩, 5), (⟨14, by decide⟩, 10)]))
    (.branch ⟨0, by decide⟩
      (.leaf 40 [(⟨3, by decide⟩, 5), (⟨8, by decide⟩, 5), (⟨9, by decide⟩, 10), (⟨11, by decide⟩, 10), (⟨12, by decide⟩, 5), (⟨13, by decide⟩, 5), (⟨14, by decide⟩, 10)])
      (.leaf 10 [(⟨4, by decide⟩, 2), (⟨7, by decide⟩, 2), (⟨9, by decide⟩, 2), (⟨10, by decide⟩, 2), (⟨11, by decide⟩, 2), (⟨13, by decide⟩, 2)]))

private def colCost (mults : List (Fin 15 × Nat)) (idx : Fin 13) : Nat :=
  mults.foldl (fun acc (r, w) => acc + w * rowHitCol r idx) 0

private def sumRHS (mults : List (Fin 15 × Nat)) : Nat :=
  mults.foldl (fun acc (r, w) => acc + w * rowRHS r) 0

private def checkH1Leaf (sLim : Nat) (eq0 ge1 : List (Fin 13)) (lim : Nat) (mults : List (Fin 15 × Nat)) : Bool :=
  (List.finRange 13).all (fun idx => eq0.contains idx || colCost mults idx ≤ lim) &&
  ge1.all (fun idx => colCost mults idx ≤ lim) &&
  sLim * lim - ge1.foldl (fun acc idx => acc + (lim - colCost mults idx)) 0 < sumRHS mults

private def checkH1Tree (sLim : Nat) (eq0 ge1 : List (Fin 13)) : H1BTree → Bool
  | .leaf lim mults => checkH1Leaf sLim eq0 ge1 lim mults
  | .branch v l r => !(ge1.contains v) && checkH1Tree sLim (v :: eq0) ge1 l && checkH1Tree sLim eq0 (v :: ge1) r

private theorem h1Tree_ok : checkH1Tree 5 [] [] h1Tree = true := by decide

private theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul]; omega

private theorem colCost_eq_sum (mults : List (Fin 15 × Nat)) (idx : Fin 13) :
    colCost mults idx = (mults.map (fun (r, w) => w * rowHitCol r idx)).sum := by
  unfold colCost
  suffices h : ∀ (l : List (Fin 15 × Nat)) (acc : Nat),
      l.foldl (fun a (rw : Fin 15 × Nat) => a + rw.2 * rowHitCol rw.1 idx) acc =
      acc + (l.map (fun (rw : Fin 15 × Nat) => rw.2 * rowHitCol rw.1 idx)).sum from h mults 0 |>.trans (Nat.zero_add _)
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih => intro acc; simp [List.foldl, List.map, List.sum, ih]; omega

private theorem sumRHS_eq_sum (mults : List (Fin 15 × Nat)) :
    sumRHS mults = (mults.map (fun (r, w) => w * rowRHS r)).sum := by
  unfold sumRHS
  suffices h : ∀ (l : List (Fin 15 × Nat)) (acc : Nat),
      l.foldl (fun a (rw : Fin 15 × Nat) => a + rw.2 * rowRHS rw.1) acc =
      acc + (l.map (fun (rw : Fin 15 × Nat) => rw.2 * rowRHS rw.1)).sum from h mults 0 |>.trans (Nat.zero_add _)
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih => intro acc; simp [List.foldl, List.map, List.sum, ih]; omega

private theorem ge1_drop_eq_sum (lim : Nat) (mults : List (Fin 15 × Nat)) (ge1 : List (Fin 13)) :
    ge1.foldl (fun acc idx => acc + (lim - colCost mults idx)) 0 =
    (ge1.map (fun idx => lim - colCost mults idx)).sum := by
  suffices h : ∀ (l : List (Fin 13)) (acc : Nat),
      l.foldl (fun a idx => a + (lim - colCost mults idx)) acc =
      acc + (l.map (fun idx => lim - colCost mults idx)).sum from h ge1 0 |>.trans (Nat.zero_add _)
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih => intro acc; simp [List.foldl, List.map, List.sum, ih]; omega

private theorem sum_map_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
    (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    induction l2 with
    | nil => rfl
    | cons b l2 ih2 => simp [List.map_cons, List.sum_cons, ih2]
  | cons a l1 ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction l2 with
    | nil => simp
    | cons b l2 ih2 => simp only [List.map_cons, List.sum_cons] at ih2 ⊢; omega

private theorem filter_len_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun a => if p a then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp [ih]; omega

private theorem fin13_sum_cnt (u' : Fin 5 → Fin 4 → F3) :
    ((List.finRange 13).map (fun idx =>
      ((List.finRange 5).filter (fun t => h1TermCol (u' t) == some idx)).length)).sum ≤ 5 := by
  have hswap : ((List.finRange 13).map (fun idx =>
      ((List.finRange 5).filter (fun t => h1TermCol (u' t) == some idx)).length)).sum =
      ((List.finRange 5).map (fun t =>
        ((List.finRange 13).map (fun idx => if h1TermCol (u' t) == some idx then 1 else 0)).sum)).sum := by
    have h1 : ∀ idx, ((List.finRange 5).filter (fun t => h1TermCol (u' t) == some idx)).length =
        ((List.finRange 5).map (fun t => if h1TermCol (u' t) == some idx then 1 else 0)).sum :=
      fun idx => filter_len_eq_sum _ _
    simp only [h1]
    exact sum_map_comm (List.finRange 13) (List.finRange 5) _
  rw [hswap]
  have h5 : ((List.finRange 5).map (fun _ : Fin 5 => 1)).sum = 5 := by
    rw [list_sum_map_const]; simp
  have hle : ((List.finRange 5).map (fun t =>
      ((List.finRange 13).map (fun idx => if h1TermCol (u' t) == some idx then 1 else 0)).sum)).sum ≤
      ((List.finRange 5).map (fun _ : Fin 5 => 1)).sum := by
    apply list_sum_map_le
    intro t _
    cases hcol : h1TermCol (u' t) with
    | none =>
      have h0 : ((List.finRange 13).map (fun idx : Fin 13 => if (none == some idx) then 1 else 0)).sum = 0 := by decide
      exact Nat.le_trans (Nat.le_of_eq h0) (Nat.zero_le _)
    | some idx0 =>
      have h1 : ∀ idx0 : Fin 13, ((List.finRange 13).map (fun idx => if (some idx0 == some idx) then 1 else 0)).sum = 1 := by decide
      exact Nat.le_of_eq (h1 idx0)
  omega

private theorem colCost_bound_of_tree {u' : Fin 5 → Fin 4 → F3}
    (hrows : ∀ r : Fin 15, rowRHS r ≤ ((List.finRange 5).filter (fun t => termHitRow r (u' t))).length)
    (eq0 ge1 : List (Fin 13)) (t : H1BTree)
    (hnd : ge1.Nodup)
    (heq0 : ∀ v ∈ eq0, ∀ i : Fin 5, h1TermCol (u' i) ≠ some v)
    (hge1 : ∀ v ∈ ge1, ∃ i : Fin 5, h1TermCol (u' i) = some v)
    (hok : checkH1Tree 5 eq0 ge1 t = true) : False := by
  induction t generalizing eq0 ge1 with
  | branch v l r ih_l ih_r =>
    simp only [checkH1Tree, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨hnotmem, hokl⟩, hokr⟩ := hok
    have hvnot : v ∉ ge1 := fun hm => absurd (List.contains_iff_mem.mpr hm) (by rw [hnotmem]; decide)
    by_cases hv : ∃ i : Fin 5, h1TermCol (u' i) = some v
    · exact ih_r eq0 (v :: ge1) (List.nodup_cons.mpr ⟨hvnot, hnd⟩) heq0
        (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hv; exact hge1 w hw)
        hokr
    · exact ih_l (v :: eq0) ge1 hnd
        (fun w hw i hi => by rcases List.mem_cons.mp hw with rfl | hw; exact hv ⟨i, hi⟩; exact heq0 w hw i hi)
        hge1 hokl
  | leaf lim mults =>
    simp only [checkH1Tree, checkH1Leaf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hcol, hcol_ge1⟩, hlt⟩ := hok
    have hsum_rhs : sumRHS mults ≤ (mults.map (fun (r, w) => w * ((List.finRange 5).filter (fun t => termHitRow r (u' t))).length)).sum := by
      rw [sumRHS_eq_sum]
      apply list_sum_map_le
      intro ⟨r, w⟩ _
      exact Nat.mul_le_mul_left w (hrows r)
    let cnt : Fin 13 → Nat := fun idx => ((List.finRange 5).filter (fun t => h1TermCol (u' t) == some idx)).length
    have hrow_term : (mults.map (fun (r, w) => w * ((List.finRange 5).filter (fun t => termHitRow r (u' t))).length)).sum ≤
        ((List.finRange 13).map (fun idx => cnt idx * colCost mults idx)).sum := by
      have step1 : (mults.map (fun (r, w) => w * ((List.finRange 5).filter (fun t => termHitRow r (u' t))).length)).sum ≤
          (mults.map (fun (r, w) => w * ((List.finRange 5).map (fun t =>
            match h1TermCol (u' t) with | none => 0 | some idx => rowHitCol r idx)).sum)).sum := by
        apply list_sum_map_le; intro ⟨r, w⟩ _
        apply Nat.mul_le_mul_left
        rw [filter_len_eq_sum]
        apply list_sum_map_le; intro t _
        exact termHitRow_le_col r (u' t)
      have step2 : (mults.map (fun (r, w) => w * ((List.finRange 5).map (fun t =>
            match h1TermCol (u' t) with | none => 0 | some idx => rowHitCol r idx)).sum)).sum =
          ((List.finRange 5).map (fun t =>
            match h1TermCol (u' t) with | none => 0 | some idx => colCost mults idx)).sum := by
        have hmul : ∀ (r : Fin 15) (w : Nat),
            w * ((List.finRange 5).map (fun t => match h1TermCol (u' t) with | none => 0 | some idx => rowHitCol r idx)).sum =
            ((List.finRange 5).map (fun t => w * match h1TermCol (u' t) with | none => 0 | some idx => rowHitCol r idx)).sum := by
          intro r w
          induction (List.finRange 5) with
          | nil => simp
          | cons t ts ih => simp [List.map_cons, List.sum_cons, Nat.mul_add, ih]
        simp only [hmul]
        rw [sum_map_comm]
        apply congrArg List.sum
        apply List.map_congr_left
        intro t _
        cases hcol_t : h1TermCol (u' t) with
        | none =>
          have hz : ∀ (l : List (Fin 15 × Nat)), (l.map (fun (rw : Fin 15 × Nat) => rw.2 * 0)).sum = 0 := by
            intro l; induction l with | nil => rfl | cons x l ih => simp only [List.map_cons, List.sum_cons]; rw [Nat.mul_zero, Nat.zero_add, ih]
          exact hz mults
        | some idx =>
          dsimp only
          rw [colCost_eq_sum]
      have step3 : ((List.finRange 5).map (fun t =>
            match h1TermCol (u' t) with | none => 0 | some idx => colCost mults idx)).sum =
          ((List.finRange 13).map (fun idx => cnt idx * colCost mults idx)).sum := by
        have hexp : ∀ t : Fin 5,
            (match h1TermCol (u' t) with | none => 0 | some idx => colCost mults idx) =
            ((List.finRange 13).map (fun idx => (if h1TermCol (u' t) == some idx then 1 else 0) * colCost mults idx)).sum := by
          intro t
          cases hcol_t : h1TermCol (u' t) with
          | none =>
            have hnone : ∀ idx : Fin 13, (if (none == some idx) then 1 else 0) = 0 := fun _ => rfl
            have h0 : ((List.finRange 13).map (fun idx => (if (none == some idx) then 1 else 0) * colCost mults idx)).sum = 0 := by
              simp only [hnone, Nat.zero_mul]
              clear hcol_t; induction (List.finRange 13) with | nil => rfl | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]
            exact h0.symm
          | some idx0 =>
            have h1 : ∀ idx, (if (some idx0 == some idx) then 1 else 0) * colCost mults idx =
                if idx = idx0 then colCost mults idx0 else 0 := by
              intro idx; by_cases h : idx = idx0
              · subst h; simp
              · have hne : (some idx0 == some idx) = false := beq_false_of_ne (fun e => h (Option.some.inj e).symm)
                simp [hne, h]
            have hsum_gen : ∀ (ls : List (Fin 13)), ls.Nodup → idx0 ∈ ls →
                (ls.map (fun idx => if idx = idx0 then colCost mults idx0 else 0)).sum = colCost mults idx0 := by
              intro ls hnd_ls hmem_ls
              induction ls with
              | nil => contradiction
              | cons a l ih_ls =>
                rw [List.nodup_cons] at hnd_ls
                simp only [List.map_cons, List.sum_cons]
                by_cases ha : a = idx0
                · subst ha
                  have hz : (l.map (fun idx => if idx = a then colCost mults a else 0)).sum = 0 := by
                    have := hnd_ls.1
                    clear hnd_ls hmem_ls ih_ls
                    induction l with
                    | nil => rfl
                    | cons b l ih2 =>
                      have hba : b ≠ a := fun e => this (by simp [e])
                      have hif : (if b = a then colCost mults a else 0) = 0 := by simp [hba]
                      simp only [List.map_cons, List.sum_cons, hif, ih2 (fun hb => this (by simp [hb]))]
                  simp [hz]
                · have hm : idx0 ∈ l := by rcases List.mem_cons.mp hmem_ls with rfl | hm; exact absurd rfl ha; exact hm
                  simp [ha, ih_ls hnd_ls.2 hm]
            have hsum1 := hsum_gen (List.finRange 13) (List.nodup_finRange 13) (List.mem_finRange idx0)
            rw [List.map_congr_left (fun idx _ => h1 idx), hsum1]
        rw [List.map_congr_left (fun t _ => hexp t), sum_map_comm]
        apply congrArg List.sum
        apply List.map_congr_left
        intro idx _
        simp only [cnt, filter_len_eq_sum]
        clear hexp
        induction (List.finRange 5) with
        | nil => simp
        | cons t ts ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
      omega
    -- Now combine cnt * colCost + drop <= 5 * lim!
    let drop : Fin 13 → Nat := fun idx => if idx ∈ ge1 then lim - colCost mults idx else 0
    have hdrop_le : ge1.foldl (fun acc idx => acc + (lim - colCost mults idx)) 0 ≤
        ((List.finRange 13).map drop).sum := by
      rw [ge1_drop_eq_sum]
      clear hsum_rhs hrow_term hlt hcol hcol_ge1 hge1 heq0 hrows
      have hsub : ge1 ⊆ List.finRange 13 := fun x _ => List.mem_finRange x
      -- Every element of Nodup ge1 appears in Fin 13!
      have hex : ∀ (l : List (Fin 13)), l.Nodup →
          (l.map (fun idx => lim - colCost mults idx)).sum ≤
          ((List.finRange 13).map (fun idx => if idx ∈ l then lim - colCost mults idx else 0)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.nodup_cons] at hl
          have ih' := ih hl.2
          have hmem : a ∈ List.finRange 13 := List.mem_finRange a
          have hstep : ∀ (xs : List (Fin 13)), xs.Nodup → a ∈ xs →
              (xs.map (fun idx => if idx ∈ a :: l then lim - colCost mults idx else 0)).sum =
              (lim - colCost mults a) + (xs.map (fun idx => if idx ∈ l then lim - colCost mults idx else 0)).sum := by
            intro xs hxs hax
            induction xs with
            | nil => contradiction
            | cons x xs ihxs =>
              rw [List.nodup_cons] at hxs
              simp only [List.map_cons, List.sum_cons]
              by_cases hxa : x = a
              · subst hxa
                have ha_not_xs : x ∉ xs := hxs.1
                have heq_xs : xs.map (fun idx => if idx ∈ x :: l then lim - colCost mults idx else 0) =
                    xs.map (fun idx => if idx ∈ l then lim - colCost mults idx else 0) := by
                  apply List.map_congr_left
                  intro idx hidx
                  have hne : idx ≠ x := fun e => ha_not_xs (by simpa [e] using hidx)
                  simp [hne]
                rw [heq_xs]; simp [hl.1]
              · have hax2 : a ∈ xs := by rcases List.mem_cons.mp hax with rfl | h; exact absurd rfl hxa; exact h
                have hif : (if x ∈ a :: l then lim - colCost mults x else 0) = (if x ∈ l then lim - colCost mults x else 0) := by simp [hxa]
                rw [hif, ihxs hxs.2 hax2]; omega
          rw [List.map_cons, List.sum_cons, hstep (List.finRange 13) (List.nodup_finRange 13) hmem]
          omega
      exact hex ge1 hnd
    have hcomb : ((List.finRange 13).map (fun idx => cnt idx * colCost mults idx)).sum + ((List.finRange 13).map drop).sum ≤
        5 * lim := by
      have h13 : ((List.finRange 13).map (fun idx => cnt idx * colCost mults idx)).sum + ((List.finRange 13).map drop).sum =
          ((List.finRange 13).map (fun idx => cnt idx * colCost mults idx + drop idx)).sum := by
        clear hsum_rhs hrow_term hdrop_le
        induction (List.finRange 13) with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega
      rw [h13]
      have hle_cnt : ((List.finRange 13).map (fun idx => cnt idx * colCost mults idx + drop idx)).sum ≤
          ((List.finRange 13).map (fun idx => cnt idx * lim)).sum := by
        apply list_sum_map_le
        intro idx _
        by_cases hge : idx ∈ ge1
        · have h1le : 1 ≤ cnt idx := by
            obtain ⟨i, hi⟩ := hge1 idx hge
            have hmem : i ∈ (List.finRange 5).filter (fun t => h1TermCol (u' t) == some idx) := by
              simp [List.mem_filter, List.mem_finRange, hi]
            exact List.length_pos_of_mem hmem
          have hclim : colCost mults idx ≤ lim := hcol_ge1 idx hge
          have hdropv : drop idx = lim - colCost mults idx := by simp [drop, hge]
          rw [hdropv]
          have hc : cnt idx * colCost mults idx + (lim - colCost mults idx) =
              (cnt idx - 1) * colCost mults idx + lim := by
            cases hc : cnt idx with
            | zero => omega
            | succ k => simp [Nat.succ_mul]; omega
          rw [hc]
          have hmul : (cnt idx - 1) * colCost mults idx ≤ (cnt idx - 1) * lim :=
            Nat.mul_le_mul_left _ hclim
          have hcnt : (cnt idx - 1) * lim + lim = cnt idx * lim := by
            cases hc : cnt idx with
            | zero => omega
            | succ k => simp [Nat.succ_mul]
          omega
        · have hdrop0 : drop idx = 0 := by simp [drop, hge]
          rw [hdrop0, Nat.add_zero]
          by_cases he : idx ∈ eq0
          · have hcnt0 : cnt idx = 0 := by
              suffices h : (List.finRange 5).filter (fun t => h1TermCol (u' t) == some idx) = [] by simp [cnt, h]
              rw [List.filter_eq_nil_iff]
              intro i _ heq
              exact heq0 idx he i (Option.some.inj (beq_iff_eq.mp heq))
            simp [hcnt0]
          · have hcontain : eq0.contains idx = false := by
              cases hc : eq0.contains idx
              · rfl
              · exact absurd (List.contains_iff_mem.mp hc) he
            have hclim : colCost mults idx ≤ lim := by
              rcases hcol idx (List.mem_finRange idx) with hmem | hle
              · exact absurd (List.contains_iff_mem.mp hmem) he
              · exact hle
            exact Nat.mul_le_mul_left _ hclim
      have hmul_sum : ((List.finRange 13).map (fun idx => cnt idx * lim)).sum =
          ((List.finRange 13).map cnt).sum * lim := by
        clear hle_cnt h13
        induction (List.finRange 13) with
        | nil => simp
        | cons x xs ih => simp [List.map_cons, List.sum_cons, ih, Nat.add_mul]
      have h5cnt : ((List.finRange 13).map cnt).sum ≤ 5 := fin13_sum_cnt u'
      exact Nat.le_trans hle_cnt (by rw [hmul_sum]; exact Nat.mul_le_mul_right lim h5cnt)
    omega



private theorem kill_on_H1 {u v w : Fin 6 → Fin 4 → F3}
    (h : IsScheme3F3 (MatMulF3 2 2 2) 6 u v w)
    (hu0 : u 0 = e00F3) : False := by
  let u' : Fin 5 → Fin 4 → F3 := fun t => u ⟨t.val + 1, by omega⟩
  let v' : Fin 5 → Fin 4 → F3 := fun t => v ⟨t.val + 1, by omega⟩
  let w' : Fin 5 → Fin 4 → F3 := fun t => w ⟨t.val + 1, by omega⟩
  have hsub : ∀ a : Fin 4 → F3, dotF3 e00F3 a = f3Zero →
      ∀ b k, sliceF3 (MatMulF3 2 2 2) a b k =
        sumF3 (List.finRange 5) (fun t => f3Mul (f3Mul (dotF3 (u' t) a) (dotF3 (v' t) b)) (w' t k)) := by
    intro a ha b k
    rw [sliceF3_scheme h]
    have h6 : List.finRange 6 = (0 : Fin 6) :: (List.finRange 5).map (fun t => ⟨t.val + 1, by omega⟩) := by decide
    rw [h6, sumF3, hu0, ha, f3Mul_zero_left, f3Mul_zero_left, f3Add_zero_left]
    clear h6 ha
    induction (List.finRange 5) with
    | nil => rfl
    | cons t ts ih => simp [sumF3, u', v', w', ih]
  have hpt_z : ∀ idx : Fin 13, dotF3 e00F3 (h1Pt idx) = f3Zero := by decide
  have h1d : ∀ {d : Nat} (idx : Fin 13) (picks : Fin d → Fin 4) (R : Fin d → Fin 4 → F3),
      (∀ l l' : Fin d,
        sumF3 (List.finRange 4) (fun k => f3Mul (sliceF3 (MatMulF3 2 2 2) (h1Pt idx) (basisVecF3 4 (picks l)) k) (R l' k)) =
        if l = l' then f3One else f3Zero) →
      d ≤ (activeF3 u' (h1Pt idx)).length := by
    intro d idx picks R hinv
    let N : Fin d → Fin 5 → F3 := fun l t => f3Mul (dotF3 (u' t) (h1Pt idx)) (dotF3 (v' t) (basisVecF3 4 (picks l)))
    let Y : Fin d → Fin 4 → F3 := fun l k => sliceF3 (MatMulF3 2 2 2) (h1Pt idx) (basisVecF3 4 (picks l)) k
    refine rank_le_F3 (activeF3 u' (h1Pt idx)) w' N Y ?_ (indep_of_right_inv_F3 Y R hinv)
    intro l k
    dsimp only [Y]
    rw [hsub (h1Pt idx) (hpt_z idx) (basisVecF3 4 (picks l)) k, activeF3]
    apply sumF3_filter_nz
    intro t _ hz
    have hdot := f3_eq_zero_of_bne_false _ hz
    rw [hdot, f3Mul_zero_left, f3Mul_zero_left]
  have hrows : ∀ r : Fin 15, rowRHS r ≤ ((List.finRange 5).filter (fun t => termHitRow r (u' t))).length := by
    intro r
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨
                       r.val = 7 ∨ r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨
                       r.val = 13 ∨ r.val = 14) with
      h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14
    · have hr : r = ⟨0, by decide⟩ := Fin.ext h0; rw [hr]; exact h1d _ h1_picks0 h1_R0 h1_inv0
    · have hr : r = ⟨1, by decide⟩ := Fin.ext h1; rw [hr]; exact h1d _ h1_picks1 h1_R1 h1_inv1
    · have hr : r = ⟨2, by decide⟩ := Fin.ext h2; rw [hr]; exact h1d _ h1_picks2 h1_R2 h1_inv2
    · have hr : r = ⟨3, by decide⟩ := Fin.ext h3; rw [hr]; exact h1d _ h1_picks3 h1_R3 h1_inv3
    · have hr : r = ⟨4, by decide⟩ := Fin.ext h4; rw [hr]; exact h1d _ h1_picks4 h1_R4 h1_inv4
    · have hr : r = ⟨5, by decide⟩ := Fin.ext h5; rw [hr]; exact h1d _ h1_picks5 h1_R5 h1_inv5
    · have hr : r = ⟨6, by decide⟩ := Fin.ext h6; rw [hr]; exact h1d _ h1_picks6 h1_R6 h1_inv6
    · have hr : r = ⟨7, by decide⟩ := Fin.ext h7; rw [hr]; exact h1d _ h1_picks7 h1_R7 h1_inv7
    · have hr : r = ⟨8, by decide⟩ := Fin.ext h8; rw [hr]; exact h1d _ h1_picks8 h1_R8 h1_inv8
    · have hr : r = ⟨9, by decide⟩ := Fin.ext h9; rw [hr]; exact h1d _ h1_picks9 h1_R9 h1_inv9
    · have hr : r = ⟨10, by decide⟩ := Fin.ext h10; rw [hr]; exact h1d _ h1_picks10 h1_R10 h1_inv10
    · have hr : r = ⟨11, by decide⟩ := Fin.ext h11; rw [hr]; exact h1d _ h1_picks11 h1_R11 h1_inv11
    · have hr : r = ⟨12, by decide⟩ := Fin.ext h12; rw [hr]; exact h1d _ h1_picks12 h1_R12 h1_inv12
    · have hr : r = ⟨13, by decide⟩ := Fin.ext h13; rw [hr]
      have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
      have hdot_basis : ∀ (x : Fin 4 → F3) (j : Fin 4), dotF3 x (basisVecF3 4 j) = x j := by
        intro x j
        unfold dotF3
        rw [hfr4]
        simp only [sumF3, basisVecF3]
        match j with
        | ⟨0, _⟩ =>
          change f3Add (f3Mul (x 0) f3One) (f3Add (f3Mul (x 1) f3Zero) (f3Add (f3Mul (x 2) f3Zero) (f3Add (f3Mul (x 3) f3Zero) f3Zero))) = x 0
          simp only [f3Mul_one_right, f3Mul_zero_right, f3Add_zero_right]
        | ⟨1, _⟩ =>
          change f3Add (f3Mul (x 0) f3Zero) (f3Add (f3Mul (x 1) f3One) (f3Add (f3Mul (x 2) f3Zero) (f3Add (f3Mul (x 3) f3Zero) f3Zero))) = x 1
          simp only [f3Mul_one_right, f3Mul_zero_right, f3Add_zero_right, f3Add_zero_left]
        | ⟨2, _⟩ =>
          change f3Add (f3Mul (x 0) f3Zero) (f3Add (f3Mul (x 1) f3Zero) (f3Add (f3Mul (x 2) f3One) (f3Add (f3Mul (x 3) f3Zero) f3Zero))) = x 2
          simp only [f3Mul_one_right, f3Mul_zero_right, f3Add_zero_right, f3Add_zero_left]
        | ⟨3, _⟩ =>
          change f3Add (f3Mul (x 0) f3Zero) (f3Add (f3Mul (x 1) f3Zero) (f3Add (f3Mul (x 2) f3Zero) (f3Add (f3Mul (x 3) f3One) f3Zero))) = x 3
          simp only [f3Mul_one_right, f3Mul_zero_right, f3Add_zero_right, f3Add_zero_left]
      change 4 ≤ ((List.finRange 5).filter (fun t => termHitRow ⟨13, by decide⟩ (u' t))).length
      let N : Fin 4 → Fin 5 → F3 := fun l t => f3Mul (dotF3 (u' t) (h1_row13_a l)) (dotF3 (w' t) (basisVecF3 4 (h1_row13_c l)))
      let Y : Fin 4 → Fin 4 → F3 := fun l j => sliceF3 (MatMulF3 2 2 2) (h1_row13_a l) (basisVecF3 4 j) (h1_row13_c l)
      refine rank_le_F3 (active2F3 u' (h1Pt ⟨0, by decide⟩) (h1Pt ⟨1, by decide⟩)) v' N Y ?_ (indep_of_right_inv_F3 Y h1_row13_R h1_row13_inv)
      intro l j
      dsimp only [Y]
      have haz : dotF3 e00F3 (h1_row13_a l) = f3Zero := by
        unfold h1_row13_a; split <;> exact hpt_z _
      rw [hsub (h1_row13_a l) haz (basisVecF3 4 j) (h1_row13_c l)]
      have hswap_t : sumF3 (List.finRange 5) (fun t => f3Mul (f3Mul (dotF3 (u' t) (h1_row13_a l)) (dotF3 (v' t) (basisVecF3 4 j))) (w' t (h1_row13_c l))) =
                     sumF3 (List.finRange 5) (fun t => f3Mul (N l t) (v' t j)) := by
        apply sumF3_congr; intro t _
        simp only [N, hdot_basis]
        rw [f3Mul_assoc, f3Mul_comm (v' t j) (w' t (h1_row13_c l)), ← f3Mul_assoc]
      rw [hswap_t, active2F3]
      apply sumF3_filter_nz
      intro t _ hz
      have hdot : dotF3 (u' t) (h1_row13_a l) = f3Zero := by
        unfold h1_row13_a at hz ⊢
        simp only [Bool.or_eq_false_iff] at hz
        split
        · exact f3_eq_zero_of_bne_false _ hz.1
        · exact f3_eq_zero_of_bne_false _ hz.2
      simp only [N, hdot, f3Mul_zero_left]
    · have hr : r = ⟨14, by decide⟩ := Fin.ext h14; rw [hr]
      change 4 ≤ ((List.finRange 5).filter (fun t => termHitRow ⟨14, by decide⟩ (u' t))).length
      let N : Fin 4 → Fin 5 → F3 := fun l t => f3Mul (dotF3 (u' t) (h1_row14_a l)) (dotF3 (v' t) (basisVecF3 4 (h1_row14_b l)))
      let Y : Fin 4 → Fin 4 → F3 := fun l k => sliceF3 (MatMulF3 2 2 2) (h1_row14_a l) (basisVecF3 4 (h1_row14_b l)) k
      refine rank_le_F3 (active2F3 u' (h1Pt ⟨0, by decide⟩) (h1Pt ⟨4, by decide⟩)) w' N Y ?_ (indep_of_right_inv_F3 Y h1_row14_R h1_row14_inv)
      intro l k
      dsimp only [Y]
      have haz : dotF3 e00F3 (h1_row14_a l) = f3Zero := by
        unfold h1_row14_a; split <;> exact hpt_z _
      rw [hsub (h1_row14_a l) haz (basisVecF3 4 (h1_row14_b l)) k, active2F3]
      apply sumF3_filter_nz
      intro t _ hz
      have hdot : dotF3 (u' t) (h1_row14_a l) = f3Zero := by
        unfold h1_row14_a at hz ⊢
        simp only [Bool.or_eq_false_iff] at hz
        split
        · exact f3_eq_zero_of_bne_false _ hz.1
        · exact f3_eq_zero_of_bne_false _ hz.2
      rw [hdot, f3Mul_zero_left, f3Mul_zero_left]
  exact colCost_bound_of_tree hrows [] [] h1Tree List.nodup_nil (fun _ h => by simp at h) (fun _ h => by simp at h) h1Tree_ok

theorem F3_MatMul222_no_scheme_6 :
    ∀ (u v w : Fin 6 → Fin 4 → F3), ¬ IsScheme3F3 (MatMulF3 2 2 2) 6 u v w := by
  intro u v w h
  by_cases hnz : ∃ i, u 0 i ≠ f3Zero
  · let gs := reducePath4 (u 0)
    have hred := IsScheme3F3_applyGens gs h
    have horb := reducePath4_ok (u 0) hnz
    rw [← applyGens_fst gs u v w 0] at horb
    rcases horb with he00 | hI2
    · exact kill_on_H1 hred he00
    · exact kill_on_H2 hred (Or.inl hI2)
  · have hz : u 0 = fun _ => f3Zero := by
      funext i
      exact Classical.byContradiction fun hne => hnz ⟨i, hne⟩
    exact kill_on_H2 h (Or.inr hz)

/-! ## Part III: Verified Upper-Bound Witnesses & 1-Bit / 1-Trit Bug-Injection Controls -/

def vecMask (codes : List Nat) {n : Nat} (t : Nat) (i : Fin n) : Bool :=
  (codes.getD t 0).testBit i.val

def pow3 : Nat → Nat
  | 0 => 1
  | k + 1 => 3 * pow3 k

def tritAt (code : Nat) (i : Nat) : F3 :=
  ⟨(code / pow3 i) % 3, Nat.mod_lt _ (by decide)⟩

def vecTrit (codes : List Nat) {n : Nat} (t : Nat) (i : Fin n) : F3 :=
  tritAt (codes.getD t 0) i.val

/-! ### MatMul222_r7: `⟨2,2,2⟩` over F_2 at rank 7 -/
private def u222_r7Mask : List Nat := [13,12,8,5,2,1,15]
private def v222_r7Mask : List Nat := [11,3,15,10,4,1,8]
private def w222_r7Mask : List Nat := [14,10,4,12,1,15,2]

def u222_r7 (t : Fin 7) (i : Fin 4) : Bool := vecMask u222_r7Mask t.val i
def v222_r7 (t : Fin 7) (j : Fin 4) : Bool := vecMask v222_r7Mask t.val j
def w222_r7 (t : Fin 7) (k : Fin 4) : Bool := vecMask w222_r7Mask t.val k

/-- Verified rank-7 upper-bound witness for `⟨2,2,2⟩` over F_2 (`schemes/tensors/MatMul_2x2x2_F2_r7.json`). -/
theorem MatMul222_r7_valid : IsScheme3 (MatMulF2 2 2 2) 7 u222_r7 v222_r7 w222_r7 := by
  unfold IsScheme3 MatMulF2 u222_r7 v222_r7 w222_r7 vecMask
  decide

/-- Existential upper bound: `rk_{F_2}(⟨2,2,2⟩) ≤ 7`. -/
theorem MatMul222_r7_exists :
    ∃ (u : Fin 7 → Fin 4 → Bool) (v : Fin 7 → Fin 4 → Bool) (w : Fin 7 → Fin 4 → Bool),
      IsScheme3 (MatMulF2 2 2 2) 7 u v w :=
  ⟨u222_r7, v222_r7, w222_r7, MatMul222_r7_valid⟩

def w222_r7Bad (t : Fin 7) (k : Fin 4) : Bool :=
  if t.val == 0 && k.val == 0 then !w222_r7 t k else w222_r7 t k

/-- Negative control: flipping 1 bit of `w222_r7[0][0]` destroys `IsScheme3 (MatMulF2 2 2 2) 7` at `(0, 0, 0)`. -/
theorem MatMul222_r7_corrupted_fails :
    ¬ IsScheme3 (MatMulF2 2 2 2) 7 u222_r7 v222_r7 w222_r7Bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  revert hce
  unfold MatMulF2 u222_r7 v222_r7 w222_r7Bad w222_r7 vecMask
  decide

/-! ### F3_MatMul222_r7: `⟨2,2,2⟩` over F_3 at rank 7 -/
private def u222F3_r7Code : List Nat := [57,30,19,1,31,70,7]
private def v222F3_r7Code : List Nat := [9,40,1,70,49,4,63]
private def w222F3_r7Code : List Nat := [44,40,45,50,26,27,57]

def u222F3_r7 (t : Fin 7) (i : Fin 4) : F3 := vecTrit u222F3_r7Code t.val i
def v222F3_r7 (t : Fin 7) (j : Fin 4) : F3 := vecTrit v222F3_r7Code t.val j
def w222F3_r7 (t : Fin 7) (k : Fin 4) : F3 := vecTrit w222F3_r7Code t.val k

/-- Verified rank-7 upper-bound witness for `⟨2,2,2⟩` over F_3 (`schemes/tensors/MatMul_2x2x2_F3_r7.json`). -/
theorem F3_MatMul222_r7_valid : IsScheme3F3 (MatMulF3 2 2 2) 7 u222F3_r7 v222F3_r7 w222F3_r7 := by
  unfold IsScheme3F3 MatMulF3 MatMulGen fieldOpsF3 u222F3_r7 v222F3_r7 w222F3_r7 vecTrit tritAt pow3
  decide

/-- Existential upper bound: `rk_{F_3}(⟨2,2,2⟩) ≤ 7`. -/
theorem F3_MatMul222_r7_exists :
    ∃ (u : Fin 7 → Fin 4 → F3) (v : Fin 7 → Fin 4 → F3) (w : Fin 7 → Fin 4 → F3),
      IsScheme3F3 (MatMulF3 2 2 2) 7 u v w :=
  ⟨u222F3_r7, v222F3_r7, w222F3_r7, F3_MatMul222_r7_valid⟩

def w222F3_r7Bad (t : Fin 7) (k : Fin 4) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (w222F3_r7 t k) f3One else w222F3_r7 t k

/-- Negative control: adding `1 mod 3` to `w222F3_r7[0][0]` destroys `IsScheme3F3 (MatMulF3 2 2 2) 7` at `(1, 2, 0)`. -/
theorem F3_MatMul222_r7_corrupted_fails :
    ¬ IsScheme3F3 (MatMulF3 2 2 2) 7 u222F3_r7 v222F3_r7 w222F3_r7Bad := by
  intro h
  have hce := h ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
  revert hce
  unfold MatMulF3 MatMulGen fieldOpsF3 u222F3_r7 v222F3_r7 w222F3_r7Bad w222F3_r7 vecTrit tritAt pow3
  decide

/-! ### MatMul223_r11: `⟨2,2,3⟩` over F_2 at rank 11 -/
private def u223_r11Mask : List Nat := [1,2,15,14,12,12,8,10,4,1,2]
private def v223_r11Mask : List Nat := [2,24,6,46,7,47,63,54,45,3,8]
private def w223_r11Mask : List Nat := [7,42,4,44,36,28,56,40,48,1,7]

def u223_r11 (t : Fin 11) (i : Fin 4) : Bool := vecMask u223_r11Mask t.val i
def v223_r11 (t : Fin 11) (j : Fin 6) : Bool := vecMask v223_r11Mask t.val j
def w223_r11 (t : Fin 11) (k : Fin 6) : Bool := vecMask w223_r11Mask t.val k

/-- Verified rank-11 upper-bound witness for `⟨2,2,3⟩` over F_2 (`schemes/tensors/MatMul_2x2x3_F2_r11.json`). -/
theorem MatMul223_r11_valid : IsScheme3 (MatMulF2 2 2 3) 11 u223_r11 v223_r11 w223_r11 := by
  unfold IsScheme3 MatMulF2 u223_r11 v223_r11 w223_r11 vecMask
  decide

/-- Existential upper bound: `rk_{F_2}(⟨2,2,3⟩) ≤ 11`. -/
theorem MatMul223_r11_exists :
    ∃ (u : Fin 11 → Fin 4 → Bool) (v : Fin 11 → Fin 6 → Bool) (w : Fin 11 → Fin 6 → Bool),
      IsScheme3 (MatMulF2 2 2 3) 11 u v w :=
  ⟨u223_r11, v223_r11, w223_r11, MatMul223_r11_valid⟩

def w223_r11Bad (t : Fin 11) (k : Fin 6) : Bool :=
  if t.val == 0 && k.val == 0 then !w223_r11 t k else w223_r11 t k

/-- Negative control: flipping 1 bit of `w223_r11[0][0]` destroys `IsScheme3 (MatMulF2 2 2 3) 11` at `(0, 1, 0)`. -/
theorem MatMul223_r11_corrupted_fails :
    ¬ IsScheme3 (MatMulF2 2 2 3) 11 u223_r11 v223_r11 w223_r11Bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
  revert hce
  unfold MatMulF2 u223_r11 v223_r11 w223_r11Bad w223_r11 vecMask
  decide

/-! ### MatMul224_r14: `⟨2,2,4⟩` over F_2 at rank 14 -/
private def u224_r14Mask : List Nat := [1,15,8,1,15,3,11,4,10,10,8,4,3,11]
private def v224_r14Mask : List Nat := [68,7,224,102,11,64,103,14,204,187,240,15,96,75]
private def w224_r14Mask : List Nat := [14,160,153,3,96,102,169,48,9,1,17,208,170,104]

def u224_r14 (t : Fin 14) (i : Fin 4) : Bool := vecMask u224_r14Mask t.val i
def v224_r14 (t : Fin 14) (j : Fin 8) : Bool := vecMask v224_r14Mask t.val j
def w224_r14 (t : Fin 14) (k : Fin 8) : Bool := vecMask w224_r14Mask t.val k

/-- Verified rank-14 upper-bound witness for `⟨2,2,4⟩` over F_2 (`schemes/tensors/MatMul_2x2x4_F2_r14.json`). -/
theorem MatMul224_r14_valid : IsScheme3 (MatMulF2 2 2 4) 14 u224_r14 v224_r14 w224_r14 := by
  unfold IsScheme3 MatMulF2 u224_r14 v224_r14 w224_r14 vecMask
  decide

/-- Existential upper bound: `rk_{F_2}(⟨2,2,4⟩) ≤ 14`. -/
theorem MatMul224_r14_exists :
    ∃ (u : Fin 14 → Fin 4 → Bool) (v : Fin 14 → Fin 8 → Bool) (w : Fin 14 → Fin 8 → Bool),
      IsScheme3 (MatMulF2 2 2 4) 14 u v w :=
  ⟨u224_r14, v224_r14, w224_r14, MatMul224_r14_valid⟩

def w224_r14Bad (t : Fin 14) (k : Fin 8) : Bool :=
  if t.val == 0 && k.val == 0 then !w224_r14 t k else w224_r14 t k

/-- Negative control: flipping 1 bit of `w224_r14[0][0]` destroys `IsScheme3 (MatMulF2 2 2 4) 14` at `(0, 2, 0)`. -/
theorem MatMul224_r14_corrupted_fails :
    ¬ IsScheme3 (MatMulF2 2 2 4) 14 u224_r14 v224_r14 w224_r14Bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
  revert hce
  unfold MatMulF2 u224_r14 v224_r14 w224_r14Bad w224_r14 vecMask
  decide

/-! ### MatMul233_r15: `⟨2,3,3⟩` over F_2 at rank 15 -/
private def u233_r15Mask : List Nat := [36,45,54,6,47,38,3,24,63,46,7,2,39,40,16]
private def v233_r15Mask : List Nat := [154,354,349,192,356,219,66,325,357,326,64,210,65,320,365]
private def w233_r15Mask : List Nat := [1,4,16,18,60,17,6,48,56,20,63,3,57,36,24]

def u233_r15 (t : Fin 15) (i : Fin 6) : Bool := vecMask u233_r15Mask t.val i
def v233_r15 (t : Fin 15) (j : Fin 9) : Bool := vecMask v233_r15Mask t.val j
def w233_r15 (t : Fin 15) (k : Fin 6) : Bool := vecMask w233_r15Mask t.val k

/-- Verified rank-15 upper-bound witness for `⟨2,3,3⟩` over F_2 (`schemes/tensors/MatMul_2x3x3_F2_r15.json`). -/
theorem MatMul233_r15_valid : IsScheme3 (MatMulF2 2 3 3) 15 u233_r15 v233_r15 w233_r15 := by
  unfold IsScheme3 MatMulF2 u233_r15 v233_r15 w233_r15 vecMask
  decide

/-- Existential upper bound: `rk_{F_2}(⟨2,3,3⟩) ≤ 15`. -/
theorem MatMul233_r15_exists :
    ∃ (u : Fin 15 → Fin 6 → Bool) (v : Fin 15 → Fin 9 → Bool) (w : Fin 15 → Fin 6 → Bool),
      IsScheme3 (MatMulF2 2 3 3) 15 u v w :=
  ⟨u233_r15, v233_r15, w233_r15, MatMul233_r15_valid⟩

def w233_r15Bad (t : Fin 15) (k : Fin 6) : Bool :=
  if t.val == 0 && k.val == 0 then !w233_r15 t k else w233_r15 t k

/-- Negative control: flipping 1 bit of `w233_r15[0][0]` destroys `IsScheme3 (MatMulF2 2 3 3) 15` at `(2, 1, 0)`. -/
theorem MatMul233_r15_corrupted_fails :
    ¬ IsScheme3 (MatMulF2 2 3 3) 15 u233_r15 v233_r15 w233_r15Bad := by
  intro h
  have hce := h ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
  revert hce
  unfold MatMulF2 u233_r15 v233_r15 w233_r15Bad w233_r15 vecMask
  decide

/-! ### MatMul333_r23: `⟨3,3,3⟩` over F_2 at rank 23 -/
private def u333_r23Mask : List Nat := [260,260,448,504,256,32,322,24,104,7,31,47,40,72,258,360,25,88,130,472,63,325,2]
private def v333_r23Mask : List Nat := [390,325,48,16,288,422,53,4,166,5,69,9,54,130,101,144,65,36,24,32,73,3,72]
private def w333_r23Mask : List Nat := [2,6,208,16,260,32,66,511,178,11,15,8,146,48,70,130,7,496,64,464,8,2,65]

def u333_r23 (t : Fin 23) (i : Fin 9) : Bool := vecMask u333_r23Mask t.val i
def v333_r23 (t : Fin 23) (j : Fin 9) : Bool := vecMask v333_r23Mask t.val j
def w333_r23 (t : Fin 23) (k : Fin 9) : Bool := vecMask w333_r23Mask t.val k

/-- Verified rank-23 upper-bound witness for `⟨3,3,3⟩` over F_2 (`schemes/tensors/MatMul_3x3x3_F2_r23.json`). -/
theorem MatMul333_r23_valid : IsScheme3 (MatMulF2 3 3 3) 23 u333_r23 v333_r23 w333_r23 := by
  unfold IsScheme3 MatMulF2 u333_r23 v333_r23 w333_r23 vecMask
  decide

/-- Existential upper bound: `rk_{F_2}(⟨3,3,3⟩) ≤ 23`. -/
theorem MatMul333_r23_exists :
    ∃ (u : Fin 23 → Fin 9 → Bool) (v : Fin 23 → Fin 9 → Bool) (w : Fin 23 → Fin 9 → Bool),
      IsScheme3 (MatMulF2 3 3 3) 23 u v w :=
  ⟨u333_r23, v333_r23, w333_r23, MatMul333_r23_valid⟩

def w333_r23Bad (t : Fin 23) (k : Fin 9) : Bool :=
  if t.val == 0 && k.val == 0 then !w333_r23 t k else w333_r23 t k

/-- Negative control: flipping 1 bit of `w333_r23[0][0]` destroys `IsScheme3 (MatMulF2 3 3 3) 23` at `(2, 1, 0)`. -/
theorem MatMul333_r23_corrupted_fails :
    ¬ IsScheme3 (MatMulF2 3 3 3) 23 u333_r23 v333_r23 w333_r23Bad := by
  intro h
  have hce := h ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
  revert hce
  unfold MatMulF2 u333_r23 v333_r23 w333_r23Bad w333_r23 vecMask
  decide

/-! ### F3_MatMul333_r23: `⟨3,3,3⟩` over F_3 at rank 23 -/
private def u333F3_r23Code : List Nat := [2920,757,15876,6295,6403,15330,675,12096,1162,10750,5944,6538,5299,9724,730,13374,3841,865,8994,270,16492,6804,189]
private def v333F3_r23Code : List Nat := [7560,448,252,8551,484,2187,4458,9,11664,316,700,8038,12096,15139,15130,18225,403,9831,4690,84,11664,6804,4539]
private def w333F3_r23Code : List Nat := [5840,7850,7310,14159,9285,8,12308,7310,7840,2924,13428,8551,4380,1467,14850,11,2193,12230,4396,3032,10,8030,165]

def u333F3_r23 (t : Fin 23) (i : Fin 9) : F3 := vecTrit u333F3_r23Code t.val i
def v333F3_r23 (t : Fin 23) (j : Fin 9) : F3 := vecTrit v333F3_r23Code t.val j
def w333F3_r23 (t : Fin 23) (k : Fin 9) : F3 := vecTrit w333F3_r23Code t.val k

/-- Verified rank-23 upper-bound witness for `⟨3,3,3⟩` over F_3 (`schemes/tensors/MatMul_3x3x3_F3_r23.json`). -/
theorem F3_MatMul333_r23_valid : IsScheme3F3 (MatMulF3 3 3 3) 23 u333F3_r23 v333F3_r23 w333F3_r23 := by
  unfold IsScheme3F3 MatMulF3 MatMulGen fieldOpsF3 u333F3_r23 v333F3_r23 w333F3_r23 vecTrit tritAt pow3
  decide

/-- Existential upper bound: `rk_{F_3}(⟨3,3,3⟩) ≤ 23`. -/
theorem F3_MatMul333_r23_exists :
    ∃ (u : Fin 23 → Fin 9 → F3) (v : Fin 23 → Fin 9 → F3) (w : Fin 23 → Fin 9 → F3),
      IsScheme3F3 (MatMulF3 3 3 3) 23 u v w :=
  ⟨u333F3_r23, v333F3_r23, w333F3_r23, F3_MatMul333_r23_valid⟩

def w333F3_r23Bad (t : Fin 23) (k : Fin 9) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (w333F3_r23 t k) f3One else w333F3_r23 t k

/-- Negative control: adding `1 mod 3` to `w333F3_r23[0][0]` destroys `IsScheme3F3 (MatMulF3 3 3 3) 23` at `(0, 3, 0)`. -/
theorem F3_MatMul333_r23_corrupted_fails :
    ¬ IsScheme3F3 (MatMulF3 3 3 3) 23 u333F3_r23 v333F3_r23 w333F3_r23Bad := by
  intro h
  have hce := h ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩
  revert hce
  unfold MatMulF3 MatMulGen fieldOpsF3 u333F3_r23 v333F3_r23 w333F3_r23Bad w333F3_r23 vecTrit tritAt pow3
  decide

/-! ## Part IV: Combined Exact Rank Theorems -/

/-- Exact rank over F_2: `rk_{F_2}(⟨2,2,2⟩) = 7` (Strassen). -/
theorem MatMul222_exact_rank_7 :
    (∀ (u v w : Fin 6 → Fin 4 → Bool), ¬ IsScheme3 (MatMulF2 2 2 2) 6 u v w) ∧
    (∃ (u v w : Fin 7 → Fin 4 → Bool), IsScheme3 (MatMulF2 2 2 2) 7 u v w) :=
  ⟨MatMul222_no_scheme_6, MatMul222_r7_exists⟩

/-- Exact rank over F_3: `rk_{F_3}(⟨2,2,2⟩) = 7` (Strassen). -/
theorem F3_MatMul222_exact_rank_7 :
    (∀ (u v w : Fin 6 → Fin 4 → F3), ¬ IsScheme3F3 (MatMulF3 2 2 2) 6 u v w) ∧
    (∃ (u v w : Fin 7 → Fin 4 → F3), IsScheme3F3 (MatMulF3 2 2 2) 7 u v w) :=
  ⟨F3_MatMul222_no_scheme_6, F3_MatMul222_r7_exists⟩

/-- Exact rank over F_2: `rk_{F_2}(⟨2,2,3⟩) = 11`. -/
theorem MatMul223_exact_rank_11 :
    (∀ (u : Fin 10 → Fin 4 → Bool) (v w : Fin 10 → Fin 6 → Bool), ¬ IsScheme3 (MatMulF2 2 2 3) 10 u v w) ∧
    (∃ (u : Fin 11 → Fin 4 → Bool) (v w : Fin 11 → Fin 6 → Bool), IsScheme3 (MatMulF2 2 2 3) 11 u v w) :=
  ⟨MatMul223_no_scheme_10, MatMul223_r11_exists⟩

/-- Exact rank over F_2: `rk_{F_2}(⟨2,2,4⟩) = 14`. -/
theorem MatMul224_exact_rank_14 :
    (∀ (u : Fin 13 → Fin 4 → Bool) (v w : Fin 13 → Fin 8 → Bool), ¬ IsScheme3 (MatMulF2 2 2 4) 13 u v w) ∧
    (∃ (u : Fin 14 → Fin 4 → Bool) (v w : Fin 14 → Fin 8 → Bool), IsScheme3 (MatMulF2 2 2 4) 14 u v w) :=
  ⟨MatMul224_no_scheme_13, MatMul224_r14_exists⟩

end MatMulKernel

#print axioms MatMulKernel.MatMul22_f2_lower_bound
#print axioms MatMulKernel.MatMul222_exact_rank_7
#print axioms MatMulKernel.F3_MatMul222_exact_rank_7
#print axioms MatMulKernel.MatMul223_exact_rank_11
#print axioms MatMulKernel.MatMul224_exact_rank_14
#print axioms MatMulKernel.MatMul233_r15_exists
#print axioms MatMulKernel.MatMul333_r23_exists
#print axioms MatMulKernel.F3_MatMul333_r23_exists
