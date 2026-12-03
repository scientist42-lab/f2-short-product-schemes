import Meaning
import Spec
import CoreLemmas
import F3Meaning
import Lemma23

/-!
# Generalizations of Bilinear Complexity (`core/BilinearGeneralizations.lean`)

Zero-Mathlib, pure Lean 4.36.0 formalization of:
1. Generic `FieldOps α` framework (`fieldOpsF2`, `fieldOpsF3`), `sumGen`, `IsSchemeGen`,
   `HasSchemeGen`, `RankLeGen`, linear mode transformations, single-term substitution lemma
   (`subst_rank_ge`), and two-sided Lemma 2.3 (`T_rank_ge_M_add_two_gen`, `T_rank_le_M_add_two_gen`,
   specialized to `F2` and `F3`).
2. Sandwich / restriction monotonicity (`IsScheme3_transform_rank_le`,
   `IsScheme3F3_transform_rank_le`, `RankLeGen_transform`, and `PolyTrunc`/`PolyPart`/`PolyFull`
   inequalities over `F2`, `F3`, and arbitrary `FieldOps α`).
3. Kronecker submultiplicativity & direct-sum additivity (`IsScheme3_kron`, `IsScheme3F3_kron`,
   `IsScheme3_directSum`, `IsScheme3F3_directSum`).
4. Matrix multiplication tensors `MatMulGen`, `MatMulF2`, `MatMulF3` with S_3 cyclic/transpose
   invariance, block submultiplicativity, and restriction monotonicity.
5. Quotient algebra tensors `PolyQuotGen`, `PolyQuotF2`, `PolyQuotF3`, `PolyCycGen`, `PolyCycF2`,
   `PolyCycF3`, general unit automorphisms, and explicit algebra isomorphism transfers
   `T_{2^k} ≅ C_{2^k}` (over F_2) and `T_{3^k} ≅ C_{3^k}` (over F_3).
-/

open Meaning

namespace F2Schemata

/-! ## Section 1: Generic `FieldOps α` Framework & Substitution Lemma -/

/-- Explicit field operations structure (not a typeclass, avoiding `DecidableEq` diamonds). -/
structure FieldOps (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  inv : α → α
  decEq : DecidableEq α
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

namespace FieldOps

section Derived
variable {α : Type} (ops : FieldOps α)

theorem add_zero (a : α) : ops.add a ops.zero = a := by
  rw [ops.add_comm, ops.zero_add]

theorem neg_add_cancel (a : α) : ops.add (ops.neg a) a = ops.zero := by
  rw [ops.add_comm, ops.add_neg_cancel]

theorem add_left_cancel {a b c : α} (h : ops.add c a = ops.add c b) : a = b := by
  have h1 := congrArg (ops.add (ops.neg c)) h
  rw [← ops.add_assoc, ← ops.add_assoc, ops.neg_add_cancel, ops.zero_add, ops.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : α} (h : ops.add a c = ops.add b c) : a = b := by
  rw [ops.add_comm a c, ops.add_comm b c] at h
  exact ops.add_left_cancel h

theorem add_four (a b c d : α) :
    ops.add (ops.add a b) (ops.add c d) = ops.add (ops.add a c) (ops.add b d) := by
  have h1 : ops.add (ops.add a b) (ops.add c d) = ops.add a (ops.add b (ops.add c d)) :=
    ops.add_assoc a b (ops.add c d)
  have h2 : ops.add b (ops.add c d) = ops.add (ops.add b c) d :=
    (ops.add_assoc b c d).symm
  have h3 : ops.add (ops.add b c) d = ops.add (ops.add c b) d := by
    rw [ops.add_comm b c]
  have h4 : ops.add (ops.add c b) d = ops.add c (ops.add b d) :=
    ops.add_assoc c b d
  rw [h1, h2, h3, h4, ← ops.add_assoc a c (ops.add b d)]

theorem mul_one (a : α) : ops.mul a ops.one = a := by
  rw [ops.mul_comm, ops.one_mul]

theorem right_distrib (a b c : α) :
    ops.mul (ops.add a b) c = ops.add (ops.mul a c) (ops.mul b c) := by
  rw [ops.mul_comm, ops.left_distrib, ops.mul_comm c a, ops.mul_comm c b]

theorem zero_mul (a : α) : ops.mul ops.zero a = ops.zero := by
  have h0 : ops.mul ops.zero a = ops.add (ops.mul ops.zero a) (ops.mul ops.zero a) := by
    calc ops.mul ops.zero a
        = ops.mul (ops.add ops.zero ops.zero) a := by rw [ops.zero_add]
      _ = ops.add (ops.mul ops.zero a) (ops.mul ops.zero a) := ops.right_distrib ops.zero ops.zero a
  have h1 : ops.add (ops.mul ops.zero a) ops.zero =
      ops.add (ops.mul ops.zero a) (ops.mul ops.zero a) := by
    rw [ops.add_zero]; exact h0
  exact (ops.add_left_cancel h1).symm

theorem mul_zero (a : α) : ops.mul a ops.zero = ops.zero := by
  rw [ops.mul_comm, ops.zero_mul]

theorem inv_mul_cancel (a : α) (ha : a ≠ ops.zero) : ops.mul (ops.inv a) a = ops.one := by
  rw [ops.mul_comm, ops.mul_inv_cancel a ha]

theorem neg_mul (a b : α) : ops.mul (ops.neg a) b = ops.neg (ops.mul a b) := by
  apply ops.add_left_cancel (c := ops.mul a b)
  rw [← ops.right_distrib, ops.add_neg_cancel, ops.zero_mul, ops.add_neg_cancel]

theorem mul_neg (a b : α) : ops.mul a (ops.neg b) = ops.neg (ops.mul a b) := by
  rw [ops.mul_comm, ops.neg_mul, ops.mul_comm]

theorem neg_zero : ops.neg ops.zero = ops.zero := by
  have h := ops.add_neg_cancel ops.zero
  rw [ops.zero_add] at h
  exact h

theorem neg_neg (a : α) : ops.neg (ops.neg a) = a := by
  apply ops.add_left_cancel (c := ops.neg a)
  rw [ops.add_neg_cancel, ops.neg_add_cancel]

theorem mul_ne_zero {a b : α} (ha : a ≠ ops.zero) (hb : b ≠ ops.zero) :
    ops.mul a b ≠ ops.zero := by
  intro hab
  have h1 : ops.mul (ops.inv a) (ops.mul (ops.mul a b) (ops.inv b)) = ops.zero := by
    rw [hab, ops.zero_mul, ops.mul_zero]
  have h2 : ops.mul (ops.inv a) (ops.mul (ops.mul a b) (ops.inv b)) = ops.one := by
    rw [ops.mul_assoc a b (ops.inv b), ops.mul_inv_cancel b hb, ops.mul_one,
      ops.inv_mul_cancel a ha]
  exact ops.zero_ne_one (h1.symm.trans h2)

end Derived

end FieldOps

/-- Canonical `FieldOps` instance on `F_2 = Bool`. -/
def fieldOpsF2 : FieldOps Bool where
  zero := false
  one := true
  add := fun a b => a ^^ b
  mul := fun a b => a && b
  neg := id
  inv := id
  decEq := inferInstance
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_neg_cancel := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide

/-- Canonical `FieldOps` instance on `F_3 = Fin 3`. -/
def fieldOpsF3 : FieldOps F3 where
  zero := f3Zero
  one := f3One
  add := f3Add
  mul := f3Mul
  neg := f3Neg
  inv := id
  decEq := inferInstance
  add_comm := f3Add_comm
  add_assoc := f3Add_assoc
  zero_add := f3Add_zero_left
  add_neg_cancel := f3Add_neg_self
  mul_comm := f3Mul_comm
  mul_assoc := f3Mul_assoc
  one_mul := f3Mul_one_left
  left_distrib := f3Mul_add_left
  mul_inv_cancel := by decide
  zero_ne_one := by decide

/-- Generic finite sum over a list in an arbitrary `FieldOps α`. -/
def sumGen {α β : Type} (ops : FieldOps α) : List β → (β → α) → α
  | [], _ => ops.zero
  | a :: l, f => ops.add (f a) (sumGen ops l f)

/-- Generic rank-r bilinear scheme predicate over `FieldOps α`. -/
def IsSchemeGen {α : Type} (ops : FieldOps α) {na nb nc : Nat}
    (T : Fin na → Fin nb → Fin nc → α) (r : Nat)
    (u : Fin r → Fin na → α) (v : Fin r → Fin nb → α) (w : Fin r → Fin nc → α) : Prop :=
  ∀ i j k,
    sumGen ops (List.finRange r) (fun t => ops.mul (ops.mul (u t i) (v t j)) (w t k)) = T i j k

/-- Existence of a rank-`r` bilinear scheme over `FieldOps α`. -/
def HasSchemeGen {α : Type} (ops : FieldOps α) {na nb nc : Nat}
    (T : Fin na → Fin nb → Fin nc → α) (r : Nat) : Prop :=
  ∃ u v w, IsSchemeGen ops T r u v w

/-- Rank inequality `rk(T1) ≤ rk(T2)` expressed without Mathlib `sInf`. -/
def RankLeGen {α : Type} (ops : FieldOps α) {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → α)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → α) : Prop :=
  ∀ r, HasSchemeGen ops T2 r → HasSchemeGen ops T1 r

/-- Existence of a rank-`r` bilinear scheme over `F_2`. -/
def HasSchemeF2 {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → Bool) (r : Nat) : Prop :=
  ∃ (u : Fin r → Fin na → Bool) (v : Fin r → Fin nb → Bool) (w : Fin r → Fin nc → Bool),
    IsScheme3 T r u v w

/-- Rank inequality `rk_{F_2}(T1) ≤ rk_{F_2}(T2)`. -/
def RankLeF2 {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool) : Prop :=
  ∀ r, HasSchemeF2 T2 r → HasSchemeF2 T1 r

/-- Existence of a rank-`r` bilinear scheme over `F_3`. -/
def HasSchemeF3 {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → F3) (r : Nat) : Prop :=
  ∃ (u : Fin r → Fin na → F3) (v : Fin r → Fin nb → F3) (w : Fin r → Fin nc → F3),
    IsScheme3F3 T r u v w

/-- Rank inequality `rk_{F_3}(T1) ≤ rk_{F_3}(T2)`. -/
def RankLeF3 {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → F3)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → F3) : Prop :=
  ∀ r, HasSchemeF3 T2 r → HasSchemeF3 T1 r

theorem sumGen_F2_eq {β : Type} (l : List β) (f : β → Bool) :
    sumGen fieldOpsF2 l f = lx l f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumGen, lx]
    exact congrArg (fun x => f a ^^ x) ih

theorem sumGen_F3_eq {β : Type} (l : List β) (f : β → F3) :
    sumGen fieldOpsF3 l f = sumF3 l f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumGen, sumF3]
    exact congrArg (fun x => f3Add (f a) x) ih

theorem isSchemeGen_F2_iff {na nb nc r : Nat}
    (T : Fin na → Fin nb → Fin nc → Bool)
    (u : Fin r → Fin na → Bool) (v : Fin r → Fin nb → Bool) (w : Fin r → Fin nc → Bool) :
    IsSchemeGen fieldOpsF2 T r u v w ↔ IsScheme3 T r u v w := by
  constructor <;> intro h i j k
  · have hi := h i j k
    rw [sumGen_F2_eq] at hi
    exact hi
  · rw [sumGen_F2_eq]
    exact h i j k

theorem isSchemeGen_F3_iff {na nb nc r : Nat}
    (T : Fin na → Fin nb → Fin nc → F3)
    (u : Fin r → Fin na → F3) (v : Fin r → Fin nb → F3) (w : Fin r → Fin nc → F3) :
    IsSchemeGen fieldOpsF3 T r u v w ↔ IsScheme3F3 T r u v w := by
  constructor <;> intro h i j k
  · have hi := h i j k
    rw [sumGen_F3_eq] at hi
    exact hi
  · rw [sumGen_F3_eq]
    exact h i j k

theorem hasSchemeGen_F2_iff {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → Bool) (r : Nat) :
    HasSchemeGen fieldOpsF2 T r ↔ HasSchemeF2 T r := by
  constructor <;> rintro ⟨u, v, w, h⟩
  · exact ⟨u, v, w, (isSchemeGen_F2_iff T u v w).mp h⟩
  · exact ⟨u, v, w, (isSchemeGen_F2_iff T u v w).mpr h⟩

theorem hasSchemeGen_F3_iff {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → F3) (r : Nat) :
    HasSchemeGen fieldOpsF3 T r ↔ HasSchemeF3 T r := by
  constructor <;> rintro ⟨u, v, w, h⟩
  · exact ⟨u, v, w, (isSchemeGen_F3_iff T u v w).mp h⟩
  · exact ⟨u, v, w, (isSchemeGen_F3_iff T u v w).mpr h⟩

theorem rankLeGen_F2_iff {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool) :
    RankLeGen fieldOpsF2 T1 T2 ↔ RankLeF2 T1 T2 := by
  constructor <;> intro h r hr
  · exact (hasSchemeGen_F2_iff T1 r).mp (h r ((hasSchemeGen_F2_iff T2 r).mpr hr))
  · exact (hasSchemeGen_F2_iff T1 r).mpr (h r ((hasSchemeGen_F2_iff T2 r).mp hr))

theorem rankLeGen_F3_iff {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → F3)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → F3) :
    RankLeGen fieldOpsF3 T1 T2 ↔ RankLeF3 T1 T2 := by
  constructor <;> intro h r hr
  · exact (hasSchemeGen_F3_iff T1 r).mp (h r ((hasSchemeGen_F3_iff T2 r).mpr hr))
  · exact (hasSchemeGen_F3_iff T1 r).mpr (h r ((hasSchemeGen_F3_iff T2 r).mp hr))

/-! ### Generic `sumGen` Algebra -/

section SumGenAlgebra
variable {α : Type} (ops : FieldOps α)

theorem sumGen_congr {β : Type} {l : List β} {f g : β → α} (h : ∀ a ∈ l, f a = g a) :
    sumGen ops l f = sumGen ops l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumGen]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sumGen_zero {β : Type} (l : List β) :
    sumGen ops l (fun _ => ops.zero) = ops.zero := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumGen, ih, ops.zero_add]

theorem sumGen_add {β : Type} (l : List β) (f g : β → α) :
    sumGen ops l (fun a => ops.add (f a) (g a)) = ops.add (sumGen ops l f) (sumGen ops l g) := by
  induction l with
  | nil => simp [sumGen, ops.zero_add]
  | cons a l ih =>
    simp only [sumGen, ih]
    exact ops.add_four (f a) (g a) (sumGen ops l f) (sumGen ops l g)

theorem sumGen_mul_left {β : Type} (c : α) (l : List β) (f : β → α) :
    ops.mul c (sumGen ops l f) = sumGen ops l (fun a => ops.mul c (f a)) := by
  induction l with
  | nil => exact ops.mul_zero c
  | cons a l ih => simp only [sumGen, ops.left_distrib, ih]

theorem sumGen_mul_right {β : Type} (c : α) (l : List β) (f : β → α) :
    ops.mul (sumGen ops l f) c = sumGen ops l (fun a => ops.mul (f a) c) := by
  rw [ops.mul_comm, sumGen_mul_left]
  apply sumGen_congr ops; intro a _; exact ops.mul_comm c (f a)

theorem sumGen_comm {β γ : Type} (l : List β) (l' : List γ) (g : β → γ → α) :
    sumGen ops l (fun a => sumGen ops l' (fun b => g a b)) =
    sumGen ops l' (fun b => sumGen ops l (fun a => g a b)) := by
  induction l with
  | nil =>
    change ops.zero = sumGen ops l' (fun _ => ops.zero)
    exact (sumGen_zero ops l').symm
  | cons a l ih => simp only [sumGen, ih, sumGen_add]

theorem sumGen_mul2 {β γ : Type} (l : List β) (l' : List γ) (f : β → α) (g : γ → α) :
    ops.mul (sumGen ops l f) (sumGen ops l' g) =
    sumGen ops l (fun i => sumGen ops l' (fun j => ops.mul (f i) (g j))) := by
  rw [sumGen_mul_right]
  apply sumGen_congr ops; intro i _
  rw [sumGen_mul_left]

theorem sumGen_append {β : Type} (l1 l2 : List β) (f : β → α) :
    sumGen ops (l1 ++ l2) f = ops.add (sumGen ops l1 f) (sumGen ops l2 f) := by
  induction l1 with
  | nil => simp [sumGen, ops.zero_add]
  | cons a l ih => simp only [List.cons_append, sumGen, ih, ops.add_assoc]

theorem sumGen_map {β γ : Type} (l : List β) (f : β → γ) (g : γ → α) :
    sumGen ops (l.map f) g = sumGen ops l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, sumGen, ih]

theorem sumGen_perm {β : Type} {l1 l2 : List β} (h : l1.Perm l2) (f : β → α) :
    sumGen ops l1 f = sumGen ops l2 f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumGen, ih]
  | swap x y l =>
    simp only [sumGen]
    rw [← ops.add_assoc, ops.add_comm (f y) (f x), ops.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumGen_singleton_fin {n : Nat} (j0 : Fin n) (f : Fin n → α)
    (hz : ∀ j : Fin n, j ≠ j0 → f j = ops.zero) :
    sumGen ops (List.finRange n) f = f j0 := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → j0 ∈ l →
      (∀ j ∈ l, j ≠ j0 → f j = ops.zero) → sumGen ops l f = f j0 := by
    intro l hnd hmem hzl
    induction l with
    | nil => cases hmem
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [sumGen]
      by_cases ha : a = j0
      · subst ha
        have hrest : sumGen ops l f = ops.zero := by
          rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
          intro j hj; exact hzl j (by simp [hj]) (fun e => hnd.1 (e ▸ hj))
        rw [hrest, ops.add_zero]
      · have hfa : f a = ops.zero := hzl a (by simp) ha
        have hmem' : j0 ∈ l := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl ha
          · exact h
        rw [hfa, ops.zero_add, ih hnd.2 hmem' (fun j hj => hzl j (by simp [hj]))]
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j0) (fun j _ => hz j)

private theorem notMem_erase_of_nodup {β : Type} [DecidableEq β] :
    ∀ {l : List β}, l.Nodup → ∀ (a : β), a ∉ l.erase a
  | [], _, _ => by simp
  | x :: l, hnd, a => by
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, hnd.1]
    · intro hmem
      have hne : (x == a) = false := beq_false_of_ne hxa
      rw [List.erase_cons, hne] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hxa rfl
      · exact notMem_erase_of_nodup hnd.2 a hmem'

theorem sumGen_pair_fin {n : Nat} {j0 j1 : Fin n} (hne : j0 ≠ j1) (f : Fin n → α)
    (hz : ∀ j : Fin n, j ≠ j0 → j ≠ j1 → f j = ops.zero) :
    sumGen ops (List.finRange n) f = ops.add (f j0) (f j1) := by
  have hp1 : (List.finRange n).Perm (j0 :: (List.finRange n).erase j0) :=
    List.perm_cons_erase (List.mem_finRange j0)
  have hj1_mem : j1 ∈ (List.finRange n).erase j0 := by
    have hmem := hp1.mem_iff.mp (List.mem_finRange j1)
    rcases List.mem_cons.mp hmem with h | h
    · exact absurd h.symm hne
    · exact h
  have hp2 : ((List.finRange n).erase j0).Perm (j1 :: ((List.finRange n).erase j0).erase j1) :=
    List.perm_cons_erase hj1_mem
  have hperm := hp1.trans (List.Perm.cons j0 hp2)
  rw [sumGen_perm ops hperm]
  simp only [sumGen]
  have hrest : sumGen ops (((List.finRange n).erase j0).erase j1) f = ops.zero := by
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro j hj
    have hj_ne1 : j ≠ j1 := by
      intro heq; subst heq
      exact notMem_erase_of_nodup ((List.nodup_finRange n).erase j0) j hj
    have hj_in_er : j ∈ (List.finRange n).erase j0 := List.mem_of_mem_erase hj
    have hj_ne0 : j ≠ j0 := by
      intro heq; subst heq
      exact notMem_erase_of_nodup (List.nodup_finRange n) j hj_in_er
    exact hz j hj_ne0 hj_ne1
  rw [hrest, ops.add_zero]

theorem exists_ne_zero_of_sumGen_ne_zero {β : Type} {l : List β} {f : β → α}
    (h : sumGen ops l f ≠ ops.zero) : ∃ a ∈ l, f a ≠ ops.zero := by
  letI := ops.decEq
  induction l with
  | nil => simp [sumGen] at h
  | cons a l ih =>
    simp only [sumGen] at h
    by_cases hfa : f a = ops.zero
    · rw [hfa, ops.zero_add] at h
      obtain ⟨b, hb, hfb⟩ := ih h
      exact ⟨b, by simp [hb], hfb⟩
    · exact ⟨a, by simp, hfa⟩

end SumGenAlgebra

/-! ### Generic Linear Transformations, Reindexing, and Mode Swaps -/

section GenericTransforms
variable {α : Type} (ops : FieldOps α)

def dotGen {n : Nat} (x y : Fin n → α) : α :=
  sumGen ops (List.finRange n) (fun i => ops.mul (x i) (y i))

def matVecGen {m n : Nat} (M : Fin m → Fin n → α) (x : Fin n → α) : Fin m → α :=
  fun i => sumGen ops (List.finRange n) (fun p => ops.mul (M i p) (x p))

def idMatGen (n : Nat) : Fin n → Fin n → α :=
  fun i j => if i = j then ops.one else ops.zero

def transformTensorGen {na nb nc na' nb' nc' : Nat}
    (T : Fin na → Fin nb → Fin nc → α)
    (A : Fin na' → Fin na → α)
    (B : Fin nb' → Fin nb → α)
    (C : Fin nc' → Fin nc → α) :
    Fin na' → Fin nb' → Fin nc' → α :=
  fun i' j' k' =>
    sumGen ops (List.finRange na) (fun i =>
      sumGen ops (List.finRange nb) (fun j =>
        sumGen ops (List.finRange nc) (fun k =>
          ops.mul (ops.mul (ops.mul (A i' i) (B j' j)) (C k' k)) (T i j k))))

theorem matVecGen_id {n : Nat} (x : Fin n → α) :
    matVecGen ops (idMatGen ops n) x = x := by
  funext i
  unfold matVecGen idMatGen
  rw [sumGen_singleton_fin ops i]
  · simp [ops.one_mul]
  · intro j hj
    have hne : i ≠ j := fun e => hj e.symm
    simp [hne, ops.zero_mul]

private theorem mul_six_reassoc (xa xb xc xu xv xw : α) :
    ops.mul (ops.mul (ops.mul xa xb) xc) (ops.mul (ops.mul xu xv) xw) =
    ops.mul (ops.mul (ops.mul xa xu) (ops.mul xb xv)) (ops.mul xc xw) := by
  have h4 : ops.mul (ops.mul xa xb) (ops.mul xu xv) =
      ops.mul (ops.mul xa xu) (ops.mul xb xv) := by
    calc ops.mul (ops.mul xa xb) (ops.mul xu xv)
        = ops.mul xa (ops.mul xb (ops.mul xu xv)) := ops.mul_assoc xa xb (ops.mul xu xv)
      _ = ops.mul xa (ops.mul (ops.mul xb xu) xv) := by rw [← ops.mul_assoc xb xu xv]
      _ = ops.mul xa (ops.mul (ops.mul xu xb) xv) := by rw [ops.mul_comm xb xu]
      _ = ops.mul xa (ops.mul xu (ops.mul xb xv)) := by rw [ops.mul_assoc xu xb xv]
      _ = ops.mul (ops.mul xa xu) (ops.mul xb xv) := (ops.mul_assoc xa xu (ops.mul xb xv)).symm
  calc ops.mul (ops.mul (ops.mul xa xb) xc) (ops.mul (ops.mul xu xv) xw)
      = ops.mul (ops.mul (ops.mul (ops.mul xa xb) xc) (ops.mul xu xv)) xw :=
          (ops.mul_assoc _ _ _).symm
    _ = ops.mul (ops.mul (ops.mul (ops.mul xa xb) (ops.mul xu xv)) xc) xw := by
          rw [ops.mul_assoc (ops.mul xa xb) xc (ops.mul xu xv),
              ops.mul_comm xc (ops.mul xu xv),
              ← ops.mul_assoc (ops.mul xa xb) (ops.mul xu xv) xc]
    _ = ops.mul (ops.mul (ops.mul (ops.mul xa xu) (ops.mul xb xv)) xc) xw := by rw [h4]
    _ = ops.mul (ops.mul (ops.mul xa xu) (ops.mul xb xv)) (ops.mul xc xw) :=
          ops.mul_assoc _ xc xw

theorem IsSchemeGen_transform {na nb nc na' nb' nc' r : Nat}
    {T : Fin na → Fin nb → Fin nc → α}
    {u : Fin r → Fin na → α} {v : Fin r → Fin nb → α} {w : Fin r → Fin nc → α}
    (h : IsSchemeGen ops T r u v w)
    (A : Fin na' → Fin na → α)
    (B : Fin nb' → Fin nb → α)
    (C : Fin nc' → Fin nc → α) :
    IsSchemeGen ops (transformTensorGen ops T A B C) r
      (fun t => matVecGen ops A (u t))
      (fun t => matVecGen ops B (v t))
      (fun t => matVecGen ops C (w t)) := by
  intro i' j' k'
  unfold transformTensorGen matVecGen
  have h1 : ∀ i j k,
      ops.mul (ops.mul (ops.mul (A i' i) (B j' j)) (C k' k)) (T i j k) =
      sumGen ops (List.finRange r) (fun t =>
        ops.mul (ops.mul (ops.mul (A i' i) (u t i)) (ops.mul (B j' j) (v t j)))
          (ops.mul (C k' k) (w t k))) := by
    intro i j k
    rw [← h i j k, sumGen_mul_left]
    apply sumGen_congr ops; intro t _
    exact mul_six_reassoc ops (A i' i) (B j' j) (C k' k) (u t i) (v t j) (w t k)
  simp only [h1]
  have swap1 : ∀ i j,
      sumGen ops (List.finRange nc) (fun k => sumGen ops (List.finRange r) (fun t =>
        ops.mul (ops.mul (ops.mul (A i' i) (u t i)) (ops.mul (B j' j) (v t j)))
          (ops.mul (C k' k) (w t k)))) =
      sumGen ops (List.finRange r) (fun t => sumGen ops (List.finRange nc) (fun k =>
        ops.mul (ops.mul (ops.mul (A i' i) (u t i)) (ops.mul (B j' j) (v t j)))
          (ops.mul (C k' k) (w t k)))) :=
    fun i j => sumGen_comm ops (List.finRange nc) (List.finRange r) _
  simp only [swap1]
  have swap2 : ∀ i,
      sumGen ops (List.finRange nb) (fun j => sumGen ops (List.finRange r) (fun t =>
        sumGen ops (List.finRange nc) (fun k =>
          ops.mul (ops.mul (ops.mul (A i' i) (u t i)) (ops.mul (B j' j) (v t j)))
            (ops.mul (C k' k) (w t k))))) =
      sumGen ops (List.finRange r) (fun t => sumGen ops (List.finRange nb) (fun j =>
        sumGen ops (List.finRange nc) (fun k =>
          ops.mul (ops.mul (ops.mul (A i' i) (u t i)) (ops.mul (B j' j) (v t j)))
            (ops.mul (C k' k) (w t k))))) :=
    fun i => sumGen_comm ops (List.finRange nb) (List.finRange r) _
  simp only [swap2]
  rw [sumGen_comm ops (List.finRange na) (List.finRange r)]
  apply sumGen_congr ops; intro t _
  rw [sumGen_mul2 ops, sumGen_mul_right ops]
  apply sumGen_congr ops; intro i _
  rw [sumGen_mul_right ops]
  apply sumGen_congr ops; intro j _
  rw [sumGen_mul_left ops]

theorem IsSchemeGen_of_aut {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → α}
    {u : Fin r → Fin na → α} {v : Fin r → Fin nb → α} {w : Fin r → Fin nc → α}
    (h : IsSchemeGen ops T r u v w)
    (A : Fin na → Fin na → α) (B : Fin nb → Fin nb → α) (C : Fin nc → Fin nc → α)
    (haut : ∀ i j k, transformTensorGen ops T A B C i j k = T i j k) :
    IsSchemeGen ops T r
      (fun t => matVecGen ops A (u t))
      (fun t => matVecGen ops B (v t))
      (fun t => matVecGen ops C (w t)) := by
  intro i j k
  rw [← haut i j k]
  exact IsSchemeGen_transform ops h A B C i j k

theorem IsSchemeGen_reindex {na nb nc na' nb' nc' r : Nat}
    {T : Fin na → Fin nb → Fin nc → α}
    {u : Fin r → Fin na → α} {v : Fin r → Fin nb → α} {w : Fin r → Fin nc → α}
    (h : IsSchemeGen ops T r u v w)
    (σA : Fin na' → Fin na) (σB : Fin nb' → Fin nb) (σC : Fin nc' → Fin nc) :
    IsSchemeGen ops (fun i' j' k' => T (σA i') (σB j') (σC k')) r
      (fun t i' => u t (σA i')) (fun t j' => v t (σB j')) (fun t k' => w t (σC k')) := by
  intro i' j' k'
  exact h (σA i') (σB j') (σC k')

theorem IsSchemeGen.swap12 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → α}
    {u : Fin r → Fin na → α} {v : Fin r → Fin nb → α} {w : Fin r → Fin nc → α}
    (h : IsSchemeGen ops T r u v w) :
    IsSchemeGen ops (fun j i k => T i j k) r v u w := by
  intro j i k
  dsimp only
  rw [← h i j k]
  apply sumGen_congr ops; intro t _
  rw [ops.mul_comm (v t j) (u t i)]

theorem IsSchemeGen.swap23 {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → α}
    {u : Fin r → Fin na → α} {v : Fin r → Fin nb → α} {w : Fin r → Fin nc → α}
    (h : IsSchemeGen ops T r u v w) :
    IsSchemeGen ops (fun i k j => T i j k) r u w v := by
  intro i k j
  dsimp only
  rw [← h i j k]
  apply sumGen_congr ops; intro t _
  rw [ops.mul_assoc (u t i) (v t j) (w t k), ops.mul_comm (v t j) (w t k),
      ← ops.mul_assoc (u t i) (w t k) (v t j)]

end GenericTransforms

/-! ### Generic Single-Term Deletion & Substitution Lemma (`subst_rank_ge`) -/

section SubstitutionLemma
variable {α : Type} (ops : FieldOps α)

theorem delete_term_gen {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → α}
    {u : Fin r → Fin na → α} {v : Fin r → Fin nb → α} {w : Fin r → Fin nc → α}
    (h : IsSchemeGen ops T r u v w) (t0 : Fin r)
    (ht0 : ∀ i j k, ops.mul (ops.mul (u t0 i) (v t0 j)) (w t0 k) = ops.zero) :
    1 ≤ r ∧ HasSchemeGen ops T (r - 1) := by
  have hr1 : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le _) t0.isLt
  let rem : List (Fin r) := (List.finRange r).erase t0
  have hrem_len : rem.length = r - 1 := by
    have h1 := List.length_erase_of_mem (List.mem_finRange t0)
    simp only [List.length_finRange] at h1
    exact h1
  let idx : Fin (r - 1) → Fin r := fun s => rem[s.val]'(by omega)
  let u' : Fin (r - 1) → Fin na → α := fun s => u (idx s)
  let v' : Fin (r - 1) → Fin nb → α := fun s => v (idx s)
  let w' : Fin (r - 1) → Fin nc → α := fun s => w (idx s)
  refine ⟨hr1, u', v', w', ?_⟩
  intro i j k
  have hrem_map : rem = (List.finRange (r - 1)).map idx := by
    apply List.ext_getElem
    · simp [hrem_len]
    · intro a ha1 ha2; simp [idx]
  have hperm : (List.finRange r).Perm (t0 :: rem) :=
    List.perm_cons_erase (List.mem_finRange t0)
  have hi := h i j k
  rw [sumGen_perm ops hperm] at hi
  simp only [sumGen, ht0 i j k, ops.zero_add] at hi
  rw [← hi, hrem_map, sumGen_map]

theorem ker_restrict_rank_ge_gen {na nb nc na' r : Nat}
    {T : Fin na → Fin nb → Fin nc → α}
    {u : Fin r → Fin na → α} {v : Fin r → Fin nb → α} {w : Fin r → Fin nc → α}
    (h : IsSchemeGen ops T r u v w) (t0 : Fin r)
    (A : Fin na' → Fin na → α)
    (hker : ∀ i', dotGen ops (A i') (u t0) = ops.zero) :
    1 ≤ r ∧ HasSchemeGen ops (transformTensorGen ops T A (idMatGen ops nb) (idMatGen ops nc)) (r - 1) := by
  have htr := IsSchemeGen_transform ops h A (idMatGen ops nb) (idMatGen ops nc)
  apply delete_term_gen ops htr t0
  intro i' j k
  have hmv : matVecGen ops A (u t0) i' = ops.zero := hker i'
  rw [hmv, ops.zero_mul, ops.zero_mul]

/-- Coordinate embedding skipping `i0 : Fin (na + 1)`. -/
def skipIdx {na : Nat} (i0 : Fin (na + 1)) (i' : Fin na) : Fin (na + 1) :=
  if h : i'.val < i0.val then ⟨i'.val, by omega⟩ else ⟨i'.val + 1, by omega⟩

theorem skipIdx_ne {na : Nat} (i0 : Fin (na + 1)) (i' : Fin na) : skipIdx i0 i' ≠ i0 := by
  unfold skipIdx
  by_cases h : i'.val < i0.val
  · simp [h]; intro heq; exact Nat.ne_of_lt h (congrArg Fin.val heq)
  · simp [h]; intro heq
    have hle : i0.val ≤ i'.val := Nat.le_of_not_lt h
    have heq' : i'.val + 1 = i0.val := congrArg Fin.val heq
    omega

theorem skipIdx_inj {na : Nat} (i0 : Fin (na + 1)) {i1 i2 : Fin na}
    (h : skipIdx i0 i1 = skipIdx i0 i2) : i1 = i2 := by
  unfold skipIdx at h
  have hval := congrArg Fin.val h
  by_cases h1 : i1.val < i0.val <;> by_cases h2 : i2.val < i0.val
  · simp [h1, h2] at hval; exact Fin.ext hval
  · simp [h1, h2] at hval; omega
  · simp [h1, h2] at hval; omega
  · simp [h1, h2] at hval; exact Fin.ext (by omega)

/-- Explicit `(na × (na + 1))` kernel matrix annihilating `x` when `x i0 ≠ 0`. -/
def kerBasis {na : Nat} (x : Fin (na + 1) → α) (i0 : Fin (na + 1)) :
    Fin na → Fin (na + 1) → α :=
  fun i' j =>
    if j = skipIdx i0 i' then ops.one
    else if j = i0 then ops.neg (ops.mul (x (skipIdx i0 i')) (ops.inv (x i0)))
    else ops.zero

theorem dotGen_kerBasis_eq_zero {na : Nat} (x : Fin (na + 1) → α) (i0 : Fin (na + 1))
    (hx : x i0 ≠ ops.zero) (i' : Fin na) :
    dotGen ops (kerBasis ops x i0 i') x = ops.zero := by
  unfold dotGen
  have hne : skipIdx i0 i' ≠ i0 := skipIdx_ne i0 i'
  rw [sumGen_pair_fin ops hne]
  · have h1 : kerBasis ops x i0 i' (skipIdx i0 i') = ops.one := by
      simp [kerBasis]
    have h2 : kerBasis ops x i0 i' i0 =
        ops.neg (ops.mul (x (skipIdx i0 i')) (ops.inv (x i0))) := by
      simp [kerBasis, hne.symm]
    rw [h1, h2, ops.one_mul, ops.neg_mul, ops.mul_assoc, ops.inv_mul_cancel (x i0) hx,
        ops.mul_one, ops.add_neg_cancel]
  · intro j hj1 hj2
    simp [kerBasis, hj1, hj2, ops.zero_mul]

theorem transformTensorGen_kerBasis_eq {na nb nc : Nat}
    (T : Fin (na + 1) → Fin nb → Fin nc → α) (x : Fin (na + 1) → α) (i0 : Fin (na + 1))
    (i' : Fin na) (j' : Fin nb) (k' : Fin nc) :
    transformTensorGen ops T (kerBasis ops x i0) (idMatGen ops nb) (idMatGen ops nc) i' j' k' =
    ops.add (T (skipIdx i0 i') j' k')
      (ops.neg (ops.mul (ops.mul (x (skipIdx i0 i')) (ops.inv (x i0))) (T i0 j' k'))) := by
  unfold transformTensorGen
  have hcol_j : ∀ i : Fin (na + 1),
      sumGen ops (List.finRange nb) (fun j =>
        sumGen ops (List.finRange nc) (fun k =>
          ops.mul (ops.mul (ops.mul (kerBasis ops x i0 i' i) (idMatGen ops nb j' j))
            (idMatGen ops nc k' k)) (T i j k))) =
      ops.mul (kerBasis ops x i0 i' i) (T i j' k') := by
    intro i
    rw [sumGen_singleton_fin ops j']
    · rw [sumGen_singleton_fin ops k']
      · simp [idMatGen, ops.mul_one]
      · intro k hk
        have hne : k' ≠ k := fun e => hk e.symm
        simp [idMatGen, hne, ops.mul_zero, ops.zero_mul]
    · intro j hj
      have hne : j' ≠ j := fun e => hj e.symm
      rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
      intro k _
      simp [idMatGen, hne, ops.mul_zero, ops.zero_mul]
  rw [sumGen_congr ops (fun i _ => hcol_j i)]
  have hne : skipIdx i0 i' ≠ i0 := skipIdx_ne i0 i'
  rw [sumGen_pair_fin ops hne]
  · have h1 : kerBasis ops x i0 i' (skipIdx i0 i') = ops.one := by simp [kerBasis]
    have h2 : kerBasis ops x i0 i' i0 =
        ops.neg (ops.mul (x (skipIdx i0 i')) (ops.inv (x i0))) := by
      simp [kerBasis, hne.symm]
    rw [h1, h2, ops.one_mul, ops.neg_mul]
  · intro i hi1 hi2
    simp [kerBasis, hi1, hi2, ops.zero_mul]

/-- **Generic Single-Term Substitution Lemma**:
    If `u t0 i0 ≠ 0`, eliminating coordinate `i0` drops `t0` and yields a rank-`(r - 1)`
    scheme for the substituted `na × nb × nc` tensor. -/
theorem subst_rank_ge {na nb nc r : Nat}
    {T : Fin (na + 1) → Fin nb → Fin nc → α}
    {u : Fin r → Fin (na + 1) → α} {v : Fin r → Fin nb → α} {w : Fin r → Fin nc → α}
    (h : IsSchemeGen ops T r u v w) (t0 : Fin r) (i0 : Fin (na + 1)) (hu : u t0 i0 ≠ ops.zero) :
    1 ≤ r ∧ HasSchemeGen ops
      (transformTensorGen ops T (kerBasis ops (u t0) i0) (idMatGen ops nb) (idMatGen ops nc))
      (r - 1) :=
  ker_restrict_rank_ge_gen ops h t0 (kerBasis ops (u t0) i0)
    (dotGen_kerBasis_eq_zero ops (u t0) i0 hu)

theorem subst_rank_ge_of_nonzero {na nb nc r : Nat}
    {T : Fin (na + 1) → Fin nb → Fin nc → α}
    {u : Fin r → Fin (na + 1) → α} {v : Fin r → Fin nb → α} {w : Fin r → Fin nc → α}
    (h : IsSchemeGen ops T r u v w) (i0 : Fin (na + 1)) (j0 : Fin nb) (k0 : Fin nc)
    (hT : T i0 j0 k0 ≠ ops.zero) :
    ∃ t0 : Fin r, u t0 i0 ≠ ops.zero ∧
      1 ≤ r ∧ HasSchemeGen ops
        (transformTensorGen ops T (kerBasis ops (u t0) i0) (idMatGen ops nb) (idMatGen ops nc))
        (r - 1) := by
  have hsum : sumGen ops (List.finRange r)
      (fun t => ops.mul (ops.mul (u t i0) (v t j0)) (w t k0)) ≠ ops.zero := by
    rw [h i0 j0 k0]; exact hT
  obtain ⟨t0, _, ht0⟩ := exists_ne_zero_of_sumGen_ne_zero ops hsum
  have hu : u t0 i0 ≠ ops.zero := by
    intro hz
    apply ht0
    rw [hz, ops.zero_mul, ops.zero_mul]
  exact ⟨t0, hu, subst_rank_ge ops h t0 i0 hu⟩

end SubstitutionLemma

/-! ### Generic Polynomial Tensors & Two-Sided Lemma 2.3 (`T_rank_ge/le_M_add_two_gen`) -/

def PolyFullGen {α : Type} (ops : FieldOps α) (n : Nat) : Fin n → Fin n → Fin (2 * n - 1) → α :=
  fun i j k => if i.val + j.val = k.val then ops.one else ops.zero

def PolyTruncGen {α : Type} (ops : FieldOps α) (n : Nat) : Fin n → Fin n → Fin n → α :=
  fun i j k => if i.val + j.val = k.val then ops.one else ops.zero

def PolyPartGen {α : Type} (ops : FieldOps α) (n l : Nat) : Fin n → Fin n → Fin l → α :=
  fun i j k => if i.val + j.val = k.val then ops.one else ops.zero

theorem polyFullGen_F2_eq (n : Nat) : PolyFullGen fieldOpsF2 n = PolyFullF2 n := by
  funext i j k; by_cases h : i.val + j.val = k.val <;> simp [PolyFullGen, PolyFullF2, fieldOpsF2, h]

theorem polyTruncGen_F2_eq (n : Nat) : PolyTruncGen fieldOpsF2 n = PolyTruncF2 n := by
  funext i j k; by_cases h : i.val + j.val = k.val <;> simp [PolyTruncGen, PolyTruncF2, fieldOpsF2, h]

theorem polyPartGen_F2_eq (n l : Nat) : PolyPartGen fieldOpsF2 n l = PolyPartF2 n l := by
  funext i j k; by_cases h : i.val + j.val = k.val <;> simp [PolyPartGen, PolyPartF2, fieldOpsF2, h]

theorem polyFullGen_F3_eq (n : Nat) : PolyFullGen fieldOpsF3 n = PolyFullF3 n := rfl
theorem polyTruncGen_F3_eq (n : Nat) : PolyTruncGen fieldOpsF3 n = PolyTruncF3 n := rfl
theorem polyPartGen_F3_eq (n l : Nat) : PolyPartGen fieldOpsF3 n l = PolyPartF3 n l := rfl

section GenericLemma23
variable {α : Type} (ops : FieldOps α)

def mulMatGen (n : Nat) (p : Fin n → α) : Fin n → Fin n → α :=
  fun k i => if h : i.val ≤ k.val then p ⟨k.val - i.val, by omega⟩ else ops.zero

def mulMatTGen (n : Nat) (p : Fin n → α) : Fin n → Fin n → α :=
  fun i k => mulMatGen ops n p k i

def unitInvAuxGen (n : Nat) (hn : 0 < n) (p : Fin n → α) : Nat → α
  | 0 => ops.inv (p ⟨0, hn⟩)
  | k + 1 =>
    ops.mul (ops.inv (p ⟨0, hn⟩)) (ops.neg
      (sumGen ops (List.finRange (k + 1)) (fun j =>
        let d := k + 1 - j.val
        ops.mul (if hd : d < n then p ⟨d, hd⟩ else ops.zero)
          (unitInvAuxGen n hn p j.val))))

def unitInvGen (n : Nat) (hn : 0 < n) (p : Fin n → α) : Fin n → α :=
  fun k => unitInvAuxGen ops n hn p k.val

private theorem finRange_map_val_gen (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem sumGen_range_eq (a b : Nat) (h : a = b) (f : Nat → α) :
    sumGen ops (List.range a) f = sumGen ops (List.range b) f := by
  subst h; rfl

private theorem sumGen_range_cut (a b : Nat) (f : Nat → α) :
    sumGen ops (List.range (a + b)) (fun j => if j < a then f j else ops.zero) =
    sumGen ops (List.range a) f := by
  induction b with
  | zero =>
    simp only [Nat.add_zero]
    apply sumGen_congr ops; intro j hj
    have := List.mem_range.mp hj
    simp [this]
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, sumGen_append, ih]
    have hlt : ¬ (a + b < a) := by omega
    simp [sumGen, hlt, ops.add_zero]

private theorem sumGen_finRange_eq_range (k : Nat) (f : Nat → α) :
    sumGen ops (List.finRange k) (fun j => f j.val) = sumGen ops (List.range k) f := by
  rw [← finRange_map_val_gen, sumGen_map]

private theorem range_reverse_eq_gen (m : Nat) :
    (List.range (m + 1)).reverse = (List.range (m + 1)).map (fun t => m - t) := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_reverse, List.length_range, List.getElem_range, List.getElem_map]
    omega

theorem unitInv_mul_gen (n : Nat) (hn : 0 < n) (p : Fin n → α) (hp0 : p ⟨0, hn⟩ ≠ ops.zero)
    (k : Fin n) :
    sumGen ops (List.finRange n) (fun j => ops.mul (mulMatGen ops n p k j) (unitInvGen ops n hn p j)) =
    (if k.val = 0 then ops.one else ops.zero) := by
  rcases k with ⟨m, hm⟩
  have hsplit :
      sumGen ops (List.finRange n)
        (fun j => ops.mul (mulMatGen ops n p ⟨m, hm⟩ j) (unitInvGen ops n hn p j)) =
      sumGen ops (List.range (m + 1)) (fun j =>
        ops.mul (if hd : m - j < n then p ⟨m - j, hd⟩ else ops.zero)
          (unitInvAuxGen ops n hn p j)) := by
    have h1 :
        sumGen ops (List.finRange n)
          (fun j => ops.mul (mulMatGen ops n p ⟨m, hm⟩ j) (unitInvGen ops n hn p j)) =
        sumGen ops (List.range n) (fun j =>
          if j < m + 1 then
            ops.mul (if hd : m - j < n then p ⟨m - j, hd⟩ else ops.zero)
              (unitInvAuxGen ops n hn p j)
          else ops.zero) := by
      rw [← finRange_map_val_gen, sumGen_map]
      apply sumGen_congr ops; intro a _
      unfold mulMatGen unitInvGen
      by_cases hle : a.val ≤ m
      · have hlt : a.val < m + 1 := by omega
        have hd : m - a.val < n := by omega
        simp [hle, hlt, hd]
      · have hlt : ¬ (a.val < m + 1) := by omega
        simp [hle, hlt, ops.zero_mul]
    rw [h1, sumGen_range_eq ops n ((m + 1) + (n - (m + 1))) (by omega)]
    exact sumGen_range_cut ops (m + 1) (n - (m + 1)) _
  rw [hsplit]
  cases m with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, sumGen, unitInvAuxGen,
      Nat.sub_zero, hn, ↓reduceDIte, ops.add_zero]
    rw [ops.mul_inv_cancel _ hp0]
    rfl
  | succ m' =>
    rw [List.range_succ, sumGen_append]
    have hlast : sumGen ops [m' + 1] (fun j =>
        ops.mul (if hd : m' + 1 - j < n then p ⟨m' + 1 - j, hd⟩ else ops.zero)
          (unitInvAuxGen ops n hn p j)) =
        ops.mul (p ⟨0, hn⟩) (unitInvAuxGen ops n hn p (m' + 1)) := by
      simp [sumGen, Nat.sub_self, hn, ops.add_zero]
    rw [hlast]
    have hmul_last : ops.mul (p ⟨0, hn⟩) (unitInvAuxGen ops n hn p (m' + 1)) =
        ops.neg (sumGen ops (List.range (m' + 1)) (fun j =>
          ops.mul (if hd : m' + 1 - j < n then p ⟨m' + 1 - j, hd⟩ else ops.zero)
            (unitInvAuxGen ops n hn p j))) := by
      simp only [unitInvAuxGen]
      rw [← ops.mul_assoc, ops.mul_inv_cancel _ hp0, ops.one_mul]
      exact congrArg ops.neg (sumGen_finRange_eq_range ops (m' + 1) (fun j =>
        ops.mul (if hd : m' + 1 - j < n then p ⟨m' + 1 - j, hd⟩ else ops.zero)
          (unitInvAuxGen ops n hn p j)))
    rw [hmul_last, ops.add_neg_cancel]
    rfl

theorem mul_unitInv_gen (n : Nat) (hn : 0 < n) (p : Fin n → α) (hp0 : p ⟨0, hn⟩ ≠ ops.zero)
    (k : Fin n) :
    sumGen ops (List.finRange n)
      (fun j => ops.mul (mulMatGen ops n (unitInvGen ops n hn p) k j) (p j)) =
    (if k.val = 0 then ops.one else ops.zero) := by
  rw [← unitInv_mul_gen ops n hn p hp0 k]
  have hL :
      sumGen ops (List.finRange n)
        (fun j => ops.mul (mulMatGen ops n (unitInvGen ops n hn p) k j) (p j)) =
      sumGen ops (List.range (k.val + 1)) (fun j =>
        ops.mul (unitInvAuxGen ops n hn p (k.val - j))
          (if hj : j < n then p ⟨j, hj⟩ else ops.zero)) := by
    have h1 :
        sumGen ops (List.finRange n)
          (fun j => ops.mul (mulMatGen ops n (unitInvGen ops n hn p) k j) (p j)) =
        sumGen ops (List.range n) (fun j =>
          if j < k.val + 1 then
            ops.mul (unitInvAuxGen ops n hn p (k.val - j))
              (if hj : j < n then p ⟨j, hj⟩ else ops.zero)
          else ops.zero) := by
      rw [← finRange_map_val_gen, sumGen_map]
      apply sumGen_congr ops; intro a _
      unfold mulMatGen unitInvGen
      by_cases hle : a.val ≤ k.val
      · have hlt : a.val < k.val + 1 := by omega
        simp [hle, hlt, a.isLt]
      · have hlt : ¬ (a.val < k.val + 1) := by omega
        simp [hle, hlt, ops.zero_mul]
    rw [h1, sumGen_range_eq ops n ((k.val + 1) + (n - (k.val + 1))) (by omega)]
    exact sumGen_range_cut ops (k.val + 1) (n - (k.val + 1)) _
  have hR :
      sumGen ops (List.finRange n)
        (fun j => ops.mul (mulMatGen ops n p k j) (unitInvGen ops n hn p j)) =
      sumGen ops (List.range (k.val + 1)) (fun j =>
        ops.mul (if hd : k.val - j < n then p ⟨k.val - j, hd⟩ else ops.zero)
          (unitInvAuxGen ops n hn p j)) := by
    have h1 :
        sumGen ops (List.finRange n)
          (fun j => ops.mul (mulMatGen ops n p k j) (unitInvGen ops n hn p j)) =
        sumGen ops (List.range n) (fun j =>
          if j < k.val + 1 then
            ops.mul (if hd : k.val - j < n then p ⟨k.val - j, hd⟩ else ops.zero)
              (unitInvAuxGen ops n hn p j)
          else ops.zero) := by
      rw [← finRange_map_val_gen, sumGen_map]
      apply sumGen_congr ops; intro a _
      unfold mulMatGen unitInvGen
      by_cases hle : a.val ≤ k.val
      · have hlt : a.val < k.val + 1 := by omega
        have hd : k.val - a.val < n := by omega
        simp [hle, hlt, hd]
      · have hlt : ¬ (a.val < k.val + 1) := by omega
        simp [hle, hlt, ops.zero_mul]
    rw [h1, sumGen_range_eq ops n ((k.val + 1) + (n - (k.val + 1))) (by omega)]
    exact sumGen_range_cut ops (k.val + 1) (n - (k.val + 1)) _
  rw [hL, hR, sumGen_perm ops (List.reverse_perm _).symm, range_reverse_eq_gen, sumGen_map]
  apply sumGen_congr ops; intro t ht
  have ht' := List.mem_range.mp ht
  have hsub : k.val - (k.val - t) = t := by omega
  rw [hsub, ops.mul_comm]

theorem unit_aut_left_gen (n : Nat) (hn : 0 < n) (p : Fin n → α) (hp0 : p ⟨0, hn⟩ ≠ ops.zero) :
    ∀ i' j' k' : Fin n,
      transformTensorGen ops (PolyTruncGen ops n)
        (mulMatTGen ops n p) (idMatGen ops n) (mulMatGen ops n (unitInvGen ops n hn p)) i' j' k' =
      PolyTruncGen ops n i' j' k' := by
  intro i' j' k'
  unfold transformTensorGen PolyTruncGen
  have hcol_j : ∀ i : Fin n,
      sumGen ops (List.finRange n) (fun j =>
        sumGen ops (List.finRange n) (fun k =>
          ops.mul (ops.mul (ops.mul (mulMatTGen ops n p i' i) (idMatGen ops n j' j))
            (mulMatGen ops n (unitInvGen ops n hn p) k' k))
            (if i.val + j.val = k.val then ops.one else ops.zero))) =
      sumGen ops (List.finRange n) (fun k =>
        ops.mul (ops.mul (mulMatTGen ops n p i' i)
          (mulMatGen ops n (unitInvGen ops n hn p) k' k))
          (if i.val + j'.val = k.val then ops.one else ops.zero)) := by
    intro i
    rw [sumGen_singleton_fin ops j']
    · apply sumGen_congr ops; intro k _
      simp [idMatGen, ops.mul_one]
    · intro j hj
      have hne : j' ≠ j := fun e => hj e.symm
      rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
      intro k _
      simp [idMatGen, hne, ops.mul_zero, ops.zero_mul]
  simp only [hcol_j]
  by_cases hkj : i'.val + j'.val ≤ k'.val
  · have hdiff_lt : k'.val - (i'.val + j'.val) < n := by omega
    let kd : Fin n := ⟨k'.val - (i'.val + j'.val), hdiff_lt⟩
    have hinv := unitInv_mul_gen ops n hn p hp0 kd
    have hcol_k : ∀ i : Fin n,
        sumGen ops (List.finRange n) (fun k =>
          ops.mul (ops.mul (mulMatTGen ops n p i' i)
            (mulMatGen ops n (unitInvGen ops n hn p) k' k))
            (if i.val + j'.val = k.val then ops.one else ops.zero)) =
        if hk : i.val + j'.val < n then
          ops.mul (mulMatTGen ops n p i' i)
            (mulMatGen ops n (unitInvGen ops n hn p) k' ⟨i.val + j'.val, hk⟩)
        else ops.zero := by
      intro i
      by_cases hk : i.val + j'.val < n
      · simp only [hk, ↓reduceDIte]
        let k0 : Fin n := ⟨i.val + j'.val, hk⟩
        rw [sumGen_singleton_fin ops k0]
        · simp [k0, ops.mul_one]
        · intro k hne
          have hne' : i.val + j'.val ≠ k.val := fun e => hne (Fin.ext e.symm)
          simp [hne', ops.mul_zero]
      · simp only [hk, ↓reduceDIte]
        rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
        intro k _
        have : i.val + j'.val ≠ k.val := by omega
        simp [this, ops.mul_zero]
    simp only [hcol_k]
    have h_rhs :
        sumGen ops (List.finRange n)
          (fun s => ops.mul (mulMatGen ops n p kd s) (unitInvGen ops n hn p s)) =
        sumGen ops (List.range (kd.val + 1)) (fun t =>
          ops.mul (if h1 : kd.val - t < n then p ⟨kd.val - t, h1⟩ else ops.zero)
            (unitInvAuxGen ops n hn p t)) := by
      have h1 :
          sumGen ops (List.finRange n)
            (fun s => ops.mul (mulMatGen ops n p kd s) (unitInvGen ops n hn p s)) =
          sumGen ops (List.range n) (fun t =>
            if t < kd.val + 1 then
              ops.mul (if h1 : kd.val - t < n then p ⟨kd.val - t, h1⟩ else ops.zero)
                (unitInvAuxGen ops n hn p t)
            else ops.zero) := by
        rw [← finRange_map_val_gen, sumGen_map]
        apply sumGen_congr ops; intro a _
        unfold mulMatGen unitInvGen
        by_cases hle : a.val ≤ kd.val
        · have hlt : a.val < kd.val + 1 := by omega
          have h2 : kd.val - a.val < n := by omega
          simp [hle, hlt, h2]
        · have hlt : ¬ (a.val < kd.val + 1) := by omega
          simp [hle, hlt, ops.zero_mul]
      rw [h1, sumGen_range_eq ops n ((kd.val + 1) + (n - (kd.val + 1))) (by omega)]
      exact sumGen_range_cut ops (kd.val + 1) (n - (kd.val + 1)) _
    have h_lhs :
        sumGen ops (List.finRange n) (fun i =>
          if hk : i.val + j'.val < n then
            ops.mul (mulMatTGen ops n p i' i)
              (mulMatGen ops n (unitInvGen ops n hn p) k' ⟨i.val + j'.val, hk⟩)
          else ops.zero) =
        sumGen ops (List.range (kd.val + 1)) (fun u =>
          ops.mul (if h1 : u < n then p ⟨u, h1⟩ else ops.zero)
            (unitInvAuxGen ops n hn p (kd.val - u))) := by
      have h1 :
          sumGen ops (List.finRange n) (fun i =>
            if hk : i.val + j'.val < n then
              ops.mul (mulMatTGen ops n p i' i)
                (mulMatGen ops n (unitInvGen ops n hn p) k' ⟨i.val + j'.val, hk⟩)
            else ops.zero) =
          sumGen ops (List.range n) (fun iv =>
            if i'.val ≤ iv ∧ iv ≤ i'.val + kd.val then
              ops.mul (if h2 : iv - i'.val < n then p ⟨iv - i'.val, h2⟩ else ops.zero)
                (unitInvAuxGen ops n hn p (i'.val + kd.val - iv))
            else ops.zero) := by
        rw [← finRange_map_val_gen, sumGen_map]
        apply sumGen_congr ops; intro a _
        by_cases hc : i'.val ≤ a.val ∧ a.val ≤ i'.val + kd.val
        · have hk : a.val + j'.val < n := by have := k'.isLt; simp only [kd] at hc; omega
          have hle2 : a.val + j'.val ≤ k'.val := by simp only [kd] at hc; omega
          have hsub : k'.val - (a.val + j'.val) = i'.val + kd.val - a.val := by simp only [kd]; omega
          have h2 : a.val - i'.val < n := by omega
          simp only [hk, ↓reduceDIte, hc.1, hc.2, and_self, ↓reduceIte, h2, mulMatTGen,
            mulMatGen, unitInvGen, hle2, hsub]
        · simp only [hc, ↓reduceIte]
          by_cases hk : a.val + j'.val < n
          · simp only [hk, ↓reduceDIte, mulMatTGen, mulMatGen]
            by_cases hle1 : i'.val ≤ a.val
            · have hgt : ¬ (a.val + j'.val ≤ k'.val) := by simp only [kd] at hc; omega
              simp [hle1, hgt, ops.mul_zero]
            · simp [hle1, ops.zero_mul]
          · simp [hk]
      rw [h1]
      have hrange_split : ∀ (a b : Nat), List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
        intro a b; induction b with
        | zero => simp
        | succ b ih => rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.append_assoc]; simp
      let fn : Nat → α := fun iv =>
        if i'.val ≤ iv ∧ iv ≤ i'.val + kd.val then
          ops.mul (if h2 : iv - i'.val < n then p ⟨iv - i'.val, h2⟩ else ops.zero)
            (unitInvAuxGen ops n hn p (i'.val + kd.val - iv))
        else ops.zero
      have hn1 : n = (i'.val + (kd.val + 1)) + (n - (i'.val + kd.val + 1)) := by
        have := k'.isLt; simp only [kd]; omega
      change sumGen ops (List.range n) fn = _
      rw [sumGen_range_eq ops n _ hn1, hrange_split, hrange_split, sumGen_append, sumGen_append]
      have hz1 : sumGen ops (List.range i'.val) fn = ops.zero := by
        rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
        intro iv hiv
        have hiv' : iv < i'.val := List.mem_range.mp hiv
        have hnot : ¬ (i'.val ≤ iv ∧ iv ≤ i'.val + kd.val) := by omega
        simp only [fn, hnot, ↓reduceIte]
      have hz2 : sumGen ops ((List.range (n - (i'.val + kd.val + 1))).map (i'.val + (kd.val + 1) + ·)) fn = ops.zero := by
        rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
        intro iv hiv; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hiv
        have hnot : ¬ (i'.val ≤ i'.val + (kd.val + 1) + x ∧ i'.val + (kd.val + 1) + x ≤ i'.val + kd.val) := by omega
        simp only [fn, hnot, ↓reduceIte]
      rw [hz1, hz2, ops.zero_add, ops.add_zero, sumGen_map]
      apply sumGen_congr ops; intro u hu
      have hu' := List.mem_range.mp hu
      have hc : i'.val ≤ i'.val + u ∧ i'.val + u ≤ i'.val + kd.val := by omega
      have hsub1 : i'.val + u - i'.val = u := by omega
      have hsub2 : i'.val + kd.val - (i'.val + u) = kd.val - u := by omega
      simp [fn, hc, hsub1, hsub2]
    have hgoal :
        sumGen ops (List.finRange n) (fun i =>
          if hk : i.val + j'.val < n then
            ops.mul (mulMatTGen ops n p i' i)
              (mulMatGen ops n (unitInvGen ops n hn p) k' ⟨i.val + j'.val, hk⟩)
          else ops.zero) =
        sumGen ops (List.finRange n)
          (fun s => ops.mul (mulMatGen ops n p kd s) (unitInvGen ops n hn p s)) := by
      rw [h_lhs, h_rhs, sumGen_perm ops (List.reverse_perm _).symm, range_reverse_eq_gen, sumGen_map]
      apply sumGen_congr ops; intro t ht
      have ht' := List.mem_range.mp ht
      have hsub : kd.val - (kd.val - t) = t := by omega
      simp [hsub]
    rw [hgoal, hinv]
    by_cases heq : i'.val + j'.val = k'.val
    · have : kd.val = 0 := by simp [kd]; omega
      simp [heq, this]
    · have : kd.val ≠ 0 := by simp [kd]; omega
      simp [heq, this]
  · have hne : i'.val + j'.val ≠ k'.val := by omega
    simp only [hne, ↓reduceIte]
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro i _
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro k _
    unfold mulMatTGen mulMatGen
    by_cases h1 : i'.val ≤ i.val
    · by_cases h2 : k.val ≤ k'.val
      · have h3 : i.val + j'.val ≠ k.val := by omega
        simp [h1, h2, h3, ops.mul_zero]
      · simp [h1, h2, ops.mul_zero, ops.zero_mul]
    · simp [h1, ops.zero_mul]

theorem unit_aut_right_gen (n : Nat) (hn : 0 < n) (q : Fin n → α) (hq0 : q ⟨0, hn⟩ ≠ ops.zero) :
    ∀ i' j' k' : Fin n,
      transformTensorGen ops (PolyTruncGen ops n)
        (idMatGen ops n) (mulMatTGen ops n q) (mulMatGen ops n (unitInvGen ops n hn q)) i' j' k' =
      PolyTruncGen ops n i' j' k' := by
  intro i' j' k'
  have hL := unit_aut_left_gen ops n hn q hq0 j' i' k'
  unfold transformTensorGen PolyTruncGen at hL ⊢
  rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
  have hswap :
      sumGen ops (List.finRange n) (fun j => sumGen ops (List.finRange n) (fun i =>
        sumGen ops (List.finRange n) (fun k =>
          ops.mul (ops.mul (ops.mul (idMatGen ops n i' i) (mulMatTGen ops n q j' j))
            (mulMatGen ops n (unitInvGen ops n hn q) k' k))
            (if i.val + j.val = k.val then ops.one else ops.zero)))) =
      sumGen ops (List.finRange n) (fun j => sumGen ops (List.finRange n) (fun i =>
        sumGen ops (List.finRange n) (fun k =>
          ops.mul (ops.mul (ops.mul (mulMatTGen ops n q j' j) (idMatGen ops n i' i))
            (mulMatGen ops n (unitInvGen ops n hn q) k' k))
            (if j.val + i.val = k.val then ops.one else ops.zero)))) := by
    apply sumGen_congr ops; intro j _
    apply sumGen_congr ops; intro i _
    apply sumGen_congr ops; intro k _
    rw [Nat.add_comm i.val j.val, ops.mul_comm (idMatGen ops n i' i) (mulMatTGen ops n q j' j)]
  rw [hswap, hL, Nat.add_comm]

theorem mulMatTGen_inv_kills_below (n : Nat) (hn : 0 < n) (x : Fin n → α)
    (hx : x ⟨n - 1, by omega⟩ ≠ ops.zero) :
    let revx : Fin n → α := fun k => x ⟨n - 1 - k.val, by omega⟩
    have _hrev0 : revx ⟨0, hn⟩ ≠ ops.zero := by
      change x ⟨n - 1 - 0, by omega⟩ ≠ ops.zero
      simpa using hx
    ∀ i' : Fin n,
      matVecGen ops (mulMatTGen ops n (unitInvGen ops n hn revx)) x i' =
      (if i'.val = n - 1 then ops.one else ops.zero) := by
  intro revx hrev0 i'
  let k : Fin n := ⟨n - 1 - i'.val, by omega⟩
  have hinv := mul_unitInv_gen ops n hn revx hrev0 k
  have heq :
      matVecGen ops (mulMatTGen ops n (unitInvGen ops n hn revx)) x i' =
      sumGen ops (List.finRange n)
        (fun j => ops.mul (mulMatGen ops n (unitInvGen ops n hn revx) k j) (revx j)) := by
    unfold matVecGen
    have h1 :
        sumGen ops (List.finRange n)
          (fun p => ops.mul (mulMatTGen ops n (unitInvGen ops n hn revx) i' p) (x p)) =
        sumGen ops (List.range n) (fun pv =>
          if hp : pv < n then
            ops.mul (mulMatTGen ops n (unitInvGen ops n hn revx) i' ⟨pv, hp⟩) (x ⟨pv, hp⟩)
          else ops.zero) := by
      rw [← finRange_map_val_gen, sumGen_map]
      apply sumGen_congr ops; intro p _
      simp [p.isLt]
    have h2 :
        sumGen ops (List.finRange n)
          (fun j => ops.mul (mulMatGen ops n (unitInvGen ops n hn revx) k j) (revx j)) =
        sumGen ops (List.range n) (fun jv =>
          if hj : jv < n then
            ops.mul (mulMatGen ops n (unitInvGen ops n hn revx) k ⟨jv, hj⟩) (revx ⟨jv, hj⟩)
          else ops.zero) := by
      rw [← finRange_map_val_gen, sumGen_map]
      apply sumGen_congr ops; intro j _
      simp [j.isLt]
    rw [h1, h2]
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [sumGen_range_eq ops n ((n - 1) + 1) hn_eq, sumGen_perm ops (List.reverse_perm _).symm,
      range_reverse_eq_gen, sumGen_map]
    rw [sumGen_range_eq ops n ((n - 1) + 1) hn_eq]
    apply sumGen_congr ops; intro jv hjv
    have hjlt : jv < n := by have := List.mem_range.mp hjv; omega
    have hplt : n - 1 - jv < n := by omega
    simp only [hjlt, hplt, ↓reduceDIte, mulMatTGen, mulMatGen, revx]
    have hle_iff : (i'.val ≤ n - 1 - jv) ↔ (jv ≤ k.val) := by simp only [k]; omega
    by_cases hle : jv ≤ k.val
    · have hle' : i'.val ≤ n - 1 - jv := hle_iff.mpr hle
      have hsub : (n - 1 - jv) - i'.val = k.val - jv := by simp only [k]; omega
      simp [hle, hle', hsub]
    · have hle' : ¬ (i'.val ≤ n - 1 - jv) := fun h => hle (hle_iff.mp h)
      simp [hle, hle']
  rw [heq, hinv]
  have hk_iff : (k.val = 0) ↔ (i'.val = n - 1) := by simp only [k]; have := i'.isLt; omega
  by_cases h0 : i'.val = n - 1
  · have : k.val = 0 := hk_iff.mpr h0; simp [h0, this]
  · have : k.val ≠ 0 := fun e => h0 (hk_iff.mp e); simp [h0, this]

/-- **Generic Lemma 2.3 (Lower Bound)**:
    For any field `ops : FieldOps α` and any `n ≥ 2`, a rank-`r` bilinear scheme of
    `PolyTruncGen ops n` satisfies `2 ≤ r` and yields a rank-`(r - 2)` scheme of
    `PolyPartGen ops (n - 1) n`. -/
theorem T_rank_ge_M_add_two_gen (n r : Nat) (hn : 2 ≤ n)
    (u v w : Fin r → Fin n → α)
    (h : IsSchemeGen ops (PolyTruncGen ops n) r u v w) :
    2 ≤ r ∧ ∃ (u' v' : Fin (r - 2) → Fin (n - 1) → α) (w' : Fin (r - 2) → Fin n → α),
      IsSchemeGen ops (PolyPartGen ops (n - 1) n) (r - 2) u' v' w' := by
  have hn0 : 0 < n := by omega
  let eTop : Fin n := ⟨n - 1, by omega⟩
  let eBot : Fin n := ⟨0, hn0⟩
  -- Step 1: Find t1 with u t1 (n - 1) ≠ 0.
  have ht1_sum :
      sumGen ops (List.finRange r) (fun t => ops.mul (ops.mul (u t eTop) (v t eBot)) (w t eTop)) ≠
      ops.zero := by
    rw [h eTop eBot eTop]
    simp only [PolyTruncGen, eTop, eBot, Nat.add_zero, ↓reduceIte]
    exact ops.zero_ne_one.symm
  obtain ⟨t1, _, ht1_nz⟩ := exists_ne_zero_of_sumGen_ne_zero ops ht1_sum
  have hu_t1 : u t1 eTop ≠ ops.zero := by
    intro hz; apply ht1_nz; rw [hz, ops.zero_mul, ops.zero_mul]
  let revU : Fin n → α := fun k => u t1 ⟨n - 1 - k.val, by omega⟩
  have hrevU0 : revU eBot ≠ ops.zero := by
    change u t1 ⟨n - 1 - 0, by omega⟩ ≠ ops.zero
    simpa [eTop] using hu_t1
  let p : Fin n → α := unitInvGen ops n hn0 revU
  have hp0 : p eBot ≠ ops.zero := by
    change unitInvAuxGen ops n hn0 revU 0 ≠ ops.zero
    simp only [unitInvAuxGen]
    intro hz
    have h1 : ops.mul (revU eBot) (ops.inv (revU eBot)) = ops.one :=
      ops.mul_inv_cancel _ hrevU0
    rw [hz, ops.mul_zero] at h1
    exact ops.zero_ne_one h1
  let u1 := fun t => matVecGen ops (mulMatTGen ops n p) (u t)
  let v1 := fun t => matVecGen ops (idMatGen ops n) (v t)
  let w1 := fun t => matVecGen ops (mulMatGen ops n (unitInvGen ops n hn0 p)) (w t)
  have h1 : IsSchemeGen ops (PolyTruncGen ops n) r u1 v1 w1 :=
    IsSchemeGen_of_aut ops h (mulMatTGen ops n p) (idMatGen ops n)
      (mulMatGen ops n (unitInvGen ops n hn0 p)) (unit_aut_left_gen ops n hn0 p hp0)
  have hu1_t1 : ∀ i : Fin n, u1 t1 i = (if i.val = n - 1 then ops.one else ops.zero) :=
    mulMatTGen_inv_kills_below ops n hn0 (u t1) hu_t1
  -- Step 2: Find t2 with u1 t2 0 ≠ 0 and v1 t2 (n - 1) ≠ 0.
  have ht2_sum :
      sumGen ops (List.finRange r) (fun t => ops.mul (ops.mul (u1 t eBot) (v1 t eTop)) (w1 t eTop)) ≠
      ops.zero := by
    rw [h1 eBot eTop eTop]
    simp only [PolyTruncGen, eTop, eBot, Nat.zero_add, ↓reduceIte]
    exact ops.zero_ne_one.symm
  obtain ⟨t2, _, ht2_nz⟩ := exists_ne_zero_of_sumGen_ne_zero ops ht2_sum
  have hu1_t2_0 : u1 t2 eBot ≠ ops.zero := by
    intro hz; apply ht2_nz; rw [hz, ops.zero_mul, ops.zero_mul]
  have hv1_t2 : v1 t2 eTop ≠ ops.zero := by
    intro hz; apply ht2_nz; rw [hz, ops.mul_zero, ops.zero_mul]
  have ht1_ne_t2 : t1 ≠ t2 := by
    intro heq
    rw [← heq, hu1_t1 eBot] at hu1_t2_0
    have hne : ¬ ((0 : Nat) = n - 1) := by omega
    simp [eBot, hne] at hu1_t2_0
  have hr2 : 2 ≤ r := by
    have hlt1 := t1.isLt; have hlt2 := t2.isLt
    have hval : t1.val ≠ t2.val := fun e => ht1_ne_t2 (Fin.ext e)
    omega
  let revV : Fin n → α := fun k => v1 t2 ⟨n - 1 - k.val, by omega⟩
  have hrevV0 : revV eBot ≠ ops.zero := by
    change v1 t2 ⟨n - 1 - 0, by omega⟩ ≠ ops.zero
    simpa [eTop] using hv1_t2
  let q : Fin n → α := unitInvGen ops n hn0 revV
  have hq0 : q eBot ≠ ops.zero := by
    change unitInvAuxGen ops n hn0 revV 0 ≠ ops.zero
    simp only [unitInvAuxGen]
    intro hz
    have h1' : ops.mul (revV eBot) (ops.inv (revV eBot)) = ops.one :=
      ops.mul_inv_cancel _ hrevV0
    rw [hz, ops.mul_zero] at h1'
    exact ops.zero_ne_one h1'
  let u2 := fun t => matVecGen ops (idMatGen ops n) (u1 t)
  let v2 := fun t => matVecGen ops (mulMatTGen ops n q) (v1 t)
  let w2 := fun t => matVecGen ops (mulMatGen ops n (unitInvGen ops n hn0 q)) (w1 t)
  have h2 : IsSchemeGen ops (PolyTruncGen ops n) r u2 v2 w2 :=
    IsSchemeGen_of_aut ops h1 (idMatGen ops n) (mulMatTGen ops n q)
      (mulMatGen ops n (unitInvGen ops n hn0 q)) (unit_aut_right_gen ops n hn0 q hq0)
  have hu2_t1 : ∀ i : Fin n, u2 t1 i = (if i.val = n - 1 then ops.one else ops.zero) := by
    intro i; simp only [u2, matVecGen_id]; exact hu1_t1 i
  have hv2_t2 : ∀ j : Fin n, v2 t2 j = (if j.val = n - 1 then ops.one else ops.zero) :=
    mulMatTGen_inv_kills_below ops n hn0 (v1 t2) hv1_t2
  -- Step 3: Drop t1 and t2 and restrict i, j to Fin (n - 1).
  let rem : List (Fin r) := ((List.finRange r).erase t1).erase t2
  have ht2_mem_er : t2 ∈ (List.finRange r).erase t1 := by
    have hp := List.perm_cons_erase (List.mem_finRange t1)
    have hmem : t2 ∈ t1 :: (List.finRange r).erase t1 := hp.mem_iff.mp (List.mem_finRange t2)
    rcases List.mem_cons.mp hmem with hEq | hIn
    · exact absurd hEq.symm ht1_ne_t2
    · exact hIn
  have hrem_len : rem.length = r - 2 := by
    have hlen1 := List.length_erase_of_mem (List.mem_finRange t1)
    have hlen2 := List.length_erase_of_mem ht2_mem_er
    simp only [List.length_finRange] at hlen1
    simp only [rem, hlen2, hlen1]
    omega
  let idx : Fin (r - 2) → Fin r := fun s => rem[s.val]'(by omega)
  let u' : Fin (r - 2) → Fin (n - 1) → α := fun s i => u2 (idx s) ⟨i.val, by omega⟩
  let v' : Fin (r - 2) → Fin (n - 1) → α := fun s j => v2 (idx s) ⟨j.val, by omega⟩
  let w' : Fin (r - 2) → Fin n → α := fun s k => w2 (idx s) k
  refine ⟨hr2, u', v', w', ?_⟩
  intro i j k
  let iN : Fin n := ⟨i.val, by omega⟩
  let jN : Fin n := ⟨j.val, by omega⟩
  have hfull := h2 iN jN k
  have h_eq_rem :
      sumGen ops rem (fun t => ops.mul (ops.mul (u2 t iN) (v2 t jN)) (w2 t k)) =
      sumGen ops (List.finRange (r - 2)) (fun s => ops.mul (ops.mul (u' s i) (v' s j)) (w' s k)) := by
    have hrem_map : rem = (List.finRange (r - 2)).map idx := by
      apply List.ext_getElem
      · simp [hrem_len]
      · intro a ha1 ha2; simp [idx]
    rw [hrem_map, sumGen_map]
  rw [← h_eq_rem]
  have hp1 : (List.finRange r).Perm (t1 :: (List.finRange r).erase t1) :=
    List.perm_cons_erase (List.mem_finRange t1)
  have hp2 : ((List.finRange r).erase t1).Perm (t2 :: rem) :=
    List.perm_cons_erase ht2_mem_er
  rw [sumGen_perm ops hp1, sumGen, sumGen_perm ops hp2, sumGen] at hfull
  have hu_t1_z : u2 t1 iN = ops.zero := by
    rw [hu2_t1 iN]
    have : iN.val ≠ n - 1 := by simp only [iN]; have := i.isLt; omega
    simp [this]
  have hv_t2_z : v2 t2 jN = ops.zero := by
    rw [hv2_t2 jN]
    have : jN.val ≠ n - 1 := by simp only [jN]; have := j.isLt; omega
    simp [this]
  rw [hu_t1_z, hv_t2_z, ops.zero_mul, ops.zero_mul, ops.mul_zero, ops.zero_mul,
      ops.zero_add, ops.zero_add] at hfull
  exact hfull

/-- **Generic Lemma 2.3 (Upper Bound)**:
    For `n ≥ 2`, any rank-`r` scheme of `PolyPartGen ops (n - 1) n` lifts to a rank-`(r + 2)`
    scheme of `PolyTruncGen ops n`. -/
theorem T_rank_le_M_add_two_gen (n r : Nat) (hn : 2 ≤ n)
    (u' v' : Fin r → Fin (n - 1) → α) (w' : Fin r → Fin n → α)
    (h : IsSchemeGen ops (PolyPartGen ops (n - 1) n) r u' v' w') :
    HasSchemeGen ops (PolyTruncGen ops n) (r + 2) := by
  let u : Fin (r + 2) → Fin n → α := fun t i =>
    if ht : t.val < r then
      if hi : i.val < n - 1 then u' ⟨t.val, ht⟩ ⟨i.val, hi⟩ else ops.zero
    else if t.val = r then
      if i.val = n - 1 then ops.one else ops.zero
    else
      if i.val = 0 then ops.one else ops.zero
  let v : Fin (r + 2) → Fin n → α := fun t j =>
    if ht : t.val < r then
      if hj : j.val < n - 1 then v' ⟨t.val, ht⟩ ⟨j.val, hj⟩ else ops.zero
    else if t.val = r then
      if j.val = 0 then ops.one else ops.zero
    else
      if j.val = n - 1 then ops.one else ops.zero
  let w : Fin (r + 2) → Fin n → α := fun t k =>
    if ht : t.val < r then w' ⟨t.val, ht⟩ k
    else if k.val = n - 1 then ops.one else ops.zero
  refine ⟨u, v, w, ?_⟩
  intro i j k
  have hsplit :
      sumGen ops (List.finRange (r + 2)) (fun t => ops.mul (ops.mul (u t i) (v t j)) (w t k)) =
      ops.add
        (sumGen ops (List.finRange r) (fun s =>
          ops.mul (ops.mul (u ⟨s.val, by omega⟩ i) (v ⟨s.val, by omega⟩ j)) (w ⟨s.val, by omega⟩ k)))
        (ops.add
          (ops.mul (ops.mul (u ⟨r, by omega⟩ i) (v ⟨r, by omega⟩ j)) (w ⟨r, by omega⟩ k))
          (ops.mul (ops.mul (u ⟨r + 1, by omega⟩ i) (v ⟨r + 1, by omega⟩ j)) (w ⟨r + 1, by omega⟩ k))) := by
    have hfr : List.finRange (r + 2) =
        (List.finRange r).map (fun s : Fin r => (⟨s.val, by omega⟩ : Fin (r + 2))) ++
        [⟨r, by omega⟩, ⟨r + 1, by omega⟩] := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.length_finRange] at h1
        rw [List.getElem_finRange]
        by_cases hidx : idx < r
        · simp [List.getElem_append_left, hidx]
        · have : idx = r ∨ idx = r + 1 := by omega
          rcases this with rfl | rfl <;> simp [List.getElem_append_right]
    rw [hfr, sumGen_append, sumGen_map]
    simp only [sumGen, ops.add_zero]
  rw [hsplit]
  have htr_r :
      ops.mul (ops.mul (u ⟨r, by omega⟩ i) (v ⟨r, by omega⟩ j)) (w ⟨r, by omega⟩ k) =
      if i.val = n - 1 ∧ j.val = 0 ∧ k.val = n - 1 then ops.one else ops.zero := by
    simp only [u, v, w, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
    by_cases hi : i.val = n - 1 <;> by_cases hj : j.val = 0 <;> by_cases hk : k.val = n - 1 <;>
      simp [hi, hj, hk, ops.one_mul, ops.zero_mul]
  have htr_r1 :
      ops.mul (ops.mul (u ⟨r + 1, by omega⟩ i) (v ⟨r + 1, by omega⟩ j)) (w ⟨r + 1, by omega⟩ k) =
      if i.val = 0 ∧ j.val = n - 1 ∧ k.val = n - 1 then ops.one else ops.zero := by
    have h1 : ¬ (r + 1 < r) := by omega
    have h2 : ¬ (r + 1 = r) := by omega
    simp only [u, v, w, h1, ↓reduceDIte, h2, ↓reduceIte]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = n - 1 <;> by_cases hk : k.val = n - 1 <;>
      simp [hi, hj, hk, ops.one_mul, ops.zero_mul]
  rw [htr_r, htr_r1]
  by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
  · have hsum_main :
        sumGen ops (List.finRange r) (fun s =>
          ops.mul (ops.mul (u ⟨s.val, by omega⟩ i) (v ⟨s.val, by omega⟩ j)) (w ⟨s.val, by omega⟩ k)) =
        PolyPartGen ops (n - 1) n ⟨i.val, hi⟩ ⟨j.val, hj⟩ k := by
      rw [← h ⟨i.val, hi⟩ ⟨j.val, hj⟩ k]
      apply sumGen_congr ops; intro s _
      simp [u, v, w, s.isLt, hi, hj]
    have hi_ne : i.val ≠ n - 1 := by omega
    have hj_ne : j.val ≠ n - 1 := by omega
    rw [hsum_main]
    simp [PolyPartGen, PolyTruncGen, hi_ne, hj_ne, ops.add_zero]
  · have hsum_zero :
        sumGen ops (List.finRange r) (fun s =>
          ops.mul (ops.mul (u ⟨s.val, by omega⟩ i) (v ⟨s.val, by omega⟩ j)) (w ⟨s.val, by omega⟩ k)) =
        ops.zero := by
      rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
      intro s _; simp [v, s.isLt, hj, ops.mul_zero, ops.zero_mul]
    have hj_eq : j.val = n - 1 := by have := j.isLt; omega
    have hi_ne : i.val ≠ n - 1 := by omega
    rw [hsum_zero, ops.zero_add]
    simp only [hi_ne, hj_eq, false_and, true_and, ↓reduceIte, ops.zero_add, PolyTruncGen]
    by_cases hk : k.val = n - 1 <;> by_cases hi0 : i.val = 0
    · simp [hi0, hk]
    · have _hneq : i.val + (n - 1) ≠ k.val := by have := k.isLt; omega
      simp [hi0, hk]
    · have h1 : (n - 1 = k.val) = False := eq_false (fun e => hk e.symm)
      have h2 : (k.val = n - 1) = False := eq_false hk
      simp [hi0, h1, h2]
    · have hneq : i.val + (n - 1) ≠ k.val := by have := k.isLt; omega
      simp [hi0, hk, hneq]
  · have hsum_zero :
        sumGen ops (List.finRange r) (fun s =>
          ops.mul (ops.mul (u ⟨s.val, by omega⟩ i) (v ⟨s.val, by omega⟩ j)) (w ⟨s.val, by omega⟩ k)) =
        ops.zero := by
      rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
      intro s _; simp [u, s.isLt, hi, ops.zero_mul]
    have hi_eq : i.val = n - 1 := by have := i.isLt; omega
    have hj_ne : j.val ≠ n - 1 := by omega
    rw [hsum_zero, ops.zero_add]
    simp only [hj_ne, hi_eq, false_and, and_false, true_and, ↓reduceIte, ops.add_zero, PolyTruncGen]
    by_cases hk : k.val = n - 1 <;> by_cases hj0 : j.val = 0
    · simp [hj0, hk]
    · have _hneq : (n - 1) + j.val ≠ k.val := by have := k.isLt; omega
      simp [hj0, hk]
    · have h1 : (n - 1 = k.val) = False := eq_false (fun e => hk e.symm)
      have h2 : (k.val = n - 1) = False := eq_false hk
      simp [hj0, h1, h2]
    · have hneq : (n - 1) + j.val ≠ k.val := by have := k.isLt; omega
      simp [hj0, hk, hneq]
  · have hsum_zero :
        sumGen ops (List.finRange r) (fun s =>
          ops.mul (ops.mul (u ⟨s.val, by omega⟩ i) (v ⟨s.val, by omega⟩ j)) (w ⟨s.val, by omega⟩ k)) =
        ops.zero := by
      rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
      intro s _; simp [u, s.isLt, hi, ops.zero_mul]
    have hi_eq : i.val = n - 1 := by have := i.isLt; omega
    have hj_eq : j.val = n - 1 := by have := j.isLt; omega
    have hi_ne0 : i.val ≠ 0 := by omega
    have hj_ne0 : j.val ≠ 0 := by omega
    have hsum_neq : i.val + j.val ≠ k.val := by have := k.isLt; omega
    rw [hsum_zero, ops.zero_add]
    simp [hi_ne0, hj_ne0, ops.add_zero, PolyTruncGen, hsum_neq]

end GenericLemma23

/-! ### `F2` and `F3` Specializations of Lemma 2.3 -/

theorem T_rank_ge_M_add_two_F2 (n r : Nat) (hn : 2 ≤ n)
    (u v w : Fin r → Fin n → Bool)
    (h : IsScheme3 (PolyTruncF2 n) r u v w) :
    2 ≤ r ∧ ∃ (u' v' : Fin (r - 2) → Fin (n - 1) → Bool) (w' : Fin (r - 2) → Fin n → Bool),
      IsScheme3 (PolyPartF2 (n - 1) n) (r - 2) u' v' w' := by
  have hg : IsSchemeGen fieldOpsF2 (PolyTruncGen fieldOpsF2 n) r u v w := by
    rw [polyTruncGen_F2_eq]
    exact (isSchemeGen_F2_iff _ u v w).mpr h
  obtain ⟨hr2, u', v', w', hsub⟩ := T_rank_ge_M_add_two_gen fieldOpsF2 n r hn u v w hg
  rw [polyPartGen_F2_eq] at hsub
  exact ⟨hr2, u', v', w', (isSchemeGen_F2_iff _ u' v' w').mp hsub⟩

theorem T_rank_le_M_add_two_F2 (n r : Nat) (hn : 2 ≤ n)
    (u' v' : Fin r → Fin (n - 1) → Bool) (w' : Fin r → Fin n → Bool)
    (h : IsScheme3 (PolyPartF2 (n - 1) n) r u' v' w') :
    HasSchemeF2 (PolyTruncF2 n) (r + 2) := by
  have hg : IsSchemeGen fieldOpsF2 (PolyPartGen fieldOpsF2 (n - 1) n) r u' v' w' := by
    rw [polyPartGen_F2_eq]
    exact (isSchemeGen_F2_iff _ u' v' w').mpr h
  have hres := T_rank_le_M_add_two_gen fieldOpsF2 n r hn u' v' w' hg
  rw [polyTruncGen_F2_eq] at hres
  exact (hasSchemeGen_F2_iff _ (r + 2)).mp hres

theorem T_rank_ge_M_add_two_F3 (n r : Nat) (hn : 2 ≤ n)
    (u v w : Fin r → Fin n → F3)
    (h : IsScheme3F3 (PolyTruncF3 n) r u v w) :
    2 ≤ r ∧ ∃ (u' v' : Fin (r - 2) → Fin (n - 1) → F3) (w' : Fin (r - 2) → Fin n → F3),
      IsScheme3F3 (PolyPartF3 (n - 1) n) (r - 2) u' v' w' := by
  have hg : IsSchemeGen fieldOpsF3 (PolyTruncGen fieldOpsF3 n) r u v w :=
    (isSchemeGen_F3_iff _ u v w).mpr h
  obtain ⟨hr2, u', v', w', hsub⟩ := T_rank_ge_M_add_two_gen fieldOpsF3 n r hn u v w hg
  exact ⟨hr2, u', v', w', (isSchemeGen_F3_iff _ u' v' w').mp hsub⟩

theorem T_rank_le_M_add_two_F3 (n r : Nat) (hn : 2 ≤ n)
    (u' v' : Fin r → Fin (n - 1) → F3) (w' : Fin r → Fin n → F3)
    (h : IsScheme3F3 (PolyPartF3 (n - 1) n) r u' v' w') :
    HasSchemeF3 (PolyTruncF3 n) (r + 2) := by
  have hg : IsSchemeGen fieldOpsF3 (PolyPartGen fieldOpsF3 (n - 1) n) r u' v' w' :=
    (isSchemeGen_F3_iff _ u' v' w').mpr h
  exact (hasSchemeGen_F3_iff _ (r + 2)).mp
    (T_rank_le_M_add_two_gen fieldOpsF3 n r hn u' v' w' hg)

/-! ## Section 2: Sandwich / Restriction Monotonicity -/

theorem HasSchemeGen_mono {α : Type} (ops : FieldOps α) {na nb nc : Nat}
    {T : Fin na → Fin nb → Fin nc → α} {r1 r2 : Nat} (hr : r1 ≤ r2)
    (h : HasSchemeGen ops T r1) : HasSchemeGen ops T r2 := by
  obtain ⟨u, v, w, hsch⟩ := h
  let u' : Fin r2 → Fin na → α := fun t i => if ht : t.val < r1 then u ⟨t.val, ht⟩ i else ops.zero
  let v' : Fin r2 → Fin nb → α := fun t j => if ht : t.val < r1 then v ⟨t.val, ht⟩ j else ops.zero
  let w' : Fin r2 → Fin nc → α := fun t k => if ht : t.val < r1 then w ⟨t.val, ht⟩ k else ops.zero
  refine ⟨u', v', w', ?_⟩
  intro i j k
  have hsplit : List.finRange r2 =
      (List.finRange r1).map (fun s : Fin r1 => (⟨s.val, Nat.lt_of_lt_of_le s.isLt hr⟩ : Fin r2)) ++
      (List.finRange (r2 - r1)).map (fun s : Fin (r2 - r1) => (⟨r1 + s.val, by omega⟩ : Fin r2)) := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2
      simp only [List.length_finRange] at h1
      rw [List.getElem_finRange]
      by_cases hidx : idx < r1
      · simp [hidx]
      · rw [List.getElem_append_right (by simp; omega)]
        apply Fin.ext
        simp; omega
  rw [hsplit, sumGen_append, sumGen_map, sumGen_map]
  have hmain :
      sumGen ops (List.finRange r1) (fun s =>
        ops.mul (ops.mul (u' ⟨s.val, Nat.lt_of_lt_of_le s.isLt hr⟩ i)
          (v' ⟨s.val, Nat.lt_of_lt_of_le s.isLt hr⟩ j))
          (w' ⟨s.val, Nat.lt_of_lt_of_le s.isLt hr⟩ k)) = T i j k := by
    rw [← hsch i j k]
    apply sumGen_congr ops; intro s _; simp [u', v', w', s.isLt]
  have htail :
      sumGen ops (List.finRange (r2 - r1)) (fun s =>
        ops.mul (ops.mul (u' ⟨r1 + s.val, by omega⟩ i) (v' ⟨r1 + s.val, by omega⟩ j))
          (w' ⟨r1 + s.val, by omega⟩ k)) = ops.zero := by
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro s _
    have hnot : ¬ (r1 + s.val < r1) := by omega
    simp [u', hnot, ops.zero_mul]
  rw [hmain, htail, ops.add_zero]

theorem HasSchemeF2_mono {na nb nc : Nat} {T : Fin na → Fin nb → Fin nc → Bool}
    {r1 r2 : Nat} (hr : r1 ≤ r2) (h : HasSchemeF2 T r1) : HasSchemeF2 T r2 :=
  (hasSchemeGen_F2_iff T r2).mp (HasSchemeGen_mono fieldOpsF2 hr ((hasSchemeGen_F2_iff T r1).mpr h))

theorem HasSchemeF3_mono {na nb nc : Nat} {T : Fin na → Fin nb → Fin nc → F3}
    {r1 r2 : Nat} (hr : r1 ≤ r2) (h : HasSchemeF3 T r1) : HasSchemeF3 T r2 :=
  (hasSchemeGen_F3_iff T r2).mp (HasSchemeGen_mono fieldOpsF3 hr ((hasSchemeGen_F3_iff T r1).mpr h))

theorem RankLeGen.refl {α : Type} (ops : FieldOps α) {na nb nc : Nat}
    (T : Fin na → Fin nb → Fin nc → α) : RankLeGen ops T T :=
  fun _ h => h

theorem RankLeGen.trans {α : Type} (ops : FieldOps α) {na1 nb1 nc1 na2 nb2 nc2 na3 nb3 nc3 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → α}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → α}
    {T3 : Fin na3 → Fin nb3 → Fin nc3 → α}
    (h12 : RankLeGen ops T1 T2) (h23 : RankLeGen ops T2 T3) : RankLeGen ops T1 T3 :=
  fun r hr => h12 r (h23 r hr)

theorem RankLeGen.no_scheme {α : Type} (ops : FieldOps α) {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → α}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → α}
    (hle : RankLeGen ops T1 T2) {r : Nat} (hno : ¬ HasSchemeGen ops T1 r) :
    ¬ HasSchemeGen ops T2 r :=
  fun h => hno (hle r h)

theorem RankLeF2.refl {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → Bool) : RankLeF2 T T :=
  fun _ h => h

theorem RankLeF2.trans {na1 nb1 nc1 na2 nb2 nc2 na3 nb3 nc3 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool}
    {T3 : Fin na3 → Fin nb3 → Fin nc3 → Bool}
    (h12 : RankLeF2 T1 T2) (h23 : RankLeF2 T2 T3) : RankLeF2 T1 T3 :=
  fun r hr => h12 r (h23 r hr)

theorem RankLeF2.no_scheme {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool}
    (hle : RankLeF2 T1 T2) {r : Nat} (hno : ¬ HasSchemeF2 T1 r) : ¬ HasSchemeF2 T2 r :=
  fun h => hno (hle r h)

theorem RankLeF3.refl {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → F3) : RankLeF3 T T :=
  fun _ h => h

theorem RankLeF3.trans {na1 nb1 nc1 na2 nb2 nc2 na3 nb3 nc3 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → F3}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → F3}
    {T3 : Fin na3 → Fin nb3 → Fin nc3 → F3}
    (h12 : RankLeF3 T1 T2) (h23 : RankLeF3 T2 T3) : RankLeF3 T1 T3 :=
  fun r hr => h12 r (h23 r hr)

theorem RankLeF3.no_scheme {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → F3}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → F3}
    (hle : RankLeF3 T1 T2) {r : Nat} (hno : ¬ HasSchemeF3 T1 r) : ¬ HasSchemeF3 T2 r :=
  fun h => hno (hle r h)

/-- Transform monotonicity over `F_2` (`CoreLemmas.IsScheme3_transform`). -/
theorem IsScheme3_transform_rank_le {na nb nc na' nb' nc' : Nat}
    (T : Fin na → Fin nb → Fin nc → Bool)
    (A : Fin na' → Fin na → Bool) (B : Fin nb' → Fin nb → Bool) (C : Fin nc' → Fin nc → Bool) :
    RankLeF2 (transformTensor T A B C) T := by
  intro r ⟨u, v, w, h⟩
  exact ⟨_, _, _, IsScheme3_transform h A B C⟩

/-- Transform monotonicity over `F_3` (`F3Meaning.IsScheme3F3_transform`). -/
theorem IsScheme3F3_transform_rank_le {na nb nc na' nb' nc' : Nat}
    (T : Fin na → Fin nb → Fin nc → F3)
    (A : Fin na' → Fin na → F3) (B : Fin nb' → Fin nb → F3) (C : Fin nc' → Fin nc → F3) :
    RankLeF3 (transformTensorF3 T A B C) T := by
  intro r ⟨u, v, w, h⟩
  exact ⟨_, _, _, IsScheme3F3_transform h A B C⟩

/-- Generic transform monotonicity over `FieldOps α`. -/
theorem RankLeGen_transform {α : Type} (ops : FieldOps α) {na nb nc na' nb' nc' : Nat}
    (T : Fin na → Fin nb → Fin nc → α)
    (A : Fin na' → Fin na → α) (B : Fin nb' → Fin nb → α) (C : Fin nc' → Fin nc → α) :
    RankLeGen ops (transformTensorGen ops T A B C) T := by
  intro r ⟨u, v, w, h⟩
  exact ⟨_, _, _, IsSchemeGen_transform ops h A B C⟩

/-- Coordinate embedding matrix `Fin m → Fin n → α`. -/
def embedMatGen {α : Type} (ops : FieldOps α) (m n : Nat) : Fin m → Fin n → α :=
  fun i' i => if i'.val = i.val then ops.one else ops.zero

def embedMatF2 (m n : Nat) : Fin m → Fin n → Bool :=
  fun i' i => decide (i'.val = i.val)

def embedMatF3 (m n : Nat) : Fin m → Fin n → F3 :=
  embedMatGen fieldOpsF3 m n

theorem transformTensorGen_embed_part {α : Type} (ops : FieldOps α)
    {n1 l1 n2 l2 : Nat} (hn : n1 ≤ n2) (hl : l1 ≤ l2) :
    transformTensorGen ops (PolyPartGen ops n2 l2)
      (embedMatGen ops n1 n2) (embedMatGen ops n1 n2) (embedMatGen ops l1 l2) =
    PolyPartGen ops n1 l1 := by
  funext i' j' k'
  unfold transformTensorGen embedMatGen PolyPartGen
  let i0 : Fin n2 := ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt hn⟩
  let j0 : Fin n2 := ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt hn⟩
  let k0 : Fin l2 := ⟨k'.val, Nat.lt_of_lt_of_le k'.isLt hl⟩
  rw [sumGen_singleton_fin ops i0]
  · rw [sumGen_singleton_fin ops j0]
    · rw [sumGen_singleton_fin ops k0]
      · simp [i0, j0, k0, ops.one_mul]
      · intro k hk
        have hne : k'.val ≠ k.val := fun e => hk (Fin.ext e.symm)
        simp [hne, ops.mul_zero, ops.zero_mul]
    · intro j hj
      rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
      intro k _
      have hne : j'.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [hne, ops.mul_zero, ops.zero_mul]
  · intro i hi
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro j _
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro k _
    have hne : i'.val ≠ i.val := fun e => hi (Fin.ext e.symm)
    simp [hne, ops.zero_mul]

theorem transformTensorGen_embed_part_full {α : Type} (ops : FieldOps α) (n l : Nat) :
    transformTensorGen ops (PolyFullGen ops n)
      (embedMatGen ops n n) (embedMatGen ops n n) (embedMatGen ops l (2 * n - 1)) =
    PolyPartGen ops n l := by
  funext i' j' k'
  unfold transformTensorGen embedMatGen PolyFullGen PolyPartGen
  rw [sumGen_singleton_fin ops i']
  · rw [sumGen_singleton_fin ops j']
    · by_cases hk : k'.val < 2 * n - 1
      · let k0 : Fin (2 * n - 1) := ⟨k'.val, hk⟩
        rw [sumGen_singleton_fin ops k0]
        · simp [k0, ops.one_mul]
        · intro k hne
          have hne' : k'.val ≠ k.val := fun e => hne (Fin.ext e.symm)
          simp [hne', ops.mul_zero, ops.zero_mul]
      · have hne_sum : i'.val + j'.val ≠ k'.val := by
          have := i'.isLt; have := j'.isLt; omega
        simp only [hne_sum, ↓reduceIte]
        rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
        intro k _
        have hne : k'.val ≠ k.val := by have := k.isLt; omega
        simp [hne, ops.mul_zero, ops.zero_mul]
    · intro j hj
      rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
      intro k _
      have hne : j'.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [hne, ops.mul_zero, ops.zero_mul]
  · intro i hi
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro j _
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro k _
    have hne : i'.val ≠ i.val := fun e => hi (Fin.ext e.symm)
    simp [hne, ops.zero_mul]

theorem PolyTruncGen_le_PolyPartGen {α : Type} (ops : FieldOps α) (n : Nat) :
    RankLeGen ops (PolyTruncGen ops n) (PolyPartGen ops n n) :=
  fun _ h => h

theorem PolyPartGen_le_PolyTruncGen {α : Type} (ops : FieldOps α) (n : Nat) :
    RankLeGen ops (PolyPartGen ops n n) (PolyTruncGen ops n) :=
  fun _ h => h

theorem PolyPartGen_mono {α : Type} (ops : FieldOps α) {n1 l1 n2 l2 : Nat}
    (hn : n1 ≤ n2) (hl : l1 ≤ l2) :
    RankLeGen ops (PolyPartGen ops n1 l1) (PolyPartGen ops n2 l2) := by
  rw [← transformTensorGen_embed_part ops hn hl]
  exact RankLeGen_transform ops _ _ _ _

theorem PolyPartGen_le_PolyFullGen {α : Type} (ops : FieldOps α) (n l : Nat) :
    RankLeGen ops (PolyPartGen ops n l) (PolyFullGen ops n) := by
  rw [← transformTensorGen_embed_part_full ops n l]
  exact RankLeGen_transform ops _ _ _ _

theorem PolyTruncGen_le_PolyFullGen {α : Type} (ops : FieldOps α) (n : Nat) :
    RankLeGen ops (PolyTruncGen ops n) (PolyFullGen ops n) :=
  (PolyTruncGen_le_PolyPartGen ops n).trans ops (PolyPartGen_le_PolyFullGen ops n n)

/-! ### `F2` and `F3` Sandwich Corollaries & Combined `T_n ≥ T_{n-1} + 2` -/

theorem PolyTruncF2_le_PolyPartF2 (n : Nat) : RankLeF2 (PolyTruncF2 n) (PolyPartF2 n n) :=
  fun _ h => h

theorem PolyPartF2_le_PolyTruncF2 (n : Nat) : RankLeF2 (PolyPartF2 n n) (PolyTruncF2 n) :=
  fun _ h => h

theorem PolyPartF2_mono {n1 l1 n2 l2 : Nat} (hn : n1 ≤ n2) (hl : l1 ≤ l2) :
    RankLeF2 (PolyPartF2 n1 l1) (PolyPartF2 n2 l2) := by
  rw [← rankLeGen_F2_iff, ← polyPartGen_F2_eq, ← polyPartGen_F2_eq]
  exact PolyPartGen_mono fieldOpsF2 hn hl

theorem PolyPartF2_le_PolyFullF2 (n l : Nat) :
    RankLeF2 (PolyPartF2 n l) (PolyFullF2 n) := by
  rw [← rankLeGen_F2_iff, ← polyPartGen_F2_eq, ← polyFullGen_F2_eq]
  exact PolyPartGen_le_PolyFullGen fieldOpsF2 n l

theorem PolyTruncF2_le_PolyFullF2 (n : Nat) :
    RankLeF2 (PolyTruncF2 n) (PolyFullF2 n) :=
  (PolyTruncF2_le_PolyPartF2 n).trans (PolyPartF2_le_PolyFullF2 n n)

theorem PolyTruncF3_le_PolyPartF3 (n : Nat) : RankLeF3 (PolyTruncF3 n) (PolyPartF3 n n) :=
  fun _ h => h

theorem PolyPartF3_le_PolyTruncF3 (n : Nat) : RankLeF3 (PolyPartF3 n n) (PolyTruncF3 n) :=
  fun _ h => h

theorem PolyPartF3_mono {n1 l1 n2 l2 : Nat} (hn : n1 ≤ n2) (hl : l1 ≤ l2) :
    RankLeF3 (PolyPartF3 n1 l1) (PolyPartF3 n2 l2) := by
  rw [← rankLeGen_F3_iff]
  exact PolyPartGen_mono fieldOpsF3 hn hl

theorem PolyPartF3_le_PolyFullF3 (n l : Nat) :
    RankLeF3 (PolyPartF3 n l) (PolyFullF3 n) := by
  rw [← rankLeGen_F3_iff]
  exact PolyPartGen_le_PolyFullGen fieldOpsF3 n l

theorem PolyTruncF3_le_PolyFullF3 (n : Nat) :
    RankLeF3 (PolyTruncF3 n) (PolyFullF3 n) :=
  (PolyTruncF3_le_PolyPartF3 n).trans (PolyPartF3_le_PolyFullF3 n n)

theorem T_rank_ge_T_pred_add_two_gen {α : Type} (ops : FieldOps α) (n r : Nat) (hn : 2 ≤ n)
    (h : HasSchemeGen ops (PolyTruncGen ops n) r) :
    2 ≤ r ∧ HasSchemeGen ops (PolyTruncGen ops (n - 1)) (r - 2) := by
  obtain ⟨u, v, w, hs⟩ := h
  obtain ⟨hr2, u', v', w', hm⟩ := T_rank_ge_M_add_two_gen ops n r hn u v w hs
  have hle : RankLeGen ops (PolyTruncGen ops (n - 1)) (PolyPartGen ops (n - 1) n) :=
    (PolyTruncGen_le_PolyPartGen ops (n - 1)).trans ops
      (PolyPartGen_mono ops (Nat.le_refl (n - 1)) (by omega))
  exact ⟨hr2, hle (r - 2) ⟨u', v', w', hm⟩⟩

theorem T_rank_ge_T_pred_add_two_F2 (n r : Nat) (hn : 2 ≤ n)
    (h : HasSchemeF2 (PolyTruncF2 n) r) :
    2 ≤ r ∧ HasSchemeF2 (PolyTruncF2 (n - 1)) (r - 2) := by
  have hg := (hasSchemeGen_F2_iff (PolyTruncF2 n) r).mpr h
  rw [← polyTruncGen_F2_eq] at hg
  obtain ⟨hr2, hpred⟩ := T_rank_ge_T_pred_add_two_gen fieldOpsF2 n r hn hg
  rw [polyTruncGen_F2_eq] at hpred
  exact ⟨hr2, (hasSchemeGen_F2_iff (PolyTruncF2 (n - 1)) (r - 2)).mp hpred⟩

theorem T_rank_ge_T_pred_add_two_F3 (n r : Nat) (hn : 2 ≤ n)
    (h : HasSchemeF3 (PolyTruncF3 n) r) :
    2 ≤ r ∧ HasSchemeF3 (PolyTruncF3 (n - 1)) (r - 2) := by
  have hg := (hasSchemeGen_F3_iff (PolyTruncF3 n) r).mpr h
  obtain ⟨hr2, hpred⟩ := T_rank_ge_T_pred_add_two_gen fieldOpsF3 n r hn hg
  exact ⟨hr2, (hasSchemeGen_F3_iff (PolyTruncF3 (n - 1)) (r - 2)).mp hpred⟩

/-! ## Section 3: Kronecker Submultiplicativity & Direct-Sum Additivity -/

/-- Row-major product index bijection `Fin n1 × Fin n2 → Fin (n1 * n2)`. -/
def pairToFin {n1 n2 : Nat} (p : Fin n1 × Fin n2) : Fin (n1 * n2) :=
  ⟨p.1.val * n2 + p.2.val, by
    have h1 : p.1.val + 1 ≤ n1 := p.1.isLt
    have h2 : p.2.val < n2 := p.2.isLt
    have h3 : (p.1.val + 1) * n2 ≤ n1 * n2 := Nat.mul_le_mul_right n2 h1
    rw [Nat.succ_mul] at h3
    omega⟩

/-- Inverse row-major index bijection `Fin (n1 * n2) → Fin n1 × Fin n2`. -/
def finToPair {n1 n2 : Nat} (x : Fin (n1 * n2)) : Fin n1 × Fin n2 :=
  have hn2 : 0 < n2 :=
    Nat.pos_of_ne_zero (fun h => by subst h; simp at x; exact Nat.not_lt_zero _ x.isLt)
  have hx : x.val < n2 * n1 := Nat.mul_comm n1 n2 ▸ x.isLt
  (⟨x.val / n2, Nat.div_lt_of_lt_mul hx⟩, ⟨x.val % n2, Nat.mod_lt x.val hn2⟩)

theorem pairToFin_finToPair {n1 n2 : Nat} (x : Fin (n1 * n2)) :
    pairToFin (finToPair x) = x := by
  apply Fin.ext
  change (x.val / n2) * n2 + x.val % n2 = x.val
  rw [Nat.mul_comm (x.val / n2) n2, Nat.div_add_mod]

theorem finToPair_pairToFin {n1 n2 : Nat} (a : Fin n1) (b : Fin n2) :
    finToPair (pairToFin (a, b)) = (a, b) := by
  have hn2 : 0 < n2 := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hb : b.val < n2 := b.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (a.val * n2 + b.val) / n2 = a.val
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn2, Nat.div_eq_of_lt hb, Nat.zero_add]
  · change (a.val * n2 + b.val) % n2 = b.val
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem pairToFin_inj {n1 n2 : Nat} {p q : Fin n1 × Fin n2}
    (h : pairToFin p = pairToFin q) : p = q := by
  have h1 := congrArg finToPair h
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  rw [finToPair_pairToFin, finToPair_pairToFin] at h1
  exact h1

/-- Disjoint sum index bijection `Sum (Fin n1) (Fin n2) → Fin (n1 + n2)`. -/
def sumToFin {n1 n2 : Nat} : Sum (Fin n1) (Fin n2) → Fin (n1 + n2)
  | Sum.inl i => ⟨i.val, by omega⟩
  | Sum.inr j => ⟨n1 + j.val, by omega⟩

/-- Inverse disjoint sum index bijection `Fin (n1 + n2) → Sum (Fin n1) (Fin n2)`. -/
def finToSum {n1 n2 : Nat} (x : Fin (n1 + n2)) : Sum (Fin n1) (Fin n2) :=
  if h : x.val < n1 then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - n1, by omega⟩

theorem finToSum_inl {n1 n2 : Nat} (i : Fin n1) :
    finToSum (⟨i.val, by omega⟩ : Fin (n1 + n2)) = Sum.inl i := by
  simp [finToSum, i.isLt]

theorem finToSum_inr {n1 n2 : Nat} (j : Fin n2) :
    finToSum (⟨n1 + j.val, by omega⟩ : Fin (n1 + n2)) = Sum.inr j := by
  have hnot : ¬ (n1 + j.val < n1) := by omega
  simp [finToSum, hnot]

theorem finToSum_sumToFin {n1 n2 : Nat} (s : Sum (Fin n1) (Fin n2)) :
    finToSum (sumToFin s) = s := by
  cases s with
  | inl i => exact finToSum_inl i
  | inr j => exact finToSum_inr j

theorem sumToFin_finToSum {n1 n2 : Nat} (x : Fin (n1 + n2)) :
    sumToFin (finToSum x) = x := by
  unfold finToSum
  by_cases h : x.val < n1
  · simp [h, sumToFin]
  · simp [h, sumToFin]; apply Fin.ext; simp; omega

section FinSumSplitting
variable {α : Type} (ops : FieldOps α)

theorem sumGen_finRange_cast {n m : Nat} (h : n = m) (f : Fin m → α) :
    sumGen ops (List.finRange m) f =
    sumGen ops (List.finRange n) (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem sumGen_finRange_add (a b : Nat) (f : Fin (a + b) → α) :
    sumGen ops (List.finRange (a + b)) f =
    ops.add
      (sumGen ops (List.finRange a) (fun i => f ⟨i.val, by omega⟩))
      (sumGen ops (List.finRange b) (fun j => f ⟨a + j.val, by omega⟩)) := by
  have hfr : List.finRange (a + b) =
      (List.finRange a).map (fun i : Fin a => (⟨i.val, by omega⟩ : Fin (a + b))) ++
      (List.finRange b).map (fun j : Fin b => (⟨a + j.val, by omega⟩ : Fin (a + b))) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.length_finRange] at h1
      rw [List.getElem_finRange]
      by_cases hidx : idx < a
      · simp [hidx]
      · rw [List.getElem_append_right (by simp; omega)]
        apply Fin.ext; simp; omega
  rw [hfr, sumGen_append, sumGen_map, sumGen_map]

private theorem finRange_succ_snoc (n : Nat) :
    List.finRange (n + 1) =
    (List.finRange n).map (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + 1))) ++ [⟨n, by omega⟩] := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.length_finRange] at h1
    rw [List.getElem_finRange]
    by_cases hidx : idx < n
    · simp [hidx]
    · rw [List.getElem_append_right (by simp; omega)]
      apply Fin.ext; simp; omega

theorem sumGen_finRange_mul (r1 r2 : Nat) (f : Fin (r1 * r2) → α) :
    sumGen ops (List.finRange (r1 * r2)) f =
    sumGen ops (List.finRange r1) (fun t1 =>
      sumGen ops (List.finRange r2) (fun t2 => f (pairToFin (t1, t2)))) := by
  induction r1 with
  | zero =>
    rw [sumGen_finRange_cast ops (Nat.zero_mul r2).symm f]
    rfl
  | succ r1 ih =>
    rw [sumGen_finRange_cast ops (Nat.succ_mul r1 r2).symm f]
    rw [sumGen_finRange_add ops (r1 * r2) r2]
    rw [finRange_succ_snoc r1, sumGen_append, sumGen_map]
    simp only [sumGen, ops.add_zero]
    have hadd : ∀ {x1 x2 y1 y2 : α}, x1 = x2 → y1 = y2 → ops.add x1 y1 = ops.add x2 y2 :=
      fun hx hy => by rw [hx, hy]
    refine hadd ?_ ?_
    · rw [ih (fun t => f ⟨t.val, by have := t.isLt; rw [Nat.succ_mul]; omega⟩)]
      apply sumGen_congr ops; intro t1 _
      apply sumGen_congr ops; intro t2 _
      rfl
    · apply sumGen_congr ops; intro t2 _
      rfl

end FinSumSplitting

/-- Kronecker product of two tensors over `FieldOps α`. -/
def kronTensorGen {α : Type} (ops : FieldOps α) {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → α)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → α) :
    Fin (na1 * na2) → Fin (nb1 * nb2) → Fin (nc1 * nc2) → α :=
  fun i j k =>
    ops.mul (T1 (finToPair i).1 (finToPair j).1 (finToPair k).1)
      (T2 (finToPair i).2 (finToPair j).2 (finToPair k).2)

def kronTensorF2 {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool) :
    Fin (na1 * na2) → Fin (nb1 * nb2) → Fin (nc1 * nc2) → Bool :=
  kronTensorGen fieldOpsF2 T1 T2

def kronTensorF3 {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → F3)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → F3) :
    Fin (na1 * na2) → Fin (nb1 * nb2) → Fin (nc1 * nc2) → F3 :=
  kronTensorGen fieldOpsF3 T1 T2

/-- Direct sum of two tensors over `FieldOps α`. -/
def directSumGen {α : Type} (ops : FieldOps α) {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → α)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → α) :
    Fin (na1 + na2) → Fin (nb1 + nb2) → Fin (nc1 + nc2) → α :=
  fun i j k =>
    match finToSum i, finToSum j, finToSum k with
    | Sum.inl i1, Sum.inl j1, Sum.inl k1 => T1 i1 j1 k1
    | Sum.inr i2, Sum.inr j2, Sum.inr k2 => T2 i2 j2 k2
    | _, _, _ => ops.zero

def directSumF2 {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool) :
    Fin (na1 + na2) → Fin (nb1 + nb2) → Fin (nc1 + nc2) → Bool :=
  directSumGen fieldOpsF2 T1 T2

def directSumF3 {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → F3)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → F3) :
    Fin (na1 + na2) → Fin (nb1 + nb2) → Fin (nc1 + nc2) → F3 :=
  directSumGen fieldOpsF3 T1 T2

/-- **Kronecker Submultiplicativity (Generic)**: `rk(T1 ⊗ T2) ≤ rk(T1) * rk(T2)`. -/
theorem IsSchemeGen_kron {α : Type} (ops : FieldOps α)
    {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → α}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → α}
    {u1 : Fin r1 → Fin na1 → α} {v1 : Fin r1 → Fin nb1 → α} {w1 : Fin r1 → Fin nc1 → α}
    {u2 : Fin r2 → Fin na2 → α} {v2 : Fin r2 → Fin nb2 → α} {w2 : Fin r2 → Fin nc2 → α}
    (h1 : IsSchemeGen ops T1 r1 u1 v1 w1)
    (h2 : IsSchemeGen ops T2 r2 u2 v2 w2) :
    IsSchemeGen ops (kronTensorGen ops T1 T2) (r1 * r2)
      (fun t i => ops.mul (u1 (finToPair t).1 (finToPair i).1) (u2 (finToPair t).2 (finToPair i).2))
      (fun t j => ops.mul (v1 (finToPair t).1 (finToPair j).1) (v2 (finToPair t).2 (finToPair j).2))
      (fun t k => ops.mul (w1 (finToPair t).1 (finToPair k).1) (w2 (finToPair t).2 (finToPair k).2)) := by
  intro i j k
  unfold kronTensorGen
  rw [sumGen_finRange_mul ops r1 r2]
  have hprod :
      ops.mul (T1 (finToPair i).1 (finToPair j).1 (finToPair k).1)
        (T2 (finToPair i).2 (finToPair j).2 (finToPair k).2) =
      sumGen ops (List.finRange r1) (fun t1 =>
        sumGen ops (List.finRange r2) (fun t2 =>
          ops.mul
            (ops.mul (ops.mul (u1 t1 (finToPair i).1) (v1 t1 (finToPair j).1))
              (w1 t1 (finToPair k).1))
            (ops.mul (ops.mul (u2 t2 (finToPair i).2) (v2 t2 (finToPair j).2))
              (w2 t2 (finToPair k).2)))) := by
    rw [← h1 (finToPair i).1 (finToPair j).1 (finToPair k).1,
        ← h2 (finToPair i).2 (finToPair j).2 (finToPair k).2,
        sumGen_mul2 ops]
  rw [hprod]
  apply sumGen_congr ops; intro t1 _
  apply sumGen_congr ops; intro t2 _
  dsimp only
  rw [finToPair_pairToFin]
  exact (mul_six_reassoc ops
    (u1 t1 (finToPair i).1) (v1 t1 (finToPair j).1) (w1 t1 (finToPair k).1)
    (u2 t2 (finToPair i).2) (v2 t2 (finToPair j).2) (w2 t2 (finToPair k).2)).symm

theorem HasSchemeGen_kron {α : Type} (ops : FieldOps α)
    {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → α}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → α}
    (h1 : HasSchemeGen ops T1 r1) (h2 : HasSchemeGen ops T2 r2) :
    HasSchemeGen ops (kronTensorGen ops T1 T2) (r1 * r2) := by
  obtain ⟨u1, v1, w1, hs1⟩ := h1
  obtain ⟨u2, v2, w2, hs2⟩ := h2
  exact ⟨_, _, _, IsSchemeGen_kron ops hs1 hs2⟩

theorem IsScheme3_kron {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool}
    {u1 : Fin r1 → Fin na1 → Bool} {v1 : Fin r1 → Fin nb1 → Bool} {w1 : Fin r1 → Fin nc1 → Bool}
    {u2 : Fin r2 → Fin na2 → Bool} {v2 : Fin r2 → Fin nb2 → Bool} {w2 : Fin r2 → Fin nc2 → Bool}
    (h1 : IsScheme3 T1 r1 u1 v1 w1) (h2 : IsScheme3 T2 r2 u2 v2 w2) :
    IsScheme3 (kronTensorF2 T1 T2) (r1 * r2)
      (fun t i => u1 (finToPair t).1 (finToPair i).1 && u2 (finToPair t).2 (finToPair i).2)
      (fun t j => v1 (finToPair t).1 (finToPair j).1 && v2 (finToPair t).2 (finToPair j).2)
      (fun t k => w1 (finToPair t).1 (finToPair k).1 && w2 (finToPair t).2 (finToPair k).2) := by
  rw [← isSchemeGen_F2_iff]
  exact IsSchemeGen_kron fieldOpsF2 ((isSchemeGen_F2_iff _ _ _ _).mpr h1)
    ((isSchemeGen_F2_iff _ _ _ _).mpr h2)

theorem IsScheme3F3_kron {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → F3}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → F3}
    {u1 : Fin r1 → Fin na1 → F3} {v1 : Fin r1 → Fin nb1 → F3} {w1 : Fin r1 → Fin nc1 → F3}
    {u2 : Fin r2 → Fin na2 → F3} {v2 : Fin r2 → Fin nb2 → F3} {w2 : Fin r2 → Fin nc2 → F3}
    (h1 : IsScheme3F3 T1 r1 u1 v1 w1) (h2 : IsScheme3F3 T2 r2 u2 v2 w2) :
    IsScheme3F3 (kronTensorF3 T1 T2) (r1 * r2)
      (fun t i => f3Mul (u1 (finToPair t).1 (finToPair i).1) (u2 (finToPair t).2 (finToPair i).2))
      (fun t j => f3Mul (v1 (finToPair t).1 (finToPair j).1) (v2 (finToPair t).2 (finToPair j).2))
      (fun t k => f3Mul (w1 (finToPair t).1 (finToPair k).1) (w2 (finToPair t).2 (finToPair k).2)) := by
  rw [← isSchemeGen_F3_iff]
  exact IsSchemeGen_kron fieldOpsF3 ((isSchemeGen_F3_iff _ _ _ _).mpr h1)
    ((isSchemeGen_F3_iff _ _ _ _).mpr h2)

theorem HasSchemeF2_kron {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool}
    (h1 : HasSchemeF2 T1 r1) (h2 : HasSchemeF2 T2 r2) :
    HasSchemeF2 (kronTensorF2 T1 T2) (r1 * r2) :=
  (hasSchemeGen_F2_iff _ _).mp (HasSchemeGen_kron fieldOpsF2
    ((hasSchemeGen_F2_iff _ _).mpr h1) ((hasSchemeGen_F2_iff _ _).mpr h2))

theorem HasSchemeF3_kron {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → F3}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → F3}
    (h1 : HasSchemeF3 T1 r1) (h2 : HasSchemeF3 T2 r2) :
    HasSchemeF3 (kronTensorF3 T1 T2) (r1 * r2) :=
  (hasSchemeGen_F3_iff _ _).mp (HasSchemeGen_kron fieldOpsF3
    ((hasSchemeGen_F3_iff _ _).mpr h1) ((hasSchemeGen_F3_iff _ _).mpr h2))

/-- **Direct-Sum Additivity (Generic)**: `rk(T1 ⊕ T2) ≤ rk(T1) + rk(T2)`. -/
theorem IsSchemeGen_directSum {α : Type} (ops : FieldOps α)
    {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → α}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → α}
    {u1 : Fin r1 → Fin na1 → α} {v1 : Fin r1 → Fin nb1 → α} {w1 : Fin r1 → Fin nc1 → α}
    {u2 : Fin r2 → Fin na2 → α} {v2 : Fin r2 → Fin nb2 → α} {w2 : Fin r2 → Fin nc2 → α}
    (h1 : IsSchemeGen ops T1 r1 u1 v1 w1)
    (h2 : IsSchemeGen ops T2 r2 u2 v2 w2) :
    let u' : Fin (r1 + r2) → Fin (na1 + na2) → α := fun t i =>
      match finToSum t, finToSum i with
      | Sum.inl t1, Sum.inl i1 => u1 t1 i1
      | Sum.inr t2, Sum.inr i2 => u2 t2 i2
      | _, _ => ops.zero
    let v' : Fin (r1 + r2) → Fin (nb1 + nb2) → α := fun t j =>
      match finToSum t, finToSum j with
      | Sum.inl t1, Sum.inl j1 => v1 t1 j1
      | Sum.inr t2, Sum.inr j2 => v2 t2 j2
      | _, _ => ops.zero
    let w' : Fin (r1 + r2) → Fin (nc1 + nc2) → α := fun t k =>
      match finToSum t, finToSum k with
      | Sum.inl t1, Sum.inl k1 => w1 t1 k1
      | Sum.inr t2, Sum.inr k2 => w2 t2 k2
      | _, _ => ops.zero
    IsSchemeGen ops (directSumGen ops T1 T2) (r1 + r2) u' v' w' := by
  intro u' v' w' i j k
  unfold directSumGen
  rw [sumGen_finRange_add ops r1 r2]
  have hu1 : ∀ t1 : Fin r1, u' ⟨t1.val, by omega⟩ i =
      match finToSum i with | Sum.inl i1 => u1 t1 i1 | Sum.inr _ => ops.zero := by
    intro t1; simp only [u', finToSum_inl]; cases finToSum i <;> rfl
  have hu2 : ∀ t2 : Fin r2, u' ⟨r1 + t2.val, by omega⟩ i =
      match finToSum i with | Sum.inl _ => ops.zero | Sum.inr i2 => u2 t2 i2 := by
    intro t2; simp only [u', finToSum_inr]; cases finToSum i <;> rfl
  have hv1 : ∀ t1 : Fin r1, v' ⟨t1.val, by omega⟩ j =
      match finToSum j with | Sum.inl j1 => v1 t1 j1 | Sum.inr _ => ops.zero := by
    intro t1; simp only [v', finToSum_inl]; cases finToSum j <;> rfl
  have hv2 : ∀ t2 : Fin r2, v' ⟨r1 + t2.val, by omega⟩ j =
      match finToSum j with | Sum.inl _ => ops.zero | Sum.inr j2 => v2 t2 j2 := by
    intro t2; simp only [v', finToSum_inr]; cases finToSum j <;> rfl
  have hw1 : ∀ t1 : Fin r1, w' ⟨t1.val, by omega⟩ k =
      match finToSum k with | Sum.inl k1 => w1 t1 k1 | Sum.inr _ => ops.zero := by
    intro t1; simp only [w', finToSum_inl]; cases finToSum k <;> rfl
  have hw2 : ∀ t2 : Fin r2, w' ⟨r1 + t2.val, by omega⟩ k =
      match finToSum k with | Sum.inl _ => ops.zero | Sum.inr k2 => w2 t2 k2 := by
    intro t2; simp only [w', finToSum_inr]; cases finToSum k <;> rfl
  rcases hi : finToSum i with i1 | i2 <;>
  rcases hj : finToSum j with j1 | j2 <;>
  rcases hk : finToSum k with k1 | k2
  · have hs1 : sumGen ops (List.finRange r1) (fun t1 =>
        ops.mul (ops.mul (u' ⟨t1.val, by omega⟩ i) (v' ⟨t1.val, by omega⟩ j))
          (w' ⟨t1.val, by omega⟩ k)) = T1 i1 j1 k1 := by
      rw [← h1 i1 j1 k1]
      apply sumGen_congr ops; intro t1 _
      rw [hu1 t1, hv1 t1, hw1 t1, hi, hj, hk]
    have hs2 : sumGen ops (List.finRange r2) (fun t2 =>
        ops.mul (ops.mul (u' ⟨r1 + t2.val, by omega⟩ i) (v' ⟨r1 + t2.val, by omega⟩ j))
          (w' ⟨r1 + t2.val, by omega⟩ k)) = ops.zero := by
      rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
      intro t2 _; rw [hu2 t2, hi]; dsimp only; rw [ops.zero_mul, ops.zero_mul]
    rw [hs1, hs2, ops.add_zero]
  all_goals
    first
    | ( have hs1 : sumGen ops (List.finRange r1) (fun t1 =>
            ops.mul (ops.mul (u' ⟨t1.val, by omega⟩ i) (v' ⟨t1.val, by omega⟩ j))
              (w' ⟨t1.val, by omega⟩ k)) = ops.zero := by
          rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
          intro t1 _; rw [hu1 t1, hi]; dsimp only; rw [ops.zero_mul, ops.zero_mul]
        have hs2 : sumGen ops (List.finRange r2) (fun t2 =>
            ops.mul (ops.mul (u' ⟨r1 + t2.val, by omega⟩ i) (v' ⟨r1 + t2.val, by omega⟩ j))
              (w' ⟨r1 + t2.val, by omega⟩ k)) = T2 i2 j2 k2 := by
          rw [← h2 i2 j2 k2]
          apply sumGen_congr ops; intro t2 _
          rw [hu2 t2, hv2 t2, hw2 t2, hi, hj, hk]
        rw [hs1, hs2, ops.zero_add]; done)
    | ( have hs1 : sumGen ops (List.finRange r1) (fun t1 =>
            ops.mul (ops.mul (u' ⟨t1.val, by omega⟩ i) (v' ⟨t1.val, by omega⟩ j))
              (w' ⟨t1.val, by omega⟩ k)) = ops.zero := by
          rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
          intro t1 _
          rw [hu1 t1, hv1 t1, hw1 t1, hi, hj, hk]
          dsimp only
          simp [ops.zero_mul, ops.mul_zero]
        have hs2 : sumGen ops (List.finRange r2) (fun t2 =>
            ops.mul (ops.mul (u' ⟨r1 + t2.val, by omega⟩ i) (v' ⟨r1 + t2.val, by omega⟩ j))
              (w' ⟨r1 + t2.val, by omega⟩ k)) = ops.zero := by
          rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
          intro t2 _
          rw [hu2 t2, hv2 t2, hw2 t2, hi, hj, hk]
          dsimp only
          simp [ops.zero_mul, ops.mul_zero]
        rw [hs1, hs2, ops.add_zero]; done)

theorem HasSchemeGen_directSum {α : Type} (ops : FieldOps α)
    {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → α}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → α}
    (h1 : HasSchemeGen ops T1 r1) (h2 : HasSchemeGen ops T2 r2) :
    HasSchemeGen ops (directSumGen ops T1 T2) (r1 + r2) := by
  obtain ⟨u1, v1, w1, hs1⟩ := h1
  obtain ⟨u2, v2, w2, hs2⟩ := h2
  exact ⟨_, _, _, IsSchemeGen_directSum ops hs1 hs2⟩

theorem IsScheme3_directSum {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool}
    {u1 : Fin r1 → Fin na1 → Bool} {v1 : Fin r1 → Fin nb1 → Bool} {w1 : Fin r1 → Fin nc1 → Bool}
    {u2 : Fin r2 → Fin na2 → Bool} {v2 : Fin r2 → Fin nb2 → Bool} {w2 : Fin r2 → Fin nc2 → Bool}
    (h1 : IsScheme3 T1 r1 u1 v1 w1) (h2 : IsScheme3 T2 r2 u2 v2 w2) :
    ∃ u v w, IsScheme3 (directSumF2 T1 T2) (r1 + r2) u v w := by
  have hg := IsSchemeGen_directSum fieldOpsF2 ((isSchemeGen_F2_iff _ _ _ _).mpr h1)
    ((isSchemeGen_F2_iff _ _ _ _).mpr h2)
  exact ⟨_, _, _, (isSchemeGen_F2_iff _ _ _ _).mp hg⟩

theorem IsScheme3F3_directSum {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → F3}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → F3}
    {u1 : Fin r1 → Fin na1 → F3} {v1 : Fin r1 → Fin nb1 → F3} {w1 : Fin r1 → Fin nc1 → F3}
    {u2 : Fin r2 → Fin na2 → F3} {v2 : Fin r2 → Fin nb2 → F3} {w2 : Fin r2 → Fin nc2 → F3}
    (h1 : IsScheme3F3 T1 r1 u1 v1 w1) (h2 : IsScheme3F3 T2 r2 u2 v2 w2) :
    ∃ u v w, IsScheme3F3 (directSumF3 T1 T2) (r1 + r2) u v w := by
  have hg := IsSchemeGen_directSum fieldOpsF3 ((isSchemeGen_F3_iff _ _ _ _).mpr h1)
    ((isSchemeGen_F3_iff _ _ _ _).mpr h2)
  exact ⟨_, _, _, (isSchemeGen_F3_iff _ _ _ _).mp hg⟩

theorem HasSchemeF2_directSum {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool}
    (h1 : HasSchemeF2 T1 r1) (h2 : HasSchemeF2 T2 r2) :
    HasSchemeF2 (directSumF2 T1 T2) (r1 + r2) := by
  obtain ⟨u1, v1, w1, hs1⟩ := h1
  obtain ⟨u2, v2, w2, hs2⟩ := h2
  exact IsScheme3_directSum hs1 hs2

theorem HasSchemeF3_directSum {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : Fin na1 → Fin nb1 → Fin nc1 → F3}
    {T2 : Fin na2 → Fin nb2 → Fin nc2 → F3}
    (h1 : HasSchemeF3 T1 r1) (h2 : HasSchemeF3 T2 r2) :
    HasSchemeF3 (directSumF3 T1 T2) (r1 + r2) := by
  obtain ⟨u1, v1, w1, hs1⟩ := h1
  obtain ⟨u2, v2, w2, hs2⟩ := h2
  exact IsScheme3F3_directSum hs1 hs2

/-! ## Section 4: Matrix Multiplication `MatMulGen`, `MatMulF2`, `MatMulF3` -/

/-- Generic `(m × n) × (n × p) → (m × p)` matrix multiplication tensor (`<m, n, p>`).
    Uses row-major `finToPair` indexing (`(i, k1)` for `A`, `(k2, j)` for `B`, `(i', j')` for `C`). -/
def MatMulGen {α : Type} (ops : FieldOps α) (m n p : Nat) :
    Fin (m * n) → Fin (n * p) → Fin (m * p) → α :=
  fun ia jb kc =>
    if ((finToPair ia).1.val == (finToPair kc).1.val) &&
       ((finToPair ia).2.val == (finToPair jb).1.val) &&
       ((finToPair jb).2.val == (finToPair kc).2.val) then ops.one else ops.zero

/-- `decide`-fast matrix multiplication tensor over `F_2`. -/
def MatMulF2 (m n p : Nat) : Fin (m * n) → Fin (n * p) → Fin (m * p) → Bool :=
  fun ia jb kc =>
    ((finToPair ia).1.val == (finToPair kc).1.val) &&
    ((finToPair ia).2.val == (finToPair jb).1.val) &&
    ((finToPair jb).2.val == (finToPair kc).2.val)

/-- Matrix multiplication tensor over `F_3`. -/
def MatMulF3 (m n p : Nat) : Fin (m * n) → Fin (n * p) → Fin (m * p) → F3 :=
  MatMulGen fieldOpsF3 m n p

theorem MatMulF2_eq_MatMulGen (m n p : Nat) :
    MatMulF2 m n p = MatMulGen fieldOpsF2 m n p := by
  funext ia jb kc
  dsimp only [MatMulF2, MatMulGen]
  cases ((finToPair ia).1.val == (finToPair kc).1.val &&
      (finToPair ia).2.val == (finToPair jb).1.val &&
      (finToPair jb).2.val == (finToPair kc).2.val) <;> rfl

/-- Transpose permutation on flattened matrix coordinates `(i, j) ↦ (j, i)`. -/
def swapPairFin {a b : Nat} (x : Fin (a * b)) : Fin (b * a) :=
  let (p, q) := finToPair x
  pairToFin (q, p)

theorem finToPair_swapPairFin {a b : Nat} (x : Fin (a * b)) :
    finToPair (swapPairFin x) = ((finToPair x).2, (finToPair x).1) := by
  unfold swapPairFin
  exact finToPair_pairToFin (finToPair x).2 (finToPair x).1

private theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (b == a) = false := beq_false_of_ne (fun e => h e.symm)
    rw [h1, h2]

/-- Cyclic invariance `<a, b, c> → <b, c, a>` for `MatMulGen`. -/
theorem MatMulGen_cyclic {α : Type} (ops : FieldOps α) {a b c r : Nat}
    {u : Fin r → Fin (a * b) → α} {v : Fin r → Fin (b * c) → α} {w : Fin r → Fin (a * c) → α}
    (h : IsSchemeGen ops (MatMulGen ops a b c) r u v w) :
    IsSchemeGen ops (MatMulGen ops b c a) r
      v (fun t jc => w t (swapPairFin jc)) (fun t ia => u t (swapPairFin ia)) := by
  have h1 := IsSchemeGen_reindex ops (h.swap12 ops).swap23 id swapPairFin swapPairFin
  intro x y z
  have hxyz := h1 x y z
  dsimp only [id] at hxyz ⊢
  rw [hxyz]
  unfold MatMulGen
  simp only [finToPair_swapPairFin]
  rw [nat_beq_comm (finToPair z).2.val (finToPair y).2.val,
      nat_beq_comm (finToPair z).1.val (finToPair x).1.val,
      Bool.and_comm ((finToPair y).2.val == (finToPair z).2.val) _,
      Bool.and_assoc,
      Bool.and_comm ((finToPair y).2.val == (finToPair z).2.val) _,
      ← Bool.and_assoc]

/-- Transpose invariance `<a, b, c> → <c, b, a>` for `MatMulGen`. -/
theorem MatMulGen_transpose {α : Type} (ops : FieldOps α) {a b c r : Nat}
    {u : Fin r → Fin (a * b) → α} {v : Fin r → Fin (b * c) → α} {w : Fin r → Fin (a * c) → α}
    (h : IsSchemeGen ops (MatMulGen ops a b c) r u v w) :
    IsSchemeGen ops (MatMulGen ops c b a) r
      (fun t => v t ∘ swapPairFin) (fun t => u t ∘ swapPairFin) (fun t => w t ∘ swapPairFin) := by
  have h1 := IsSchemeGen_reindex ops (h.swap12 ops) swapPairFin swapPairFin swapPairFin
  intro x y z
  have hxyz := h1 x y z
  dsimp only [Function.comp] at hxyz ⊢
  rw [hxyz]
  unfold MatMulGen
  simp only [finToPair_swapPairFin]
  rw [nat_beq_comm (finToPair y).2.val (finToPair z).2.val,
      nat_beq_comm (finToPair y).1.val (finToPair x).2.val,
      nat_beq_comm (finToPair x).1.val (finToPair z).1.val,
      Bool.and_comm ((finToPair z).2.val == (finToPair y).2.val) _,
      Bool.and_assoc,
      Bool.and_comm ((finToPair z).2.val == (finToPair y).2.val) _,
      ← Bool.and_assoc,
      nat_beq_comm (finToPair z).1.val (finToPair x).1.val,
      nat_beq_comm (finToPair z).2.val (finToPair y).2.val,
      Bool.and_comm ((finToPair x).2.val == (finToPair y).1.val) _]

/-- Remaining generator of `S_3`: `<a, b, c> → <a, c, b>`. -/
theorem MatMulGen_swap23 {α : Type} (ops : FieldOps α) {a b c r : Nat}
    (h : HasSchemeGen ops (MatMulGen ops a b c) r) :
    HasSchemeGen ops (MatMulGen ops a c b) r := by
  obtain ⟨u, v, w, hs⟩ := h
  exact ⟨_, _, _, MatMulGen_cyclic ops (MatMulGen_cyclic ops (MatMulGen_transpose ops hs))⟩

theorem MatMulF2_cyclic {a b c r : Nat}
    {u : Fin r → Fin (a * b) → Bool} {v : Fin r → Fin (b * c) → Bool} {w : Fin r → Fin (a * c) → Bool}
    (h : IsScheme3 (MatMulF2 a b c) r u v w) :
    IsScheme3 (MatMulF2 b c a) r
      v (fun t jc => w t (swapPairFin jc)) (fun t ia => u t (swapPairFin ia)) := by
  rw [← isSchemeGen_F2_iff, MatMulF2_eq_MatMulGen]
  have h' : IsSchemeGen fieldOpsF2 (MatMulGen fieldOpsF2 a b c) r u v w := by
    rw [← MatMulF2_eq_MatMulGen]; exact (isSchemeGen_F2_iff _ _ _ _).mpr h
  exact MatMulGen_cyclic fieldOpsF2 h'

theorem MatMulF2_transpose {a b c r : Nat}
    {u : Fin r → Fin (a * b) → Bool} {v : Fin r → Fin (b * c) → Bool} {w : Fin r → Fin (a * c) → Bool}
    (h : IsScheme3 (MatMulF2 a b c) r u v w) :
    IsScheme3 (MatMulF2 c b a) r
      (fun t => v t ∘ swapPairFin) (fun t => u t ∘ swapPairFin) (fun t => w t ∘ swapPairFin) := by
  rw [← isSchemeGen_F2_iff, MatMulF2_eq_MatMulGen]
  have h' : IsSchemeGen fieldOpsF2 (MatMulGen fieldOpsF2 a b c) r u v w := by
    rw [← MatMulF2_eq_MatMulGen]; exact (isSchemeGen_F2_iff _ _ _ _).mpr h
  exact MatMulGen_transpose fieldOpsF2 h'

theorem MatMulF2_swap23 {a b c r : Nat} (h : HasSchemeF2 (MatMulF2 a b c) r) :
    HasSchemeF2 (MatMulF2 a c b) r := by
  rw [← hasSchemeGen_F2_iff, MatMulF2_eq_MatMulGen]
  have h' : HasSchemeGen fieldOpsF2 (MatMulGen fieldOpsF2 a b c) r := by
    rw [← MatMulF2_eq_MatMulGen]; exact (hasSchemeGen_F2_iff _ _).mpr h
  exact MatMulGen_swap23 fieldOpsF2 h'

theorem MatMulF3_cyclic {a b c r : Nat}
    {u : Fin r → Fin (a * b) → F3} {v : Fin r → Fin (b * c) → F3} {w : Fin r → Fin (a * c) → F3}
    (h : IsScheme3F3 (MatMulF3 a b c) r u v w) :
    IsScheme3F3 (MatMulF3 b c a) r
      v (fun t jc => w t (swapPairFin jc)) (fun t ia => u t (swapPairFin ia)) := by
  rw [← isSchemeGen_F3_iff]
  exact MatMulGen_cyclic fieldOpsF3 ((isSchemeGen_F3_iff _ _ _ _).mpr h)

theorem MatMulF3_transpose {a b c r : Nat}
    {u : Fin r → Fin (a * b) → F3} {v : Fin r → Fin (b * c) → F3} {w : Fin r → Fin (a * c) → F3}
    (h : IsScheme3F3 (MatMulF3 a b c) r u v w) :
    IsScheme3F3 (MatMulF3 c b a) r
      (fun t => v t ∘ swapPairFin) (fun t => u t ∘ swapPairFin) (fun t => w t ∘ swapPairFin) := by
  rw [← isSchemeGen_F3_iff]
  exact MatMulGen_transpose fieldOpsF3 ((isSchemeGen_F3_iff _ _ _ _).mpr h)

theorem MatMulF3_swap23 {a b c r : Nat} (h : HasSchemeF3 (MatMulF3 a b c) r) :
    HasSchemeF3 (MatMulF3 a c b) r := by
  rw [← hasSchemeGen_F3_iff]
  exact MatMulGen_swap23 fieldOpsF3 ((hasSchemeGen_F3_iff _ _).mpr h)

theorem MatMulF2_cyclic_rank_le (a b c : Nat) : RankLeF2 (MatMulF2 b c a) (MatMulF2 a b c) := by
  rintro r ⟨u, v, w, h⟩; exact ⟨_, _, _, MatMulF2_cyclic h⟩

theorem MatMulF2_transpose_rank_le (a b c : Nat) : RankLeF2 (MatMulF2 c b a) (MatMulF2 a b c) := by
  rintro r ⟨u, v, w, h⟩; exact ⟨_, _, _, MatMulF2_transpose h⟩

theorem MatMulF2_swap23_rank_le (a b c : Nat) : RankLeF2 (MatMulF2 a c b) (MatMulF2 a b c) :=
  fun _ h => MatMulF2_swap23 h

theorem MatMulF3_cyclic_rank_le (a b c : Nat) : RankLeF3 (MatMulF3 b c a) (MatMulF3 a b c) := by
  rintro r ⟨u, v, w, h⟩; exact ⟨_, _, _, MatMulF3_cyclic h⟩

theorem MatMulF3_transpose_rank_le (a b c : Nat) : RankLeF3 (MatMulF3 c b a) (MatMulF3 a b c) := by
  rintro r ⟨u, v, w, h⟩; exact ⟨_, _, _, MatMulF3_transpose h⟩

theorem MatMulF3_swap23_rank_le (a b c : Nat) : RankLeF3 (MatMulF3 a c b) (MatMulF3 a b c) :=
  fun _ h => MatMulF3_swap23 h

/-- Coordinate reassociation for Kronecker product of two `MatMul` tensors:
    `Fin ((X1 * X2) * (Y1 * Y2)) → Fin ((X1 * Y1) * (X2 * Y2))`. -/
def reassoc22 {X1 X2 Y1 Y2 : Nat} (idx : Fin ((X1 * X2) * (Y1 * Y2))) :
    Fin ((X1 * Y1) * (X2 * Y2)) :=
  pairToFin
    (pairToFin ((finToPair (finToPair idx).1).1, (finToPair (finToPair idx).2).1),
     pairToFin ((finToPair (finToPair idx).1).2, (finToPair (finToPair idx).2).2))

private theorem finToPair_reassoc22 {X1 X2 Y1 Y2 : Nat} (idx : Fin ((X1 * X2) * (Y1 * Y2))) :
    finToPair (reassoc22 idx) =
    (pairToFin ((finToPair (finToPair idx).1).1, (finToPair (finToPair idx).2).1),
     pairToFin ((finToPair (finToPair idx).1).2, (finToPair (finToPair idx).2).2)) := by
  unfold reassoc22
  exact finToPair_pairToFin _ _

private theorem pairToFin_val_beq {n1 n2 : Nat} (a1 a2 : Fin n1) (b1 b2 : Fin n2) :
    ((pairToFin (a1, b1)).val == (pairToFin (a2, b2)).val) =
    ((a1.val == a2.val) && (b1.val == b2.val)) := by
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2
  · subst ha; subst hb; simp
  · have hne : pairToFin (a1, b1) ≠ pairToFin (a2, b2) :=
      fun e => hb (congrArg Prod.snd (pairToFin_inj e))
    have hval_ne : (pairToFin (a1, b1)).val ≠ (pairToFin (a2, b2)).val := fun e => hne (Fin.ext e)
    have hbv : b1.val ≠ b2.val := fun e => hb (Fin.ext e)
    have h1 : ((pairToFin (a1, b1)).val == (pairToFin (a2, b2)).val) = false := beq_false_of_ne hval_ne
    have h2 : (b1.val == b2.val) = false := beq_false_of_ne hbv
    rw [h1, h2, Bool.and_false]
  · have hne : pairToFin (a1, b1) ≠ pairToFin (a2, b2) :=
      fun e => ha (congrArg Prod.fst (pairToFin_inj e))
    have hval_ne : (pairToFin (a1, b1)).val ≠ (pairToFin (a2, b2)).val := fun e => hne (Fin.ext e)
    have hav : a1.val ≠ a2.val := fun e => ha (Fin.ext e)
    have h1 : ((pairToFin (a1, b1)).val == (pairToFin (a2, b2)).val) = false := beq_false_of_ne hval_ne
    have h2 : (a1.val == a2.val) = false := beq_false_of_ne hav
    rw [h1, h2, Bool.false_and]
  · have hne : pairToFin (a1, b1) ≠ pairToFin (a2, b2) :=
      fun e => ha (congrArg Prod.fst (pairToFin_inj e))
    have hval_ne : (pairToFin (a1, b1)).val ≠ (pairToFin (a2, b2)).val := fun e => hne (Fin.ext e)
    have hav : a1.val ≠ a2.val := fun e => ha (Fin.ext e)
    have h1 : ((pairToFin (a1, b1)).val == (pairToFin (a2, b2)).val) = false := beq_false_of_ne hval_ne
    have h2 : (a1.val == a2.val) = false := beq_false_of_ne hav
    rw [h1, h2, Bool.false_and]

private theorem fin_mul_val_beq {n1 n2 : Nat} (x y : Fin (n1 * n2)) :
    (x.val == y.val) =
    (((finToPair x).1.val == (finToPair y).1.val) &&
     ((finToPair x).2.val == (finToPair y).2.val)) := by
  calc (x.val == y.val)
      = ((pairToFin (finToPair x)).val == (pairToFin (finToPair y)).val) := by
          rw [pairToFin_finToPair, pairToFin_finToPair]
    _ = (((finToPair x).1.val == (finToPair y).1.val) &&
         ((finToPair x).2.val == (finToPair y).2.val)) :=
          pairToFin_val_beq (finToPair x).1 (finToPair y).1 (finToPair x).2 (finToPair y).2

/-- **Block Matrix Multiplication Submultiplicativity (Generic)**:
    `rk(<a1 * a2, b1 * b2, c1 * c2>) ≤ rk(<a1, b1, c1>) * rk(<a2, b2, c2>)`. -/
theorem MatMulGen_block_submul {α : Type} (ops : FieldOps α)
    {a1 b1 c1 a2 b2 c2 r1 r2 : Nat}
    (h1 : HasSchemeGen ops (MatMulGen ops a1 b1 c1) r1)
    (h2 : HasSchemeGen ops (MatMulGen ops a2 b2 c2) r2) :
    HasSchemeGen ops (MatMulGen ops (a1 * a2) (b1 * b2) (c1 * c2)) (r1 * r2) := by
  obtain ⟨u1, v1, w1, hs1⟩ := h1
  obtain ⟨u2, v2, w2, hs2⟩ := h2
  have hk := IsSchemeGen_kron ops hs1 hs2
  have hr := IsSchemeGen_reindex ops hk reassoc22 reassoc22 reassoc22
  refine ⟨
    (fun t i' => ops.mul (u1 (finToPair t).1 (finToPair (reassoc22 i')).1)
      (u2 (finToPair t).2 (finToPair (reassoc22 i')).2)),
    (fun t j' => ops.mul (v1 (finToPair t).1 (finToPair (reassoc22 j')).1)
      (v2 (finToPair t).2 (finToPair (reassoc22 j')).2)),
    (fun t k' => ops.mul (w1 (finToPair t).1 (finToPair (reassoc22 k')).1)
      (w2 (finToPair t).2 (finToPair (reassoc22 k')).2)),
    ?_⟩
  intro ia jb kc
  have hgoal := hr ia jb kc
  dsimp only at hgoal ⊢
  rw [hgoal]
  unfold kronTensorGen MatMulGen
  simp only [finToPair_reassoc22, finToPair_pairToFin]
  rw [fin_mul_val_beq (finToPair ia).1 (finToPair kc).1,
      fin_mul_val_beq (finToPair ia).2 (finToPair jb).1,
      fin_mul_val_beq (finToPair jb).2 (finToPair kc).2]
  cases ((finToPair (finToPair ia).1).1.val == (finToPair (finToPair kc).1).1.val) <;>
  cases ((finToPair (finToPair ia).1).2.val == (finToPair (finToPair kc).1).2.val) <;>
  cases ((finToPair (finToPair ia).2).1.val == (finToPair (finToPair jb).1).1.val) <;>
  cases ((finToPair (finToPair ia).2).2.val == (finToPair (finToPair jb).1).2.val) <;>
  cases ((finToPair (finToPair jb).2).1.val == (finToPair (finToPair kc).2).1.val) <;>
  cases ((finToPair (finToPair jb).2).2.val == (finToPair (finToPair kc).2).2.val) <;>
  simp [ops.one_mul, ops.zero_mul]

theorem MatMulF2_block_submul {a1 b1 c1 a2 b2 c2 r1 r2 : Nat}
    (h1 : HasSchemeF2 (MatMulF2 a1 b1 c1) r1)
    (h2 : HasSchemeF2 (MatMulF2 a2 b2 c2) r2) :
    HasSchemeF2 (MatMulF2 (a1 * a2) (b1 * b2) (c1 * c2)) (r1 * r2) := by
  rw [← hasSchemeGen_F2_iff, MatMulF2_eq_MatMulGen]
  have h1' : HasSchemeGen fieldOpsF2 (MatMulGen fieldOpsF2 a1 b1 c1) r1 := by
    rw [← MatMulF2_eq_MatMulGen]; exact (hasSchemeGen_F2_iff _ _).mpr h1
  have h2' : HasSchemeGen fieldOpsF2 (MatMulGen fieldOpsF2 a2 b2 c2) r2 := by
    rw [← MatMulF2_eq_MatMulGen]; exact (hasSchemeGen_F2_iff _ _).mpr h2
  exact MatMulGen_block_submul fieldOpsF2 h1' h2'

theorem MatMulF3_block_submul {a1 b1 c1 a2 b2 c2 r1 r2 : Nat}
    (h1 : HasSchemeF3 (MatMulF3 a1 b1 c1) r1)
    (h2 : HasSchemeF3 (MatMulF3 a2 b2 c2) r2) :
    HasSchemeF3 (MatMulF3 (a1 * a2) (b1 * b2) (c1 * c2)) (r1 * r2) := by
  rw [← hasSchemeGen_F3_iff]
  exact MatMulGen_block_submul fieldOpsF3
    ((hasSchemeGen_F3_iff _ _).mpr h1) ((hasSchemeGen_F3_iff _ _).mpr h2)

/-- Coordinate embedding `Fin m → Fin m'` for `m ≤ m'`. -/
def embedFin {m m' : Nat} (h : m ≤ m') (x : Fin m) : Fin m' :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩

/-- Matrix entry embedding `Fin (a * b) → Fin (a' * b')` for `a ≤ a'`, `b ≤ b'`. -/
def embedPair {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b') (x : Fin (a * b)) : Fin (a' * b') :=
  let (i, j) := finToPair x
  pairToFin (embedFin ha i, embedFin hb j)

/-- **Matrix Restriction Monotonicity (Generic)**:
    `m ≤ m' → n ≤ n' → p ≤ p' → rk(<m, n, p>) ≤ rk(<m', n', p'>)`. -/
theorem MatMulGen_restrict {α : Type} (ops : FieldOps α)
    {m n p m' n' p' : Nat} (hm : m ≤ m') (hn : n ≤ n') (hp : p ≤ p') :
    RankLeGen ops (MatMulGen ops m n p) (MatMulGen ops m' n' p') := by
  intro r ⟨u, v, w, hs⟩
  have hr := IsSchemeGen_reindex ops hs (embedPair hm hn) (embedPair hn hp) (embedPair hm hp)
  refine ⟨(fun t i' => u t (embedPair hm hn i')),
    (fun t j' => v t (embedPair hn hp j')),
    (fun t k' => w t (embedPair hm hp k')), ?_⟩
  intro ia jb kc
  have hgoal := hr ia jb kc
  dsimp only at hgoal ⊢
  rw [hgoal]
  unfold MatMulGen embedPair embedFin
  simp only [finToPair_pairToFin]

theorem MatMulF2_restrict {m n p m' n' p' : Nat} (hm : m ≤ m') (hn : n ≤ n') (hp : p ≤ p') :
    RankLeF2 (MatMulF2 m n p) (MatMulF2 m' n' p') := by
  rw [← rankLeGen_F2_iff, MatMulF2_eq_MatMulGen, MatMulF2_eq_MatMulGen]
  exact MatMulGen_restrict fieldOpsF2 hm hn hp

theorem MatMulF3_restrict {m n p m' n' p' : Nat} (hm : m ≤ m') (hn : n ≤ n') (hp : p ≤ p') :
    RankLeF3 (MatMulF3 m n p) (MatMulF3 m' n' p') := by
  rw [← rankLeGen_F3_iff]
  exact MatMulGen_restrict fieldOpsF3 hm hn hp

/-! ## Section 5: Quotient Algebras `PolyQuotGen` / `PolyCycGen` & Algebra Transfers -/

def basisGen {α : Type} (ops : FieldOps α) (n : Nat) (k : Fin n) : Fin n → α :=
  fun j => if j = k then ops.one else ops.zero

def addVecGen {α : Type} (ops : FieldOps α) {n : Nat} (a b : Fin n → α) : Fin n → α :=
  fun i => ops.add (a i) (b i)

def smulVecGen {α : Type} (ops : FieldOps α) {n : Nat} (c : α) (a : Fin n → α) : Fin n → α :=
  fun i => ops.mul c (a i)

/-- Multiplication by `x` in `F[x] / (x^n + ∑_{k < n} f_k x^k)`. -/
def mulXGen {α : Type} (ops : FieldOps α) (n : Nat) (f : Fin n → α) (a : Fin n → α) :
    Fin n → α :=
  match n with
  | 0 => a
  | m + 1 => fun k =>
    let shifted := if hk : k.val = 0 then ops.zero else a ⟨k.val - 1, by omega⟩
    ops.add shifted (ops.neg (ops.mul (a ⟨m, by omega⟩) (f k)))

/-- Representative of `x^d mod (x^n + ∑ f_k x^k)`. -/
def xPowMod {α : Type} (ops : FieldOps α) (n : Nat) (f : Fin n → α) : Nat → Fin n → α
  | 0 => fun k => if k.val = 0 then ops.one else ops.zero
  | d + 1 => mulXGen ops n f (xPowMod ops n f d)

/-- Multiplication tensor of the quotient algebra `F[x]/(x^n + ∑ f_k x^k)`. -/
def PolyQuotGen {α : Type} (ops : FieldOps α) (n : Nat) (f : Fin n → α) :
    Fin n → Fin n → Fin n → α :=
  fun i j k => xPowMod ops n f (i.val + j.val) k

def PolyQuotF2 (n : Nat) (f : Fin n → Bool) : Fin n → Fin n → Fin n → Bool :=
  PolyQuotGen fieldOpsF2 n f

def PolyQuotF3 (n : Nat) (f : Fin n → F3) : Fin n → Fin n → Fin n → F3 :=
  PolyQuotGen fieldOpsF3 n f

/-- Cyclic convolution tensor `F[x]/(x^n - 1)`. -/
def PolyCycGen {α : Type} (ops : FieldOps α) (n : Nat) : Fin n → Fin n → Fin n → α :=
  fun i j k =>
    if n = 0 then ops.zero
    else if (i.val + j.val) % n = k.val then ops.one else ops.zero

def PolyCycF2 (n : Nat) : Fin n → Fin n → Fin n → Bool :=
  fun i j k => if n = 0 then false else decide ((i.val + j.val) % n = k.val)

def PolyCycF3 (n : Nat) : Fin n → Fin n → Fin n → F3 :=
  PolyCycGen fieldOpsF3 n

/-! ### Identification Lemmas for `PolyTrunc` and `PolyCyc` -/

private theorem xPowMod_zero_eq {α : Type} (ops : FieldOps α) (n : Nat) :
    ∀ (d : Nat) (k : Fin n),
      xPowMod ops n (fun _ => ops.zero) d k = (if d = k.val then ops.one else ops.zero) := by
  intro d
  induction d with
  | zero =>
    intro k
    simp [xPowMod, eq_comm]
  | succ d ih =>
    intro k
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      unfold xPowMod mulXGen
      simp only [ops.mul_zero, ops.neg_zero, ops.add_zero]
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceDIte]
        rw [ih ⟨k.val - 1, by omega⟩]
        by_cases hdk : d + 1 = k.val
        · have h1 : d = k.val - 1 := by omega
          have hsub : k.val - 1 + 1 = k.val := by omega
          simp only [h1, hsub, ↓reduceIte]
        · have h1 : d ≠ k.val - 1 := by omega
          simp only [h1, hdk, ↓reduceIte]

theorem PolyQuotF2_zero_eq_PolyTruncF2 (n : Nat) :
    PolyQuotF2 n (fun _ => false) = PolyTruncF2 n := by
  funext i j k
  unfold PolyQuotF2 PolyQuotGen PolyTruncF2
  change xPowMod fieldOpsF2 n (fun _ => fieldOpsF2.zero) (i.val + j.val) k =
    decide (i.val + j.val = k.val)
  rw [xPowMod_zero_eq fieldOpsF2 n (i.val + j.val) k]
  by_cases h : i.val + j.val = k.val <;> simp [fieldOpsF2, h]

theorem PolyQuotF3_zero_eq_PolyTruncF3 (n : Nat) :
    PolyQuotF3 n (fun _ => f3Zero) = PolyTruncF3 n := by
  funext i j k
  unfold PolyQuotF3 PolyQuotGen PolyTruncF3
  exact xPowMod_zero_eq fieldOpsF3 n (i.val + j.val) k

private theorem xPowMod_cyc_eq {α : Type} (ops : FieldOps α) (n : Nat) (hn : 0 < n) :
    ∀ (d : Nat) (k : Fin n),
      xPowMod ops n (fun j => if j.val = 0 then ops.neg ops.one else ops.zero) d k =
      (if d % n = k.val then ops.one else ops.zero) := by
  intro d
  induction d with
  | zero =>
    intro k
    simp only [xPowMod, Nat.zero_mod]
    by_cases hk : k.val = 0 <;> simp [hk, eq_comm]
  | succ d ih =>
    intro k
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        have hk0 : k.val = 0 := by omega
        unfold xPowMod mulXGen
        dsimp only
        simp only [hk0, ↓reduceDIte, ↓reduceIte, ops.zero_add, ops.mul_neg, ops.mul_one,
          ops.neg_neg]
        rw [ih ⟨0, hn⟩]
        simp
      | succ m' =>
        unfold xPowMod mulXGen
        dsimp only
        have hpos : 0 < m' + 2 := by omega
        have h1m : 1 % (m' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceDIte, ↓reduceIte, ops.zero_add, ops.mul_neg, ops.mul_one,
            ops.neg_neg]
          rw [ih ⟨m' + 1, by omega⟩]
          have hm_eq : (d + 1) % (m' + 2) = 0 ↔ d % (m' + 2) = m' + 1 := by
            have hlt : d % (m' + 2) < m' + 2 := Nat.mod_lt d hpos
            rw [Nat.add_mod, h1m]
            by_cases hm : d % (m' + 2) = m' + 1
            · simp [hm]
            · have hlt2 : d % (m' + 2) + 1 < m' + 2 := by omega
              rw [Nat.mod_eq_of_lt hlt2]
              constructor <;> intro h <;> omega
          by_cases h0 : (d + 1) % (m' + 2) = 0
          · have hd := hm_eq.mp h0
            simp only [h0, hd, ↓reduceIte]
          · have hd : d % (m' + 2) ≠ m' + 1 := fun e => h0 (hm_eq.mpr e)
            simp only [h0, hd, ↓reduceIte]
        · simp only [hk0, ↓reduceDIte, ↓reduceIte, ops.mul_zero, ops.neg_zero, ops.add_zero]
          rw [ih ⟨k.val - 1, by omega⟩]
          have hkm : (d + 1) % (m' + 2) = k.val ↔ d % (m' + 2) = k.val - 1 := by
            have hlt : d % (m' + 2) < m' + 2 := Nat.mod_lt d hpos
            by_cases hm : d % (m' + 2) = m' + 1
            · have hzero : (d + 1) % (m' + 2) = 0 := by
                rw [Nat.add_mod, hm, h1m]; simp
              rw [hzero]; constructor <;> intro heq <;> omega
            · have hsucc : (d + 1) % (m' + 2) = d % (m' + 2) + 1 := by
                rw [Nat.add_mod, h1m]
                have hlt2 : d % (m' + 2) + 1 < m' + 2 := by omega
                exact Nat.mod_eq_of_lt hlt2
              rw [hsucc]; omega
          by_cases h1 : (d + 1) % (m' + 2) = k.val
          · have h2 := hkm.mp h1; simp only [h1, h2, ↓reduceIte]
          · have h2 : d % (m' + 2) ≠ k.val - 1 := fun e => h1 (hkm.mpr e)
            simp only [h1, h2, ↓reduceIte]

theorem PolyQuotF2_cyc_eq_PolyCycF2 (n : Nat) (hn : 0 < n) :
    PolyQuotF2 n (fun k => decide (k.val = 0)) = PolyCycF2 n := by
  funext i j k
  have hf : (fun k : Fin n => decide (k.val = 0)) =
      (fun j : Fin n => if j.val = 0 then fieldOpsF2.neg fieldOpsF2.one else fieldOpsF2.zero) := by
    funext x; by_cases hx : x.val = 0 <;> simp [fieldOpsF2, hx]
  have hn0 : n ≠ 0 := by omega
  unfold PolyQuotF2 PolyQuotGen PolyCycF2
  rw [hf, xPowMod_cyc_eq fieldOpsF2 n hn (i.val + j.val) k]
  by_cases h : (i.val + j.val) % n = k.val <;> simp [fieldOpsF2, hn0, h]

theorem PolyQuotF3_cyc_eq_PolyCycF3 (n : Nat) (hn : 0 < n) :
    PolyQuotF3 n (fun k => if k.val = 0 then f3Two else f3Zero) = PolyCycF3 n := by
  funext i j k
  have hf : (fun k : Fin n => if k.val = 0 then f3Two else f3Zero) =
      (fun j : Fin n => if j.val = 0 then fieldOpsF3.neg fieldOpsF3.one else fieldOpsF3.zero) := by
    funext x; by_cases hx : x.val = 0 <;> simp [fieldOpsF3, hx]; decide
  have hn0 : n ≠ 0 := by omega
  unfold PolyQuotF3 PolyQuotGen PolyCycF3 PolyCycGen
  rw [hf, xPowMod_cyc_eq fieldOpsF3 n hn (i.val + j.val) k]
  simp [hn0]

/-! ### Quotient Ring Algebra Laws & General Unit Automorphisms -/

section QuotientAlgebra
variable {α : Type} (ops : FieldOps α)

private theorem xPowMod_lt_eq_basis (n : Nat) (f : Fin n → α) :
    ∀ (d : Nat) (_hd : d < n) (k : Fin n),
      xPowMod ops n f d k = (if d = k.val then ops.one else ops.zero) := by
  intro d
  induction d with
  | zero =>
    intro _ k
    simp [xPowMod, eq_comm]
  | succ d ih =>
    intro _hd k
    cases n with
    | zero => omega
    | succ m =>
      unfold xPowMod mulXGen
      dsimp only
      have htop : xPowMod ops (m + 1) f d ⟨m, by omega⟩ = ops.zero := by
        rw [ih (by omega) ⟨m, by omega⟩]
        have hne : d ≠ m := by omega
        simp [hne]
      rw [htop, ops.zero_mul, ops.neg_zero, ops.add_zero]
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceDIte]
        rw [ih (by omega) ⟨k.val - 1, by omega⟩]
        by_cases hdk : d + 1 = k.val
        · have h1 : d = k.val - 1 := by omega
          have hsub : k.val - 1 + 1 = k.val := by omega
          simp only [h1, hsub, ↓reduceIte]
        · have h1 : d ≠ k.val - 1 := by omega
          simp only [h1, hdk, ↓reduceIte]

private theorem mulXGen_add (n : Nat) (f : Fin n → α) (a b : Fin n → α) (k : Fin n) :
    mulXGen ops n f (addVecGen ops a b) k =
    ops.add (mulXGen ops n f a k) (mulXGen ops n f b k) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    unfold mulXGen addVecGen
    dsimp only
    have hneg_add : ∀ x y : α, ops.neg (ops.add x y) = ops.add (ops.neg x) (ops.neg y) := by
      intro x y
      apply ops.add_left_cancel (c := ops.add x y)
      rw [ops.add_neg_cancel, ops.add_four, ops.add_neg_cancel, ops.add_neg_cancel, ops.add_zero]
    rw [ops.right_distrib, hneg_add]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte, ops.zero_add]
    · simp only [hk0, ↓reduceDIte]
      exact ops.add_four _ _ _ _

private theorem mulXGen_smul (n : Nat) (f : Fin n → α) (c : α) (a : Fin n → α) (k : Fin n) :
    mulXGen ops n f (smulVecGen ops c a) k =
    ops.mul c (mulXGen ops n f a k) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    unfold mulXGen smulVecGen
    dsimp only
    rw [ops.left_distrib, ops.mul_neg, ops.mul_assoc]
    by_cases hk0 : k.val = 0
    · simp [hk0, ops.mul_zero]
    · simp [hk0]

private theorem mulXGen_sum {β : Type} (n : Nat) (f : Fin n → α) (l : List β)
    (g : β → Fin n → α) (k : Fin n) :
    mulXGen ops n f (fun j => sumGen ops l (fun b => g b j)) k =
    sumGen ops l (fun b => mulXGen ops n f (g b) k) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    induction l with
    | nil =>
      unfold mulXGen
      dsimp only
      simp only [sumGen, ops.zero_mul, ops.neg_zero, ops.add_zero]
      by_cases hk : k.val = 0 <;> simp [hk]
    | cons a l ih =>
      simp only [sumGen]
      have h1 : (fun j => ops.add (g a j) (sumGen ops l (fun b => g b j))) =
          addVecGen ops (g a) (fun j => sumGen ops l (fun b => g b j)) := rfl
      rw [h1, mulXGen_add, ih]

theorem xPowMod_mul_sum (n : Nat) (f : Fin n → α) :
    ∀ (d2 d1 : Nat) (k : Fin n),
      sumGen ops (List.finRange n) (fun m =>
        ops.mul (xPowMod ops n f d1 m) (xPowMod ops n f (m.val + d2) k)) =
      xPowMod ops n f (d1 + d2) k := by
  intro d2
  induction d2 with
  | zero =>
    intro d1 k
    simp only [Nat.add_zero]
    rw [sumGen_singleton_fin ops k]
    · rw [xPowMod_lt_eq_basis ops n f k.val k.isLt k]
      simp [ops.mul_one]
    · intro m hm
      rw [xPowMod_lt_eq_basis ops n f m.val m.isLt k]
      have hne : m.val ≠ k.val := fun e => hm (Fin.ext e)
      simp [hne, ops.mul_zero]
  | succ d2 ih =>
    intro d1 k
    have hstep : ∀ m : Fin n,
        ops.mul (xPowMod ops n f d1 m) (xPowMod ops n f (m.val + (d2 + 1)) k) =
        mulXGen ops n f (smulVecGen ops (xPowMod ops n f d1 m) (xPowMod ops n f (m.val + d2))) k := by
      intro m
      rw [mulXGen_smul]
      rfl
    rw [sumGen_congr ops (fun m _ => hstep m)]
    rw [← mulXGen_sum ops n f (List.finRange n)
      (fun m => smulVecGen ops (xPowMod ops n f d1 m) (xPowMod ops n f (m.val + d2))) k]
    have hinner : (fun j => sumGen ops (List.finRange n) (fun m =>
        smulVecGen ops (xPowMod ops n f d1 m) (xPowMod ops n f (m.val + d2)) j)) =
        xPowMod ops n f (d1 + d2) := by
      funext j
      exact ih d1 j
    rw [hinner]
    rfl

/-- Multiplication in the quotient ring `F[x]/(x^n + ∑ f_k x^k)`. -/
def mulMod (n : Nat) (f : Fin n → α) (a b : Fin n → α) : Fin n → α :=
  fun k => sumGen ops (List.finRange n) (fun i =>
    sumGen ops (List.finRange n) (fun j =>
      ops.mul (ops.mul (a i) (b j)) (PolyQuotGen ops n f i j k)))

theorem mulMod_xPowMod (n : Nat) (f : Fin n → α) (d1 d2 : Nat) :
    mulMod ops n f (xPowMod ops n f d1) (xPowMod ops n f d2) = xPowMod ops n f (d1 + d2) := by
  funext k
  unfold mulMod PolyQuotGen
  have hinner : ∀ i : Fin n,
      sumGen ops (List.finRange n) (fun j =>
        ops.mul (ops.mul (xPowMod ops n f d1 i) (xPowMod ops n f d2 j))
          (xPowMod ops n f (i.val + j.val) k)) =
      ops.mul (xPowMod ops n f d1 i) (xPowMod ops n f (i.val + d2) k) := by
    intro i
    have h1 : ∀ j : Fin n,
        ops.mul (ops.mul (xPowMod ops n f d1 i) (xPowMod ops n f d2 j))
          (xPowMod ops n f (i.val + j.val) k) =
        ops.mul (xPowMod ops n f d1 i)
          (ops.mul (xPowMod ops n f d2 j) (xPowMod ops n f (j.val + i.val) k)) := by
      intro j
      rw [ops.mul_assoc, Nat.add_comm i.val j.val]
    rw [sumGen_congr ops (fun j _ => h1 j), ← sumGen_mul_left]
    rw [xPowMod_mul_sum ops n f i.val d2 k, Nat.add_comm d2 i.val]
  rw [sumGen_congr ops (fun i _ => hinner i)]
  exact xPowMod_mul_sum ops n f d2 d1 k

theorem mulMod_basis (n : Nat) (f : Fin n → α) (i j : Fin n) :
    mulMod ops n f (basisGen ops n i) (basisGen ops n j) = PolyQuotGen ops n f i j := by
  funext k
  unfold mulMod basisGen
  rw [sumGen_singleton_fin ops i]
  · rw [sumGen_singleton_fin ops j]
    · simp [ops.one_mul]
    · intro j' hj'; simp [hj', ops.mul_zero, ops.zero_mul]
  · intro i' hi'
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro j' _; simp [hi', ops.zero_mul]

theorem mulMod_comm (n : Nat) (f : Fin n → α) (a b : Fin n → α) :
    mulMod ops n f a b = mulMod ops n f b a := by
  funext k
  unfold mulMod PolyQuotGen
  rw [sumGen_comm]
  apply sumGen_congr ops; intro j _
  apply sumGen_congr ops; intro i _
  rw [ops.mul_comm (a i) (b j), Nat.add_comm i.val j.val]

theorem mulMod_add_left (n : Nat) (f : Fin n → α) (a b c : Fin n → α) :
    mulMod ops n f (addVecGen ops a b) c =
    addVecGen ops (mulMod ops n f a c) (mulMod ops n f b c) := by
  funext k
  unfold mulMod addVecGen
  rw [← sumGen_add]
  apply sumGen_congr ops; intro i _
  rw [← sumGen_add]
  apply sumGen_congr ops; intro j _
  rw [ops.right_distrib, ops.right_distrib]

theorem mulMod_add_right (n : Nat) (f : Fin n → α) (a b c : Fin n → α) :
    mulMod ops n f a (addVecGen ops b c) =
    addVecGen ops (mulMod ops n f a b) (mulMod ops n f a c) := by
  rw [mulMod_comm, mulMod_add_left, mulMod_comm ops n f c a, mulMod_comm ops n f b a]

theorem mulMod_smul_left (n : Nat) (f : Fin n → α) (s : α) (a b : Fin n → α) :
    mulMod ops n f (smulVecGen ops s a) b = smulVecGen ops s (mulMod ops n f a b) := by
  funext k
  unfold mulMod smulVecGen
  rw [sumGen_mul_left]
  apply sumGen_congr ops; intro i _
  rw [sumGen_mul_left]
  apply sumGen_congr ops; intro j _
  rw [ops.mul_assoc s (a i) (b j), ops.mul_assoc s (ops.mul (a i) (b j)) _]

theorem mulMod_smul_right (n : Nat) (f : Fin n → α) (s : α) (a b : Fin n → α) :
    mulMod ops n f a (smulVecGen ops s b) = smulVecGen ops s (mulMod ops n f a b) := by
  rw [mulMod_comm, mulMod_smul_left, mulMod_comm]

theorem mulMod_zero_left (n : Nat) (f : Fin n → α) (b : Fin n → α) :
    mulMod ops n f (fun _ => ops.zero) b = fun _ => ops.zero := by
  funext k
  unfold mulMod
  rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
  intro i _
  rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
  intro j _; simp [ops.zero_mul]

theorem mulMod_zero_right (n : Nat) (f : Fin n → α) (a : Fin n → α) :
    mulMod ops n f a (fun _ => ops.zero) = fun _ => ops.zero := by
  rw [mulMod_comm, mulMod_zero_left]

theorem mulMod_one_left (n : Nat) (hn : 0 < n) (f : Fin n → α) (a : Fin n → α) :
    mulMod ops n f (basisGen ops n ⟨0, hn⟩) a = a := by
  funext k
  unfold mulMod basisGen PolyQuotGen
  rw [sumGen_singleton_fin ops ⟨0, hn⟩]
  · rw [sumGen_singleton_fin ops k]
    · simp only [Nat.zero_add]
      rw [xPowMod_lt_eq_basis ops n f k.val k.isLt k]
      simp [ops.one_mul, ops.mul_one]
    · intro j hj
      simp only [Nat.zero_add]
      rw [xPowMod_lt_eq_basis ops n f j.val j.isLt k]
      have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
      simp [hne, ops.mul_zero]
  · intro i hi
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro j _; simp [hi, ops.zero_mul]

theorem mulMod_one_right (n : Nat) (hn : 0 < n) (f : Fin n → α) (a : Fin n → α) :
    mulMod ops n f a (basisGen ops n ⟨0, hn⟩) = a := by
  rw [mulMod_comm, mulMod_one_left]

private theorem mul_reassoc_assoc5 (ops : FieldOps α) (xi yj p q zk : α) :
    ops.mul (ops.mul (ops.mul (ops.mul xi yj) p) zk) q =
    ops.mul (ops.mul (ops.mul xi yj) zk) (ops.mul p q) := by
  calc ops.mul (ops.mul (ops.mul (ops.mul xi yj) p) zk) q
      = ops.mul (ops.mul (ops.mul xi yj) (ops.mul p zk)) q := by
          rw [ops.mul_assoc (ops.mul xi yj) p zk]
    _ = ops.mul (ops.mul (ops.mul xi yj) (ops.mul zk p)) q := by
          rw [ops.mul_comm p zk]
    _ = ops.mul (ops.mul (ops.mul (ops.mul xi yj) zk) p) q := by
          rw [← ops.mul_assoc (ops.mul xi yj) zk p]
    _ = ops.mul (ops.mul (ops.mul xi yj) zk) (ops.mul p q) :=
          ops.mul_assoc (ops.mul (ops.mul xi yj) zk) p q

theorem mulMod_assoc (n : Nat) (f : Fin n → α) (a b c : Fin n → α) :
    mulMod ops n f (mulMod ops n f a b) c = mulMod ops n f a (mulMod ops n f b c) := by
  have hL : ∀ (x y z : Fin n → α) (m : Fin n),
      mulMod ops n f (mulMod ops n f x y) z m =
      sumGen ops (List.finRange n) (fun i =>
        sumGen ops (List.finRange n) (fun j =>
          sumGen ops (List.finRange n) (fun k =>
            ops.mul (ops.mul (ops.mul (x i) (y j)) (z k))
              (xPowMod ops n f (i.val + j.val + k.val) m)))) := by
    intro x y z m
    unfold mulMod PolyQuotGen
    have hstep1 : ∀ l : Fin n,
        sumGen ops (List.finRange n) (fun k =>
          ops.mul (ops.mul (sumGen ops (List.finRange n) (fun i =>
            sumGen ops (List.finRange n) (fun j =>
              ops.mul (ops.mul (x i) (y j)) (xPowMod ops n f (i.val + j.val) l)))) (z k))
            (xPowMod ops n f (l.val + k.val) m)) =
        sumGen ops (List.finRange n) (fun i =>
          sumGen ops (List.finRange n) (fun j =>
            sumGen ops (List.finRange n) (fun k =>
              ops.mul (ops.mul (ops.mul (x i) (y j)) (z k))
                (ops.mul (xPowMod ops n f (i.val + j.val) l)
                  (xPowMod ops n f (l.val + k.val) m))))) := by
      intro l
      have ha : ∀ k : Fin n,
          ops.mul (ops.mul (sumGen ops (List.finRange n) (fun i =>
            sumGen ops (List.finRange n) (fun j =>
              ops.mul (ops.mul (x i) (y j)) (xPowMod ops n f (i.val + j.val) l)))) (z k))
            (xPowMod ops n f (l.val + k.val) m) =
          sumGen ops (List.finRange n) (fun i =>
            sumGen ops (List.finRange n) (fun j =>
              ops.mul (ops.mul (ops.mul (x i) (y j)) (z k))
                (ops.mul (xPowMod ops n f (i.val + j.val) l)
                  (xPowMod ops n f (l.val + k.val) m)))) := by
        intro k
        rw [sumGen_mul_right, sumGen_mul_right]
        apply sumGen_congr ops; intro i _
        rw [sumGen_mul_right, sumGen_mul_right]
        apply sumGen_congr ops; intro j _
        exact mul_reassoc_assoc5 ops (x i) (y j) (xPowMod ops n f (i.val + j.val) l)
          (xPowMod ops n f (l.val + k.val) m) (z k)
      rw [sumGen_congr ops (fun k _ => ha k)]
      rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
      apply sumGen_congr ops; intro i _
      exact sumGen_comm ops (List.finRange n) (List.finRange n) _
    rw [sumGen_congr ops (fun l _ => hstep1 l)]
    rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
    apply sumGen_congr ops; intro i _
    rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
    apply sumGen_congr ops; intro j _
    rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
    apply sumGen_congr ops; intro k _
    rw [← sumGen_mul_left, xPowMod_mul_sum ops n f k.val (i.val + j.val) m]
  funext m
  rw [hL a b c m, mulMod_comm ops n f a (mulMod ops n f b c), hL b c a m]
  rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
  apply sumGen_congr ops; intro i _
  rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
  apply sumGen_congr ops; intro j _
  apply sumGen_congr ops; intro k _
  have hxyz : ∀ u1 u2 u3 : α,
      ops.mul (ops.mul u1 u2) u3 = ops.mul (ops.mul u2 u3) u1 := by
    intro u1 u2 u3
    rw [ops.mul_comm (ops.mul u1 u2) u3, ← ops.mul_assoc u3 u1 u2,
        ops.mul_comm u3 u1, ops.mul_assoc u1 u3 u2,
        ops.mul_comm u1 (ops.mul u3 u2), ops.mul_comm u3 u2]
  have hadd : ∀ u1 u2 u3 : Nat, u1 + u2 + u3 = u2 + u3 + u1 := fun _ _ _ => by omega
  rw [hxyz (a _) (b _) (c _), hadd]

/-- Multiplication matrix in `F[x]/(f)`: `(mulMatQuot p) k i = (p * e_i)_k`. -/
def mulMatQuot (n : Nat) (f : Fin n → α) (p : Fin n → α) : Fin n → Fin n → α :=
  fun k i => mulMod ops n f p (basisGen ops n i) k

def mulMatQuotT (n : Nat) (f : Fin n → α) (p : Fin n → α) : Fin n → Fin n → α :=
  fun i k => mulMatQuot ops n f p k i

theorem matVecGen_mulMatQuot (n : Nat) (f : Fin n → α) (p a : Fin n → α) :
    matVecGen ops (mulMatQuot ops n f p) a = mulMod ops n f p a := by
  funext k
  unfold matVecGen mulMatQuot mulMod
  have h1 : ∀ i : Fin n,
      ops.mul (sumGen ops (List.finRange n) (fun pi =>
        sumGen ops (List.finRange n) (fun pj =>
          ops.mul (ops.mul (p pi) (basisGen ops n i pj)) (PolyQuotGen ops n f pi pj k)))) (a i) =
      sumGen ops (List.finRange n) (fun pi =>
        ops.mul (ops.mul (p pi) (a i)) (PolyQuotGen ops n f pi i k)) := by
    intro i
    rw [sumGen_mul_right]
    apply sumGen_congr ops; intro pi _
    rw [sumGen_singleton_fin ops i]
    · simp only [basisGen, ↓reduceIte, ops.mul_one]
      rw [ops.mul_assoc (p pi) (PolyQuotGen ops n f pi i k) (a i),
          ops.mul_comm (PolyQuotGen ops n f pi i k) (a i),
          ← ops.mul_assoc (p pi) (a i) (PolyQuotGen ops n f pi i k)]
    · intro pj hpj; simp [basisGen, hpj, ops.mul_zero, ops.zero_mul]
  rw [sumGen_congr ops (fun i _ => h1 i), sumGen_comm]

/-- **General Unit Automorphism Theorem for `PolyQuotGen`**:
    If `p * q = 1` in `F[x]/(f)`, then `(mulMatQuotT p, id, mulMatQuot q)` preserves `PolyQuotGen ops n f`. -/
theorem transformTensorGen_quot_eq (n : Nat) (f : Fin n → α)
    {na' nb' nc' : Nat} (A : Fin na' → Fin n → α) (B : Fin nb' → Fin n → α) (C : Fin nc' → Fin n → α)
    (i' : Fin na') (j' : Fin nb') (k' : Fin nc') :
    transformTensorGen ops (PolyQuotGen ops n f) A B C i' j' k' =
    matVecGen ops C (mulMod ops n f (A i') (B j')) k' := by
  unfold transformTensorGen matVecGen mulMod
  have h1 : ∀ i j k : Fin n,
      ops.mul (ops.mul (ops.mul (A i' i) (B j' j)) (C k' k)) (PolyQuotGen ops n f i j k) =
      ops.mul (C k' k) (ops.mul (ops.mul (A i' i) (B j' j)) (PolyQuotGen ops n f i j k)) := by
    intro i j k
    rw [ops.mul_assoc (ops.mul (A i' i) (B j' j)) (C k' k) (PolyQuotGen ops n f i j k),
        ops.mul_comm (C k' k) (PolyQuotGen ops n f i j k),
        ← ops.mul_assoc (ops.mul (A i' i) (B j' j)) (PolyQuotGen ops n f i j k) (C k' k),
        ops.mul_comm _ (C k' k)]
  have h2 : ∀ i j : Fin n,
      sumGen ops (List.finRange n) (fun k =>
        ops.mul (ops.mul (ops.mul (A i' i) (B j' j)) (C k' k)) (PolyQuotGen ops n f i j k)) =
      sumGen ops (List.finRange n) (fun k =>
        ops.mul (C k' k) (ops.mul (ops.mul (A i' i) (B j' j)) (PolyQuotGen ops n f i j k))) :=
    fun i j => sumGen_congr ops (fun k _ => h1 i j k)
  rw [sumGen_congr ops (fun i _ => sumGen_congr ops (fun j _ => h2 i j))]
  have hswap1 : ∀ i : Fin n,
      sumGen ops (List.finRange n) (fun j => sumGen ops (List.finRange n) (fun k =>
        ops.mul (C k' k) (ops.mul (ops.mul (A i' i) (B j' j)) (PolyQuotGen ops n f i j k)))) =
      sumGen ops (List.finRange n) (fun k => sumGen ops (List.finRange n) (fun j =>
        ops.mul (C k' k) (ops.mul (ops.mul (A i' i) (B j' j)) (PolyQuotGen ops n f i j k)))) :=
    fun i => sumGen_comm ops (List.finRange n) (List.finRange n) _
  rw [sumGen_congr ops (fun i _ => hswap1 i)]
  rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
  apply sumGen_congr ops; intro k _
  rw [sumGen_mul_left]
  apply sumGen_congr ops; intro i _
  rw [sumGen_mul_left]

/-- **General Unit Automorphism Theorem for `PolyQuotGen`**:
    If `p * q = 1` in `F[x]/(f)`, then `(mulMatQuotT p, id, mulMatQuot q)` preserves `PolyQuotGen ops n f`. -/
theorem unit_aut_quot_gen (n : Nat) (hn : 0 < n) (f : Fin n → α) (p q : Fin n → α)
    (hpq : mulMod ops n f p q = basisGen ops n ⟨0, hn⟩) :
    ∀ i' j' k' : Fin n,
      transformTensorGen ops (PolyQuotGen ops n f)
        (mulMatQuotT ops n f p) (idMatGen ops n) (mulMatQuot ops n f q) i' j' k' =
      PolyQuotGen ops n f i' j' k' := by
  intro i' j' k'
  rw [transformTensorGen_quot_eq, matVecGen_mulMatQuot]
  have hrowA : mulMatQuotT ops n f p i' = mulMod ops n f p (basisGen ops n i') := rfl
  have hrowB : idMatGen ops n j' = basisGen ops n j' := by
    funext x; unfold idMatGen basisGen
    by_cases hx : j' = x <;> simp [hx, eq_comm]
  rw [hrowA, hrowB]
  have hcalc : mulMod ops n f q (mulMod ops n f (mulMod ops n f p (basisGen ops n i')) (basisGen ops n j')) =
      PolyQuotGen ops n f i' j' := by
    calc mulMod ops n f q (mulMod ops n f (mulMod ops n f p (basisGen ops n i')) (basisGen ops n j'))
        = mulMod ops n f q (mulMod ops n f p (mulMod ops n f (basisGen ops n i') (basisGen ops n j'))) := by
            rw [mulMod_assoc]
      _ = mulMod ops n f (mulMod ops n f q p) (mulMod ops n f (basisGen ops n i') (basisGen ops n j')) := by
            rw [← mulMod_assoc]
      _ = mulMod ops n f (basisGen ops n ⟨0, hn⟩) (PolyQuotGen ops n f i' j') := by
            rw [mulMod_comm ops n f q p, hpq, mulMod_basis]
      _ = PolyQuotGen ops n f i' j' := mulMod_one_left ops n hn f _
  exact congrFun hcalc k'

theorem IsSchemeGen_unit_aut_quot {n r : Nat} (hn : 0 < n) (f : Fin n → α) (p q : Fin n → α)
    (hpq : mulMod ops n f p q = basisGen ops n ⟨0, hn⟩)
    {u v w : Fin r → Fin n → α}
    (h : IsSchemeGen ops (PolyQuotGen ops n f) r u v w) :
    IsSchemeGen ops (PolyQuotGen ops n f) r
      (fun t => matVecGen ops (mulMatQuotT ops n f p) (u t))
      (fun t => matVecGen ops (idMatGen ops n) (v t))
      (fun t => matVecGen ops (mulMatQuot ops n f q) (w t)) :=
  IsSchemeGen_of_aut ops h (mulMatQuotT ops n f p) (idMatGen ops n) (mulMatQuot ops n f q)
    (unit_aut_quot_gen ops n hn f p q hpq)

end QuotientAlgebra

theorem IsScheme3_unit_aut_quot_F2 {n r : Nat} (hn : 0 < n) (f : Fin n → Bool) (p q : Fin n → Bool)
    (hpq : mulMod fieldOpsF2 n f p q = basisGen fieldOpsF2 n ⟨0, hn⟩)
    {u v w : Fin r → Fin n → Bool}
    (h : IsScheme3 (PolyQuotF2 n f) r u v w) :
    IsScheme3 (PolyQuotF2 n f) r
      (fun t => matVecGen fieldOpsF2 (mulMatQuotT fieldOpsF2 n f p) (u t))
      (fun t => matVecGen fieldOpsF2 (idMatGen fieldOpsF2 n) (v t))
      (fun t => matVecGen fieldOpsF2 (mulMatQuot fieldOpsF2 n f q) (w t)) := by
  rw [← isSchemeGen_F2_iff]
  exact IsSchemeGen_unit_aut_quot fieldOpsF2 hn f p q hpq
    ((isSchemeGen_F2_iff _ _ _ _).mpr h)

theorem IsScheme3F3_unit_aut_quot_F3 {n r : Nat} (hn : 0 < n) (f : Fin n → F3) (p q : Fin n → F3)
    (hpq : mulMod fieldOpsF3 n f p q = basisGen fieldOpsF3 n ⟨0, hn⟩)
    {u v w : Fin r → Fin n → F3}
    (h : IsScheme3F3 (PolyQuotF3 n f) r u v w) :
    IsScheme3F3 (PolyQuotF3 n f) r
      (fun t => matVecGen fieldOpsF3 (mulMatQuotT fieldOpsF3 n f p) (u t))
      (fun t => matVecGen fieldOpsF3 (idMatGen fieldOpsF3 n) (v t))
      (fun t => matVecGen fieldOpsF3 (mulMatQuot fieldOpsF3 n f q) (w t)) := by
  rw [← isSchemeGen_F3_iff]
  exact IsSchemeGen_unit_aut_quot fieldOpsF3 hn f p q hpq
    ((isSchemeGen_F3_iff _ _ _ _).mpr h)

/-! ### Explicit Algebra Isomorphism Transfers (`T_{2^k} ≅ C_{2^k}`, `T_{3^k} ≅ C_{3^k}`) -/

section AlgebraIsomorphism
variable {α : Type} (ops : FieldOps α)

def transposeMat {m n : Nat} (M : Fin m → Fin n → α) : Fin n → Fin m → α :=
  fun i j => M j i

/-- General algebra isomorphism transfer:
    if `Φ(x) = matVecGen M x` maps `PolyQuotGen f1` multiplicatively into `PolyQuotGen f2`
    and `Ψ(y) = matVecGen N y` is a left inverse of `Φ`, then `rk(f1) ≤ rk(f2)`. -/
theorem IsSchemeGen_of_alg_iso {n r : Nat} (f1 f2 : Fin n → α)
    (M N : Fin n → Fin n → α)
    (h_hom : ∀ i j : Fin n,
      mulMod ops n f2 (transposeMat M i) (transposeMat M j) =
      matVecGen ops M (PolyQuotGen ops n f1 i j))
    (h_inv : ∀ x : Fin n → α, matVecGen ops N (matVecGen ops M x) = x)
    {u v w : Fin r → Fin n → α}
    (h : IsSchemeGen ops (PolyQuotGen ops n f2) r u v w) :
    IsSchemeGen ops (PolyQuotGen ops n f1) r
      (fun t => matVecGen ops (transposeMat M) (u t))
      (fun t => matVecGen ops (transposeMat M) (v t))
      (fun t => matVecGen ops N (w t)) := by
  have htr := IsSchemeGen_transform ops h (transposeMat M) (transposeMat M) N
  intro i' j' k'
  have hi := htr i' j' k'
  rw [transformTensorGen_quot_eq, h_hom i' j', h_inv] at hi
  exact hi

def powMod (n : Nat) (f : Fin n → α) (hn : 0 < n) (a : Fin n → α) : Nat → Fin n → α
  | 0 => basisGen ops n ⟨0, hn⟩
  | m + 1 => mulMod ops n f a (powMod n f hn a m)

theorem powMod_add (n : Nat) (f : Fin n → α) (hn : 0 < n) (a : Fin n → α) (d1 d2 : Nat) :
    powMod ops n f hn a (d1 + d2) =
    mulMod ops n f (powMod ops n f hn a d1) (powMod ops n f hn a d2) := by
  induction d1 with
  | zero =>
    simp only [Nat.zero_add, powMod]
    exact (mulMod_one_left ops n hn f _).symm
  | succ d1 ih =>
    rw [Nat.succ_add, powMod, ih, powMod, mulMod_assoc]

theorem powMod_mul (n : Nat) (f : Fin n → α) (hn : 0 < n) (a : Fin n → α) (d1 d2 : Nat) :
    powMod ops n f hn a (d1 * d2) =
    powMod ops n f hn (powMod ops n f hn a d1) d2 := by
  induction d2 with
  | zero => simp [powMod]
  | succ d2 ih =>
    rw [Nat.mul_succ, Nat.add_comm (d1 * d2) d1, powMod_add, ih]
    rfl

theorem powMod_zero_eq_zero (n : Nat) (f : Fin n → α) (hn : 0 < n) (d : Nat) (hd : 0 < d) :
    powMod ops n f hn (fun _ => ops.zero) d = fun _ => ops.zero := by
  cases d with
  | zero => omega
  | succ d' => exact mulMod_zero_left ops n f _

theorem powMod_one (n : Nat) (f : Fin n → α) (hn : 0 < n) (d : Nat) :
    powMod ops n f hn (basisGen ops n ⟨0, hn⟩) d = basisGen ops n ⟨0, hn⟩ := by
  induction d with
  | zero => rfl
  | succ d ih => rw [powMod, ih, mulMod_one_left]

theorem powMod_e1 (n : Nat) (f : Fin n → α) (hn : 0 < n) (hn1 : 1 < n) (d : Nat) :
    powMod ops n f hn (basisGen ops n ⟨1, hn1⟩) d = xPowMod ops n f d := by
  induction d with
  | zero =>
    funext k; unfold powMod basisGen xPowMod
    by_cases hk : k = ⟨0, hn⟩
    · subst hk; simp
    · have hk0 : k.val ≠ 0 := fun e => hk (Fin.ext e)
      simp [hk, hk0]
  | succ d ih =>
    rw [powMod, ih]
    have he1 : basisGen ops n ⟨1, hn1⟩ = xPowMod ops n f 1 := by
      funext k; unfold basisGen
      rw [xPowMod_lt_eq_basis ops n f 1 hn1 k]
      by_cases hk : k = ⟨1, hn1⟩
      · subst hk; simp
      · have hk1 : (1 : Nat) ≠ k.val := fun e => hk (Fin.ext e.symm)
        simp [hk, hk1]
    rw [he1, mulMod_xPowMod, Nat.add_comm 1 d]

theorem powMod_ge_n_eq_zero (n : Nat) (f : Fin n → α) (hn : 0 < n) (y : Fin n → α)
    (hyn : powMod ops n f hn y n = fun _ => ops.zero) :
    ∀ d : Nat, n ≤ d → powMod ops n f hn y d = fun _ => ops.zero := by
  intro d hd
  have hsplit : d = n + (d - n) := by omega
  rw [hsplit, powMod_add, hyn, mulMod_zero_left]

theorem powMod_mod_n_of_pow_one (n : Nat) (f : Fin n → α) (hn : 0 < n) (z : Fin n → α)
    (hzn : powMod ops n f hn z n = basisGen ops n ⟨0, hn⟩) :
    ∀ d : Nat, powMod ops n f hn z d = powMod ops n f hn z (d % n) := by
  intro d
  have hdiv : d = n * (d / n) + d % n := (Nat.div_add_mod d n).symm
  calc powMod ops n f hn z d
      = powMod ops n f hn z (n * (d / n) + d % n) := congrArg (powMod ops n f hn z) hdiv
    _ = mulMod ops n f (powMod ops n f hn (powMod ops n f hn z n) (d / n))
          (powMod ops n f hn z (d % n)) := by rw [powMod_add, powMod_mul]
    _ = powMod ops n f hn z (d % n) := by rw [hzn, powMod_one, mulMod_one_left]

/-- Evaluation matrix at `y`: `(evalMat y) m i = (y^i)_m`. -/
def evalMat (n : Nat) (f : Fin n → α) (hn : 0 < n) (y : Fin n → α) : Fin n → Fin n → α :=
  fun m i => powMod ops n f hn y i.val m

theorem transposeMat_evalMat (n : Nat) (f : Fin n → α) (hn : 0 < n) (y : Fin n → α) (i : Fin n) :
    transposeMat (evalMat ops n f hn y) i = powMod ops n f hn y i.val := rfl

theorem matVecGen_evalMat_basis (n : Nat) (f : Fin n → α) (hn : 0 < n) (y : Fin n → α)
    (k : Fin n) :
    matVecGen ops (evalMat ops n f hn y) (basisGen ops n k) = powMod ops n f hn y k.val := by
  funext m
  unfold matVecGen evalMat basisGen
  rw [sumGen_singleton_fin ops k]
  · simp [ops.mul_one]
  · intro i hi; simp [hi, ops.mul_zero]

theorem matVecGen_evalMat_add (n : Nat) (f : Fin n → α) (hn : 0 < n) (y a b : Fin n → α) :
    matVecGen ops (evalMat ops n f hn y) (addVecGen ops a b) =
    addVecGen ops (matVecGen ops (evalMat ops n f hn y) a)
      (matVecGen ops (evalMat ops n f hn y) b) := by
  funext m
  unfold matVecGen addVecGen
  rw [← sumGen_add]
  apply sumGen_congr ops; intro i _
  exact ops.left_distrib _ _ _

theorem matVecGen_evalMat_hom_of_pow_zero (n : Nat) (f1 f2 : Fin n → α) (hn : 0 < n)
    (hf1 : f1 = fun _ => ops.zero) (y : Fin n → α)
    (hyn : powMod ops n f2 hn y n = fun _ => ops.zero) (i j : Fin n) :
    mulMod ops n f2 (transposeMat (evalMat ops n f2 hn y) i)
      (transposeMat (evalMat ops n f2 hn y) j) =
    matVecGen ops (evalMat ops n f2 hn y) (PolyQuotGen ops n f1 i j) := by
  rw [transposeMat_evalMat, transposeMat_evalMat, ← powMod_add]
  subst hf1
  by_cases hlt : i.val + j.val < n
  · have hq : PolyQuotGen ops n (fun _ => ops.zero) i j = basisGen ops n ⟨i.val + j.val, hlt⟩ := by
      funext k
      unfold PolyQuotGen basisGen
      rw [xPowMod_zero_eq]
      by_cases hk : k = ⟨i.val + j.val, hlt⟩
      · subst hk; simp
      · have hne : i.val + j.val ≠ k.val := fun e => hk (Fin.ext e.symm)
        simp [hk, hne]
    rw [hq, matVecGen_evalMat_basis]
  · have hge : n ≤ i.val + j.val := Nat.le_of_not_lt hlt
    have hq : PolyQuotGen ops n (fun _ => ops.zero) i j = fun _ => ops.zero := by
      funext k
      unfold PolyQuotGen
      rw [xPowMod_zero_eq]
      have hne : i.val + j.val ≠ k.val := by have := k.isLt; omega
      simp [hne]
    rw [hq, powMod_ge_n_eq_zero ops n f2 hn y hyn _ hge]
    funext m
    unfold matVecGen
    rw [sumGen_congr ops (g := fun _ => ops.zero), sumGen_zero]
    intro p _; simp [ops.mul_zero]

theorem matVecGen_evalMat_hom_of_pow_one (n : Nat) (f1 f2 : Fin n → α) (hn : 0 < n)
    (hf1 : f1 = fun j => if j.val = 0 then ops.neg ops.one else ops.zero) (z : Fin n → α)
    (hzn : powMod ops n f2 hn z n = basisGen ops n ⟨0, hn⟩) (i j : Fin n) :
    mulMod ops n f2 (transposeMat (evalMat ops n f2 hn z) i)
      (transposeMat (evalMat ops n f2 hn z) j) =
    matVecGen ops (evalMat ops n f2 hn z) (PolyQuotGen ops n f1 i j) := by
  rw [transposeMat_evalMat, transposeMat_evalMat, ← powMod_add]
  subst hf1
  have hmod : (i.val + j.val) % n < n := Nat.mod_lt _ hn
  have hq : PolyQuotGen ops n (fun j => if j.val = 0 then ops.neg ops.one else ops.zero) i j =
      basisGen ops n ⟨(i.val + j.val) % n, hmod⟩ := by
    funext k
    unfold PolyQuotGen basisGen
    rw [xPowMod_cyc_eq ops n hn]
    by_cases hk : k = ⟨(i.val + j.val) % n, hmod⟩
    · subst hk; simp
    · have hne : (i.val + j.val) % n ≠ k.val := fun e => hk (Fin.ext e.symm)
      simp [hk, hne]
  rw [hq, matVecGen_evalMat_basis]
  exact powMod_mod_n_of_pow_one ops n f2 hn z hzn (i.val + j.val)

theorem matVecGen_evalMat_mulMod (n : Nat) (f1 f2 : Fin n → α) (hn : 0 < n) (z : Fin n → α)
    (h_hom : ∀ i j : Fin n,
      mulMod ops n f2 (transposeMat (evalMat ops n f2 hn z) i)
        (transposeMat (evalMat ops n f2 hn z) j) =
      matVecGen ops (evalMat ops n f2 hn z) (PolyQuotGen ops n f1 i j))
    (a b : Fin n → α) :
    matVecGen ops (evalMat ops n f2 hn z) (mulMod ops n f1 a b) =
    mulMod ops n f2 (matVecGen ops (evalMat ops n f2 hn z) a)
      (matVecGen ops (evalMat ops n f2 hn z) b) := by
  funext m
  unfold matVecGen mulMod
  have hL :
      sumGen ops (List.finRange n) (fun p =>
        ops.mul (evalMat ops n f2 hn z m p)
          (sumGen ops (List.finRange n) (fun i => sumGen ops (List.finRange n) (fun j =>
            ops.mul (ops.mul (a i) (b j)) (PolyQuotGen ops n f1 i j p))))) =
      sumGen ops (List.finRange n) (fun i => sumGen ops (List.finRange n) (fun j =>
        ops.mul (ops.mul (a i) (b j))
          (matVecGen ops (evalMat ops n f2 hn z) (PolyQuotGen ops n f1 i j) m))) := by
    have hpull : ∀ p : Fin n,
        ops.mul (evalMat ops n f2 hn z m p)
          (sumGen ops (List.finRange n) (fun i => sumGen ops (List.finRange n) (fun j =>
            ops.mul (ops.mul (a i) (b j)) (PolyQuotGen ops n f1 i j p)))) =
        sumGen ops (List.finRange n) (fun i => sumGen ops (List.finRange n) (fun j =>
          ops.mul (ops.mul (a i) (b j))
            (ops.mul (evalMat ops n f2 hn z m p) (PolyQuotGen ops n f1 i j p)))) := by
      intro p
      rw [sumGen_mul_left]
      apply sumGen_congr ops; intro i _
      rw [sumGen_mul_left]
      apply sumGen_congr ops; intro j _
      calc ops.mul (evalMat ops n f2 hn z m p) (ops.mul (ops.mul (a i) (b j)) (PolyQuotGen ops n f1 i j p))
          = ops.mul (ops.mul (evalMat ops n f2 hn z m p) (ops.mul (a i) (b j))) (PolyQuotGen ops n f1 i j p) :=
              (ops.mul_assoc _ _ _).symm
        _ = ops.mul (ops.mul (ops.mul (a i) (b j)) (evalMat ops n f2 hn z m p)) (PolyQuotGen ops n f1 i j p) := by
              rw [ops.mul_comm (evalMat ops n f2 hn z m p) (ops.mul (a i) (b j))]
        _ = ops.mul (ops.mul (a i) (b j)) (ops.mul (evalMat ops n f2 hn z m p) (PolyQuotGen ops n f1 i j p)) :=
              ops.mul_assoc _ _ _
    rw [sumGen_congr ops (fun p _ => hpull p)]
    rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
    apply sumGen_congr ops; intro i _
    rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
    apply sumGen_congr ops; intro j _
    unfold matVecGen
    rw [sumGen_mul_left]
  rw [hL]
  have hR :
      sumGen ops (List.finRange n) (fun i => sumGen ops (List.finRange n) (fun j =>
        ops.mul (ops.mul (sumGen ops (List.finRange n) (fun pi =>
          ops.mul (evalMat ops n f2 hn z i pi) (a pi)))
          (sumGen ops (List.finRange n) (fun pj =>
            ops.mul (evalMat ops n f2 hn z j pj) (b pj))))
          (PolyQuotGen ops n f2 i j m))) =
      sumGen ops (List.finRange n) (fun pi => sumGen ops (List.finRange n) (fun pj =>
        ops.mul (ops.mul (a pi) (b pj))
          (mulMod ops n f2 (transposeMat (evalMat ops n f2 hn z) pi)
            (transposeMat (evalMat ops n f2 hn z) pj) m))) := by
    have h1 : ∀ i j : Fin n,
        ops.mul (ops.mul (sumGen ops (List.finRange n) (fun pi =>
          ops.mul (evalMat ops n f2 hn z i pi) (a pi)))
          (sumGen ops (List.finRange n) (fun pj =>
            ops.mul (evalMat ops n f2 hn z j pj) (b pj))))
          (PolyQuotGen ops n f2 i j m) =
        sumGen ops (List.finRange n) (fun pi => sumGen ops (List.finRange n) (fun pj =>
          ops.mul (ops.mul (a pi) (b pj))
            (ops.mul (ops.mul (evalMat ops n f2 hn z i pi) (evalMat ops n f2 hn z j pj))
              (PolyQuotGen ops n f2 i j m)))) := by
      intro i j
      rw [sumGen_mul2, sumGen_mul_right]
      apply sumGen_congr ops; intro pi _
      rw [sumGen_mul_right]
      apply sumGen_congr ops; intro pj _
      have h4 :
          ops.mul (ops.mul (evalMat ops n f2 hn z i pi) (a pi))
            (ops.mul (evalMat ops n f2 hn z j pj) (b pj)) =
          ops.mul (ops.mul (a pi) (b pj))
            (ops.mul (evalMat ops n f2 hn z i pi) (evalMat ops n f2 hn z j pj)) := by
        calc ops.mul (ops.mul (evalMat ops n f2 hn z i pi) (a pi))
              (ops.mul (evalMat ops n f2 hn z j pj) (b pj))
            = ops.mul (ops.mul (a pi) (evalMat ops n f2 hn z i pi))
                (ops.mul (b pj) (evalMat ops n f2 hn z j pj)) := by
                rw [ops.mul_comm (evalMat ops n f2 hn z i pi) (a pi),
                    ops.mul_comm (evalMat ops n f2 hn z j pj) (b pj)]
          _ = ops.mul (a pi) (ops.mul (evalMat ops n f2 hn z i pi)
                (ops.mul (b pj) (evalMat ops n f2 hn z j pj))) :=
                ops.mul_assoc _ _ _
          _ = ops.mul (a pi) (ops.mul (ops.mul (evalMat ops n f2 hn z i pi) (b pj))
                (evalMat ops n f2 hn z j pj)) := by
                rw [← ops.mul_assoc (evalMat ops n f2 hn z i pi) (b pj) _]
          _ = ops.mul (a pi) (ops.mul (ops.mul (b pj) (evalMat ops n f2 hn z i pi))
                (evalMat ops n f2 hn z j pj)) := by
                rw [ops.mul_comm (evalMat ops n f2 hn z i pi) (b pj)]
          _ = ops.mul (a pi) (ops.mul (b pj)
                (ops.mul (evalMat ops n f2 hn z i pi) (evalMat ops n f2 hn z j pj))) := by
                rw [ops.mul_assoc (b pj) (evalMat ops n f2 hn z i pi) _]
          _ = ops.mul (ops.mul (a pi) (b pj))
                (ops.mul (evalMat ops n f2 hn z i pi) (evalMat ops n f2 hn z j pj)) :=
                (ops.mul_assoc _ _ _).symm
      rw [h4, ops.mul_assoc]
    have h2 : ∀ i : Fin n,
        sumGen ops (List.finRange n) (fun j =>
          sumGen ops (List.finRange n) (fun pi => sumGen ops (List.finRange n) (fun pj =>
            ops.mul (ops.mul (a pi) (b pj))
              (ops.mul (ops.mul (evalMat ops n f2 hn z i pi) (evalMat ops n f2 hn z j pj))
                (PolyQuotGen ops n f2 i j m))))) =
        sumGen ops (List.finRange n) (fun pi => sumGen ops (List.finRange n) (fun pj =>
          sumGen ops (List.finRange n) (fun j =>
            ops.mul (ops.mul (a pi) (b pj))
              (ops.mul (ops.mul (evalMat ops n f2 hn z i pi) (evalMat ops n f2 hn z j pj))
                (PolyQuotGen ops n f2 i j m))))) := by
      intro i
      rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
      apply sumGen_congr ops; intro pi _
      exact sumGen_comm ops (List.finRange n) (List.finRange n) _
    rw [sumGen_congr ops (fun i _ => sumGen_congr ops (fun j _ => h1 i j))]
    rw [sumGen_congr ops (fun i _ => h2 i)]
    rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
    apply sumGen_congr ops; intro pi _
    rw [sumGen_comm ops (List.finRange n) (List.finRange n)]
    apply sumGen_congr ops; intro pj _
    have hpj :
        sumGen ops (List.finRange n) (fun i' => sumGen ops (List.finRange n) (fun j =>
          ops.mul (ops.mul (a pi) (b pj))
            (ops.mul (ops.mul (evalMat ops n f2 hn z i' pi) (evalMat ops n f2 hn z j pj))
              (PolyQuotGen ops n f2 i' j m)))) =
        ops.mul (ops.mul (a pi) (b pj))
          (sumGen ops (List.finRange n) (fun i' => sumGen ops (List.finRange n) (fun j =>
            ops.mul (ops.mul (evalMat ops n f2 hn z i' pi) (evalMat ops n f2 hn z j pj))
              (PolyQuotGen ops n f2 i' j m)))) := by
      rw [sumGen_mul_left]
      apply sumGen_congr ops; intro i' _
      rw [sumGen_mul_left]
    rw [hpj]
    apply congrArg (ops.mul (ops.mul (a pi) (b pj)))
    rfl
  rw [hR]
  apply sumGen_congr ops; intro pi _
  apply sumGen_congr ops; intro pj _
  rw [h_hom pi pj]

theorem matVecGen_evalMat_inv (n : Nat) (f1 f2 : Fin n → α) (hn : 0 < n) (hn1 : 1 < n)
    (y z : Fin n → α)
    (h_hom_z : ∀ i j : Fin n,
      mulMod ops n f1 (transposeMat (evalMat ops n f1 hn z) i)
        (transposeMat (evalMat ops n f1 hn z) j) =
      matVecGen ops (evalMat ops n f1 hn z) (PolyQuotGen ops n f2 i j))
    (hzy : matVecGen ops (evalMat ops n f1 hn z) y = basisGen ops n ⟨1, hn1⟩) :
    ∀ x : Fin n → α,
      matVecGen ops (evalMat ops n f1 hn z) (matVecGen ops (evalMat ops n f2 hn y) x) = x := by
  have hpow : ∀ d : Nat,
      matVecGen ops (evalMat ops n f1 hn z) (powMod ops n f2 hn y d) = xPowMod ops n f1 d := by
    intro d
    induction d with
    | zero =>
      change matVecGen ops (evalMat ops n f1 hn z) (basisGen ops n ⟨0, hn⟩) = xPowMod ops n f1 0
      rw [matVecGen_evalMat_basis, powMod]
      funext k; unfold basisGen xPowMod
      by_cases hk : k = ⟨0, hn⟩
      · subst hk; simp
      · have hk0 : k.val ≠ 0 := fun e => hk (Fin.ext e); simp [hk, hk0]
    | succ d ih =>
      rw [powMod, matVecGen_evalMat_mulMod ops n f2 f1 hn z h_hom_z, hzy, ih]
      have h1 : xPowMod ops n f1 1 = basisGen ops n ⟨1, hn1⟩ := by
        funext k; unfold basisGen
        rw [xPowMod_lt_eq_basis ops n f1 1 hn1 k]
        by_cases hk : k = ⟨1, hn1⟩
        · subst hk; simp
        · have hk1 : (1 : Nat) ≠ k.val := fun e => hk (Fin.ext e.symm); simp [hk, hk1]
      rw [← h1, mulMod_xPowMod, Nat.add_comm 1 d]
  intro x
  funext m
  unfold matVecGen
  have h1 : ∀ k : Fin n,
      ops.mul (evalMat ops n f1 hn z m k)
        (sumGen ops (List.finRange n) (fun i => ops.mul (evalMat ops n f2 hn y k i) (x i))) =
      sumGen ops (List.finRange n) (fun i =>
        ops.mul (x i) (ops.mul (evalMat ops n f1 hn z m k) (evalMat ops n f2 hn y k i))) := by
    intro k
    rw [sumGen_mul_left]
    apply sumGen_congr ops; intro i _
    calc ops.mul (evalMat ops n f1 hn z m k) (ops.mul (evalMat ops n f2 hn y k i) (x i))
        = ops.mul (ops.mul (evalMat ops n f1 hn z m k) (evalMat ops n f2 hn y k i)) (x i) :=
            (ops.mul_assoc _ _ _).symm
      _ = ops.mul (x i) (ops.mul (evalMat ops n f1 hn z m k) (evalMat ops n f2 hn y k i)) :=
            ops.mul_comm _ _
  rw [sumGen_congr ops (fun k _ => h1 k), sumGen_comm]
  rw [sumGen_singleton_fin ops m]
  · rw [← sumGen_mul_left]
    have hm_val : sumGen ops (List.finRange n) (fun k =>
        ops.mul (evalMat ops n f1 hn z m k) (evalMat ops n f2 hn y k m)) = ops.one := by
      have hlhs : sumGen ops (List.finRange n) (fun k =>
          ops.mul (evalMat ops n f1 hn z m k) (evalMat ops n f2 hn y k m)) =
          matVecGen ops (evalMat ops n f1 hn z) (powMod ops n f2 hn y m.val) m := rfl
      rw [hlhs, hpow m.val, xPowMod_lt_eq_basis ops n f1 m.val m.isLt m]
      simp
    rw [hm_val, ops.mul_one]
  · intro i hi
    rw [← sumGen_mul_left]
    have hi_val : sumGen ops (List.finRange n) (fun k =>
        ops.mul (evalMat ops n f1 hn z m k) (evalMat ops n f2 hn y k i)) = ops.zero := by
      have hlhs : sumGen ops (List.finRange n) (fun k =>
          ops.mul (evalMat ops n f1 hn z m k) (evalMat ops n f2 hn y k i)) =
          matVecGen ops (evalMat ops n f1 hn z) (powMod ops n f2 hn y i.val) m := rfl
      rw [hlhs, hpow i.val, xPowMod_lt_eq_basis ops n f1 i.val i.isLt m]
      have hne : i.val ≠ m.val := fun e => hi (Fin.ext e)
      simp [hne]
    rw [hi_val, ops.mul_zero]

end AlgebraIsomorphism

/-! ### `F_2`: Freshmen's Dream & `T_{2^k} ≅ C_{2^k}` -/

private theorem f2_add_self : ∀ x : Bool, fieldOpsF2.add x x = fieldOpsF2.zero := by decide

private theorem f2_powMod_two (n : Nat) (f : Fin n → Bool) (hn : 0 < n) (a b : Fin n → Bool) :
    powMod fieldOpsF2 n f hn (addVecGen fieldOpsF2 a b) 2 =
    addVecGen fieldOpsF2 (powMod fieldOpsF2 n f hn a 2) (powMod fieldOpsF2 n f hn b 2) := by
  have hp2 : ∀ x : Fin n → Bool,
      powMod fieldOpsF2 n f hn x 2 = mulMod fieldOpsF2 n f x x := by
    intro x; simp [powMod, mulMod_one_right]
  rw [hp2, hp2, hp2, mulMod_add_left, mulMod_add_right, mulMod_add_right]
  funext k
  unfold addVecGen
  have hcomm : mulMod fieldOpsF2 n f b a k = mulMod fieldOpsF2 n f a b k := by
    rw [mulMod_comm]
  rw [hcomm, fieldOpsF2.add_assoc (mulMod fieldOpsF2 n f a a k) (mulMod fieldOpsF2 n f a b k) _,
      ← fieldOpsF2.add_assoc (mulMod fieldOpsF2 n f a b k) (mulMod fieldOpsF2 n f a b k) _,
      f2_add_self, fieldOpsF2.zero_add]

private theorem f2_powMod_pow2 (n : Nat) (f : Fin n → Bool) (hn : 0 < n) (a b : Fin n → Bool) :
    ∀ k : Nat,
      powMod fieldOpsF2 n f hn (addVecGen fieldOpsF2 a b) (2 ^ k) =
      addVecGen fieldOpsF2
        (powMod fieldOpsF2 n f hn a (2 ^ k))
        (powMod fieldOpsF2 n f hn b (2 ^ k)) := by
  intro k
  induction k with
  | zero =>
    have hp1 : ∀ x : Fin n → Bool, powMod fieldOpsF2 n f hn x 1 = x := by
      intro x; simp [powMod, mulMod_one_right]
    simp only [Nat.pow_zero, hp1]
  | succ k ih =>
    rw [Nat.pow_succ, powMod_mul, powMod_mul, powMod_mul, ih, f2_powMod_two]

/-- Over `F_2`, every rank-`r` scheme of `PolyCycF2 (2^k)` transforms to a rank-`r` scheme of
    `PolyTruncF2 (2^k)`. -/
theorem IsScheme3_T_pow2_to_C_pow2 (k r : Nat)
    {u v w : Fin r → Fin (2 ^ k) → Bool}
    (h : IsScheme3 (PolyCycF2 (2 ^ k)) r u v w) :
    ∃ u' v' w', IsScheme3 (PolyTruncF2 (2 ^ k)) r u' v' w' := by
  cases k with
  | zero =>
    have heq : PolyTruncF2 (2 ^ 0) = PolyCycF2 (2 ^ 0) := by
      funext i j m
      simp [PolyTruncF2, PolyCycF2]
    rw [heq]
    exact ⟨u, v, w, h⟩
  | succ k' =>
    let n := 2 ^ (k' + 1)
    have hn : 0 < n := Nat.pow_pos (by decide : 0 < 2)
    have hn1 : 1 < n := by
      have hk1 : 1 ≤ k' + 1 := by omega
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hk1
    let fT : Fin n → Bool := fun _ => false
    let fC : Fin n → Bool := fun j => decide (j.val = 0)
    let e0 : Fin n := ⟨0, hn⟩
    let e1 : Fin n := ⟨1, hn1⟩
    let y : Fin n → Bool := addVecGen fieldOpsF2 (basisGen fieldOpsF2 n e1) (basisGen fieldOpsF2 n e0)
    let z : Fin n → Bool := addVecGen fieldOpsF2 (basisGen fieldOpsF2 n e1) (basisGen fieldOpsF2 n e0)
    have hfC : fC = fun j : Fin n =>
        if j.val = 0 then fieldOpsF2.neg fieldOpsF2.one else fieldOpsF2.zero := by
      funext j; dsimp only [fC]; by_cases hj : j.val = 0
      · simp only [hj, decide_true, ↓reduceIte]; rfl
      · simp only [hj, decide_false, ↓reduceIte]; rfl
    have hyn : powMod fieldOpsF2 n fC hn y n = fun _ => false := by
      rw [f2_powMod_pow2, powMod_one, powMod_e1]
      have he1n : xPowMod fieldOpsF2 n fC n = basisGen fieldOpsF2 n e0 := by
        funext m
        rw [hfC, xPowMod_cyc_eq fieldOpsF2 n hn n m]
        simp only [Nat.mod_self, basisGen]
        by_cases hm : m = e0
        · subst hm; simp [e0]
        · have hm0 : (0 : Nat) ≠ m.val := fun e => hm (Fin.ext e.symm)
          simp [hm, hm0]
      rw [he1n]
      funext m; unfold addVecGen; exact f2_add_self _
    have hzn : powMod fieldOpsF2 n fT hn z n = basisGen fieldOpsF2 n e0 := by
      rw [f2_powMod_pow2, powMod_one, powMod_e1]
      have he1n : xPowMod fieldOpsF2 n fT n = fun _ => false := by
        funext m; change xPowMod fieldOpsF2 n (fun _ => fieldOpsF2.zero) n m = false
        rw [xPowMod_zero_eq]
        have hne : n ≠ m.val := by have := m.isLt; omega
        simp [fieldOpsF2, hne]
      rw [he1n]
      funext m; unfold addVecGen; exact fieldOpsF2.zero_add _
    have h_hom_y : ∀ i j : Fin n,
        mulMod fieldOpsF2 n fC (transposeMat (evalMat fieldOpsF2 n fC hn y) i)
          (transposeMat (evalMat fieldOpsF2 n fC hn y) j) =
        matVecGen fieldOpsF2 (evalMat fieldOpsF2 n fC hn y) (PolyQuotGen fieldOpsF2 n fT i j) :=
      matVecGen_evalMat_hom_of_pow_zero fieldOpsF2 n fT fC hn rfl y hyn
    have h_hom_z : ∀ i j : Fin n,
        mulMod fieldOpsF2 n fT (transposeMat (evalMat fieldOpsF2 n fT hn z) i)
          (transposeMat (evalMat fieldOpsF2 n fT hn z) j) =
        matVecGen fieldOpsF2 (evalMat fieldOpsF2 n fT hn z) (PolyQuotGen fieldOpsF2 n fC i j) :=
      matVecGen_evalMat_hom_of_pow_one fieldOpsF2 n fC fT hn hfC z hzn
    have hzy : matVecGen fieldOpsF2 (evalMat fieldOpsF2 n fT hn z) y = basisGen fieldOpsF2 n e1 := by
      rw [matVecGen_evalMat_add, matVecGen_evalMat_basis, matVecGen_evalMat_basis]
      have hz1 : powMod fieldOpsF2 n fT hn z 1 = z := by simp [powMod, mulMod_one_right]
      have he1v : e1.val = 1 := rfl
      rw [he1v, hz1]
      funext m
      change fieldOpsF2.add (fieldOpsF2.add (basisGen fieldOpsF2 n e1 m) (basisGen fieldOpsF2 n e0 m))
        (basisGen fieldOpsF2 n e0 m) = basisGen fieldOpsF2 n e1 m
      rw [fieldOpsF2.add_assoc, f2_add_self, fieldOpsF2.add_zero]
    have h_inv := matVecGen_evalMat_inv fieldOpsF2 n fT fC hn hn1 y z h_hom_z hzy
    have hC : IsSchemeGen fieldOpsF2 (PolyQuotGen fieldOpsF2 n fC) r u v w := by
      change IsSchemeGen fieldOpsF2 (PolyQuotF2 n fC) r u v w
      rw [PolyQuotF2_cyc_eq_PolyCycF2 n hn]
      exact (isSchemeGen_F2_iff _ _ _ _).mpr h
    have hT := IsSchemeGen_of_alg_iso fieldOpsF2 fT fC
      (evalMat fieldOpsF2 n fC hn y) (evalMat fieldOpsF2 n fT hn z) h_hom_y h_inv hC
    refine ⟨
      (fun t => matVecGen fieldOpsF2 (transposeMat (evalMat fieldOpsF2 n fC hn y)) (u t)),
      (fun t => matVecGen fieldOpsF2 (transposeMat (evalMat fieldOpsF2 n fC hn y)) (v t)),
      (fun t => matVecGen fieldOpsF2 (evalMat fieldOpsF2 n fT hn z) (w t)),
      ?_⟩
    rw [← PolyQuotF2_zero_eq_PolyTruncF2 n]
    exact (isSchemeGen_F2_iff (PolyQuotF2 n fT) _ _ _).mp hT

/-- Over `F_2`, every rank-`r` scheme of `PolyTruncF2 (2^k)` transforms to a rank-`r` scheme of
    `PolyCycF2 (2^k)`. -/
theorem IsScheme3_C_pow2_to_T_pow2 (k r : Nat)
    {u v w : Fin r → Fin (2 ^ k) → Bool}
    (h : IsScheme3 (PolyTruncF2 (2 ^ k)) r u v w) :
    ∃ u' v' w', IsScheme3 (PolyCycF2 (2 ^ k)) r u' v' w' := by
  cases k with
  | zero =>
    have heq : PolyCycF2 (2 ^ 0) = PolyTruncF2 (2 ^ 0) := by
      funext i j m
      simp [PolyTruncF2, PolyCycF2]
    rw [heq]
    exact ⟨u, v, w, h⟩
  | succ k' =>
    let n := 2 ^ (k' + 1)
    have hn : 0 < n := Nat.pow_pos (by decide : 0 < 2)
    have hn1 : 1 < n := by
      have hk1 : 1 ≤ k' + 1 := by omega
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hk1
    let fT : Fin n → Bool := fun _ => false
    let fC : Fin n → Bool := fun j => decide (j.val = 0)
    let e0 : Fin n := ⟨0, hn⟩
    let e1 : Fin n := ⟨1, hn1⟩
    let y : Fin n → Bool := addVecGen fieldOpsF2 (basisGen fieldOpsF2 n e1) (basisGen fieldOpsF2 n e0)
    let z : Fin n → Bool := addVecGen fieldOpsF2 (basisGen fieldOpsF2 n e1) (basisGen fieldOpsF2 n e0)
    have hfC : fC = fun j : Fin n =>
        if j.val = 0 then fieldOpsF2.neg fieldOpsF2.one else fieldOpsF2.zero := by
      funext j; dsimp only [fC]; by_cases hj : j.val = 0
      · simp only [hj, decide_true, ↓reduceIte]; rfl
      · simp only [hj, decide_false, ↓reduceIte]; rfl
    have hyn : powMod fieldOpsF2 n fC hn y n = fun _ => false := by
      rw [f2_powMod_pow2, powMod_one, powMod_e1]
      have he1n : xPowMod fieldOpsF2 n fC n = basisGen fieldOpsF2 n e0 := by
        funext m
        rw [hfC, xPowMod_cyc_eq fieldOpsF2 n hn n m]
        simp only [Nat.mod_self, basisGen]
        by_cases hm : m = e0
        · subst hm; simp [e0]
        · have hm0 : (0 : Nat) ≠ m.val := fun e => hm (Fin.ext e.symm)
          simp [hm, hm0]
      rw [he1n]
      funext m; unfold addVecGen; exact f2_add_self _
    have hzn : powMod fieldOpsF2 n fT hn z n = basisGen fieldOpsF2 n e0 := by
      rw [f2_powMod_pow2, powMod_one, powMod_e1]
      have he1n : xPowMod fieldOpsF2 n fT n = fun _ => false := by
        funext m; change xPowMod fieldOpsF2 n (fun _ => fieldOpsF2.zero) n m = false
        rw [xPowMod_zero_eq]
        have hne : n ≠ m.val := by have := m.isLt; omega
        simp [fieldOpsF2, hne]
      rw [he1n]
      funext m; unfold addVecGen; exact fieldOpsF2.zero_add _
    have h_hom_y : ∀ i j : Fin n,
        mulMod fieldOpsF2 n fC (transposeMat (evalMat fieldOpsF2 n fC hn y) i)
          (transposeMat (evalMat fieldOpsF2 n fC hn y) j) =
        matVecGen fieldOpsF2 (evalMat fieldOpsF2 n fC hn y) (PolyQuotGen fieldOpsF2 n fT i j) :=
      matVecGen_evalMat_hom_of_pow_zero fieldOpsF2 n fT fC hn rfl y hyn
    have h_hom_z : ∀ i j : Fin n,
        mulMod fieldOpsF2 n fT (transposeMat (evalMat fieldOpsF2 n fT hn z) i)
          (transposeMat (evalMat fieldOpsF2 n fT hn z) j) =
        matVecGen fieldOpsF2 (evalMat fieldOpsF2 n fT hn z) (PolyQuotGen fieldOpsF2 n fC i j) :=
      matVecGen_evalMat_hom_of_pow_one fieldOpsF2 n fC fT hn hfC z hzn
    have hyz : matVecGen fieldOpsF2 (evalMat fieldOpsF2 n fC hn y) z = basisGen fieldOpsF2 n e1 := by
      rw [matVecGen_evalMat_add, matVecGen_evalMat_basis, matVecGen_evalMat_basis]
      have hy1 : powMod fieldOpsF2 n fC hn y 1 = y := by simp [powMod, mulMod_one_right]
      have he1v : e1.val = 1 := rfl
      rw [he1v, hy1]
      funext m
      change fieldOpsF2.add (fieldOpsF2.add (basisGen fieldOpsF2 n e1 m) (basisGen fieldOpsF2 n e0 m))
        (basisGen fieldOpsF2 n e0 m) = basisGen fieldOpsF2 n e1 m
      rw [fieldOpsF2.add_assoc, f2_add_self, fieldOpsF2.add_zero]
    have h_inv := matVecGen_evalMat_inv fieldOpsF2 n fC fT hn hn1 z y h_hom_y hyz
    have hT : IsSchemeGen fieldOpsF2 (PolyQuotGen fieldOpsF2 n fT) r u v w := by
      change IsSchemeGen fieldOpsF2 (PolyQuotF2 n fT) r u v w
      rw [PolyQuotF2_zero_eq_PolyTruncF2 n]
      exact (isSchemeGen_F2_iff _ _ _ _).mpr h
    have hC := IsSchemeGen_of_alg_iso fieldOpsF2 fC fT
      (evalMat fieldOpsF2 n fT hn z) (evalMat fieldOpsF2 n fC hn y) h_hom_z h_inv hT
    refine ⟨
      (fun t => matVecGen fieldOpsF2 (transposeMat (evalMat fieldOpsF2 n fT hn z)) (u t)),
      (fun t => matVecGen fieldOpsF2 (transposeMat (evalMat fieldOpsF2 n fT hn z)) (v t)),
      (fun t => matVecGen fieldOpsF2 (evalMat fieldOpsF2 n fC hn y) (w t)),
      ?_⟩
    rw [← PolyQuotF2_cyc_eq_PolyCycF2 n hn]
    exact (isSchemeGen_F2_iff (PolyQuotF2 n fC) _ _ _).mp hC

theorem IsScheme3_T_pow2_iff_C_pow2 (k r : Nat) :
    HasSchemeF2 (PolyTruncF2 (2 ^ k)) r ↔ HasSchemeF2 (PolyCycF2 (2 ^ k)) r := by
  constructor
  · rintro ⟨u, v, w, h⟩; exact IsScheme3_C_pow2_to_T_pow2 k r h
  · rintro ⟨u, v, w, h⟩; exact IsScheme3_T_pow2_to_C_pow2 k r h

theorem RankLeF2_T_pow2_le_C_pow2 (k : Nat) :
    RankLeF2 (PolyTruncF2 (2 ^ k)) (PolyCycF2 (2 ^ k)) :=
  fun r hr => (IsScheme3_T_pow2_iff_C_pow2 k r).mpr hr

theorem RankLeF2_C_pow2_le_T_pow2 (k : Nat) :
    RankLeF2 (PolyCycF2 (2 ^ k)) (PolyTruncF2 (2 ^ k)) :=
  fun r hr => (IsScheme3_T_pow2_iff_C_pow2 k r).mp hr

/-! ### `F_3`: Freshmen's Dream & `T_{3^k} ≅ C_{3^k}` -/

private theorem f3_add_three : ∀ x : F3,
    fieldOpsF3.add (fieldOpsF3.add x x) x = f3Zero := by decide

private theorem f3_two_eq_neg_one : f3Two = fieldOpsF3.neg fieldOpsF3.one := by decide

private theorem f3_powMod_three (n : Nat) (f : Fin n → F3) (hn : 0 < n) (a b : Fin n → F3) :
    powMod fieldOpsF3 n f hn (addVecGen fieldOpsF3 a b) 3 =
    addVecGen fieldOpsF3 (powMod fieldOpsF3 n f hn a 3) (powMod fieldOpsF3 n f hn b 3) := by
  let a2 := mulMod fieldOpsF3 n f a a
  let ab := mulMod fieldOpsF3 n f a b
  let b2 := mulMod fieldOpsF3 n f b b
  have h2 : powMod fieldOpsF3 n f hn (addVecGen fieldOpsF3 a b) 2 =
      addVecGen fieldOpsF3 (addVecGen fieldOpsF3 a2 b2) (addVecGen fieldOpsF3 ab ab) := by
    have hp2 : powMod fieldOpsF3 n f hn (addVecGen fieldOpsF3 a b) 2 =
        mulMod fieldOpsF3 n f (addVecGen fieldOpsF3 a b) (addVecGen fieldOpsF3 a b) := by
      simp [powMod, mulMod_one_right]
    rw [hp2, mulMod_add_left, mulMod_add_right, mulMod_add_right]
    funext k
    have hcomm : mulMod fieldOpsF3 n f b a k = ab k := by rw [mulMod_comm]
    simp only [addVecGen, hcomm]
    have h4 : ∀ x1 x2 x3 x4 : F3,
        f3Add (f3Add x1 x2) (f3Add x3 x4) = f3Add (f3Add x1 x4) (f3Add x2 x3) := by decide
    exact h4 (a2 k) (ab k) (ab k) (b2 k)
  have hp3 : powMod fieldOpsF3 n f hn (addVecGen fieldOpsF3 a b) 3 =
      mulMod fieldOpsF3 n f (addVecGen fieldOpsF3 a b)
        (powMod fieldOpsF3 n f hn (addVecGen fieldOpsF3 a b) 2) := rfl
  rw [hp3, h2, mulMod_add_left, mulMod_add_right, mulMod_add_right,
      mulMod_add_right, mulMod_add_right, mulMod_add_right, mulMod_add_right]
  have hpa3 : powMod fieldOpsF3 n f hn a 3 = mulMod fieldOpsF3 n f a a2 := by
    simp [powMod, mulMod_one_right, a2]
  have hpb3 : powMod fieldOpsF3 n f hn b 3 = mulMod fieldOpsF3 n f b b2 := by
    simp [powMod, mulMod_one_right, b2]
  rw [hpa3, hpb3]
  have h1 : mulMod fieldOpsF3 n f a ab = mulMod fieldOpsF3 n f b a2 := by
    rw [← mulMod_assoc, mulMod_comm fieldOpsF3 n f a a, mulMod_comm fieldOpsF3 n f b a2]
  have h2' : mulMod fieldOpsF3 n f a b2 = mulMod fieldOpsF3 n f b ab := by
    rw [← mulMod_assoc, mulMod_comm fieldOpsF3 n f a b]
    exact mulMod_assoc fieldOpsF3 n f b a b
  funext k
  unfold addVecGen
  have ha1 : mulMod fieldOpsF3 n f a ab k = mulMod fieldOpsF3 n f b a2 k := congrFun h1 k
  have ha2 : mulMod fieldOpsF3 n f a b2 k = mulMod fieldOpsF3 n f b ab k := congrFun h2' k
  rw [ha1, ← ha2]
  let x := mulMod fieldOpsF3 n f a a2 k
  let y := mulMod fieldOpsF3 n f a b2 k
  let z := mulMod fieldOpsF3 n f b a2 k
  let w := mulMod fieldOpsF3 n f b b2 k
  change f3Add (f3Add (f3Add x y) (f3Add z z)) (f3Add (f3Add z w) (f3Add y y)) = f3Add x w
  have hcheck : ∀ x y z w : F3,
      f3Add (f3Add (f3Add x y) (f3Add z z)) (f3Add (f3Add z w) (f3Add y y)) = f3Add x w := by
    decide
  exact hcheck x y z w

private theorem f3_powMod_pow3 (n : Nat) (f : Fin n → F3) (hn : 0 < n) (a b : Fin n → F3) :
    ∀ k : Nat,
      powMod fieldOpsF3 n f hn (addVecGen fieldOpsF3 a b) (3 ^ k) =
      addVecGen fieldOpsF3
        (powMod fieldOpsF3 n f hn a (3 ^ k))
        (powMod fieldOpsF3 n f hn b (3 ^ k)) := by
  intro k
  induction k with
  | zero =>
    have hp1 : ∀ x : Fin n → F3, powMod fieldOpsF3 n f hn x 1 = x := by
      intro x; simp [powMod, mulMod_one_right]
    simp only [Nat.pow_zero, hp1]
  | succ k ih =>
    rw [Nat.pow_succ, powMod_mul, powMod_mul, powMod_mul, ih, f3_powMod_three]

/-- Over `F_3`, every rank-`r` scheme of `PolyCycF3 (3^k)` transforms to a rank-`r` scheme of
    `PolyTruncF3 (3^k)`. -/
theorem IsScheme3F3_T_pow3_to_C_pow3 (k r : Nat)
    {u v w : Fin r → Fin (3 ^ k) → F3}
    (h : IsScheme3F3 (PolyCycF3 (3 ^ k)) r u v w) :
    ∃ u' v' w', IsScheme3F3 (PolyTruncF3 (3 ^ k)) r u' v' w' := by
  cases k with
  | zero =>
    have heq : PolyTruncF3 (3 ^ 0) = PolyCycF3 (3 ^ 0) := by
      funext i j m
      simp [PolyTruncF3, PolyCycF3, PolyCycGen, fieldOpsF3]
      rfl
    rw [heq]
    exact ⟨u, v, w, h⟩
  | succ k' =>
    let n := 3 ^ (k' + 1)
    have hn : 0 < n := Nat.pow_pos (by decide : 0 < 3)
    have hn1 : 1 < n := by
      have hk1 : 1 ≤ k' + 1 := by omega
      calc 1 < 3 ^ 1 := by decide
        _ ≤ 3 ^ (k' + 1) := Nat.pow_le_pow_right (by decide : 0 < 3) hk1
    let fT : Fin n → F3 := fun _ => f3Zero
    let fC : Fin n → F3 := fun j => if j.val = 0 then f3Two else f3Zero
    let e0 : Fin n := ⟨0, hn⟩
    let e1 : Fin n := ⟨1, hn1⟩
    let be0 := basisGen fieldOpsF3 n e0
    let be1 := basisGen fieldOpsF3 n e1
    let two_e0 : Fin n → F3 := addVecGen fieldOpsF3 be0 be0
    let y : Fin n → F3 := addVecGen fieldOpsF3 be1 two_e0
    let z : Fin n → F3 := addVecGen fieldOpsF3 be1 be0
    have hfC : fC = fun j : Fin n =>
        if j.val = 0 then fieldOpsF3.neg fieldOpsF3.one else fieldOpsF3.zero := by
      funext j; dsimp only [fC]; by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte]; exact f3_two_eq_neg_one
      · simp only [hj, ↓reduceIte]; rfl
    have hyn : powMod fieldOpsF3 n fC hn y n = fun _ => f3Zero := by
      rw [f3_powMod_pow3, f3_powMod_pow3, powMod_one, powMod_e1]
      have he1n : xPowMod fieldOpsF3 n fC n = be0 := by
        funext m
        rw [hfC, xPowMod_cyc_eq fieldOpsF3 n hn n m]
        simp only [Nat.mod_self, be0, basisGen]
        by_cases hm : m = e0
        · subst hm; simp [e0]
        · have hm0 : (0 : Nat) ≠ m.val := fun e => hm (Fin.ext e.symm)
          simp [hm, hm0]
      rw [he1n]
      funext m
      change fieldOpsF3.add (be0 m) (fieldOpsF3.add (be0 m) (be0 m)) = f3Zero
      rw [← fieldOpsF3.add_assoc]
      exact f3_add_three (be0 m)
    have hzn : powMod fieldOpsF3 n fT hn z n = be0 := by
      rw [f3_powMod_pow3, powMod_one, powMod_e1]
      have he1n : xPowMod fieldOpsF3 n fT n = fun _ => f3Zero := by
        funext m; change xPowMod fieldOpsF3 n (fun _ => fieldOpsF3.zero) n m = f3Zero
        rw [xPowMod_zero_eq]
        have hne : n ≠ m.val := by have := m.isLt; omega
        simp [fieldOpsF3, hne]
      rw [he1n]
      funext m; unfold addVecGen; exact fieldOpsF3.zero_add _
    have h_hom_y : ∀ i j : Fin n,
        mulMod fieldOpsF3 n fC (transposeMat (evalMat fieldOpsF3 n fC hn y) i)
          (transposeMat (evalMat fieldOpsF3 n fC hn y) j) =
        matVecGen fieldOpsF3 (evalMat fieldOpsF3 n fC hn y) (PolyQuotGen fieldOpsF3 n fT i j) :=
      matVecGen_evalMat_hom_of_pow_zero fieldOpsF3 n fT fC hn rfl y hyn
    have h_hom_z : ∀ i j : Fin n,
        mulMod fieldOpsF3 n fT (transposeMat (evalMat fieldOpsF3 n fT hn z) i)
          (transposeMat (evalMat fieldOpsF3 n fT hn z) j) =
        matVecGen fieldOpsF3 (evalMat fieldOpsF3 n fT hn z) (PolyQuotGen fieldOpsF3 n fC i j) :=
      matVecGen_evalMat_hom_of_pow_one fieldOpsF3 n fC fT hn hfC z hzn
    have hzy : matVecGen fieldOpsF3 (evalMat fieldOpsF3 n fT hn z) y = be1 := by
      rw [matVecGen_evalMat_add, matVecGen_evalMat_add, matVecGen_evalMat_basis,
          matVecGen_evalMat_basis]
      have hz1 : powMod fieldOpsF3 n fT hn z 1 = z := by simp [powMod, mulMod_one_right]
      have he1v : e1.val = 1 := rfl
      rw [he1v, hz1]
      funext m
      change fieldOpsF3.add (fieldOpsF3.add (be1 m) (be0 m)) (fieldOpsF3.add (be0 m) (be0 m)) = be1 m
      by_cases hm : m = e0
      · subst hm
        have hne : e0 ≠ e1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
        simp only [be0, be1, basisGen, ↓reduceIte, hne]
        exact (fieldOpsF3.add_assoc _ _ _).trans
          ((congrArg (fieldOpsF3.add _) (f3_add_three f3One)).trans (fieldOpsF3.add_zero _))
      · simp only [be0, basisGen, hm, ↓reduceIte, fieldOpsF3.add_zero]
    have h_inv := matVecGen_evalMat_inv fieldOpsF3 n fT fC hn hn1 y z h_hom_z hzy
    have hC : IsSchemeGen fieldOpsF3 (PolyQuotGen fieldOpsF3 n fC) r u v w := by
      change IsSchemeGen fieldOpsF3 (PolyQuotF3 n fC) r u v w
      rw [PolyQuotF3_cyc_eq_PolyCycF3 n hn]
      exact (isSchemeGen_F3_iff _ _ _ _).mpr h
    have hT := IsSchemeGen_of_alg_iso fieldOpsF3 fT fC
      (evalMat fieldOpsF3 n fC hn y) (evalMat fieldOpsF3 n fT hn z) h_hom_y h_inv hC
    refine ⟨
      (fun t => matVecGen fieldOpsF3 (transposeMat (evalMat fieldOpsF3 n fC hn y)) (u t)),
      (fun t => matVecGen fieldOpsF3 (transposeMat (evalMat fieldOpsF3 n fC hn y)) (v t)),
      (fun t => matVecGen fieldOpsF3 (evalMat fieldOpsF3 n fT hn z) (w t)),
      ?_⟩
    rw [← PolyQuotF3_zero_eq_PolyTruncF3 n]
    exact (isSchemeGen_F3_iff (PolyQuotF3 n fT) _ _ _).mp hT

/-- Over `F_3`, every rank-`r` scheme of `PolyTruncF3 (3^k)` transforms to a rank-`r` scheme of
    `PolyCycF3 (3^k)`. -/
theorem IsScheme3F3_C_pow3_to_T_pow3 (k r : Nat)
    {u v w : Fin r → Fin (3 ^ k) → F3}
    (h : IsScheme3F3 (PolyTruncF3 (3 ^ k)) r u v w) :
    ∃ u' v' w', IsScheme3F3 (PolyCycF3 (3 ^ k)) r u' v' w' := by
  cases k with
  | zero =>
    have heq : PolyCycF3 (3 ^ 0) = PolyTruncF3 (3 ^ 0) := by
      funext i j m
      simp [PolyTruncF3, PolyCycF3, PolyCycGen, fieldOpsF3]
      rfl
    rw [heq]
    exact ⟨u, v, w, h⟩
  | succ k' =>
    let n := 3 ^ (k' + 1)
    have hn : 0 < n := Nat.pow_pos (by decide : 0 < 3)
    have hn1 : 1 < n := by
      have hk1 : 1 ≤ k' + 1 := by omega
      calc 1 < 3 ^ 1 := by decide
        _ ≤ 3 ^ (k' + 1) := Nat.pow_le_pow_right (by decide : 0 < 3) hk1
    let fT : Fin n → F3 := fun _ => f3Zero
    let fC : Fin n → F3 := fun j => if j.val = 0 then f3Two else f3Zero
    let e0 : Fin n := ⟨0, hn⟩
    let e1 : Fin n := ⟨1, hn1⟩
    let be0 := basisGen fieldOpsF3 n e0
    let be1 := basisGen fieldOpsF3 n e1
    let two_e0 : Fin n → F3 := addVecGen fieldOpsF3 be0 be0
    let y : Fin n → F3 := addVecGen fieldOpsF3 be1 two_e0
    let z : Fin n → F3 := addVecGen fieldOpsF3 be1 be0
    have hfC : fC = fun j : Fin n =>
        if j.val = 0 then fieldOpsF3.neg fieldOpsF3.one else fieldOpsF3.zero := by
      funext j; dsimp only [fC]; by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte]; exact f3_two_eq_neg_one
      · simp only [hj, ↓reduceIte]; rfl
    have hyn : powMod fieldOpsF3 n fC hn y n = fun _ => f3Zero := by
      rw [f3_powMod_pow3, f3_powMod_pow3, powMod_one, powMod_e1]
      have he1n : xPowMod fieldOpsF3 n fC n = be0 := by
        funext m
        rw [hfC, xPowMod_cyc_eq fieldOpsF3 n hn n m]
        simp only [Nat.mod_self, be0, basisGen]
        by_cases hm : m = e0
        · subst hm; simp [e0]
        · have hm0 : (0 : Nat) ≠ m.val := fun e => hm (Fin.ext e.symm)
          simp [hm, hm0]
      rw [he1n]
      funext m
      change fieldOpsF3.add (be0 m) (fieldOpsF3.add (be0 m) (be0 m)) = f3Zero
      rw [← fieldOpsF3.add_assoc]
      exact f3_add_three (be0 m)
    have hzn : powMod fieldOpsF3 n fT hn z n = be0 := by
      rw [f3_powMod_pow3, powMod_one, powMod_e1]
      have he1n : xPowMod fieldOpsF3 n fT n = fun _ => f3Zero := by
        funext m; change xPowMod fieldOpsF3 n (fun _ => fieldOpsF3.zero) n m = f3Zero
        rw [xPowMod_zero_eq]
        have hne : n ≠ m.val := by have := m.isLt; omega
        simp [fieldOpsF3, hne]
      rw [he1n]
      funext m; unfold addVecGen; exact fieldOpsF3.zero_add _
    have h_hom_y : ∀ i j : Fin n,
        mulMod fieldOpsF3 n fC (transposeMat (evalMat fieldOpsF3 n fC hn y) i)
          (transposeMat (evalMat fieldOpsF3 n fC hn y) j) =
        matVecGen fieldOpsF3 (evalMat fieldOpsF3 n fC hn y) (PolyQuotGen fieldOpsF3 n fT i j) :=
      matVecGen_evalMat_hom_of_pow_zero fieldOpsF3 n fT fC hn rfl y hyn
    have h_hom_z : ∀ i j : Fin n,
        mulMod fieldOpsF3 n fT (transposeMat (evalMat fieldOpsF3 n fT hn z) i)
          (transposeMat (evalMat fieldOpsF3 n fT hn z) j) =
        matVecGen fieldOpsF3 (evalMat fieldOpsF3 n fT hn z) (PolyQuotGen fieldOpsF3 n fC i j) :=
      matVecGen_evalMat_hom_of_pow_one fieldOpsF3 n fC fT hn hfC z hzn
    have hyz : matVecGen fieldOpsF3 (evalMat fieldOpsF3 n fC hn y) z = be1 := by
      rw [matVecGen_evalMat_add, matVecGen_evalMat_basis, matVecGen_evalMat_basis]
      have hy1 : powMod fieldOpsF3 n fC hn y 1 = y := by simp [powMod, mulMod_one_right]
      have he1v : e1.val = 1 := rfl
      rw [he1v, hy1]
      funext m
      change fieldOpsF3.add (fieldOpsF3.add (be1 m) (fieldOpsF3.add (be0 m) (be0 m))) (be0 m) = be1 m
      by_cases hm : m = e0
      · subst hm
        have hne : e0 ≠ e1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
        simp only [be0, be1, basisGen, ↓reduceIte, hne]
        rw [fieldOpsF3.zero_add, fieldOpsF3.add_comm]
        exact f3_add_three f3One
      · simp only [be0, basisGen, hm, ↓reduceIte, fieldOpsF3.add_zero]
    have h_inv := matVecGen_evalMat_inv fieldOpsF3 n fC fT hn hn1 z y h_hom_y hyz
    have hT : IsSchemeGen fieldOpsF3 (PolyQuotGen fieldOpsF3 n fT) r u v w := by
      change IsSchemeGen fieldOpsF3 (PolyQuotF3 n fT) r u v w
      rw [PolyQuotF3_zero_eq_PolyTruncF3 n]
      exact (isSchemeGen_F3_iff _ _ _ _).mpr h
    have hC := IsSchemeGen_of_alg_iso fieldOpsF3 fC fT
      (evalMat fieldOpsF3 n fT hn z) (evalMat fieldOpsF3 n fC hn y) h_hom_z h_inv hT
    refine ⟨
      (fun t => matVecGen fieldOpsF3 (transposeMat (evalMat fieldOpsF3 n fT hn z)) (u t)),
      (fun t => matVecGen fieldOpsF3 (transposeMat (evalMat fieldOpsF3 n fT hn z)) (v t)),
      (fun t => matVecGen fieldOpsF3 (evalMat fieldOpsF3 n fC hn y) (w t)),
      ?_⟩
    rw [← PolyQuotF3_cyc_eq_PolyCycF3 n hn]
    exact (isSchemeGen_F3_iff (PolyQuotF3 n fC) _ _ _).mp hC

theorem IsScheme3F3_T_pow3_iff_C_pow3 (k r : Nat) :
    HasSchemeF3 (PolyTruncF3 (3 ^ k)) r ↔ HasSchemeF3 (PolyCycF3 (3 ^ k)) r := by
  constructor
  · rintro ⟨u, v, w, h⟩; exact IsScheme3F3_C_pow3_to_T_pow3 k r h
  · rintro ⟨u, v, w, h⟩; exact IsScheme3F3_T_pow3_to_C_pow3 k r h

theorem RankLeF3_T_pow3_le_C_pow3 (k : Nat) :
    RankLeF3 (PolyTruncF3 (3 ^ k)) (PolyCycF3 (3 ^ k)) :=
  fun r hr => (IsScheme3F3_T_pow3_iff_C_pow3 k r).mpr hr

theorem RankLeF3_C_pow3_le_T_pow3 (k : Nat) :
    RankLeF3 (PolyCycF3 (3 ^ k)) (PolyTruncF3 (3 ^ k)) :=
  fun r hr => (IsScheme3F3_T_pow3_iff_C_pow3 k r).mp hr

end F2Schemata

#print axioms F2Schemata.subst_rank_ge
#print axioms F2Schemata.T_rank_ge_M_add_two_gen
#print axioms F2Schemata.T_rank_le_M_add_two_gen
#print axioms F2Schemata.IsScheme3_transform_rank_le
#print axioms F2Schemata.IsScheme3F3_transform_rank_le
#print axioms F2Schemata.IsScheme3_kron
#print axioms F2Schemata.IsScheme3F3_kron
#print axioms F2Schemata.IsScheme3_directSum
#print axioms F2Schemata.IsScheme3F3_directSum
#print axioms F2Schemata.MatMulF2_cyclic
#print axioms F2Schemata.MatMulF2_block_submul
#print axioms F2Schemata.MatMulF2_restrict
#print axioms F2Schemata.MatMulF3_cyclic
#print axioms F2Schemata.MatMulF3_block_submul
#print axioms F2Schemata.MatMulF3_restrict
#print axioms F2Schemata.IsScheme3_unit_aut_quot_F2
#print axioms F2Schemata.IsScheme3F3_unit_aut_quot_F3
#print axioms F2Schemata.IsScheme3_T_pow2_iff_C_pow2
#print axioms F2Schemata.IsScheme3F3_T_pow3_iff_C_pow3



