import Spec
import F3Meaning
import F3P6Irred5

/-!
# Generic Pure-Kernel Irreducible-Subspace Engine over `F_3` (`F3PolyIrredCore.lean`)

Zero Mathlib, zero `native_decide`, zero `sorry`.
Proves completely generically for ANY degree `n` over `F_3`:
1. Polynomial arithmetic, Euclidean division (`pDivMod`), Bézout `extGcd` (`pExtGcd`), and a
   decidable irreducibility certificate `isIrred3` giving multiplicative inverses mod `f`
   (`irred3_inv` — zero inverse tables!).
2. RREF pivot basis (`PivBasis d`) giving `dim Im + dim K = d` with an explicit linear
   injection `K = Im^⊥` (`ellOfBasis`), fiber-rank bound `n + m ≤ |S_f|` via `rank_le_F3`,
   Singleton bound (`d + k - 1 ≤ r - s`), and ternary Plotkin bound
   (`3 * d * (3^k - 1) ≤ 2 * (r - s) * 3^k`), yielding the single universal theorem
   `F3_Pn_irred_active_ge` for ANY `(n, r, s_irred)`!
3. Universal 2D (`3 * |active2F3| = sum_4 |S_a|`) and 3D (`9 * |active3F3| = sum_13 |S_a|`)
   pigeonhole elimination lemmas (`F3_Pn_2d_3irred_kill`, `F3_Pn_3d_kirred_kill`).
4. Generic `PGL_2(F_3) ≅ S_4` (`rev`, `scale2`, `shift1`) + `neg` invariance of `PolyFullF3 n`
   proved on generators (no 24-matrix tables!).
5. Generic `a_kill` contradiction (`F3_Pn_akill_contra`) and 1-leaf plain-`n` Farkas contradiction
   (`F3_Pn_plain_farkas_contra`).
-/

open F2Schemata F3P6Kernel

set_option maxRecDepth 2000

namespace F3PolyIrred

theorem sumF3_nil {α : Type} (f : α → F3) : sumF3 [] f = f3Zero := rfl
theorem sumF3_cons {α : Type} (a : α) (l : List α) (f : α → F3) : sumF3 (a :: l) f = f3Add (f a) (sumF3 l f) := rfl
theorem sumF3_singleton {α : Type} (a : α) (f : α → F3) : sumF3 [a] f = f a := by rw [sumF3_cons, sumF3_nil, f3Add_zero_right]

theorem len_pos_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

def choose3 : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose3 n k + choose3 n (k + 1)

theorem choose3_zero_right (n : Nat) : choose3 n 0 = 1 := by cases n <;> rfl
theorem choose3_zero_succ (k : Nat) : choose3 0 (k + 1) = 0 := rfl
theorem choose3_succ_succ (n k : Nat) : choose3 (n + 1) (k + 1) = choose3 n k + choose3 n (k + 1) := rfl
theorem choose3_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose3 n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [choose3_succ_succ, choose3_eq_zero_of_lt (by omega), choose3_eq_zero_of_lt (by omega)]
theorem choose3_self : ∀ n : Nat, choose3 n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose3_succ_succ, choose3_self n, choose3_eq_zero_of_lt (Nat.lt_succ_self n)]

def fact3 : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact3 n

theorem fact3_pos : ∀ n : Nat, 0 < fact3 n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact3_pos n)

theorem choose3_mul_fact : ∀ (n k : Nat), k ≤ n →
    choose3 n k * (fact3 k * fact3 (n - k)) = fact3 n
  | 0, 0, _ => rfl
  | 0, k + 1, h => by omega
  | n + 1, 0, _ => by simp [choose3_zero_right, fact3]
  | n + 1, k + 1, h => by
    by_cases hkn : k + 1 = n + 1
    · have hke : k = n := by omega
      subst hke; simp [choose3_self, fact3]
    · have h1 := choose3_mul_fact n k (by omega)
      have h2 := choose3_mul_fact n (k + 1) (by omega)
      rw [choose3_succ_succ, Nat.add_mul]
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub]
      have hA : choose3 n k * (fact3 (k + 1) * fact3 (n - k)) = (k + 1) * fact3 n := by
        calc choose3 n k * (fact3 (k + 1) * fact3 (n - k))
            = (k + 1) * (choose3 n k * (fact3 k * fact3 (n - k))) := by simp [fact3]; ac_rfl
          _ = (k + 1) * fact3 n := by rw [h1]
      have hB : choose3 n (k + 1) * (fact3 (k + 1) * fact3 (n - k)) = (n - k) * fact3 n := by
        calc choose3 n (k + 1) * (fact3 (k + 1) * fact3 (n - k))
            = (n - k) * (choose3 n (k + 1) * (fact3 (k + 1) * fact3 (n - (k + 1)))) := by
                have hfk : fact3 (n - k) = (n - k) * fact3 (n - (k + 1)) := by rw [hsub2, fact3, ← hsub2]
                rw [hfk]; ac_rfl
          _ = (n - k) * fact3 n := by rw [h2]
      rw [hA, hB, ← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]; rfl

/-! ### 1. Basic `F_3` and List Helpers -/

theorem f3Mul_self_eq_one (x : F3) (hx : x ≠ f3Zero) : f3Mul x x = f3One := by
  revert x hx; decide

theorem f3_eq_zero_or_one_or_two (x : F3) : x = f3Zero ∨ x = f3One ∨ x = f3Two := by
  revert x; decide +revert

theorem f3Add_cancel_right (a b : F3) : f3Add (f3Add a b) (f3Neg b) = a := by
  revert a b; decide

theorem f3Neg_zero : f3Neg f3Zero = f3Zero := by decide
theorem f3Neg_add (a b : F3) : f3Neg (f3Add a b) = f3Add (f3Neg a) (f3Neg b) := by
  revert a b; decide
theorem f3Neg_mul_right (a b : F3) : f3Neg (f3Mul a b) = f3Mul a (f3Neg b) := by
  revert a b; decide
theorem f3Neg_mul_left (a b : F3) : f3Neg (f3Mul a b) = f3Mul (f3Neg a) b := by
  revert a b; decide

theorem sumF3_neg {α : Type} (l : List α) (f : α → F3) :
    sumF3 l (fun x => f3Neg (f x)) = f3Neg (sumF3 l f) := by
  induction l with
  | nil => rw [sumF3_nil, sumF3_nil]; exact f3Neg_zero.symm
  | cons a xs ih => simp only [sumF3_cons, ih, f3Neg_add]

theorem sumF3_finRange_singleton {n : Nat} (i0 : Fin n) (f : Fin n → F3)
    (h0 : ∀ i : Fin n, i ≠ i0 → f i = f3Zero) :
    sumF3 (List.finRange n) f = f i0 := by
  have hgen : ∀ (ls : List (Fin n)), ls.Nodup → i0 ∈ ls → sumF3 ls f = f i0 := by
    intro ls hnd hmem
    induction ls with
    | nil => cases hmem
    | cons a xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [sumF3]
      by_cases ha : a = i0
      · subst ha
        have hr : sumF3 xs f = f3Zero := by
          rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
          intro x hx; exact h0 x (fun he => hnd.1 (he ▸ hx))
        rw [hr, f3Add_zero_right]
      · have hmem' : i0 ∈ xs := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl ha
          · exact h
        rw [h0 a ha, f3Add_zero_left, ih hnd.2 hmem']
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i0)

theorem sumF3_range_zero_above (m n : Nat) (hmn : m ≤ n) (f : Nat → F3)
    (h0 : ∀ i, m ≤ i → f i = f3Zero) :
    sumF3 (List.range n) f = sumF3 (List.range m) f := by
  induction n with
  | zero => rw [show m = 0 by omega]
  | succ k ih =>
    by_cases hmk : m ≤ k
    · rw [List.range_succ]
      have hsapp : ∀ (l1 l2 : List Nat), sumF3 (l1 ++ l2) f = f3Add (sumF3 l1 f) (sumF3 l2 f) := by
        intro l1 l2; induction l1 with
        | nil => simp [sumF3_nil, f3Add_zero_left]
        | cons a xs ih1 => simp [sumF3, ih1, f3Add_assoc]
      rw [hsapp, ih hmk, sumF3_cons, sumF3_nil, h0 k hmk, f3Add_zero_right, f3Add_zero_right]
    · have : m = k + 1 := by omega
      subst this; rfl

theorem sumF3_append {α : Type} (l1 l2 : List α) (f : α → F3) :
    sumF3 (l1 ++ l2) f = f3Add (sumF3 l1 f) (sumF3 l2 f) := by
  induction l1 with
  | nil => simp [sumF3_nil, f3Add_zero_left]
  | cons a xs ih => simp [sumF3, ih, f3Add_assoc]

theorem sumF3_range_rev (k : Nat) (f : Nat → F3) :
    sumF3 (List.range (k + 1)) (fun i => f (k - i)) = sumF3 (List.range (k + 1)) f := by
  induction k generalizing f with
  | zero => simp [List.range_succ, sumF3]
  | succ m ih =>
    rw [List.range_succ, sumF3_append, sumF3_cons, sumF3_nil, f3Add_zero_right, Nat.sub_self]
    have h1 : sumF3 (List.range (m + 1)) (fun i => f (m + 1 - i)) =
        sumF3 (List.range (m + 1)) (fun i => f ((m - i) + 1)) := by
      apply sumF3_congr; intro i hi; have := List.mem_range.mp hi; congr 1; omega
    rw [h1, ih (fun j => f (j + 1))]
    have hshift : ∀ d, sumF3 (List.range (d + 1)) f =
        f3Add (f 0) (sumF3 (List.range d) (fun i => f (i + 1))) := by
      intro d; induction d with
      | zero => simp [List.range_succ, sumF3]
      | succ d' ihd =>
        rw [List.range_succ, sumF3_append, ihd, List.range_succ (n := d'), sumF3_append]
        simp [sumF3, f3Add_assoc]
    rw [← List.range_succ, hshift (m + 1), f3Add_comm]

theorem dotF3_comm {n : Nat} (x y : Fin n → F3) : dotF3 x y = dotF3 y x := by
  unfold dotF3; apply sumF3_congr; intro i _; exact f3Mul_comm _ _

theorem dotF3_add_right {n : Nat} (x a b : Fin n → F3) :
    dotF3 x (fun i => f3Add (a i) (b i)) = f3Add (dotF3 x a) (dotF3 x b) := by
  unfold dotF3; rw [← sumF3_add]; apply sumF3_congr; intro i _; exact f3Mul_add_left _ _ _

theorem dotF3_add_left {n : Nat} (a b y : Fin n → F3) :
    dotF3 (fun i => f3Add (a i) (b i)) y = f3Add (dotF3 a y) (dotF3 b y) := by
  rw [dotF3_comm, dotF3_add_right, dotF3_comm y a, dotF3_comm y b]

theorem dotF3_scale_right {n : Nat} (x : Fin n → F3) (c : F3) (y : Fin n → F3) :
    dotF3 x (fun i => f3Mul c (y i)) = f3Mul c (dotF3 x y) := by
  unfold dotF3; rw [sumF3_mul_left]; apply sumF3_congr; intro i _
  rw [← f3Mul_assoc, f3Mul_comm (x i) c, f3Mul_assoc]

theorem dotF3_scale_left {n : Nat} (c : F3) (x y : Fin n → F3) :
    dotF3 (fun i => f3Mul c (x i)) y = f3Mul c (dotF3 x y) := by
  rw [dotF3_comm, dotF3_scale_right, dotF3_comm]

theorem dotF3_neg_right {n : Nat} (x y : Fin n → F3) :
    dotF3 x (fun i => f3Neg (y i)) = f3Neg (dotF3 x y) := by
  unfold dotF3; rw [← sumF3_neg]; apply sumF3_congr; intro i _; exact (f3Neg_mul_right _ _).symm

theorem dotF3_zero_right {n : Nat} (x : Fin n → F3) :
    dotF3 x (fun _ => f3Zero) = f3Zero := by
  unfold dotF3; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
  intro i _; exact f3Mul_zero_right _

/-! ### 2. Polynomial Arithmetic, Euclidean Division, Bézout `extGcd`, and `isIrred3` over `F_3` -/

abbrev Poly3 := List F3

def pCoeff (p : Poly3) (k : Nat) : F3 := p.getD k f3Zero

def pEquiv (a b : Poly3) : Prop := ∀ k : Nat, pCoeff a k = pCoeff b k

theorem pEquiv_refl (a : Poly3) : pEquiv a a := fun _ => rfl
theorem pEquiv_symm {a b : Poly3} (h : pEquiv a b) : pEquiv b a := fun k => (h k).symm
theorem pEquiv_trans {a b c : Poly3} (h1 : pEquiv a b) (h2 : pEquiv b c) : pEquiv a c :=
  fun k => (h1 k).trans (h2 k)

theorem pCoeff_ge_len (p : Poly3) (k : Nat) (hk : p.length ≤ k) : pCoeff p k = f3Zero := by
  unfold pCoeff
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]

def pTrimAux : Poly3 → Poly3
  | [] => []
  | c :: cs =>
    let t := pTrimAux cs
    if t.isEmpty && c == f3Zero then [] else c :: t

theorem pTrimAux_len_le (p : Poly3) : (pTrimAux p).length ≤ p.length := by
  induction p with
  | nil => simp [pTrimAux]
  | cons c cs ih =>
    simp only [pTrimAux]
    split
    · simp
    · simp only [List.length_cons]; omega

theorem pTrimAux_equiv (p : Poly3) : pEquiv (pTrimAux p) p := by
  induction p with
  | nil => exact pEquiv_refl []
  | cons c cs ih =>
    intro k
    simp only [pTrimAux]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hcond
      obtain ⟨hempty, rfl⟩ := hcond
      cases k with
      | zero => simp [pCoeff]
      | succ k' =>
        have hk := ih k'
        rw [hempty] at hk
        simpa [pCoeff] using hk
    · cases k with
      | zero => simp [pCoeff]
      | succ k' => simpa [pCoeff] using ih k'

theorem pTrimAux_idem : ∀ (l : Poly3), pTrimAux (pTrimAux l) = pTrimAux l
  | [] => rfl
  | x :: xs => by
    simp only [pTrimAux]
    split
    · rfl
    · next hc =>
      simp only [pTrimAux, pTrimAux_idem xs]
      have hf : ((pTrimAux xs).isEmpty && (x == f3Zero)) = false := by
        cases h : ((pTrimAux xs).isEmpty && (x == f3Zero)) <;> simp_all
      simp [hf]

theorem pTrimAux_last_nz : ∀ (p : Poly3) (_h : pTrimAux p ≠ []),
    pCoeff (pTrimAux p) ((pTrimAux p).length - 1) ≠ f3Zero
  | [], h => absurd rfl h
  | c :: cs, h => by
    simp only [pTrimAux] at h ⊢
    split at h
    · exact absurd rfl h
    · next hcond =>
      simp only [hcond]
      cases ht : pTrimAux cs with
      | nil =>
        have hc : c ≠ f3Zero := by
          intro hcz; apply hcond; simp [ht, hcz]
        simpa [pCoeff] using hc
      | cons y ys =>
        have hne : pTrimAux cs ≠ [] := by simp [ht]
        have ih := pTrimAux_last_nz cs hne
        rw [ht] at ih
        simpa [pCoeff] using ih

theorem pTrimAux_eq_nil_iff (p : Poly3) : pTrimAux p = [] ↔ pEquiv p [] := by
  constructor
  · intro h k; rw [← pTrimAux_equiv p k, h]
  · intro h
    by_cases hn : pTrimAux p = []
    · exact hn
    · exfalso
      have hnz := pTrimAux_last_nz p hn
      have hz := (pTrimAux_equiv p ((pTrimAux p).length - 1)).trans (h _)
      exact hnz hz

def pAddRaw : Poly3 → Poly3 → Poly3
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => f3Add x y :: pAddRaw xs ys

def pAdd (a b : Poly3) : Poly3 := pTrimAux (pAddRaw a b)

theorem pCoeff_pAddRaw (a b : Poly3) (k : Nat) :
    pCoeff (pAddRaw a b) k = f3Add (pCoeff a k) (pCoeff b k) := by
  induction a generalizing b k with
  | nil => simp [pAddRaw, pCoeff, f3Add_zero_left]
  | cons x xs ih =>
    cases b with
    | nil => simp [pAddRaw, pCoeff, f3Add_zero_right]
    | cons y ys =>
      cases k with
      | zero => simp [pAddRaw, pCoeff]
      | succ k' => simpa [pAddRaw, pCoeff] using ih ys k'

theorem pCoeff_pAdd (a b : Poly3) (k : Nat) :
    pCoeff (pAdd a b) k = f3Add (pCoeff a k) (pCoeff b k) := by
  unfold pAdd; rw [pTrimAux_equiv, pCoeff_pAddRaw]

def pScale (c : F3) (a : Poly3) : Poly3 :=
  pTrimAux (a.map (f3Mul c))

theorem pCoeff_pScale (c : F3) (a : Poly3) (k : Nat) :
    pCoeff (pScale c a) k = f3Mul c (pCoeff a k) := by
  rw [pScale, pTrimAux_equiv]
  unfold pCoeff
  by_cases hk : k < a.length
  · simp [List.getD_eq_getElem?_getD, hk]
  · have hge : a.length ≤ k := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, f3Mul_zero_right]

def pShift (s : Nat) (a : Poly3) : Poly3 :=
  pTrimAux (List.replicate s f3Zero ++ a)

theorem pCoeff_pShift (s : Nat) (a : Poly3) (k : Nat) :
    pCoeff (pShift s a) k = if s ≤ k then pCoeff a (k - s) else f3Zero := by
  rw [pShift, pTrimAux_equiv]
  unfold pCoeff
  by_cases hs : s ≤ k
  · simp only [hs, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate, show ¬ k < s by omega]
  · simp only [hs, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate, show k < s by omega, List.getElem?_replicate, Option.getD_some]

def pMul (a b : Poly3) : Poly3 :=
  if a.isEmpty || b.isEmpty then []
  else
    pTrimAux ((List.range (a.length + b.length - 1)).map (fun k =>
      sumF3 (List.range (k + 1)) (fun i => f3Mul (pCoeff a i) (pCoeff b (k - i)))))

theorem pCoeff_pMul (a b : Poly3) (k : Nat) :
    pCoeff (pMul a b) k = sumF3 (List.range (k + 1)) (fun i => f3Mul (pCoeff a i) (pCoeff b (k - i))) := by
  unfold pMul
  by_cases hem : (a.isEmpty || b.isEmpty) = true
  · simp only [hem, ↓reduceIte]
    simp only [Bool.or_eq_true, List.isEmpty_iff] at hem
    have hnil : pCoeff [] k = f3Zero := rfl
    rw [hnil]; symm
    rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro i _
    rcases hem with rfl | rfl
    · rw [show pCoeff [] i = f3Zero from rfl, f3Mul_zero_left]
    · rw [show pCoeff [] (k - i) = f3Zero from rfl, f3Mul_zero_right]
  · simp only [hem, Bool.false_eq_true, ↓reduceIte]
    rw [pTrimAux_equiv]
    simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hem
    have ha0 : 0 < a.length := len_pos_of_ne_nil hem.1
    have hb0 : 0 < b.length := len_pos_of_ne_nil hem.2
    by_cases hk : k < a.length + b.length - 1
    · unfold pCoeff
      simp [List.getD_eq_getElem?_getD, hk]
    · rw [pCoeff_ge_len _ k (by simp; omega)]
      symm; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro i hi
      by_cases hia : i < a.length
      · have hkb : b.length ≤ k - i := by omega
        rw [pCoeff_ge_len b (k - i) hkb, f3Mul_zero_right]
      · rw [pCoeff_ge_len a i (by omega), f3Mul_zero_left]

theorem pMul_nil_left (b : Poly3) : pMul [] b = [] := rfl
theorem pMul_nil_right (a : Poly3) : pMul a [] = [] := by unfold pMul; simp
theorem pCoeff_nil (k : Nat) : pCoeff [] k = f3Zero := rfl

theorem pEquiv_pAdd_congr {a a' b b' : Poly3} (ha : pEquiv a a') (hb : pEquiv b b') :
    pEquiv (pAdd a b) (pAdd a' b') := fun k => by rw [pCoeff_pAdd, pCoeff_pAdd, ha k, hb k]

theorem pEquiv_pMul_congr {a a' b b' : Poly3} (ha : pEquiv a a') (hb : pEquiv b b') :
    pEquiv (pMul a b) (pMul a' b') := fun k => by
  rw [pCoeff_pMul, pCoeff_pMul]; apply sumF3_congr; intro i _; rw [ha i, hb (k - i)]

theorem pAdd_comm (a b : Poly3) : pEquiv (pAdd a b) (pAdd b a) := fun k => by
  rw [pCoeff_pAdd, pCoeff_pAdd, f3Add_comm]

theorem pAdd_assoc (a b c : Poly3) : pEquiv (pAdd (pAdd a b) c) (pAdd a (pAdd b c)) := fun k => by
  rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pAdd, pCoeff_pAdd, f3Add_assoc]

theorem pAdd_zero_left (a : Poly3) : pEquiv (pAdd [] a) a := fun k => by
  rw [pCoeff_pAdd]; simp [pCoeff, f3Add_zero_left]

theorem pAdd_zero_right (a : Poly3) : pEquiv (pAdd a []) a := fun k => by
  rw [pCoeff_pAdd]; simp [pCoeff, f3Add_zero_right]

theorem pMul_comm (a b : Poly3) : pEquiv (pMul a b) (pMul b a) := fun k => by
  rw [pCoeff_pMul, pCoeff_pMul, ← sumF3_range_rev k]
  apply sumF3_congr; intro i hi
  have := List.mem_range.mp hi
  have hsub : k - (k - i) = i := by omega
  rw [hsub, f3Mul_comm]

theorem pMul_add_left (a b c : Poly3) : pEquiv (pMul a (pAdd b c)) (pAdd (pMul a b) (pMul a c)) := fun k => by
  rw [pCoeff_pAdd, pCoeff_pMul, pCoeff_pMul, pCoeff_pMul, ← sumF3_add]
  apply sumF3_congr; intro i _; rw [pCoeff_pAdd, f3Mul_add_left]

theorem pMul_add_right (a b c : Poly3) : pEquiv (pMul (pAdd a b) c) (pAdd (pMul a c) (pMul b c)) :=
  pEquiv_trans (pMul_comm _ _) (pEquiv_trans (pMul_add_left c a b)
    (pEquiv_pAdd_congr (pMul_comm c a) (pMul_comm c b)))

theorem pMul_one_right (a : Poly3) : pEquiv (pMul a [f3One]) a := fun k => by
  rw [pCoeff_pMul]
  have hterm : ∀ i ∈ List.range (k + 1),
      f3Mul (pCoeff a i) (pCoeff [f3One] (k - i)) = if i = k then pCoeff a k else f3Zero := by
    intro i hi
    have hle : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    by_cases hik : i = k
    · subst hik; simp [pCoeff, f3Mul_one_right]
    · have hpos : 0 < k - i := by omega
      have : pCoeff [f3One] (k - i) = f3Zero := pCoeff_ge_len [f3One] (k - i) (by simp; omega)
      simp [hik, this, f3Mul_zero_right]
  rw [sumF3_congr hterm, List.range_succ, sumF3_append]
  have hz : sumF3 (List.range k) (fun i => if i = k then pCoeff a k else f3Zero) = f3Zero := by
    rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro i hi; have := List.mem_range.mp hi; simp [show i ≠ k by omega]
  rw [hz, f3Add_zero_left, sumF3_singleton]; simp

theorem pMul_assoc (a b c : Poly3) : pEquiv (pMul (pMul a b) c) (pMul a (pMul b c)) := by
  intro k
  rw [pCoeff_pMul, pCoeff_pMul]
  have hL : sumF3 (List.range (k + 1)) (fun m => f3Mul (pCoeff (pMul a b) m) (pCoeff c (k - m))) =
      sumF3 (List.range (k + 1)) (fun m => sumF3 (List.range (k + 1)) (fun i =>
        if i ≤ m then f3Mul (f3Mul (pCoeff a i) (pCoeff b (m - i))) (pCoeff c (k - m)) else f3Zero)) := by
    apply sumF3_congr; intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hm)
    rw [pCoeff_pMul, sumF3_mul_right]
    symm
    rw [sumF3_range_zero_above (m + 1) (k + 1) (by omega)]
    · apply sumF3_congr; intro i hi; have := List.mem_range.mp hi; simp [show i ≤ m by omega]
    · intro i hi; simp [show ¬ i ≤ m by omega]
  have hR : sumF3 (List.range (k + 1)) (fun i => f3Mul (pCoeff a i) (pCoeff (pMul b c) (k - i))) =
      sumF3 (List.range (k + 1)) (fun i => sumF3 (List.range (k + 1)) (fun m =>
        if i ≤ m then f3Mul (f3Mul (pCoeff a i) (pCoeff b (m - i))) (pCoeff c (k - m)) else f3Zero)) := by
    apply sumF3_congr; intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    rw [pCoeff_pMul, sumF3_mul_left]
    -- Reindex j = m - i (m = i + j) on right side
    have hsplit : List.range (k + 1) = List.range i ++ (List.range (k - i + 1)).map (fun j => i + j) := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        simp only [List.getElem_range]
        by_cases hlt : idx < i
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [hsplit, sumF3_append]
    have hz : sumF3 (List.range i) (fun m =>
        if i ≤ m then f3Mul (f3Mul (pCoeff a i) (pCoeff b (m - i))) (pCoeff c (k - m)) else f3Zero) = f3Zero := by
      rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro m hm; have := List.mem_range.mp hm; simp [show ¬ i ≤ m by omega]
    rw [hz, f3Add_zero_left]
    have hmap : ∀ (ls : List Nat) (g : Nat → F3), sumF3 (ls.map (fun j => i + j)) g = sumF3 ls (fun j => g (i + j)) := by
      intro ls g; induction ls with
      | nil => rfl
      | cons x xs ih => simp [sumF3, ih]
    rw [hmap]
    apply sumF3_congr; intro j hj
    have hjk : j ≤ k - i := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    have h1 : i ≤ i + j := by omega
    have h2 : i + j - i = j := by omega
    have h3 : k - (i + j) = k - i - j := by omega
    simp only [h1, ↓reduceIte, h2, h3, f3Mul_assoc]
  rw [hL, hR, sumF3_comm]

theorem pMul_scale_shift (c : F3) (s : Nat) (b : Poly3) :
    pEquiv (pMul (pShift s [c]) b) (pScale c (pShift s b)) := by
  intro k
  rw [pCoeff_pMul, pCoeff_pScale, pCoeff_pShift]
  by_cases hs : s ≤ k
  · simp only [hs, ↓reduceIte]
    have hterm : ∀ i ∈ List.range (k + 1),
        f3Mul (pCoeff (pShift s [c]) i) (pCoeff b (k - i)) = if i = s then f3Mul c (pCoeff b (k - s)) else f3Zero := by
      intro i _
      rw [pCoeff_pShift]
      by_cases his : i = s
      · subst his; simp [pCoeff]
      · by_cases hge : s ≤ i
        · have : pCoeff [c] (i - s) = f3Zero := pCoeff_ge_len [c] (i - s) (by simp; omega)
          simp [his, hge, this, f3Mul_zero_left]
        · simp [his, hge, f3Mul_zero_left]
    rw [sumF3_congr hterm]
    have hpick : ∀ (m : Nat) (v : F3), s < m → sumF3 (List.range m) (fun i => if i = s then v else f3Zero) = v := by
      intro m v hm; induction m with
      | zero => omega
      | succ m' ih =>
        rw [List.range_succ, sumF3_append]
        by_cases hsm : s = m'
        · subst hsm
          have hz : sumF3 (List.range s) (fun i => if i = s then v else f3Zero) = f3Zero := by
            rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
            intro i hi; have := List.mem_range.mp hi; simp [show i ≠ s by omega]
          rw [hz, f3Add_zero_left, sumF3_singleton]; simp
        · rw [ih (by omega)]; rw [sumF3_singleton]; simp [show m' ≠ s by omega, f3Add_zero_right]
    exact hpick (k + 1) _ (by omega)
  · simp only [hs, ↓reduceIte, f3Mul_zero_right]
    rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro i hi; have := List.mem_range.mp hi
    rw [pCoeff_pShift]; simp [show ¬ s ≤ i by omega, f3Mul_zero_left]

/-! ### Euclidean Division `pDivMod` and Bézout `pExtGcd` -/

def pDivModFuel : Nat → Poly3 → Poly3 → Poly3 × Poly3
  | 0, a, _ => ([], pTrimAux a)
  | fuel + 1, a, b =>
    let a' := pTrimAux a
    let b' := pTrimAux b
    if b'.isEmpty || a'.length < b'.length then ([], a')
    else
      let s := a'.length - b'.length
      let la := pCoeff a' (a'.length - 1)
      let lb := pCoeff b' (b'.length - 1)
      let c := f3Mul la lb  -- since lb ∈ {1, 2}, lb⁻¹ = lb!
      let term := pShift s [c]
      let sub := pAdd a' (pScale (f3Neg c) (pShift s b'))
      let (q, r) := pDivModFuel fuel sub b'
      (pAdd term q, r)

def pDivMod (a b : Poly3) : Poly3 × Poly3 := pDivModFuel (a.length + 1) a b
def pRem (a b : Poly3) : Poly3 := (pDivMod a b).2

theorem pDivModFuel_spec : ∀ (fuel : Nat) (a b : Poly3),
    (pTrimAux a).length ≤ fuel →
    pTrimAux b ≠ [] →
    pEquiv a (pAdd (pMul (pDivModFuel fuel a b).1 b) (pDivModFuel fuel a b).2) ∧
    (pDivModFuel fuel a b).2 = pTrimAux (pDivModFuel fuel a b).2 ∧
    (pDivModFuel fuel a b).2.length < (pTrimAux b).length := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hlen hb
    have ha0 : (pTrimAux a).length = 0 := by omega
    have ha_nil : pTrimAux a = [] := List.eq_nil_of_length_eq_zero ha0
    have hb_pos : 0 < (pTrimAux b).length := len_pos_of_ne_nil hb
    simp only [pDivModFuel, ha_nil]
    refine ⟨?_, rfl, by simpa using hb_pos⟩
    intro k; rw [← pTrimAux_equiv a k, ha_nil, pCoeff_pAdd, pMul_nil_left, pCoeff_nil, f3Add_zero_left]
  | succ fuel ih =>
    intro a b hlen hb
    simp only [pDivModFuel]
    have hbn : (pTrimAux b).isEmpty = false := by
      cases hbt : pTrimAux b with | nil => exact absurd hbt hb | cons _ _ => rfl
    by_cases hlt : (pTrimAux a).length < (pTrimAux b).length
    · have hcond : ((pTrimAux b).isEmpty || decide ((pTrimAux a).length < (pTrimAux b).length)) = true := by simp [hbn, hlt]
      simp only [hcond, ↓reduceIte]
      refine ⟨?_, (pTrimAux_idem a).symm, hlt⟩
      intro k; rw [pCoeff_pAdd, pMul_nil_left, pCoeff_nil, pTrimAux_equiv, f3Add_zero_left]
    · simp only [hbn, Bool.false_or, hlt]
      let a' := pTrimAux a
      let b' := pTrimAux b
      let s := a'.length - b'.length
      let la := pCoeff a' (a'.length - 1)
      let lb := pCoeff b' (b'.length - 1)
      let c := f3Mul la lb
      let sub := pAdd a' (pScale (f3Neg c) (pShift s b'))
      have ha'_ge : b'.length ≤ a'.length := by dsimp only [a', b']; omega
      have hlb_nz : lb ≠ f3Zero := pTrimAux_last_nz b hb
      have hsub_zero_above : ∀ k, a'.length - 1 ≤ k → pCoeff sub k = f3Zero := by
        intro k hk
        rw [pCoeff_pAdd, pCoeff_pScale, pCoeff_pShift]
        have hb_pos : 0 < b'.length := len_pos_of_ne_nil hb
        have ha_pos : 0 < a'.length := by omega
        by_cases heq : k = a'.length - 1
        · subst heq
          have hsk : s ≤ a'.length - 1 := by omega
          have hidx : a'.length - 1 - s = b'.length - 1 := by omega
          simp only [hsk, ↓reduceIte, hidx]
          change f3Add la (f3Mul (f3Neg (f3Mul la lb)) lb) = f3Zero
          rw [← f3Neg_mul_left, f3Mul_assoc, f3Mul_self_eq_one lb hlb_nz, f3Mul_one_right, f3Add_neg_self]
        · have hgt : a'.length ≤ k := by omega
          rw [pCoeff_ge_len a' k hgt, f3Add_zero_left]
          by_cases hsk : s ≤ k
          · simp only [hsk, ↓reduceIte]
            rw [pCoeff_ge_len b' (k - s) (by omega), f3Mul_zero_right]
          · simp [hsk, f3Mul_zero_right]
      have hsub_len : (pTrimAux sub).length ≤ fuel := by
        by_cases hsn : pTrimAux sub = []
        · simp [hsn]
        · have hnz := pTrimAux_last_nz sub hsn
          have ha'_le : a'.length ≤ fuel + 1 := hlen
          have hlt_a : (pTrimAux sub).length - 1 < a'.length - 1 := by
            apply Nat.lt_of_not_le; intro hge
            exact hnz ((pTrimAux_equiv sub _).trans (hsub_zero_above _ hge))
          have hpos := len_pos_of_ne_nil hsn
          omega
      have htrb : pTrimAux b' = b' := pTrimAux_idem b
      have hbb : pTrimAux b' ≠ [] := by rwa [htrb]
      have hrec := ih sub b' hsub_len hbb
      rw [htrb] at hrec
      obtain ⟨hsub_eq, hr_tr, hr_lt⟩ := hrec
      refine ⟨?_, hr_tr, hr_lt⟩
      intro k
      have h1 : pCoeff sub k = f3Add (pCoeff (pMul (pDivModFuel fuel sub b').1 b') k) (pCoeff (pDivModFuel fuel sub b').2 k) :=
        (hsub_eq k).trans (pCoeff_pAdd _ _ k)
      have hcancel : pCoeff a' k = f3Add (pCoeff sub k) (pCoeff (pMul (pShift s [c]) b') k) := by
        change pCoeff a' k = f3Add (pCoeff (pAdd a' (pScale (f3Neg c) (pShift s b'))) k) (pCoeff (pMul (pShift s [c]) b') k)
        rw [pCoeff_pAdd, pMul_scale_shift c s b' k, pCoeff_pScale, pCoeff_pScale, ← f3Neg_mul_left]
        rw [f3Add_assoc, f3Add_comm (f3Neg _), f3Add_neg_self, f3Add_zero_right]
      have hqeq : pCoeff (pMul (pAdd (pShift s [c]) (pDivModFuel fuel sub b').1) b) k =
          f3Add (pCoeff (pMul (pShift s [c]) b') k) (pCoeff (pMul (pDivModFuel fuel sub b').1 b') k) := by
        have hb_eq : pEquiv b b' := pEquiv_symm (pTrimAux_equiv b)
        rw [pEquiv_pMul_congr (pEquiv_refl _) hb_eq k, pMul_add_right _ _ b' k, pCoeff_pAdd]
      rw [pCoeff_pAdd, ← pTrimAux_equiv a k]
      change pCoeff a' k = f3Add (pCoeff (pMul (pAdd (pShift s [c]) (pDivModFuel fuel sub b').1) b) k) (pCoeff (pDivModFuel fuel sub b').2 k)
      rw [hcancel, h1, hqeq]
      rw [f3Add_comm (f3Add _ _), ← f3Add_assoc]

theorem pDivMod_spec (a b : Poly3) (hb : pTrimAux b ≠ []) :
    pEquiv a (pAdd (pMul (pDivMod a b).1 b) (pDivMod a b).2) ∧
    (pDivMod a b).2 = pTrimAux (pDivMod a b).2 ∧
    (pDivMod a b).2.length < (pTrimAux b).length :=
  pDivModFuel_spec (a.length + 1) a b (Nat.le_trans (pTrimAux_len_le a) (Nat.le_succ _)) hb

theorem pEquiv_len_eq {a b : Poly3} (ha : a = pTrimAux a) (hb : b = pTrimAux b) (heq : pEquiv a b) :
    a.length = b.length := by
  apply Classical.byContradiction; intro hne
  by_cases hlt : a.length < b.length
  · have hb_ne : b ≠ [] := by intro h; rw [h] at hlt; simp at hlt
    have hbnz : pCoeff b (b.length - 1) ≠ f3Zero := by
      have := pTrimAux_last_nz b (hb ▸ hb_ne); rwa [← hb] at this
    have haz : pCoeff a (b.length - 1) = f3Zero := pCoeff_ge_len a _ (by omega)
    exact hbnz ((heq _).symm.trans haz)
  · have ha_ne : a ≠ [] := by intro h; rw [h, List.length_nil] at hlt hne; omega
    have hanz : pCoeff a (a.length - 1) ≠ f3Zero := by
      have := pTrimAux_last_nz a (ha ▸ ha_ne); rwa [← ha] at this
    have hbz : pCoeff b (a.length - 1) = f3Zero := pCoeff_ge_len b _ (by omega)
    exact hanz ((heq _).trans hbz)

theorem pMul_len_trimmed {a b : Poly3} (ha : a ≠ []) (hb : b ≠ [])
    (ha_tr : a = pTrimAux a) (hb_tr : b = pTrimAux b) :
    (pMul a b).length = a.length + b.length - 1 := by
  have ha0 : 0 < a.length := len_pos_of_ne_nil ha
  have hb0 : 0 < b.length := len_pos_of_ne_nil hb
  let m := a.length + b.length - 2
  have htop_nz : pCoeff (pMul a b) m ≠ f3Zero := by
    rw [pCoeff_pMul]
    have h1 : ∀ i ∈ List.range (m + 1),
        f3Mul (pCoeff a i) (pCoeff b (m - i)) =
        if i = a.length - 1 then f3Mul (pCoeff a (a.length - 1)) (pCoeff b (b.length - 1)) else f3Zero := by
      intro i hi
      by_cases he : i = a.length - 1
      · subst he; simp [show m - (a.length - 1) = b.length - 1 by omega]
      · by_cases hlt : i < a.length - 1
        · have : b.length ≤ m - i := by omega
          simp [he, pCoeff_ge_len b (m - i) this, f3Mul_zero_right]
        · have : a.length ≤ i := by omega
          simp [he, pCoeff_ge_len a i this, f3Mul_zero_left]
    rw [sumF3_congr h1]
    have hpick : ∀ (M : Nat) (s : Nat) (v : F3), s < M →
        sumF3 (List.range M) (fun i => if i = s then v else f3Zero) = v := by
      intro M s v hs; induction M with
      | zero => omega
      | succ M' ih =>
        rw [List.range_succ, sumF3_append]
        by_cases hsm : s = M'
        · subst hsm
          have hz : sumF3 (List.range s) (fun i => if i = s then v else f3Zero) = f3Zero := by
            rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
            intro i hi; have := List.mem_range.mp hi; simp [show i ≠ s by omega]
          rw [hz, f3Add_zero_left, sumF3_singleton]; simp
        · rw [ih (by omega)]; rw [sumF3_singleton]; simp [show M' ≠ s by omega, f3Add_zero_right]
    rw [hpick (m + 1) (a.length - 1) _ (by omega)]
    have hanz : pCoeff a (a.length - 1) ≠ f3Zero := by
      have := pTrimAux_last_nz a (ha_tr ▸ ha); rwa [← ha_tr] at this
    have hbnz : pCoeff b (b.length - 1) ≠ f3Zero := by
      have := pTrimAux_last_nz b (hb_tr ▸ hb); rwa [← hb_tr] at this
    revert hanz hbnz; generalize pCoeff a (a.length - 1) = x; generalize pCoeff b (b.length - 1) = y
    decide +revert
  have hle : (pMul a b).length ≤ m + 1 := by
    unfold pMul
    have hna : a.isEmpty = false := by cases a with | nil => exact absurd rfl ha | cons _ _ => rfl
    have hnb : b.isEmpty = false := by cases b with | nil => exact absurd rfl hb | cons _ _ => rfl
    simp only [hna, hnb, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have h1 := pTrimAux_len_le ((List.range (a.length + b.length - 1)).map (fun k => sumF3 (List.range (k + 1)) (fun i => f3Mul (pCoeff a i) (pCoeff b (k - i)))))
    simp only [List.length_map, List.length_range] at h1
    omega
  have hge : m + 1 ≤ (pMul a b).length := by
    apply Classical.byContradiction; intro hlt; exact htop_nz (pCoeff_ge_len (pMul a b) m (by omega))
  omega

/-- Bézout Extended Euclidean Algorithm over `F_3[x]` by structural recursion on `fuel ≥ (pTrimAux b).length`. -/
theorem pMul_trim (x y : Poly3) : pMul x y = pTrimAux (pMul x y) := by
  unfold pMul; split
  · rfl
  · exact (pTrimAux_idem _).symm

theorem pAddRaw_len_le : ∀ (a b : Poly3), (pAddRaw a b).length ≤ max a.length b.length
  | [], b => by simp [pAddRaw]
  | _ :: xs, [] => by simp [pAddRaw]
  | _ :: xs, _ :: ys => by simp only [pAddRaw, List.length_cons]; have := pAddRaw_len_le xs ys; omega

theorem f3_sub_eq_neg_mul {a b : F3} (h : f3Add a b = f3Zero) : b = f3Mul f3Two a := by
  revert h; generalize a = x; generalize b = y; decide +revert

theorem f3_rearr_4 {x y z w : F3} (h : f3Add x y = f3Add z w) :
    f3Add y (f3Neg w) = f3Add z (f3Mul f3Two x) := by
  revert h; decide +revert

theorem f3_rearr_3 {a c r : F3} (h : a = f3Add c r) :
    r = f3Add a (f3Mul f3Two c) := by
  revert h; decide +revert

theorem sumF3_finRange_getElem {α : Type} : ∀ (ls : List α) (G : α → F3),
    sumF3 (List.finRange ls.length) (fun i => G ls[i.val]) = sumF3 ls G
  | [], _ => rfl
  | a :: xs, G => by
    change sumF3 (List.finRange (xs.length + 1)) (fun i => G (a :: xs)[i.val]) = _
    rw [List.finRange_succ, sumF3, sumF3]; congr 1
    have hm : ∀ (ms : List (Fin xs.length)) (H : Fin (xs.length + 1) → F3),
        sumF3 (ms.map Fin.succ) H = sumF3 ms (fun i => H i.succ) := by
      intro ms H; induction ms with | nil => rfl | cons x ys ih => simp [sumF3, ih]
    rw [hm]; exact sumF3_finRange_getElem xs G

theorem nodup_getElem_inj {α : Type} : ∀ {l : List α}, l.Nodup →
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: xs, hnd, 0, 0, _, _, _ => rfl
  | a :: xs, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hm : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    exact absurd (heq ▸ hm) hnd.1
  | a :: xs, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hm : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    exact absurd (heq.symm ▸ hm) hnd.1
  | a :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    exact congrArg (· + 1) (nodup_getElem_inj hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem pMul_pScale_left (c : F3) (a b : Poly3) : pEquiv (pMul (pScale c a) b) (pScale c (pMul a b)) := by
  intro k; rw [pCoeff_pMul, pCoeff_pScale, pCoeff_pMul, sumF3_mul_left]
  apply sumF3_congr; intro i _; rw [pCoeff_pScale, f3Mul_assoc]

theorem pMul_pScale_right (c : F3) (a b : Poly3) : pEquiv (pMul a (pScale c b)) (pScale c (pMul a b)) :=
  pEquiv_trans (pMul_comm a (pScale c b)) (pEquiv_trans (pMul_pScale_left c b a)
    (fun k => by rw [pCoeff_pScale, pCoeff_pScale, pMul_comm b a k]))

def pExtGcdFuel : Nat → Poly3 → Poly3 → Poly3 × Poly3 × Poly3
  | 0, a, _ => ([f3One], [], pTrimAux a)
  | fuel + 1, a, b =>
    let b' := pTrimAux b
    if b'.isEmpty then ([f3One], [], pTrimAux a)
    else
      let (q, r) := pDivMod a b'
      let (s', t', g) := pExtGcdFuel fuel b' r
      -- g = s'*b' + t'*r = s'*b' + t'*(a - q*b') = t'*a + (s' - t'*q)*b'
      (t', pAdd s' (pScale f3Two (pMul t' q)), g)

theorem pExtGcdFuel_spec : ∀ (fuel : Nat) (a b : Poly3),
    (pTrimAux b).length ≤ fuel →
    (pExtGcdFuel fuel a b).2.2 = pTrimAux (pExtGcdFuel fuel a b).2.2 ∧
    pEquiv (pExtGcdFuel fuel a b).2.2 (pAdd (pMul (pExtGcdFuel fuel a b).1 a) (pMul (pExtGcdFuel fuel a b).2.1 b)) ∧
    (∃ q1, pEquiv a (pMul q1 (pExtGcdFuel fuel a b).2.2)) ∧
    (∃ q2, pEquiv b (pMul q2 (pExtGcdFuel fuel a b).2.2)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hlen
    have hb0 : pTrimAux b = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [pExtGcdFuel]
    refine ⟨?_, ?_, ⟨[f3One], ?_⟩, ⟨[], ?_⟩⟩
    · exact (pTrimAux_idem a).symm
    · intro k; rw [pCoeff_pAdd, pMul_comm [f3One] a k, pMul_one_right a k, pTrimAux_equiv]
      rw [pMul_nil_left, pCoeff_nil, f3Add_zero_right]
    · intro k; rw [pMul_comm [f3One], pMul_one_right, pTrimAux_equiv]
    · intro k; rw [← pTrimAux_equiv b k, hb0, pMul_nil_left, pCoeff_nil]
  | succ fuel ih =>
    intro a b hlen
    simp only [pExtGcdFuel]
    by_cases hbn : pTrimAux b = []
    · simp only [hbn, List.isEmpty_nil, ↓reduceIte]
      refine ⟨?_, ?_, ⟨[f3One], ?_⟩, ⟨[], ?_⟩⟩
      · exact (pTrimAux_idem a).symm
      · intro k; rw [pCoeff_pAdd, pMul_comm [f3One] a k, pMul_one_right a k, pTrimAux_equiv]
        rw [pMul_nil_left, pCoeff_nil, f3Add_zero_right]
      · intro k; rw [pMul_comm [f3One], pMul_one_right, pTrimAux_equiv]
      · intro k; rw [← pTrimAux_equiv b k, hbn, pMul_nil_left, pCoeff_nil]
    · have hb_emp : (pTrimAux b).isEmpty = false := by
        cases h : pTrimAux b with | nil => exact absurd h hbn | cons _ _ => rfl
      simp only [hb_emp, Bool.false_eq_true, ↓reduceIte]
      have htrb : pTrimAux (pTrimAux b) = pTrimAux b := pTrimAux_idem b
      have hdm := pDivMod_spec a (pTrimAux b) (by rwa [htrb])
      rw [htrb] at hdm
      obtain ⟨ha_eq, hr_tr, hr_lt⟩ := hdm
      let q := (pDivMod a (pTrimAux b)).1
      let r := (pDivMod a (pTrimAux b)).2
      have hr_tr' : pTrimAux r = r := hr_tr.symm
      have hr_lt' : r.length < (pTrimAux b).length := hr_lt
      have hr_le : (pTrimAux r).length ≤ fuel := by rw [hr_tr']; omega
      obtain ⟨hg_tr, hg_bez, ⟨qb, hqb⟩, ⟨qr, hqr⟩⟩ := ih (pTrimAux b) r hr_le
      let s' := (pExtGcdFuel fuel (pTrimAux b) r).1
      let t' := (pExtGcdFuel fuel (pTrimAux b) r).2.1
      let g := (pExtGcdFuel fuel (pTrimAux b) r).2.2
      refine ⟨hg_tr, ?_, ⟨pAdd (pMul q qb) qr, ?_⟩, ⟨qb, ?_⟩⟩
      · -- g = t'*a + (s' + 2*t'*q)*b
        intro k
        have h1 := hg_bez k
        have ha_k : pCoeff a k = f3Add (pCoeff (pMul q (pTrimAux b)) k) (pCoeff r k) := by
          rw [← pCoeff_pAdd]; exact ha_eq k
        have hr_k : pCoeff r k = f3Add (pCoeff a k) (f3Mul f3Two (pCoeff (pMul q (pTrimAux b)) k)) := by
          rw [ha_k, f3Mul_two_eq_neg, f3Add_comm (pCoeff (pMul q (pTrimAux b)) k), f3Add_cancel_right]
        have htr : pEquiv r (pAdd a (pScale f3Two (pMul q b))) := fun m => by
          rw [pCoeff_pAdd, pCoeff_pScale, ← pEquiv_pMul_congr (pEquiv_refl q) (pTrimAux_equiv b) m]
          have hm : pCoeff a m = f3Add (pCoeff (pMul q (pTrimAux b)) m) (pCoeff r m) := (ha_eq m).trans (pCoeff_pAdd _ _ m)
          rw [hm, f3Mul_two_eq_neg, f3Add_comm (pCoeff (pMul q (pTrimAux b)) m), f3Add_cancel_right]
        have hstep : pEquiv g (pAdd (pMul s' b) (pMul t' (pAdd a (pScale f3Two (pMul q b))))) :=
          pEquiv_trans hg_bez (pEquiv_pAdd_congr
            (pEquiv_pMul_congr (pEquiv_refl s') (pTrimAux_equiv b))
            (pEquiv_pMul_congr (pEquiv_refl t') htr))
        have hsc : pEquiv (pMul t' (pScale f3Two (pMul q b))) (pMul (pScale f3Two (pMul t' q)) b) :=
          pEquiv_trans (pMul_pScale_right f3Two t' (pMul q b))
            (pEquiv_trans (fun m => by rw [pCoeff_pScale, pCoeff_pScale, ← pMul_assoc t' q b m])
              (pEquiv_symm (pMul_pScale_left f3Two (pMul t' q) b)))
        have hfin := pEquiv_trans hstep (pEquiv_trans
          (pEquiv_pAdd_congr (pEquiv_refl _) (pMul_add_left t' a _))
          (pEquiv_trans
            (pEquiv_symm (pAdd_assoc (pMul s' b) (pMul t' a) _))
            (pEquiv_trans
              (pEquiv_pAdd_congr (pAdd_comm (pMul s' b) (pMul t' a)) hsc)
              (pEquiv_trans
                (pAdd_assoc (pMul t' a) (pMul s' b) _)
                (pEquiv_pAdd_congr (pEquiv_refl _) (pEquiv_symm (pMul_add_right s' _ b)))))))
        exact hfin k
      · exact pEquiv_trans ha_eq (pEquiv_trans
          (pEquiv_pAdd_congr (pEquiv_trans (pEquiv_pMul_congr (pEquiv_refl q) hqb) (pEquiv_symm (pMul_assoc q qb g))) hqr)
          (pEquiv_symm (pMul_add_right (pMul q qb) qr g)))
      · exact pEquiv_trans (pEquiv_symm (pTrimAux_equiv b)) hqb

/-- Construct a monic polynomial of degree `k` from its lower `k` trits `x < 3^k`. -/
def monicOfNat (k x : Nat) : Poly3 :=
  (List.range k).map (fun i => ⟨(x / 3 ^ i) % 3, Nat.mod_lt _ (by decide)⟩) ++ [f3One]

theorem monicOfNat_exists (g : Poly3) (hpos : 1 < g.length) (hmonic : pCoeff g (g.length - 1) = f3One) :
    ∃ x < 3 ^ (g.length - 1), pEquiv g (monicOfNat (g.length - 1) x) := by
  let k := g.length - 1
  let x := sumList (List.range k) (fun i => (pCoeff g i).val * 3 ^ i)
  have hcode : ∀ (m : Nat),
      sumList (List.range m) (fun i => (pCoeff g i).val * 3 ^ i) < 3 ^ m ∧
      ∀ i < m, ((sumList (List.range m) (fun j => (pCoeff g j).val * 3 ^ j)) / 3 ^ i) % 3 = (pCoeff g i).val := by
    intro m; induction m with
    | zero => exact ⟨by simp [sumList], fun _ h => by omega⟩
    | succ m' ih =>
      obtain ⟨hlt, hdig⟩ := ih
      have hsplit : sumList (List.range (m' + 1)) (fun j => (pCoeff g j).val * 3 ^ j) =
          sumList (List.range m') (fun j => (pCoeff g j).val * 3 ^ j) + (pCoeff g m').val * 3 ^ m' := by
        rw [List.range_succ, sumList_append]; simp [sumList]
      rw [hsplit]
      have hcm : (pCoeff g m').val < 3 := (pCoeff g m').isLt
      have hpow_pos : 0 < 3 ^ m' := Nat.pow_pos (by decide)
      have hmul : (pCoeff g m').val * 3 ^ m' ≤ 2 * 3 ^ m' := Nat.mul_le_mul_right _ (by omega)
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      intro i hi
      by_cases him : i = m'
      · subst him
        rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt hcm]
      · have hilt : i < m' := by omega
        have hpow_i : 0 < 3 ^ i := Nat.pow_pos (by decide)
        have hmul_pow : 3 ^ m' = 3 ^ i * (3 * 3 ^ (m' - i - 1)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        rw [hmul_pow, show (pCoeff g m').val * (3 ^ i * (3 * 3 ^ (m' - i - 1))) =
            ((pCoeff g m').val * 3 ^ (m' - i - 1) * 3) * 3 ^ i by ac_rfl,
            Nat.add_mul_div_right _ _ hpow_i, Nat.add_mul_mod_self_right]
        exact hdig i hilt
  obtain ⟨hx_lt, hx_dig⟩ := hcode k
  refine ⟨x, hx_lt, ?_⟩
  intro i
  unfold monicOfNat
  by_cases hik : i < k
  · have hrhs : pCoeff ((List.range k).map (fun i => (⟨(x / 3 ^ i) % 3, Nat.mod_lt _ (by decide)⟩ : F3)) ++ [f3One]) i =
        ⟨(x / 3 ^ i) % 3, Nat.mod_lt _ (by decide)⟩ := by
      unfold pCoeff
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
      simp [hik]
    rw [hrhs]; apply Fin.ext; exact (hx_dig i hik).symm
  · by_cases heq : i = k
    · subst heq
      have hrhs : pCoeff ((List.range k).map (fun i => (⟨(x / 3 ^ i) % 3, Nat.mod_lt _ (by decide)⟩ : F3)) ++ [f3One]) k = f3One := by
        unfold pCoeff
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
        simp
      rw [hrhs]; exact hmonic
    · have hge : g.length ≤ i := by omega
      rw [pCoeff_ge_len g i hge, pCoeff_ge_len _ i (by simp; omega)]

/-- Decidable irreducibility checker for monic degree-`d` polynomials over `F_3`:
    checks `f.length == d + 1`, leading coeff `1`, and no monic divisor of degree `1..d/2`. -/
def checkRangeBool (n : Nat) (p : Nat → Bool) : Bool :=
  (List.range n).all p

def isIrred3 (f : Poly3) (d : Nat) : Bool :=
  (f.length == d + 1) &&
  (pCoeff f d == f3One) &&
  (List.range (d / 2)).all (fun k0 =>
    let k := k0 + 1
    (List.range (3 ^ k)).all (fun x => !(pRem f (monicOfNat k x)).isEmpty))

/-- **UNIVERSAL FIELD INVERSE THEOREM** (zero inverse tables!):
    For ANY `f` passing `isIrred3 f d = true` and ANY nonzero `g` of length `≤ d`,
    there exists `h` of length `≤ d` such that `g * h ≡ 1 (mod f)`. -/
theorem irred3_inv (f : Poly3) (d : Nat) (hd : 1 ≤ d) (hf : isIrred3 f d = true)
    (g : Poly3) (hg_ne : pTrimAux g ≠ []) (hg_len : (pTrimAux g).length ≤ d) :
    ∃ h : Poly3, h.length ≤ d ∧ pEquiv (pRem (pMul g h) f) [f3One] := by
  simp only [isIrred3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨⟨hflen, hflc⟩, hnodiv⟩ := hf
  have hf_tr : pTrimAux f = f := by
    have hnd : f ≠ [] := by intro h; rw [h] at hflen; simp at hflen
    have h1 : pEquiv (pTrimAux f) f := pTrimAux_equiv f
    have hlen_le := pTrimAux_len_le f
    have hlen_ge : d + 1 ≤ (pTrimAux f).length := by
      apply Classical.byContradiction; intro hlt
      have hz := pCoeff_ge_len (pTrimAux f) d (by omega)
      have h1d := h1 d; rw [hz, hflc] at h1d; exact (by decide : f3Zero ≠ f3One) h1d
    have hlen_eq : (pTrimAux f).length = f.length := by omega
    apply List.ext_getElem hlen_eq
    intro i hi1 hi2
    have := h1 i; unfold pCoeff at this
    simpa [List.getD_eq_getElem?_getD, hi1, hi2] using this
  have hf_ne : pTrimAux f ≠ [] := by rw [hf_tr]; intro h; rw [h] at hflen; simp at hflen
  obtain ⟨hgd_tr, hgd_bez, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := pExtGcdFuel_spec d f (pTrimAux g) (by rwa [pTrimAux_idem])
  let s := (pExtGcdFuel d f (pTrimAux g)).1
  let t := (pExtGcdFuel d f (pTrimAux g)).2.1
  let gd := (pExtGcdFuel d f (pTrimAux g)).2.2
  have hgd_ne : gd ≠ [] := by
    intro hnil
    have hz : pEquiv f [] := fun k => by have h1 := hq1 k; change pCoeff f k = pCoeff (pMul q1 gd) k at h1; rw [h1, hnil, pMul_nil_right, pCoeff_nil]
    exact hf_ne ((pTrimAux_eq_nil_iff f).mpr hz)
  -- Trim q1 and q2 to compare lengths!
  have hq1_tr : pEquiv f (pMul (pTrimAux q1) gd) := pEquiv_trans hq1 (pEquiv_pMul_congr (pEquiv_symm (pTrimAux_equiv q1)) (pEquiv_refl gd))
  have hq2_tr : pEquiv (pTrimAux g) (pMul (pTrimAux q2) gd) := pEquiv_trans hq2 (pEquiv_pMul_congr (pEquiv_symm (pTrimAux_equiv q2)) (pEquiv_refl gd))
  have hq1_ne : pTrimAux q1 ≠ [] := by
    intro hnil; have hz : pEquiv f [] := fun k => by rw [hq1_tr k, hnil, pMul_nil_left, pCoeff_nil]
    exact hf_ne ((pTrimAux_eq_nil_iff f).mpr hz)
  have hq2_ne : pTrimAux q2 ≠ [] := by
    intro hnil; have hz : pEquiv (pTrimAux g) [] := fun k => by rw [hq2_tr k, hnil, pMul_nil_left, pCoeff_nil]
    exact hg_ne ((pTrimAux_idem g) ▸ (pTrimAux_eq_nil_iff _).mpr hz)
  have htr_id := pTrimAux_idem
  have hmul_tr : ∀ x y, pMul x y = pTrimAux (pMul x y) := by
    intro x y; unfold pMul; split
    · rfl
    · exact (htr_id _).symm
  have hlen1 := pEquiv_len_eq hf_tr.symm (hmul_tr _ _) hq1_tr
  rw [pMul_len_trimmed hq1_ne hgd_ne (htr_id q1).symm hgd_tr] at hlen1
  have hlen2 := pEquiv_len_eq (htr_id g).symm (hmul_tr _ _) hq2_tr
  rw [pMul_len_trimmed hq2_ne hgd_ne (htr_id q2).symm hgd_tr] at hlen2
  have hgd_pos : 0 < gd.length := len_pos_of_ne_nil hgd_ne
  have hq1_pos : 0 < (pTrimAux q1).length := len_pos_of_ne_nil hq1_ne
  have hq2_pos : 0 < (pTrimAux q2).length := len_pos_of_ne_nil hq2_ne
  -- Helper: any trimmed divisor dv of f with 1 ≤ dv.length - 1 ≤ d / 2 contradicts hnodiv!
  have hno_small_div : ∀ (dv qv : Poly3), dv = pTrimAux dv → dv ≠ [] →
      pEquiv f (pMul qv dv) → 2 ≤ dv.length → dv.length - 1 ≤ d / 2 → False := by
    intro dv qv hdv_tr hdv_ne hdiv hdv_ge2 hdv_le
    let c := pCoeff dv (dv.length - 1)
    have hcnz : c ≠ f3Zero := by
      have := pTrimAux_last_nz dv (hdv_tr ▸ hdv_ne); rwa [← hdv_tr] at this
    let dvM := pScale c dv
    have hdvM_tr : dvM = pTrimAux dvM := (htr_id _).symm
    have hdvM_len : dvM.length = dv.length := by
      have hne_top : pCoeff dvM (dv.length - 1) ≠ f3Zero := by
        rw [pCoeff_pScale, f3Mul_self_eq_one c hcnz]; decide
      have hle : dvM.length ≤ dv.length := Nat.le_trans (pTrimAux_len_le _) (by simp)
      have hge : dv.length ≤ dvM.length := by
        apply Classical.byContradiction; intro hlt; exact hne_top (pCoeff_ge_len dvM _ (by omega))
      omega
    have hdvM_monic : pCoeff dvM (dvM.length - 1) = f3One := by
      rw [hdvM_len, pCoeff_pScale]; exact f3Mul_self_eq_one c hcnz
    obtain ⟨x, hx_lt, hx_eq⟩ := monicOfNat_exists dvM (by omega) hdvM_monic
    rw [hdvM_len] at hx_lt hx_eq
    have hrem_nz := hnodiv (dv.length - 2) (List.mem_range.mpr (by omega)) x (List.mem_range.mpr (by simpa [show dv.length - 2 + 1 = dv.length - 1 by omega] using hx_lt))
    have hmx_tr : pTrimAux (monicOfNat (dv.length - 1) x) ≠ [] := by
      intro hnil
      have h1 : pCoeff dvM (dv.length - 1) = pCoeff (monicOfNat (dv.length - 1) x) (dv.length - 1) := hx_eq (dv.length - 1)
      have h2 : pCoeff (monicOfNat (dv.length - 1) x) (dv.length - 1) = f3Zero := by
        rw [← pTrimAux_equiv, hnil]; rfl
      have h3 : pCoeff dvM (dv.length - 1) = f3One := by
        rw [pCoeff_pScale]; exact f3Mul_self_eq_one c hcnz
      exact (by decide : f3One ≠ f3Zero) (h3.symm.trans (h1.trans h2))
    have hdm := pDivMod_spec f (monicOfNat (dv.length - 1) x) hmx_tr
    obtain ⟨hf_dm, hr_tr, hr_lt⟩ := hdm
    -- Show r = [] because monicOfNat divides f!
    let rem := pRem f (monicOfNat (dv.length - 1) x)
    let quo := (pDivMod f (monicOfNat (dv.length - 1) x)).1
    have hrem_eq : pEquiv rem (pMul (pAdd (pScale c qv) (pScale f3Two quo)) (monicOfNat (dv.length - 1) x)) := by
      -- f = qv * dv = (c * qv) * (c * dv) = (c * qv) * mx, and f = quo * mx + rem => rem = (c*qv - quo)*mx
      have hdiv2 : pEquiv f (pMul (pScale c qv) (monicOfNat (dv.length - 1) x)) := by
        intro k
        rw [hdiv k, pEquiv_pMul_congr (pEquiv_refl _) (pEquiv_symm hx_eq) k]
        rw [pCoeff_pMul, pCoeff_pMul]; apply sumF3_congr; intro i _
        rw [pCoeff_pScale, pCoeff_pScale, f3Mul_assoc, ← f3Mul_assoc c, f3Mul_comm c (pCoeff qv i),
            f3Mul_assoc, ← f3Mul_assoc c c, f3Mul_self_eq_one c hcnz, f3Mul_one_left]
      intro k
      have h1 := hdiv2 k; have h2 := hf_dm k; rw [pCoeff_pAdd] at h2
      have h3 : pCoeff rem k = f3Add (pCoeff (pMul (pScale c qv) (monicOfNat (dv.length - 1) x)) k)
          (f3Mul f3Two (pCoeff (pMul quo (monicOfNat (dv.length - 1) x)) k)) := f3_rearr_3 (h1.symm.trans h2)
      rw [h3, pMul_add_right _ _ _ k, pCoeff_pAdd]
      congr 1; rw [pMul_pScale_left, pCoeff_pScale]
    by_cases hrem_nil : rem = []
    · have : rem.isEmpty = true := by simp [hrem_nil]
      change (pRem f (monicOfNat (dv.length - 2 + 1) x)).isEmpty = false at hrem_nz
      have heq_len : dv.length - 2 + 1 = dv.length - 1 := by omega
      rw [heq_len] at hrem_nz; exact absurd this (by rw [hrem_nz]; decide)
    · -- rem ≠ [] contradicts rem.length < (pTrimAux mx).length!
      let diffQ := pTrimAux (pAdd (pScale c qv) (pScale f3Two quo))
      have hdiff_ne : diffQ ≠ [] := by
        intro hnil
        have hz : pEquiv rem [] := fun k => by
          have hrk := hrem_eq k; rw [pEquiv_pMul_congr (pEquiv_symm (pTrimAux_equiv _)) (pEquiv_refl _) k] at hrk; change pCoeff rem k = pCoeff (pMul diffQ _) k at hrk; rw [hrk, hnil, pMul_nil_left, pCoeff_nil]
        exact hrem_nil (hr_tr.trans ((pTrimAux_eq_nil_iff rem).mpr hz))
      have hrem_eq2 : pEquiv rem (pMul diffQ (pTrimAux (monicOfNat (dv.length - 1) x))) :=
        pEquiv_trans hrem_eq (pEquiv_pMul_congr (pEquiv_symm (pTrimAux_equiv _)) (pEquiv_symm (pTrimAux_equiv _)))
      have hrl := pEquiv_len_eq hr_tr (hmul_tr _ _) hrem_eq2
      rw [pMul_len_trimmed hdiff_ne hmx_tr (htr_id _).symm (htr_id _).symm] at hrl
      have hdp : 0 < diffQ.length := len_pos_of_ne_nil hdiff_ne
      omega
  -- Now prove gd.length = 1!
  have hgd_len1 : gd.length = 1 := by
    apply Classical.byContradiction; intro hne1
    have hgd_ge2 : 2 ≤ gd.length := by omega
    have hgd_le_d : gd.length ≤ d := by omega
    by_cases hhalf : gd.length - 1 ≤ d / 2
    · exact hno_small_div gd (pTrimAux q1) hgd_tr hgd_ne hq1_tr hgd_ge2 hhalf
    · have hq1_le : (pTrimAux q1).length - 1 ≤ d / 2 := by omega
      have hq1_ge2 : 2 ≤ (pTrimAux q1).length := by omega
      exact hno_small_div (pTrimAux q1) gd (htr_id q1).symm hq1_ne
        (pEquiv_trans hq1_tr (pMul_comm _ _)) hq1_ge2 hq1_le
  -- gd = [c0] with c0 ≠ 0 -> scale Bézout by c0 (c0 * c0 = 1)!
  let c0 := pCoeff gd 0
  have hc0_nz : c0 ≠ f3Zero := by
    have := pTrimAux_last_nz gd (hgd_tr ▸ hgd_ne); rw [← hgd_tr, hgd_len1] at this; exact this
  have hgd_const : pEquiv (pScale c0 gd) [f3One] := by
    intro k; rw [pCoeff_pScale]
    cases k with
    | zero => change f3Mul c0 c0 = f3One; exact f3Mul_self_eq_one c0 hc0_nz
    | succ k' => rw [pCoeff_ge_len gd (k' + 1) (by omega), f3Mul_zero_right]; rfl
  let h_raw := pScale c0 t
  let h := pRem h_raw f
  have hdm_h := pDivMod_spec h_raw f hf_ne
  obtain ⟨hh_eq, hh_tr, hh_lt⟩ := hdm_h
  refine ⟨h, by dsimp only [h, pRem]; rw [hf_tr, hflen] at hh_lt; omega, ?_⟩
  -- Show pRem (pMul g h) f ~ [f3One]!
  have hgh_mod : ∃ Q, pEquiv (pMul g h) (pAdd (pMul Q f) [f3One]) := by
    -- c0 * gd = c0 * s * f + c0 * t * (pTrimAux g) ~ [1]
    -- and h_raw = qh * f + h => g * h = g * h_raw - g * qh * f = [1] - (c0*s + g*qh)*f!
    let qh := (pDivMod h_raw f).1
    refine ⟨pScale f3Two (pAdd (pScale c0 s) (pMul g qh)), ?_⟩
    intro k
    have hbez := hgd_bez k
    have hsc_bez : pCoeff (pScale c0 gd) k =
        f3Add (pCoeff (pMul (pScale c0 s) f) k) (pCoeff (pMul g h_raw) k) := by
      rw [pCoeff_pScale, hbez, pCoeff_pAdd, f3Mul_add_left]
      congr 1
      · rw [pCoeff_pMul, pCoeff_pMul, sumF3_mul_left]; apply sumF3_congr; intro i _
        rw [pCoeff_pScale, f3Mul_assoc]
      · rw [pMul_comm g h_raw k, pCoeff_pMul, pCoeff_pMul, sumF3_mul_left]
        apply sumF3_congr; intro i _
        rw [pCoeff_pScale, pTrimAux_equiv, f3Mul_assoc]
    have h1 := (hgd_const k).symm.trans hsc_bez
    -- g * h_raw = g * (qh * f) + g * h
    have h2 : pCoeff (pMul g h_raw) k =
        f3Add (pCoeff (pMul (pMul g qh) f) k) (pCoeff (pMul g h) k) := by
      have := pEquiv_trans (pEquiv_pMul_congr (pEquiv_refl g) hh_eq)
        (pEquiv_trans (pMul_add_left g (pMul qh f) h)
          (pEquiv_pAdd_congr (pEquiv_symm (pMul_assoc g qh f)) (pEquiv_refl _)))
      rw [← pCoeff_pAdd]; exact this k
    rw [h2, ← f3Add_assoc] at h1
    have h3 : pCoeff (pMul (pScale f3Two (pAdd (pScale c0 s) (pMul g qh))) f) k =
        f3Neg (f3Add (pCoeff (pMul (pScale c0 s) f) k) (pCoeff (pMul (pMul g qh) f) k)) := by
      rw [← f3Mul_two_eq_neg, ← pCoeff_pAdd, ← pMul_add_right _ _ f k, pCoeff_pMul, pCoeff_pMul, sumF3_mul_left]
      apply sumF3_congr; intro i _; rw [pCoeff_pScale, f3Mul_assoc]
    rw [pCoeff_pAdd, h3, h1, f3Add_comm (f3Neg _), f3Add_assoc, f3Add_comm (pCoeff (pMul g h) k),
        ← f3Add_assoc, f3Add_neg_self, f3Add_zero_left]
  obtain ⟨Q, hQ⟩ := hgh_mod
  have hdm_gh := pDivMod_spec (pMul g h) f hf_ne
  obtain ⟨hgh_dm, hrem_tr, hrem_lt⟩ := hdm_gh
  let R := pRem (pMul g h) f
  let Q2 := (pDivMod (pMul g h) f).1
  -- (R - [1]) = (Q - Q2) * f and deg(R - [1]) < d = deg(f) => R = [1]!
  let diffR := pAdd R (pScale f3Two [f3One])
  let diffQ := pTrimAux (pAdd Q (pScale f3Two Q2))
  have hdiff_eq : pEquiv diffR (pMul diffQ f) := by
    intro k
    have h1 := hQ k; have h2 := hgh_dm k; rw [pCoeff_pAdd] at h1 h2
    have h3 : pCoeff diffR k = f3Add (pCoeff (pMul Q f) k) (f3Mul f3Two (pCoeff (pMul Q2 f) k)) := by
      rw [pCoeff_pAdd, pCoeff_pScale, f3Mul_two_eq_neg]
      have h4 : f3Add (pCoeff (pMul Q2 f) k) (pCoeff R k) = f3Add (pCoeff (pMul Q f) k) (pCoeff [f3One] k) :=
        h2.symm.trans h1
      -- Rearrange over F3
      exact f3_rearr_4 h4
    rw [h3, pEquiv_pMul_congr (pTrimAux_equiv _) (pEquiv_refl f) k, pMul_add_right _ _ f k, pCoeff_pAdd]
    congr 1; rw [pCoeff_pMul, pCoeff_pMul, sumF3_mul_left]; apply sumF3_congr; intro i _
    rw [pCoeff_pScale, f3Mul_assoc]
  have hdiffQ_nil : diffQ = [] := by
    apply Classical.byContradiction; intro hne
    have hdl : diffR.length ≤ d := by
      have hle : (pAddRaw R (pScale f3Two [f3One])).length ≤ max R.length (pScale f3Two [f3One]).length := by
        have : ∀ a b, (pAddRaw a b).length ≤ max a.length b.length := by
          intro a; induction a with
          | nil => intro b; simp [pAddRaw]
          | cons x xs iha =>
            intro b; cases b with
            | nil => simp [pAddRaw]
            | cons y ys => simp only [pAddRaw, List.length_cons]; have := iha ys; omega
        exact this _ _
      have h1 : diffR.length ≤ max R.length (pScale f3Two [f3One]).length :=
        Nat.le_trans (pTrimAux_len_le _) hle
      have h2 : (pScale f3Two [f3One]).length ≤ 1 := Nat.le_trans (pTrimAux_len_le _) (by simp)
      have hRl : R.length < d + 1 := by dsimp only [R, pRem]; rwa [hf_tr, hflen] at hrem_lt
      omega
    have heq_l := pEquiv_len_eq (htr_id _).symm (hmul_tr _ _) hdiff_eq
    rw [pMul_len_trimmed hne (hf_tr ▸ hf_ne) (htr_id _).symm hf_tr.symm, hflen] at heq_l
    have hpos : 0 < diffQ.length := len_pos_of_ne_nil hne
    change diffR.length = diffQ.length + (d + 1) - 1 at heq_l; omega
  intro k
  have hk := hdiff_eq k
  rw [hdiffQ_nil, pMul_nil_left, pCoeff_nil] at hk
  have hz : pCoeff diffR k = f3Zero := hk
  rw [pCoeff_pAdd, pCoeff_pScale, f3Mul_two_eq_neg] at hz
  exact f3_eq_of_add_neg _ _ hz

/-! ### 3. Generic Modular Projection `projModF3` and Rank-`d` Hankel Lemma -/

def vecToPoly {m : Nat} (v : Fin m → F3) : Poly3 :=
  (List.finRange m).map v

theorem pCoeff_vecToPoly {m : Nat} (v : Fin m → F3) (k : Nat) :
    pCoeff (vecToPoly v) k = if hk : k < m then v ⟨k, hk⟩ else f3Zero := by
  unfold vecToPoly pCoeff
  by_cases hk : k < m
  · simp [List.getD_eq_getElem?_getD, hk]
  · simp [List.getD_eq_getElem?_getD, hk]

def polyToVec (d : Nat) (p : Poly3) : Fin d → F3 :=
  fun i => pCoeff p i.val

def projModF3 {m : Nat} (f : Poly3) (d : Nat) (v : Fin m → F3) : Fin d → F3 :=
  polyToVec d (pRem (vecToPoly v) f)

theorem projModF3_add {m d : Nat} (f : Poly3) (hf_tr : pTrimAux f = f) (hflen : f.length = d + 1)
    (v1 v2 : Fin m → F3) :
    projModF3 f d (fun k => f3Add (v1 k) (v2 k)) =
    fun i => f3Add (projModF3 f d v1 i) (projModF3 f d v2 i) := by
  have hf_ne : pTrimAux f ≠ [] := by rw [hf_tr]; intro h; rw [h] at hflen; simp at hflen
  have h1 := pDivMod_spec (vecToPoly v1) f hf_ne
  have h2 := pDivMod_spec (vecToPoly v2) f hf_ne
  have h12 := pDivMod_spec (vecToPoly (fun k => f3Add (v1 k) (v2 k))) f hf_ne
  let r1 := pRem (vecToPoly v1) f; let r2 := pRem (vecToPoly v2) f
  let r12 := pRem (vecToPoly (fun k => f3Add (v1 k) (v2 k))) f
  let q1 := (pDivMod (vecToPoly v1) f).1; let q2 := (pDivMod (vecToPoly v2) f).1
  let q12 := (pDivMod (vecToPoly (fun k => f3Add (v1 k) (v2 k))) f).1
  -- (r12 - (r1 + r2)) is a multiple of f of length <= d < d+1 -> 0!
  have hsum_v : pEquiv (vecToPoly (fun k => f3Add (v1 k) (v2 k))) (pAdd (vecToPoly v1) (vecToPoly v2)) := by
    intro k; rw [pCoeff_pAdd, pCoeff_vecToPoly, pCoeff_vecToPoly, pCoeff_vecToPoly]
    split <;> simp [f3Add_zero_left]
  let diffR := pAdd r12 (pScale f3Two (pAdd r1 r2))
  let diffQ := pTrimAux (pAdd (pAdd q1 q2) (pScale f3Two q12))
  have hdiff : pEquiv diffR (pMul diffQ f) := by
    intro k
    have ea := h1.1 k; have eb := h2.1 k; have ec := h12.1 k; have es := hsum_v k
    rw [pCoeff_pAdd] at ea eb ec es
    have hq : pCoeff (pMul diffQ f) k =
        f3Add (f3Add (pCoeff (pMul q1 f) k) (pCoeff (pMul q2 f) k)) (f3Mul f3Two (pCoeff (pMul q12 f) k)) := by
      rw [pEquiv_pMul_congr (pTrimAux_equiv _) (pEquiv_refl f) k,
          pMul_add_right _ _ f k, pCoeff_pAdd, pMul_add_right q1 q2 f k, pCoeff_pAdd]
      congr 1; rw [pCoeff_pMul, pCoeff_pMul, sumF3_mul_left]; apply sumF3_congr; intro i _
      rw [pCoeff_pScale, f3Mul_assoc]
    rw [hq, pCoeff_pAdd, pCoeff_pScale, pCoeff_pAdd]
    rw [ea, eb] at es; rw [ec] at es
    have hrearr : ∀ a1 b1 a2 b2 a3 b3 : F3,
        f3Add a3 b3 = f3Add (f3Add a1 b1) (f3Add a2 b2) →
        f3Add b3 (f3Mul f3Two (f3Add b1 b2)) = f3Add (f3Add a1 a2) (f3Mul f3Two a3) := by
      intro a1 b1 a2 b2 a3 b3 h
      -- b3 - (b1 + b2) = (a1 + a2) - a3 iff a3 + b3 = (a1 + b1) + (a2 + b2)
      have h1 : f3Add (f3Add a3 b3) (f3Neg (f3Add (f3Add b1 b2) a3)) =
                f3Add (f3Add (f3Add a1 b1) (f3Add a2 b2)) (f3Neg (f3Add (f3Add b1 b2) a3)) := by rw [h]
      have hL : f3Add (f3Add a3 b3) (f3Neg (f3Add (f3Add b1 b2) a3)) = f3Add b3 (f3Mul f3Two (f3Add b1 b2)) := by
        rw [f3Mul_two_eq_neg, f3Neg_add, f3Add_comm a3 b3, f3Add_assoc, f3Add_comm a3, f3Add_assoc,
            f3Add_comm (f3Neg (f3Add b1 b2)), f3Add_comm (f3Neg a3) a3, f3Add_neg_self, f3Add_zero_left]
      have hR : f3Add (f3Add (f3Add a1 b1) (f3Add a2 b2)) (f3Neg (f3Add (f3Add b1 b2) a3)) =
                f3Add (f3Add a1 a2) (f3Mul f3Two a3) := by
        have hswap : f3Add (f3Add a1 b1) (f3Add a2 b2) = f3Add (f3Add a1 a2) (f3Add b1 b2) := by
          rw [f3Add_assoc, ← f3Add_assoc b1 a2 b2, f3Add_comm b1 a2, f3Add_assoc a2 b1 b2, ← f3Add_assoc]
        rw [hswap, f3Mul_two_eq_neg, f3Neg_add, f3Add_assoc, ← f3Add_assoc (f3Add b1 b2), f3Add_neg_self, f3Add_zero_left]
      rw [← hL, ← hR]; exact h1
    exact hrearr _ _ _ _ _ _ es
  have htr_id := pTrimAux_idem
  have hdiffQ_nil : diffQ = [] := by
    apply Classical.byContradiction; intro hne
    have hmax : ∀ a b : Poly3, (pAddRaw a b).length ≤ max a.length b.length := by
      intro a; induction a with
      | nil => intro b; simp [pAddRaw]
      | cons x xs ih => intro b; cases b with | nil => simp [pAddRaw] | cons y ys => simp only [pAddRaw, List.length_cons]; have := ih ys; omega
    have hr1l : r1.length ≤ d := by have := h1.2.2; dsimp only [r1, pRem]; rw [hf_tr, hflen] at this; omega
    have hr2l : r2.length ≤ d := by have := h2.2.2; dsimp only [r2, pRem]; rw [hf_tr, hflen] at this; omega
    have hr12l : r12.length ≤ d := by have := h12.2.2; dsimp only [r12, pRem]; rw [hf_tr, hflen] at this; omega
    have hdl : diffR.length ≤ d := by
      have h1' : (pAdd r1 r2).length ≤ d := Nat.le_trans (pTrimAux_len_le _) (Nat.le_trans (hmax _ _) (by omega))
      have h2' : (pScale f3Two (pAdd r1 r2)).length ≤ d := Nat.le_trans (pTrimAux_len_le _) (by simp; omega)
      exact Nat.le_trans (pTrimAux_len_le _) (Nat.le_trans (hmax _ _) (by omega))
    have hmul_tr : pMul diffQ f = pTrimAux (pMul diffQ f) := by
      unfold pMul; split
      · rfl
      · exact (htr_id _).symm
    have heq_l := pEquiv_len_eq (htr_id _).symm hmul_tr hdiff
    rw [pMul_len_trimmed hne (hf_tr ▸ hf_ne) (htr_id _).symm hf_tr.symm, hflen] at heq_l
    have hpos := len_pos_of_ne_nil hne; change diffR.length = diffQ.length + (d + 1) - 1 at heq_l; omega
  funext i
  have hk := hdiff i.val
  rw [hdiffQ_nil, pMul_nil_left, pCoeff_nil] at hk
  have hz : pCoeff diffR i.val = f3Zero := hk
  rw [pCoeff_pAdd, pCoeff_pScale, pCoeff_pAdd, f3Mul_two_eq_neg] at hz
  exact f3_eq_of_add_neg _ _ hz

theorem projModF3_scale {m d : Nat} (f : Poly3) (hf_tr : pTrimAux f = f) (hflen : f.length = d + 1)
    (c : F3) (v : Fin m → F3) :
    projModF3 f d (fun k => f3Mul c (v k)) = fun i => f3Mul c (projModF3 f d v i) := by
  rcases f3_eq_zero_or_one_or_two c with rfl | rfl | rfl
  · funext i
    simp only [f3Mul_zero_left]
    have hvz : pEquiv (vecToPoly (fun _ : Fin m => f3Zero)) [] := fun k => by
      rw [pCoeff_vecToPoly]; split <;> rfl
    have hf_ne : pTrimAux f ≠ [] := by rw [hf_tr]; intro h; rw [h] at hflen; simp at hflen
    have hdm := pDivMod_spec (vecToPoly (fun _ : Fin m => f3Zero)) f hf_ne
    -- pRem of zero poly is zero
    let r0 := pRem (vecToPoly (fun _ : Fin m => f3Zero)) f
    let q0 := (pDivMod (vecToPoly (fun _ : Fin m => f3Zero)) f).1
    have htr_id := pTrimAux_idem
    have hq_nil : pTrimAux q0 = [] := by
      apply Classical.byContradiction; intro hne
      have heq : pEquiv r0 (pMul (pScale f3Two (pTrimAux q0)) f) := fun k => by
        have h1 := (hvz k).symm.trans (hdm.1 k); rw [pCoeff_pAdd] at h1
        have h2 : pCoeff r0 k = f3Mul f3Two (pCoeff (pMul q0 f) k) := f3_sub_eq_neg_mul h1.symm
        rw [h2, pCoeff_pMul, pCoeff_pMul, sumF3_mul_left]; apply sumF3_congr; intro j _
        rw [pCoeff_pScale, pTrimAux_equiv, f3Mul_assoc]
      have hsc_ne : pScale f3Two (pTrimAux q0) ≠ [] := by
        intro hnil
        have h1 : pEquiv (pTrimAux q0) [] := fun k => by
          have hk : pCoeff (pScale f3Two (pTrimAux q0)) k = f3Zero := by rw [hnil]; rfl
          rw [pCoeff_pScale] at hk
          have h2z : ∀ x : F3, f3Mul f3Two x = f3Zero → x = f3Zero := by decide
          exact h2z _ hk
        exact hne ((htr_id q0) ▸ (pTrimAux_eq_nil_iff _).mpr h1)
      have hmul_tr : pMul (pScale f3Two (pTrimAux q0)) f = pTrimAux (pMul (pScale f3Two (pTrimAux q0)) f) := by
        unfold pMul; split
        · rfl
        · exact (htr_id _).symm
      have heql := pEquiv_len_eq hdm.2.1 hmul_tr heq
      rw [pMul_len_trimmed hsc_ne (hf_tr ▸ hf_ne) (htr_id _).symm hf_tr.symm, hflen] at heql
      have hpos := len_pos_of_ne_nil hsc_ne
      have hlt : r0.length < d + 1 := by dsimp only [r0, pRem]; have := hdm.2.2; rwa [hf_tr, hflen] at this
      change r0.length = (pScale f3Two (pTrimAux q0)).length + (d + 1) - 1 at heql; omega
    have hr_z : pCoeff r0 i.val = f3Zero := by
      have h1 := (hvz i.val).symm.trans (hdm.1 i.val); rw [pCoeff_pAdd] at h1
      have hq0 : pCoeff (pMul q0 f) i.val = f3Zero := by
        rw [pEquiv_pMul_congr (pEquiv_symm (pTrimAux_equiv q0)) (pEquiv_refl f) i.val, hq_nil, pMul_nil_left, pCoeff_nil]
      rw [hq0, f3Add_zero_left] at h1; exact h1.symm
    exact hr_z
  · funext i; simp [f3Mul_one_left]
  · have h2 : (fun k => f3Mul f3Two (v k)) = (fun k => f3Add (v k) (v k)) := by
      funext k; exact (by decide : ∀ x : F3, f3Mul f3Two x = f3Add x x) (v k)
    have h2' : (fun i => f3Mul f3Two (projModF3 f d v i)) =
        (fun i => f3Add (projModF3 f d v i) (projModF3 f d v i)) := by
      funext i; exact (by decide : ∀ x : F3, f3Mul f3Two x = f3Add x x) (projModF3 f d v i)
    rw [h2, h2', projModF3_add f hf_tr hflen]

theorem projModF3_sum {α : Type} {m d : Nat} (f : Poly3) (hf_tr : pTrimAux f = f) (hflen : f.length = d + 1)
    (l : List α) (g : α → Fin m → F3) (i : Fin d) :
    projModF3 f d (fun k => sumF3 l (fun x => g x k)) i = sumF3 l (fun x => projModF3 f d (g x) i) := by
  induction l with
  | nil =>
    have h0 := projModF3_scale f hf_tr hflen f3Zero (fun _ : Fin m => f3Zero)
    have h0' := congrFun h0 i
    change projModF3 f d (fun _ => f3Zero) i = f3Zero
    simpa [f3Mul_zero_left] using h0'
  | cons a xs ih =>
    have ha := projModF3_add f hf_tr hflen (g a) (fun k => sumF3 xs (fun x => g x k))
    have ha' := congrFun ha i
    simpa [sumF3, ih] using ha'

theorem vecToPoly_slice_PolyFullF3 {n : Nat} (hn : 1 ≤ n) (a b : Fin n → F3) :
    pEquiv (vecToPoly (sliceF3 (PolyFullF3 n) a b)) (pMul (vecToPoly a) (vecToPoly b)) := by
  intro k
  rw [pCoeff_vecToPoly, pCoeff_pMul]
  by_cases hk : k < 2 * n - 1
  · simp only [hk, ↓reduceDIte]
    unfold sliceF3
    have hpf : ∀ (i j : Fin n), PolyFullF3 n i j ⟨k, hk⟩ = if i.val + j.val = k then f3One else f3Zero := fun i j => by
      unfold PolyFullF3; split <;> rfl
    simp only [hpf]
    have hinner : ∀ i : Fin n,
        sumF3 (List.finRange n) (fun j => f3Mul (f3Mul (a i) (b j)) (if i.val + j.val = k then f3One else f3Zero)) =
        if h : i.val ≤ k ∧ k - i.val < n then f3Mul (a i) (b ⟨k - i.val, h.2⟩) else f3Zero := by
      intro i
      by_cases h : i.val ≤ k ∧ k - i.val < n
      · simp only [h]
        let j0 : Fin n := ⟨k - i.val, h.2⟩
        rw [sumF3_finRange_singleton j0]
        · simp [j0, show i.val + (k - i.val) = k by omega, f3Mul_one_right]
        · intro j hne
          have : i.val + j.val ≠ k := fun he => hne (Fin.ext (by simp [j0]; omega))
          simp [this, f3Mul_zero_right]
      · simp only [h, ↓reduceDIte]
        rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
        intro j _
        have : i.val + j.val ≠ k := by omega
        simp [this, f3Mul_zero_right]
    simp only [hinner]
    -- Compare sum over Fin n with sum over List.range (k+1)
    have hfin_range : ∀ (m : Nat) (F : Nat → F3),
        sumF3 (List.finRange m) (fun i => F i.val) = sumF3 (List.range m) F := by
      intro m; induction m with
      | zero => intro F; rfl
      | succ m' ih =>
        intro F
        rw [List.finRange_succ, sumF3, List.range_succ_eq_map, sumF3]
        congr 1
        have hm1 : ∀ (ls : List (Fin m')) (G : Fin (m' + 1) → F3),
            sumF3 (ls.map Fin.succ) G = sumF3 ls (fun i => G i.succ) := by
          intro ls G; induction ls with | nil => rfl | cons x xs ihl => simp [sumF3, ihl]
        have hm2 : ∀ (ls : List Nat) (G : Nat → F3),
            sumF3 (ls.map (· + 1)) G = sumF3 ls (fun i => G (i + 1)) := by
          intro ls G; induction ls with | nil => rfl | cons x xs ihl => simp [sumF3, ihl]
        rw [hm1, hm2]; exact ih (fun i => F (i + 1))
    let F : Nat → F3 := fun i =>
      if h : i < n ∧ i ≤ k ∧ k - i < n then f3Mul (a ⟨i, h.1⟩) (b ⟨k - i, h.2.2⟩) else f3Zero
    have hL : sumF3 (List.finRange n) (fun i => if h : i.val ≤ k ∧ k - i.val < n then f3Mul (a i) (b ⟨k - i.val, h.2⟩) else f3Zero) =
        sumF3 (List.range n) F := by
      rw [← hfin_range n F]; apply sumF3_congr; intro i _
      simp only [F, i.isLt, true_and]
    have hR : sumF3 (List.range (k + 1)) (fun i => f3Mul (pCoeff (vecToPoly a) i) (pCoeff (vecToPoly b) (k - i))) =
        sumF3 (List.range (k + 1)) F := by
      apply sumF3_congr; intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
      rw [pCoeff_vecToPoly, pCoeff_vecToPoly]
      by_cases h1 : i < n <;> by_cases h2 : k - i < n <;> simp [F, h1, h2, hik, f3Mul_zero_left, f3Mul_zero_right]
    rw [hL, hR]
    by_cases hnk : n ≤ k + 1
    · symm; apply sumF3_range_zero_above n (k + 1) hnk F; intro i hi; simp [F, show ¬ i < n by omega]
    · apply sumF3_range_zero_above (k + 1) n (by omega) F; intro i hi; simp [F, show ¬ i ≤ k by omega]
  · simp only [hk, ↓reduceDIte]
    symm; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro i _
    rw [pCoeff_vecToPoly, pCoeff_vecToPoly]
    by_cases h1 : i < n
    · have h2 : ¬ (k - i < n) := by omega
      simp [h1, h2, f3Mul_zero_right]
    · simp [h1, f3Mul_zero_left]

theorem projModF3_slice_f_zero {n : Nat} (hn : 2 ≤ n) (f : Poly3) (hf_tr : pTrimAux f = f)
    (hflen : f.length = n) (b : Fin n → F3) (q : Fin (n - 1)) :
    projModF3 f (n - 1) (sliceF3 (PolyFullF3 n) (polyToVec n f) b) q = f3Zero := by
  have hf_ne : pTrimAux f ≠ [] := by rw [hf_tr]; intro h; rw [h] at hflen; simp at hflen; omega
  have hvp : pEquiv (vecToPoly (polyToVec n f)) f := by
    intro k; rw [pCoeff_vecToPoly]; by_cases hk : k < n
    · simp [hk, polyToVec]
    · simp [hk, pCoeff_ge_len f k (by omega)]
  have hdiv : pEquiv (vecToPoly (sliceF3 (PolyFullF3 n) (polyToVec n f) b)) (pMul (vecToPoly b) f) :=
    pEquiv_trans (vecToPoly_slice_PolyFullF3 (by omega) _ b)
      (pEquiv_trans (pEquiv_pMul_congr hvp (pEquiv_refl _)) (pMul_comm f _))
  have hdm := pDivMod_spec (vecToPoly (sliceF3 (PolyFullF3 n) (polyToVec n f) b)) f hf_ne
  let R := pRem (vecToPoly (sliceF3 (PolyFullF3 n) (polyToVec n f) b)) f
  let Q := (pDivMod (vecToPoly (sliceF3 (PolyFullF3 n) (polyToVec n f) b)) f).1
  -- R = (vecToPoly b - Q) * f, deg R < n - 1 => R = []!
  let diffQ := pTrimAux (pAdd (vecToPoly b) (pScale f3Two Q))
  have hReq : pEquiv R (pMul diffQ f) := by
    intro k
    have h1 := (hdiv k).symm.trans (hdm.1 k); rw [pCoeff_pAdd] at h1
    have h2 : pCoeff R k = f3Add (pCoeff (pMul (vecToPoly b) f) k) (f3Mul f3Two (pCoeff (pMul Q f) k)) := f3_rearr_3 h1
    rw [h2, pEquiv_pMul_congr (pTrimAux_equiv _) (pEquiv_refl f) k, pMul_add_right _ _ f k, pCoeff_pAdd]
    congr 1; rw [pCoeff_pMul, pCoeff_pMul, sumF3_mul_left]; apply sumF3_congr; intro i _
    rw [pCoeff_pScale, f3Mul_assoc]
  have htr_id := pTrimAux_idem
  have hnil : diffQ = [] := by
    apply Classical.byContradiction; intro hne
    have hmul_tr : pMul diffQ f = pTrimAux (pMul diffQ f) := by
      unfold pMul; split
      · rfl
      · exact (htr_id _).symm
    have hl := pEquiv_len_eq hdm.2.1 hmul_tr hReq
    rw [pMul_len_trimmed hne (hf_tr ▸ hf_ne) (htr_id _).symm hf_tr.symm, hflen] at hl
    have hpos := len_pos_of_ne_nil hne
    have hlt := hdm.2.2; rw [hf_tr, hflen] at hlt; omega
  have hRz := hReq q.val; rw [hnil, pMul_nil_left, pCoeff_nil] at hRz
  exact hRz

/-- Modular Hankel full-rank weight bound: for ANY monic irreducible `f` of degree `d = n - 1`
    and ANY nonzero functional `ell : Fin d → F3` vanishing on `projModF3 f d (w t)` for all `t ∉ Min`,
    at least `d` terms in `Min` must have `dotF3 (projModF3 f d (w t)) ell ≠ 0`! -/
theorem mod_irred_weight_ge_d {n r : Nat} (hn : 2 ≤ n)
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w)
    (f : Poly3) (hf : isIrred3 f (n - 1) = true)
    (inMin : Fin r → Bool) (ell : Fin (n - 1) → F3) (hell : ∃ k, ell k ≠ f3Zero)
    (hvanish : ∀ t : Fin r, inMin t = false → dotF3 (projModF3 f (n - 1) (w t)) ell = f3Zero) :
    n - 1 ≤ (((List.finRange r).filter inMin).filter (fun t => dotF3 (projModF3 f (n - 1) (w t)) ell != f3Zero)).length := by
  let d := n - 1
  have hd : 1 ≤ d := by omega
  have hf_parts := hf
  simp only [isIrred3, Bool.and_eq_true, beq_iff_eq] at hf_parts
  have hflen : f.length = d + 1 := hf_parts.1.1
  have hflc : pCoeff f d = f3One := hf_parts.1.2
  have hf_tr : pTrimAux f = f := by
    have h1 := pTrimAux_equiv f
    have hle := pTrimAux_len_le f
    have hge : d + 1 ≤ (pTrimAux f).length := by
      apply Classical.byContradiction; intro hlt
      have hz := pCoeff_ge_len (pTrimAux f) d (by omega)
      have := h1 d; rw [hz, hflc] at this; exact (by decide : f3Zero ≠ f3One) this
    apply List.ext_getElem (by omega)
    intro i hi1 hi2; have := h1 i; unfold pCoeff at this
    simpa [List.getD_eq_getElem?_getD, hi1, hi2] using this
  have hf_ne : pTrimAux f ≠ [] := by rw [hf_tr]; intro h0; rw [h0] at hflen; simp at hflen
  -- Build d x d Hankel matrix Y l j = dotF3 (projModF3 f d (slice x^l x^j)) ell
  let emb : Fin d → Fin n → F3 := fun l i => if i.val = l.val then f3One else f3Zero
  let S := ((List.finRange r).filter inMin).filter (fun t => dotF3 (projModF3 f d (w t)) ell != f3Zero)
  let ws : Fin r → Fin d → F3 := fun t j => f3Mul (dotF3 (v t) (emb j)) (dotF3 (projModF3 f d (w t)) ell)
  let N : Fin d → Fin r → F3 := fun l t => dotF3 (u t) (emb l)
  let Y : Fin d → Fin d → F3 := fun l j => dotF3 (projModF3 f d (sliceF3 (PolyFullF3 n) (emb l) (emb j))) ell
  refine rank_le_F3 S ws N Y ?_ ?_
  · intro l j
    simp only [Y, ws, N]
    have hsc : sliceF3 (PolyFullF3 n) (emb l) (emb j) =
        fun k => sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (dotF3 (u t) (emb l)) (dotF3 (v t) (emb j))) (w t k)) := by
      funext k; exact sliceF3_scheme h (emb l) (emb j) k
    rw [hsc]
    unfold dotF3
    have hp : ∀ q : Fin d, projModF3 f d (fun k => sumF3 (List.finRange r)
        (fun t => f3Mul (f3Mul (dotF3 (u t) (emb l)) (dotF3 (v t) (emb j))) (w t k))) q =
        sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (dotF3 (u t) (emb l)) (dotF3 (v t) (emb j))) (projModF3 f d (w t) q)) := by
      intro q
      rw [projModF3_sum f hf_tr hflen]
      apply sumF3_congr; intro t _
      exact congrFun (projModF3_scale f hf_tr hflen _ (w t)) q
    change sumF3 (List.finRange d) (fun q => f3Mul (projModF3 f d (fun k => sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (dotF3 (u t) (emb l)) (dotF3 (v t) (emb j))) (w t k))) q) (ell q)) = _
    rw [sumF3_congr (fun q _ => by rw [hp q])]
    have hstep : ∀ q : Fin d,
        f3Mul (sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (dotF3 (u t) (emb l)) (dotF3 (v t) (emb j))) (projModF3 f d (w t) q))) (ell q) =
        sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (dotF3 (u t) (emb l)) (dotF3 (v t) (emb j))) (f3Mul (projModF3 f d (w t) q) (ell q))) := by
      intro q; rw [sumF3_mul_right]; apply sumF3_congr; intro t _; exact f3Mul_assoc _ _ _
    rw [sumF3_congr (fun q _ => hstep q)]
    rw [sumF3_comm]
    have hterm : ∀ t : Fin r,
        sumF3 (List.finRange d) (fun q => f3Mul (f3Mul (dotF3 (u t) (emb l)) (dotF3 (v t) (emb j))) (f3Mul (projModF3 f d (w t) q) (ell q))) =
        f3Mul (dotF3 (u t) (emb l)) (f3Mul (dotF3 (v t) (emb j)) (dotF3 (projModF3 f d (w t)) ell)) := by
      intro t; rw [← sumF3_mul_left]; unfold dotF3; exact f3Mul_assoc _ _ _
    rw [sumF3_congr (fun t _ => hterm t)]
    -- Filter to S = (finRange r).filter inMin |>.filter (dot != 0)
    rw [sumF3_filter_nz (List.finRange r) inMin _ (fun t _ hf0 => by rw [hvanish t hf0, f3Mul_zero_right, f3Mul_zero_right])]
    rw [sumF3_filter_nz ((List.finRange r).filter inMin) (fun t => dotF3 (projModF3 f d (w t)) ell != f3Zero) _
      (fun t _ hf0 => by rw [f3_eq_zero_of_bne_false _ hf0, f3Mul_zero_right, f3Mul_zero_right])]; rfl
  · -- Linear independence of rows of Y via irred3_inv!
    intro c ⟨l0, hl0⟩
    let a_vec : Fin n → F3 := fun i => if hi : i.val < d then c ⟨i.val, hi⟩ else f3Zero
    let a_poly : Poly3 := vecToPoly c
    have ha_ne : pTrimAux a_poly ≠ [] := by
      intro hnil
      have hz := (pTrimAux_eq_nil_iff a_poly).mp hnil l0.val
      rw [pCoeff_vecToPoly] at hz; simp [l0.isLt] at hz; exact hl0 hz
    have ha_len : (pTrimAux a_poly).length ≤ d := Nat.le_trans (pTrimAux_len_le _) (by simp [a_poly, vecToPoly, d])
    obtain ⟨h_poly, hh_len, hh_inv⟩ := irred3_inv f d hd hf a_poly ha_ne ha_len
    obtain ⟨k0, hk0⟩ := hell
    -- Let b_poly = pRem (pMul h_poly (pShift k0.val [f3One])) f (length <= d)
    let b_poly := pRem (pMul h_poly (pShift k0.val [f3One])) f
    have hdm_b := pDivMod_spec (pMul h_poly (pShift k0.val [f3One])) f hf_ne
    have hb_len : b_poly.length ≤ d := by dsimp only [b_poly, pRem]; have := hdm_b.2.2; rw [hf_tr, hflen] at this; omega
    let b_vec : Fin d → F3 := polyToVec d b_poly
    -- Compute sum_j b_vec j * (sum_l c l * Y l j) = ell k0 ≠ 0!
    -- Therefore some j has sum_l c l * Y l j ≠ 0!
    apply Classical.byContradiction; intro hno
    have hall0 : ∀ j : Fin d, sumF3 (List.finRange d) (fun l => f3Mul (c l) (Y l j)) = f3Zero := by
      intro j; apply Classical.byContradiction; intro hne; exact hno ⟨j, hne⟩
    have hsum0 : sumF3 (List.finRange d) (fun j => f3Mul (b_vec j)
        (sumF3 (List.finRange d) (fun l => f3Mul (c l) (Y l j)))) = f3Zero := by
      rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro j _; rw [hall0 j, f3Mul_zero_right]
    -- Show LHS = dotF3 (projModF3 f d (slice a_vec b_n)) ell = ell k0!
    let b_n : Fin n → F3 := fun i => if hi : i.val < d then b_vec ⟨i.val, hi⟩ else f3Zero
    have hbilin : sumF3 (List.finRange d) (fun j => f3Mul (b_vec j)
        (sumF3 (List.finRange d) (fun l => f3Mul (c l) (Y l j)))) =
        dotF3 (projModF3 f d (sliceF3 (PolyFullF3 n) a_vec b_n)) ell := by
      have h1 : ∀ l j : Fin d, f3Mul (b_vec j) (f3Mul (c l) (Y l j)) =
          dotF3 (fun q => f3Mul (f3Mul (c l) (b_vec j)) (projModF3 f d (sliceF3 (PolyFullF3 n) (emb l) (emb j)) q)) ell := by
        intro l j; dsimp only [Y]; rw [← f3Mul_assoc, f3Mul_comm (b_vec j) (c l), dotF3_scale_left]
      have h2 : sumF3 (List.finRange d) (fun j => f3Mul (b_vec j) (sumF3 (List.finRange d) (fun l => f3Mul (c l) (Y l j)))) =
          dotF3 (fun q => sumF3 (List.finRange d) (fun j => sumF3 (List.finRange d) (fun l =>
            f3Mul (f3Mul (c l) (b_vec j)) (projModF3 f d (sliceF3 (PolyFullF3 n) (emb l) (emb j)) q)))) ell := by
        unfold dotF3
        have hstep1 : ∀ j : Fin d, f3Mul (b_vec j) (sumF3 (List.finRange d) (fun l => f3Mul (c l) (Y l j))) =
            sumF3 (List.finRange d) (fun l => f3Mul (b_vec j) (f3Mul (c l) (Y l j))) :=
          fun j => sumF3_mul_left _ _ _
        simp only [hstep1, h1]
        unfold dotF3
        have hswap1 : ∀ j : Fin d,
            sumF3 (List.finRange d) (fun l => sumF3 (List.finRange d) (fun q =>
              f3Mul (f3Mul (f3Mul (c l) (b_vec j)) (projModF3 f d (sliceF3 (PolyFullF3 n) (emb l) (emb j)) q)) (ell q))) =
            sumF3 (List.finRange d) (fun q => sumF3 (List.finRange d) (fun l =>
              f3Mul (f3Mul (f3Mul (c l) (b_vec j)) (projModF3 f d (sliceF3 (PolyFullF3 n) (emb l) (emb j)) q)) (ell q))) :=
          fun j => sumF3_comm _ _ _
        rw [sumF3_congr (fun j _ => hswap1 j), sumF3_comm]
        apply sumF3_congr; intro q _
        rw [sumF3_mul_right]
        apply sumF3_congr; intro j _
        exact (sumF3_mul_right _ _ _).symm
      rw [h2]; congr 1; funext q
      have hsc_sum : sliceF3 (PolyFullF3 n) a_vec b_n =
          fun k => sumF3 (List.finRange d) (fun j => sumF3 (List.finRange d) (fun l =>
            f3Mul (f3Mul (c l) (b_vec j)) (sliceF3 (PolyFullF3 n) (emb l) (emb j) k))) := by
        funext k; unfold sliceF3
        -- For fixed k, both sides equal sum_{l < d, j < d} c l * b_vec j * T(l, j, k)!
        have hL1 : ∀ i : Fin n, sumF3 (List.finRange n) (fun j => f3Mul (f3Mul (a_vec i) (b_n j)) (PolyFullF3 n i j k)) =
            if hi : i.val < d then sumF3 (List.finRange d) (fun j => f3Mul (f3Mul (c ⟨i.val, hi⟩) (b_vec j)) (PolyFullF3 n i ⟨j.val, by omega⟩ k)) else f3Zero := by
          intro i
          by_cases hi : i.val < d
          · simp only [hi, ↓reduceDIte]
            -- Split finRange n at d (n = d + 1): last term has b_n ⟨d, _⟩ = 0!
            have hd_add : d + 1 = n := by dsimp only [d]; omega
            have hfr : List.finRange n = (List.finRange d).map (fun j => ⟨j.val, by omega⟩) ++ [⟨d, by omega⟩] := by
              apply List.ext_getElem
              · simp; omega
              · intro idx h1 h2
                have hidx : idx < n := by simpa using h1
                apply Fin.ext
                by_cases hid : idx < d
                · rw [List.getElem_append_left (by simp; omega)]; simp
                · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_map, List.length_finRange]; have h0 : idx - d = 0 := by omega
                  simp only [h0, List.getElem_cons_zero, List.getElem_finRange, Fin.val_cast, Fin.val_mk]; omega
            rw [hfr, sumF3_append]
            have hlast : sumF3 [⟨d, by omega⟩] (fun j => f3Mul (f3Mul (a_vec i) (b_n j)) (PolyFullF3 n i j k)) = f3Zero := by
              rw [sumF3_singleton]; dsimp only [b_n]; simp [Nat.lt_irrefl, f3Mul_zero_right, f3Mul_zero_left]
            rw [hlast, f3Add_zero_right]
            have hm : ∀ (ls : List (Fin d)) (G : Fin n → F3),
                sumF3 (ls.map (fun j => (⟨j.val, by omega⟩ : Fin n))) G = sumF3 ls (fun j => G ⟨j.val, by omega⟩) := by
              intro ls G; induction ls with | nil => rfl | cons x xs ih => simp [sumF3, ih]
            rw [hm]; apply sumF3_congr; intro j _; simp [a_vec, b_n, hi, j.isLt]
          · simp only [hi, ↓reduceDIte]
            rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
            intro j _; simp [a_vec, hi, f3Mul_zero_left]
        rw [sumF3_congr (fun i _ => hL1 i)]
        have hd_add : d + 1 = n := by dsimp only [d]; omega
        have hfr : List.finRange n = (List.finRange d).map (fun l => ⟨l.val, by omega⟩) ++ [⟨d, by omega⟩] := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            have hidx : idx < n := by simpa using h1
            apply Fin.ext
            by_cases hid : idx < d
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_map, List.length_finRange]; have h0 : idx - d = 0 := by omega
              simp only [h0, List.getElem_cons_zero, List.getElem_finRange, Fin.val_cast, Fin.val_mk]; omega
        rw [hfr, sumF3_append]
        have hlast : sumF3 [⟨d, by omega⟩] (fun i : Fin n => if hi : i.val < d then sumF3 (List.finRange d) (fun j => f3Mul (f3Mul (c ⟨i.val, hi⟩) (b_vec j)) (PolyFullF3 n i ⟨j.val, by omega⟩ k)) else f3Zero) = f3Zero := by
          rw [sumF3_singleton]; simp [Nat.lt_irrefl]
        rw [hlast, f3Add_zero_right]
        have hm : ∀ (ls : List (Fin d)) (G : Fin n → F3),
            sumF3 (ls.map (fun l => (⟨l.val, by omega⟩ : Fin n))) G = sumF3 ls (fun l => G ⟨l.val, by omega⟩) := by
          intro ls G; induction ls with | nil => rfl | cons x xs ih => simp [sumF3, ih]
        rw [hm, sumF3_comm]
        apply sumF3_congr; intro l _
        simp only [l.isLt, ↓reduceDIte]
        apply sumF3_congr; intro j _
        have hemb : sliceF3 (PolyFullF3 n) (emb l) (emb j) k = PolyFullF3 n ⟨l.val, by omega⟩ ⟨j.val, by omega⟩ k := by
          unfold sliceF3
          rw [sumF3_finRange_singleton ⟨l.val, by omega⟩]
          · rw [sumF3_finRange_singleton ⟨j.val, by omega⟩]
            · simp [emb, f3Mul_one_left]
            · intro j' hne; have : j'.val ≠ j.val := fun e => hne (Fin.ext e)
              simp [emb, this, f3Mul_zero_right, f3Mul_zero_left]
          · intro i' hne; have : i'.val ≠ l.val := fun e => hne (Fin.ext e)
            rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
            intro j' _; simp [emb, this, f3Mul_zero_left]
        rw [← hfr]; change _ = f3Mul (f3Mul (c l) (b_vec j)) (sliceF3 (PolyFullF3 n) (emb l) (emb j) k); rw [hemb]
      rw [hsc_sum, projModF3_sum f hf_tr hflen]
      apply sumF3_congr; intro j _
      rw [projModF3_sum f hf_tr hflen]
      apply sumF3_congr; intro l _
      exact (congrFun (projModF3_scale f hf_tr hflen _ _) q).symm
    -- Finally prove projModF3 f d (slice a_vec b_n) = e_{k0}!
    have hproj_ek0 : projModF3 f d (sliceF3 (PolyFullF3 n) a_vec b_n) =
        fun q => if q = k0 then f3One else f3Zero := by
      have ha_eq : pEquiv (vecToPoly a_vec) a_poly := fun k => by
        rw [pCoeff_vecToPoly, pCoeff_vecToPoly]
        by_cases h1 : k < d
        · have hk2 : k < n := by dsimp only [d] at h1; omega
          have h1' : k < n - 1 := h1
          simp only [hk2, h1, h1', ↓reduceDIte, a_vec]
        · by_cases h2 : k < n
          · have h1' : ¬ k < n - 1 := h1
            simp only [h1, h1', h2, ↓reduceDIte, a_vec]
          · have h1' : ¬ k < n - 1 := h1
            simp only [h1', h2, ↓reduceDIte]
      have hb_eq : pEquiv (vecToPoly b_n) b_poly := fun k => by
        rw [pCoeff_vecToPoly]
        by_cases h1 : k < d
        · have hk2 : k < n := by dsimp only [d] at h1; omega
          simp only [hk2, h1, ↓reduceDIte, b_n, b_vec, polyToVec]
        · rw [pCoeff_ge_len b_poly k (by omega)]; by_cases h2 : k < n <;> simp [b_n, h1, h2]
      -- a_poly * b_poly ≡ a_poly * h_poly * x^k0 ≡ 1 * x^k0 = x^k0 (mod f)!
      have hdm_gh := pDivMod_spec (pMul a_poly h_poly) f hf_ne
      let q_ah := (pDivMod (pMul a_poly h_poly) f).1
      let q_b := (pDivMod (pMul h_poly (pShift k0.val [f3One])) f).1
      have hmod_ek0 : ∃ Q, pEquiv (vecToPoly (sliceF3 (PolyFullF3 n) a_vec b_n))
          (pAdd (pMul Q f) (pShift k0.val [f3One])) := by
        -- a*b = a*(h*x^k0 - q_b*f) = (a*h)*x^k0 - a*q_b*f = (q_ah*f + 1)*x^k0 - a*q_b*f
        --     = (q_ah*x^k0 - a*q_b)*f + x^k0!
        refine ⟨pAdd (pMul q_ah (pShift k0.val [f3One])) (pScale f3Two (pMul a_poly q_b)), ?_⟩
        intro k
        have hs1 := vecToPoly_slice_PolyFullF3 (by omega) a_vec b_n k
        rw [pEquiv_pMul_congr ha_eq hb_eq k] at hs1
        -- Express b_poly = h*x^k0 - q_b*f
        have hb_sub : pEquiv b_poly (pAdd (pMul h_poly (pShift k0.val [f3One])) (pScale f3Two (pMul q_b f))) := fun m => by
          have hm := hdm_b.1 m; rw [pCoeff_pAdd] at hm
          rw [pCoeff_pAdd, pCoeff_pScale]; exact f3_rearr_3 hm
        have hah_sub : pEquiv (pMul a_poly h_poly) (pAdd (pMul q_ah f) [f3One]) :=
          pEquiv_trans hdm_gh.1 (pEquiv_pAdd_congr (pEquiv_refl _) hh_inv)
        have hchain : pEquiv (pMul a_poly b_poly)
            (pAdd (pMul (pAdd (pMul q_ah (pShift k0.val [f3One])) (pScale f3Two (pMul a_poly q_b))) f)
                  (pShift k0.val [f3One])) := by
          intro m
          have hstep1 := pEquiv_pMul_congr (pEquiv_refl a_poly) hb_sub m
          rw [pMul_add_left a_poly _ _ m, pCoeff_pAdd] at hstep1
          have hstep2 : pCoeff (pMul a_poly (pMul h_poly (pShift k0.val [f3One]))) m =
              f3Add (pCoeff (pMul (pMul q_ah (pShift k0.val [f3One])) f) m) (pCoeff (pShift k0.val [f3One]) m) := by
            rw [← pMul_assoc a_poly h_poly _ m,
                pEquiv_pMul_congr hah_sub (pEquiv_refl _) m,
                pMul_add_right _ _ _ m, pCoeff_pAdd,
                pMul_comm [f3One] _ m, pMul_one_right _ m,
                pMul_assoc q_ah f _ m, pEquiv_pMul_congr (pEquiv_refl q_ah) (pMul_comm f _) m,
                ← pMul_assoc q_ah _ f m]
          have hstep3 : pCoeff (pMul a_poly (pScale f3Two (pMul q_b f))) m =
              pCoeff (pMul (pScale f3Two (pMul a_poly q_b)) f) m := by
            rw [pMul_pScale_right f3Two a_poly (pMul q_b f) m,
                pMul_pScale_left f3Two (pMul a_poly q_b) f m,
                pCoeff_pScale, pCoeff_pScale, pMul_assoc a_poly q_b f m]
          rw [hstep1, hstep2, hstep3, pCoeff_pAdd, pMul_add_right _ _ f m, pCoeff_pAdd]
          rw [f3Add_assoc, f3Add_comm (pCoeff (pShift k0.val [f3One]) m), ← f3Add_assoc]
        exact hs1.trans (hchain k)
      obtain ⟨Q, hQ⟩ := hmod_ek0
      have hdm_s := pDivMod_spec (vecToPoly (sliceF3 (PolyFullF3 n) a_vec b_n)) f hf_ne
      let R := pRem (vecToPoly (sliceF3 (PolyFullF3 n) a_vec b_n)) f
      let Q2 := (pDivMod (vecToPoly (sliceF3 (PolyFullF3 n) a_vec b_n)) f).1
      let diffR := pAdd R (pScale f3Two (pShift k0.val [f3One]))
      let diffQ := pTrimAux (pAdd Q (pScale f3Two Q2))
      have hdiff_eq : pEquiv diffR (pMul diffQ f) := by
        intro k
        have h1 := hQ k; have h2 := hdm_s.1 k; rw [pCoeff_pAdd] at h1 h2
        have h3 : pCoeff diffR k = f3Add (pCoeff (pMul Q f) k) (f3Mul f3Two (pCoeff (pMul Q2 f) k)) := by
          rw [pCoeff_pAdd, pCoeff_pScale, f3Mul_two_eq_neg]
          have h4 := h2.symm.trans h1
          exact f3_rearr_4 h4
        rw [h3, pEquiv_pMul_congr (pTrimAux_equiv _) (pEquiv_refl f) k, pMul_add_right _ _ f k, pCoeff_pAdd]
        congr 1; rw [pCoeff_pMul, pCoeff_pMul, sumF3_mul_left]; apply sumF3_congr; intro i _
        rw [pCoeff_pScale, f3Mul_assoc]
      have htr_id := pTrimAux_idem
      have hdiffQ_nil : diffQ = [] := by
        apply Classical.byContradiction; intro hne
        have hmax : ∀ a b : Poly3, (pAddRaw a b).length ≤ max a.length b.length := by
          intro a; induction a with
          | nil => intro b; simp [pAddRaw]
          | cons x xs ih => intro b; cases b with | nil => simp [pAddRaw] | cons y ys => simp only [pAddRaw, List.length_cons]; have := ih ys; omega
        have hRl : R.length ≤ d := by dsimp only [R, pRem]; have := hdm_s.2.2; rw [hf_tr, hflen] at this; omega
        have hshl : (pScale f3Two (pShift k0.val [f3One])).length ≤ d := by
          have h1 : (pShift k0.val [f3One]).length ≤ k0.val + 1 := Nat.le_trans (pTrimAux_len_le _) (by simp)
          have h2 : (pScale f3Two (pShift k0.val [f3One])).length ≤ (pShift k0.val [f3One]).length :=
            Nat.le_trans (pTrimAux_len_le _) (by simp)
          omega
        have hdl : diffR.length ≤ d := Nat.le_trans (pTrimAux_len_le _) (Nat.le_trans (hmax _ _) (by omega))
        have hmul_tr : pMul diffQ f = pTrimAux (pMul diffQ f) := by
          unfold pMul; split
          · rfl
          · exact (htr_id _).symm
        have heq_l := pEquiv_len_eq (htr_id _).symm hmul_tr hdiff_eq
        rw [pMul_len_trimmed hne (hf_tr ▸ hf_ne) (htr_id _).symm hf_tr.symm, hflen] at heq_l
        have hpos := len_pos_of_ne_nil hne; change diffR.length = diffQ.length + (d + 1) - 1 at heq_l; omega
      funext q
      have hk := hdiff_eq q.val
      rw [hdiffQ_nil, pMul_nil_left, pCoeff_nil] at hk
      have hz : pCoeff diffR q.val = f3Zero := hk
      rw [pCoeff_pAdd, pCoeff_pScale, f3Mul_two_eq_neg] at hz
      have hRq := f3_eq_of_add_neg _ _ hz
      change pCoeff R q.val = _
      rw [hRq, pCoeff_pShift]
      by_cases hq : q = k0
      · subst hq; simp [pCoeff]
      · by_cases hle : k0.val ≤ q.val
        · have hgt : 1 ≤ q.val - k0.val := by have : q.val ≠ k0.val := fun e => hq (Fin.ext e); omega
          simp [hq, hle, pCoeff_ge_len [f3One] (q.val - k0.val) (by simp; omega)]
        · simp [hq, hle]
    rw [hbilin, hproj_ek0] at hsum0
    have hdot_k0 : dotF3 (fun q => if q = k0 then f3One else f3Zero) ell = ell k0 := by
      unfold dotF3
      rw [sumF3_finRange_singleton k0]
      · simp [f3Mul_one_left]
      · intro q hne; simp [hne, f3Mul_zero_left]
    rw [hdot_k0] at hsum0
    exact hk0 hsum0

/-! ### 4. Generic RREF Pivot Basis, Rank-Nullity `n + m ≤ s`, Singleton, and Ternary Plotkin -/

/-- Reduced Row Echelon Form (RREF) basis in `F_3^d`:
    each entry `(p, v)` satisfies `v p = 1` and `v' p = 0` for all other entries `(p', v')`. -/
structure PivBasis (d : Nat) where
  rows : List (Fin d × (Fin d → F3))
  nodup_pivs : (rows.map Prod.fst).Nodup
  piv_one : ∀ e ∈ rows, e.2 e.1 = f3One
  piv_zero : ∀ e1 ∈ rows, ∀ e2 ∈ rows, e1.1 ≠ e2.1 → e2.2 e1.1 = f3Zero

def reduceByPiv {d : Nat} (B : PivBasis d) (w : Fin d → F3) : Fin d → F3 :=
  fun j => f3Add (w j) (f3Neg (sumF3 B.rows (fun e => f3Mul (w e.1) (e.2 j))))

theorem reduceByPiv_at_piv {d : Nat} (B : PivBasis d) (w : Fin d → F3) (e0 : Fin d × (Fin d → F3)) (he0 : e0 ∈ B.rows) :
    reduceByPiv B w e0.1 = f3Zero := by
  unfold reduceByPiv
  have hsum : sumF3 B.rows (fun e => f3Mul (w e.1) (e.2 e0.1)) = w e0.1 := by
    have hgen : ∀ (ls : List (Fin d × (Fin d → F3))), (ls.map Prod.fst).Nodup → e0 ∈ ls →
        (∀ e ∈ ls, e.1 = e0.1 → e.2 e0.1 = f3One) →
        (∀ e ∈ ls, e.1 ≠ e0.1 → e.2 e0.1 = f3Zero) →
        sumF3 ls (fun e => f3Mul (w e.1) (e.2 e0.1)) = w e0.1 := by
      intro ls hnd hmem h1 h0
      induction ls with
      | nil => cases hmem
      | cons a xs ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [sumF3]
        by_cases ha : a.1 = e0.1
        · rw [ha, h1 a (by simp) ha, f3Mul_one_right]
          have hr : sumF3 xs (fun e => f3Mul (w e.1) (e.2 e0.1)) = f3Zero := by
            rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
            intro e he
            have hne : e.1 ≠ e0.1 := fun h => hnd.1 (ha ▸ h ▸ List.mem_map_of_mem he)
            rw [h0 e (by simp [he]) hne, f3Mul_zero_right]
          rw [hr, f3Add_zero_right]
        · have hmem' : e0 ∈ xs := by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact absurd rfl ha
            · exact h
          rw [h0 a (by simp) ha, f3Mul_zero_right, f3Add_zero_left]
          exact ih hnd.2 hmem' (fun e he => h1 e (by simp [he])) (fun e he => h0 e (by simp [he]))
    exact hgen B.rows B.nodup_pivs he0
      (fun e he heq => heq ▸ B.piv_one e he)
      (fun e he hne => B.piv_zero e0 he0 e he hne.symm)
  rw [hsum, f3Add_neg_self]

def insertPiv {d : Nat} (B : PivBasis d) (w : Fin d → F3) : PivBasis d :=
  let r := reduceByPiv B w
  match hfind : (List.finRange d).find? (fun j => r j != f3Zero) with
  | none => B
  | some p0 =>
    let v0 : Fin d → F3 := fun j => f3Mul (r p0) (r j)
    let rows' := B.rows.map (fun e => (e.1, fun j => f3Add (e.2 j) (f3Neg (f3Mul (e.2 p0) (v0 j)))))
    { rows := (p0, v0) :: rows'
      nodup_pivs := by
        have hr_nz : r p0 ≠ f3Zero := by
          have := List.find?_some hfind; intro hz; simp [hz] at this
        have hp0_not_mem : p0 ∉ B.rows.map Prod.fst := by
          intro hmem
          obtain ⟨e, he, hep⟩ := List.mem_map.mp hmem
          exact hr_nz (hep ▸ reduceByPiv_at_piv B w e he)
        have hmap_fst : rows'.map Prod.fst = B.rows.map Prod.fst := by
          simp [rows', List.map_map, Function.comp_def]
        rw [List.map_cons, List.nodup_cons, hmap_fst]
        exact ⟨hp0_not_mem, B.nodup_pivs⟩
      piv_one := by
        have hr_nz : r p0 ≠ f3Zero := by
          have := List.find?_some hfind; intro hz; simp [hz] at this
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact f3Mul_self_eq_one (r p0) hr_nz
        · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hmem
          have hv0z : v0 e0.1 = f3Zero := by
            simp only [v0, r, reduceByPiv_at_piv B w e0 he0, f3Mul_zero_right]
          simp [hv0z, f3Mul_zero_right, f3Neg_zero, f3Add_zero_right, B.piv_one e0 he0]
      piv_zero := by
        have hr_nz : r p0 ≠ f3Zero := by
          have := List.find?_some hfind; intro hz; simp [hz] at this
        intro e1 he1 e2 he2 hne
        rcases List.mem_cons.mp he1 with rfl | h1 <;> rcases List.mem_cons.mp he2 with rfl | h2
        · exact absurd rfl hne
        · obtain ⟨e2', he2', rfl⟩ := List.mem_map.mp h2
          simp only [v0, f3Mul_self_eq_one (r p0) hr_nz, f3Mul_one_right, f3Add_neg_self]
        · obtain ⟨e1', he1', rfl⟩ := List.mem_map.mp h1
          simp only [v0, r, reduceByPiv_at_piv B w e1' he1', f3Mul_zero_right]
        · obtain ⟨e1', he1', rfl⟩ := List.mem_map.mp h1
          obtain ⟨e2', he2', rfl⟩ := List.mem_map.mp h2
          have hv0z : v0 e1'.1 = f3Zero := by
            simp only [v0, r, reduceByPiv_at_piv B w e1' he1', f3Mul_zero_right]
          simp [hv0z, f3Mul_zero_right, f3Neg_zero, f3Add_zero_right, B.piv_zero e1' he1' e2' he2' hne] }

/-- Build RREF basis for a list of vectors in `F_3^d`, tracking expressibility in both directions. -/
def inSpan {d : Nat} (vs : List (Fin d → F3)) (x : Fin d → F3) : Prop :=
  ∃ cs : Fin vs.length → F3, ∀ j : Fin d,
    x j = sumF3 (List.finRange vs.length) (fun i => f3Mul (cs i) (vs[i.val] j))

theorem inSpan_zero {d : Nat} (vs : List (Fin d → F3)) : inSpan vs (fun _ => f3Zero) :=
  ⟨fun _ => f3Zero, fun _ => by rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]; intro _ _; exact f3Mul_zero_left _⟩

theorem inSpan_add {d : Nat} {vs : List (Fin d → F3)} {x y : Fin d → F3}
    (hx : inSpan vs x) (hy : inSpan vs y) : inSpan vs (fun j => f3Add (x j) (y j)) := by
  obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
  refine ⟨fun i => f3Add (cx i) (cy i), fun j => ?_⟩
  dsimp only; rw [hcx j, hcy j, ← sumF3_add]; apply sumF3_congr; intro i _; exact (f3Mul_add_right _ _ _).symm

theorem inSpan_scale {d : Nat} {vs : List (Fin d → F3)} {x : Fin d → F3}
    (c : F3) (hx : inSpan vs x) : inSpan vs (fun j => f3Mul c (x j)) := by
  obtain ⟨cx, hcx⟩ := hx
  refine ⟨fun i => f3Mul c (cx i), fun j => ?_⟩
  dsimp only; rw [hcx j, sumF3_mul_left]; apply sumF3_congr; intro i _; exact (f3Mul_assoc _ _ _).symm

theorem inSpan_neg {d : Nat} {vs : List (Fin d → F3)} {x : Fin d → F3} (hx : inSpan vs x) :
    inSpan vs (fun j => f3Neg (x j)) := by
  have := inSpan_scale f3Two hx
  simpa [f3Mul_two_eq_neg] using this

theorem inSpan_sum {α : Type} {d : Nat} {vs : List (Fin d → F3)} (ls : List α)
    (g : α → Fin d → F3) (hg : ∀ a ∈ ls, inSpan vs (g a)) :
    inSpan vs (fun j => sumF3 ls (fun a => g a j)) := by
  induction ls with
  | nil => exact inSpan_zero vs
  | cons a xs ih =>
    exact inSpan_add (hg a (by simp)) (ih (fun b hb => hg b (by simp [hb])))

theorem inSpan_mem {d : Nat} {vs : List (Fin d → F3)} {x : Fin d → F3} (hx : x ∈ vs) :
    inSpan vs x := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
  refine ⟨fun i => if i = ⟨idx, hidx⟩ then f3One else f3Zero, fun j => ?_⟩
  rw [sumF3_finRange_singleton ⟨idx, hidx⟩]
  · simp [f3Mul_one_left]
  · intro i hne; simp [hne, f3Mul_zero_left]

theorem inSpan_trans {d : Nat} {vs1 vs2 : List (Fin d → F3)} {x : Fin d → F3}
    (hsub : ∀ v ∈ vs1, inSpan vs2 v) (hx : inSpan vs1 x) : inSpan vs2 x := by
  obtain ⟨cs, hcs⟩ := hx
  have heq : x = fun j => sumF3 (List.finRange vs1.length) (fun i => f3Mul (cs i) (vs1[i.val] j)) :=
    funext hcs
  rw [heq]
  exact inSpan_sum _ (fun i j => f3Mul (cs i) (vs1[i.val] j))
    (fun i _ => inSpan_scale (cs i) (hsub _ (List.getElem_mem i.isLt)))

theorem insertPiv_span_eq {d : Nat} (B : PivBasis d) (w : Fin d → F3) :
    (∀ e ∈ (insertPiv B w).rows, inSpan (w :: B.rows.map Prod.snd) e.2) ∧
    (inSpan ((insertPiv B w).rows.map Prod.snd) w) ∧
    (∀ e ∈ B.rows, inSpan ((insertPiv B w).rows.map Prod.snd) e.2) := by
  unfold insertPiv
  dsimp only
  split
  · next hnone =>
    have hr0 : ∀ j : Fin d, reduceByPiv B w j = f3Zero := by
      intro j
      have h1 := List.find?_eq_none.mp hnone j (List.mem_finRange j)
      exact f3_eq_zero_of_bne_false _ (by cases hb : (reduceByPiv B w j != f3Zero) <;> simp_all)
    refine ⟨fun e he => inSpan_mem (by simp [List.mem_map_of_mem he]), ?_, fun e he => inSpan_mem (List.mem_map_of_mem he)⟩
    have hw : w = fun j => sumF3 B.rows (fun e => f3Mul (w e.1) (e.2 j)) := funext (fun j => f3_eq_of_add_neg _ _ (hr0 j))
    rw [hw]
    exact inSpan_sum B.rows (fun e j => f3Mul (w e.1) (e.2 j))
      (fun e he => inSpan_scale _ (inSpan_mem (List.mem_map_of_mem he)))
  · next p0 hsome =>
    let r := reduceByPiv B w
    let v0 : Fin d → F3 := fun j => f3Mul (r p0) (r j)
    let rows' := B.rows.map (fun e => (e.1, fun j => f3Add (e.2 j) (f3Neg (f3Mul (e.2 p0) (v0 j)))))
    have hr_nz : r p0 ≠ f3Zero := by have h := List.find?_some hsome; intro hz; change reduceByPiv B w p0 = f3Zero at hz; simp [hz] at h
    have hr_in : inSpan (w :: B.rows.map Prod.snd) r := by
      exact inSpan_add (inSpan_mem (by simp)) (inSpan_neg (inSpan_sum B.rows (fun e j => f3Mul (w e.1) (e.2 j))
        (fun e he => inSpan_scale _ (inSpan_mem (by simp [List.mem_map_of_mem he])))))
    have hv0_in : inSpan (w :: B.rows.map Prod.snd) v0 := inSpan_scale (r p0) hr_in
    have hdir1 : ∀ e ∈ (p0, v0) :: rows', inSpan (w :: B.rows.map Prod.snd) e.2 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | hm
      · exact hv0_in
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hm
        exact inSpan_add (inSpan_mem (by simp [List.mem_map_of_mem he0])) (inSpan_neg (inSpan_scale _ hv0_in))
    have hv0_new : inSpan (((p0, v0) :: rows').map Prod.snd) v0 := inSpan_mem (by simp)
    have hB_new : ∀ e ∈ B.rows, inSpan (((p0, v0) :: rows').map Prod.snd) e.2 := by
      intro e he
      have hmem' : (fun j => f3Add (e.2 j) (f3Neg (f3Mul (e.2 p0) (v0 j)))) ∈ ((p0, v0) :: rows').map Prod.snd := by
        simp only [List.map_cons, List.mem_cons]; right
        exact List.mem_map.mpr ⟨(e.1, _), List.mem_map_of_mem he, rfl⟩
      have heq : e.2 = fun j => f3Add (f3Add (e.2 j) (f3Neg (f3Mul (e.2 p0) (v0 j)))) (f3Mul (e.2 p0) (v0 j)) := by
        funext j; rw [f3Add_assoc, f3Add_comm (f3Neg _), f3Add_neg_self, f3Add_zero_right]
      rw [heq]
      exact inSpan_add (inSpan_mem hmem') (inSpan_scale _ hv0_new)
    have hw_new : inSpan (((p0, v0) :: rows').map Prod.snd) w := by
      have hr_eq : r = fun j => f3Mul (r p0) (v0 j) := by
        funext j; simp only [v0, ← f3Mul_assoc, f3Mul_self_eq_one (r p0) hr_nz, f3Mul_one_left]
      have hw_eq : w = fun j => f3Add (r j) (sumF3 B.rows (fun e => f3Mul (w e.1) (e.2 j))) := by
        funext j; simp only [r, reduceByPiv, f3Add_assoc, f3Add_comm (f3Neg _), f3Add_neg_self, f3Add_zero_right]
      rw [hw_eq, hr_eq]
      exact inSpan_add (inSpan_scale (r p0) hv0_new)
        (inSpan_sum B.rows (fun e j => f3Mul (w e.1) (e.2 j)) (fun e he => inSpan_scale _ (hB_new e he)))
    exact ⟨hdir1, hw_new, hB_new⟩

def emptyPivBasis (d : Nat) : PivBasis d :=
  { rows := [], nodup_pivs := List.nodup_nil, piv_one := (fun _ h => by cases h), piv_zero := (fun _ h => by cases h) }

def buildPivBasis {d : Nat} : List (Fin d → F3) → PivBasis d
  | [] => emptyPivBasis d
  | w :: ws => insertPiv (buildPivBasis ws) w

theorem buildPivBasis_spec {d : Nat} (vs : List (Fin d → F3)) :
    (∀ e ∈ (buildPivBasis vs).rows, inSpan vs e.2) ∧
    (∀ w ∈ vs, inSpan ((buildPivBasis vs).rows.map Prod.snd) w) := by
  induction vs with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons w ws ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨ha, hb, hc⟩ := insertPiv_span_eq (buildPivBasis ws) w
    refine ⟨?_, ?_⟩
    · intro e he
      refine inSpan_trans ?_ (ha e he)
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hvm
      · exact inSpan_mem (by simp)
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hvm
        obtain ⟨cs, hcs⟩ := h1 e0 he0
        have hlen_c : (w :: ws).length = ws.length + 1 := rfl
        refine ⟨fun i => if h : i.val = 0 then f3Zero else cs ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩, fun j => ?_⟩
        rw [hcs j]; change _ = sumF3 (List.finRange (ws.length + 1)) _; rw [List.finRange_succ, sumF3]
        simp only [Fin.val_zero, ↓reduceDIte, f3Mul_zero_left, f3Add_zero_left]
        have hm : ∀ (ls : List (Fin ws.length)) (G : Fin (ws.length + 1) → F3),
            sumF3 (ls.map Fin.succ) G = sumF3 ls (fun i => G i.succ) := by
          intro ls G; induction ls with | nil => rfl | cons x xs ihl => simp [sumF3, ihl]
        rw [hm]; apply sumF3_congr; intro i _; simp
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hvs
      · exact hb
      · exact inSpan_trans (fun u hu => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu; exact hc e he) (h2 v hvs)

theorem PivBasis_len_le {d : Nat} (B : PivBasis d) : B.rows.length ≤ d := by
  have hsub : B.rows.map Prod.fst ⊆ List.finRange d := fun x _ => List.mem_finRange x
  have hle := B.nodup_pivs.length_le_of_subset hsub
  simpa using hle

/-- Explicit dual orthogonal complement `K = Im^⊥` parametrized by `c : Fin k → F3`
    where `k = d - B.rows.length` is the number of free columns! -/
def freeCols {d : Nat} (B : PivBasis d) : List (Fin d) :=
  (List.finRange d).filter (fun j => !(B.rows.map Prod.fst).contains j)

theorem freeCols_len {d : Nat} (B : PivBasis d) :
    (freeCols B).length + B.rows.length = d := by
  have hsp := length_filter_split (List.finRange d) (fun j => (B.rows.map Prod.fst).contains j)
  simp only [List.length_finRange] at hsp
  have hperm : ((List.finRange d).filter (fun j => (B.rows.map Prod.fst).contains j)).Perm (B.rows.map Prod.fst) := by
    apply List.Perm.symm
    have hsub1 : B.rows.map Prod.fst ⊆ (List.finRange d).filter (fun j => (B.rows.map Prod.fst).contains j) := by
      intro x hx; exact List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hx]⟩
    have hsub2 : (List.finRange d).filter (fun j => (B.rows.map Prod.fst).contains j) ⊆ B.rows.map Prod.fst := by
      intro x hx; simpa using (List.mem_filter.mp hx).2
    have hnd1 := B.nodup_pivs
    have hnd2 : ((List.finRange d).filter (fun j => (B.rows.map Prod.fst).contains j)).Nodup := (List.nodup_finRange d).filter (fun j => (B.rows.map Prod.fst).contains j)
    have hlen : (B.rows.map Prod.fst).length = ((List.finRange d).filter (fun j => (B.rows.map Prod.fst).contains j)).length :=
      Nat.le_antisymm (hnd1.length_le_of_subset hsub1) (hnd2.length_le_of_subset hsub2)
    exact perm_of_nodup_subset_eq_length _ _ hnd1 hnd2 hsub1 hlen
  have hl := hperm.length_eq
  simp only [List.length_map] at hl
  unfold freeCols; omega

def ellOfBasis {d : Nat} (B : PivBasis d) (c : Fin (freeCols B).length → F3) : Fin d → F3 :=
  fun j =>
    match B.rows.find? (fun e => e.1 == j) with
    | some e => f3Neg (sumF3 (List.finRange (freeCols B).length) (fun i => f3Mul (c i) (e.2 ((freeCols B)[i.val]))))
    | none =>
      match (List.finRange (freeCols B).length).find? (fun i => (freeCols B)[i.val] == j) with
      | some i => c i
      | none => f3Zero

theorem ellOfBasis_at_free {d : Nat} (B : PivBasis d) (c : Fin (freeCols B).length → F3)
    (i : Fin (freeCols B).length) :
    ellOfBasis B c ((freeCols B)[i.val]) = c i := by
  unfold ellOfBasis
  have hmem_f : (freeCols B)[i.val] ∈ freeCols B := List.getElem_mem i.isLt
  have hnot_piv : (freeCols B)[i.val] ∉ B.rows.map Prod.fst := by
    have := (List.mem_filter.mp hmem_f).2; simpa using this
  have hnone : B.rows.find? (fun e => e.1 == (freeCols B)[i.val]) = none := by
    rw [List.find?_eq_none]; intro e he; simp
    intro heq; exact hnot_piv (heq ▸ List.mem_map_of_mem he)
  rw [hnone]
  have hnd : (freeCols B).Nodup := (List.nodup_finRange d).filter _
  cases hf : (List.finRange (freeCols B).length).find? (fun i' => (freeCols B)[i'.val] == (freeCols B)[i.val]) with
  | none =>
    have := List.find?_eq_none.mp hf i (List.mem_finRange i); simp at this
  | some i' =>
    have hsome := List.find?_some hf; have heq : (freeCols B)[i'.val] = (freeCols B)[i.val] := beq_iff_eq.mp hsome
    have hi_eq : i'.val = i.val := nodup_getElem_inj hnd i'.isLt i.isLt heq
    have : i' = i := Fin.ext hi_eq
    rw [this]

theorem ellOfBasis_at_piv {d : Nat} (B : PivBasis d) (c : Fin (freeCols B).length → F3)
    (e0 : Fin d × (Fin d → F3)) (he0 : e0 ∈ B.rows) :
    ellOfBasis B c e0.1 =
    f3Neg (sumF3 (List.finRange (freeCols B).length) (fun i => f3Mul (c i) (e0.2 ((freeCols B)[i.val])))) := by
  unfold ellOfBasis
  cases hf : B.rows.find? (fun e => e.1 == e0.1) with
  | none =>
    have := List.find?_eq_none.mp hf e0 he0; simp at this
  | some e =>
    have he_mem := List.mem_of_find?_eq_some hf
    have hsome := List.find?_some hf; have he_eq : e.1 = e0.1 := beq_iff_eq.mp hsome
    have he_same : e = e0 := by
      -- Nodup of B.rows.map Prod.fst implies unique entry per pivot column
      have huniq : ∀ (ls : List (Fin d × (Fin d → F3))), (ls.map Prod.fst).Nodup →
          ∀ a ∈ ls, ∀ b ∈ ls, a.1 = b.1 → a = b := by
        intro ls hnd a ha b hb hab; induction ls with
        | nil => cases ha
        | cons x xs ih =>
          simp only [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact absurd (hab ▸ List.mem_map_of_mem hb') hnd.1
          · exact absurd (hab.symm ▸ List.mem_map_of_mem ha') hnd.1
          · exact ih hnd.2 ha' hb'
      exact huniq B.rows B.nodup_pivs e he_mem e0 he0 he_eq
    rw [he_same]

theorem ellOfBasis_orth_piv {d : Nat} (B : PivBasis d) (c : Fin (freeCols B).length → F3)
    (e0 : Fin d × (Fin d → F3)) (he0 : e0 ∈ B.rows) :
    dotF3 e0.2 (ellOfBasis B c) = f3Zero := by
  unfold dotF3
  have hsp : sumF3 (List.finRange d) (fun j => f3Mul (e0.2 j) (ellOfBasis B c j)) =
      f3Add (sumF3 ((List.finRange d).filter (fun j => (B.rows.map Prod.fst).contains j))
              (fun j => f3Mul (e0.2 j) (ellOfBasis B c j)))
            (sumF3 (freeCols B) (fun j => f3Mul (e0.2 j) (ellOfBasis B c j))) := by
    have hgen : ∀ (ls : List (Fin d)) (p : Fin d → Bool) (F : Fin d → F3),
        sumF3 ls F = f3Add (sumF3 (ls.filter p) F) (sumF3 (ls.filter (fun x => !p x)) F) := by
      intro ls p F; induction ls with
      | nil => rfl
      | cons a xs ih =>
        cases hp : p a
        · simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte, sumF3, ih]
          rw [← f3Add_assoc, f3Add_comm (F a) (sumF3 (xs.filter p) F), f3Add_assoc]
        · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sumF3, ih]
          rw [f3Add_assoc]
    exact hgen (List.finRange d) (fun j => (B.rows.map Prod.fst).contains j) _
  rw [hsp]
  -- First sum: ONLY j = e0.1 survives (all other pivot cols have e0.2 j = 0)!
  have h1 : sumF3 ((List.finRange d).filter (fun j => (B.rows.map Prod.fst).contains j))
      (fun j => f3Mul (e0.2 j) (ellOfBasis B c j)) = ellOfBasis B c e0.1 := by
    have hmem : e0.1 ∈ (List.finRange d).filter (fun j => (B.rows.map Prod.fst).contains j) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, by simp [List.mem_map_of_mem he0]⟩
    have hnd := (List.nodup_finRange d).filter (fun j => (B.rows.map Prod.fst).contains j)
    have hpick : ∀ (ls : List (Fin d)), ls.Nodup → e0.1 ∈ ls →
        (∀ j ∈ ls, j ≠ e0.1 → e0.2 j = f3Zero) →
        sumF3 ls (fun j => f3Mul (e0.2 j) (ellOfBasis B c j)) = ellOfBasis B c e0.1 := by
      intro ls hnd' hm hz; induction ls with
      | nil => cases hm
      | cons a xs ih =>
        rw [List.nodup_cons] at hnd'; simp only [sumF3]
        by_cases ha : a = e0.1
        · subst ha
          have hr : sumF3 xs (fun j => f3Mul (e0.2 j) (ellOfBasis B c j)) = f3Zero := by
            rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
            intro j hj; rw [hz j (by simp [hj]) (fun h => hnd'.1 (h ▸ hj)), f3Mul_zero_left]
          rw [B.piv_one e0 he0, f3Mul_one_left, hr, f3Add_zero_right]
        · have hm' : e0.1 ∈ xs := by rcases List.mem_cons.mp hm with rfl | h; exact absurd rfl ha; exact h
          rw [hz a (by simp) ha, f3Mul_zero_left, f3Add_zero_left]
          exact ih hnd'.2 hm' (fun j hj => hz j (by simp [hj]))
    apply hpick _ hnd hmem
    intro j hj hne
    have hjp : j ∈ B.rows.map Prod.fst := by simpa using (List.mem_filter.mp hj).2
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hjp
    exact B.piv_zero e1 he1 e0 he0 hne
  -- Second sum over freeCols B = sum over finRange (freeCols B).length!
  have h2 : sumF3 (freeCols B) (fun j => f3Mul (e0.2 j) (ellOfBasis B c j)) =
      sumF3 (List.finRange (freeCols B).length) (fun i => f3Mul (c i) (e0.2 ((freeCols B)[i.val]))) := by
    rw [← sumF3_finRange_getElem]; apply sumF3_congr; intro i _
    rw [ellOfBasis_at_free, f3Mul_comm]
  rw [h1, h2, ellOfBasis_at_piv B c e0 he0, f3Add_comm, f3Add_neg_self]

theorem ellOfBasis_add {d : Nat} (B : PivBasis d) (c1 c2 : Fin (freeCols B).length → F3) :
    ellOfBasis B (fun i => f3Add (c1 i) (c2 i)) = fun j => f3Add (ellOfBasis B c1 j) (ellOfBasis B c2 j) := by
  funext j; unfold ellOfBasis
  cases hf : B.rows.find? (fun e => e.1 == j) with
  | some e =>
    dsimp only; rw [← f3Neg_add]; congr 1; rw [← sumF3_add]; apply sumF3_congr; intro i _; exact f3Mul_add_right _ _ _
  | none =>
    dsimp only
    cases hf2 : (List.finRange (freeCols B).length).find? (fun i => (freeCols B)[i.val] == j) with
    | some i => rfl
    | none => rfl

theorem ellOfBasis_scale {d : Nat} (B : PivBasis d) (s : F3) (c : Fin (freeCols B).length → F3) :
    ellOfBasis B (fun i => f3Mul s (c i)) = fun j => f3Mul s (ellOfBasis B c j) := by
  funext j; unfold ellOfBasis
  cases hf : B.rows.find? (fun e => e.1 == j) with
  | some e =>
    dsimp only; rw [← f3Neg_mul_right]; congr 1; rw [sumF3_mul_left]; apply sumF3_congr; intro i _; exact f3Mul_assoc _ _ _
  | none =>
    dsimp only
    cases hf2 : (List.finRange (freeCols B).length).find? (fun i => (freeCols B)[i.val] == j) with
    | some i => rfl
    | none => exact (f3Mul_zero_right s).symm

/-- **UNIVERSAL FIBER RANK BOUND (`n + m ≤ |S_f|`)**:
    Proved directly via `rank_le_F3` on the `n + m` linearly independent vectors
    `{g_0..g_{n-1}} ∪ {h_0..h_{m-1}}` in `F_3^{|S_f|}`! Zero `flatMap`, zero `3^d` lists! -/
theorem irred_fiber_dim_bound {n r : Nat} (hn : 2 ≤ n)
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w)
    (f : Poly3) (hf_tr : pTrimAux f = f) (hflen : f.length = n) (hflc : pCoeff f (n - 1) = f3One) :
    let Sf := activeF3 u (polyToVec n f)
    let vs := Sf.map (fun t => projModF3 f (n - 1) (w t))
    n + (buildPivBasis vs).rows.length ≤ Sf.length := by
  intro Sf vs
  let d := n - 1
  have hflen_d : f.length = d + 1 := by dsimp only [d]; omega
  let B := buildPivBasis vs
  let m := B.rows.length
  obtain ⟨hB_in_vs, _⟩ := buildPivBasis_spec vs
  -- For each i : Fin m, B.rows[i].2 is inSpan vs -> extract coefficients cs_i : Fin Sf.length → F3!
  have hcs_ex : ∀ i : Fin m, ∃ cs : Fin Sf.length → F3, ∀ q : Fin d,
      B.rows[i.val].2 q = sumF3 (List.finRange Sf.length) (fun idx => f3Mul (cs idx) (projModF3 f d (w (Sf[idx.val])) q)) := by
    intro i
    obtain ⟨cs, hcs⟩ := hB_in_vs (B.rows[i.val]) (List.getElem_mem i.isLt)
    have hlen_vs : vs.length = Sf.length := by simp [vs]
    refine ⟨fun idx => cs ⟨idx.val, by omega⟩, fun q => ?_⟩
    rw [hcs q]
    have heq_fr : ∀ (a b : Nat) (hab : a = b) (G1 : Fin a → F3) (G2 : Fin b → F3),
        (∀ k (hk : k < a), G1 ⟨k, hk⟩ = G2 ⟨k, hab ▸ hk⟩) →
        sumF3 (List.finRange a) G1 = sumF3 (List.finRange b) G2 := by
      intro a b hab G1 G2 hg; subst hab; apply sumF3_congr; intro k _; exact hg k.val k.isLt
    apply heq_fr vs.length Sf.length hlen_vs
    intro k hk; simp [vs, d]
  let hcoeff : Fin m → Fin Sf.length → F3 := fun i => Classical.choose (hcs_ex i)
  have hcoeff_spec : ∀ (i : Fin m) (q : Fin d),
      B.rows[i.val].2 q = sumF3 (List.finRange Sf.length) (fun idx => f3Mul (hcoeff i idx) (projModF3 f d (w (Sf[idx.val])) q)) :=
    fun i => Classical.choose_spec (hcs_ex i)
  -- Build the n + m vectors in F_3^{Sf.length} and show linear independence!
  let embN : Fin n → Fin n → F3 := fun j i => if i = j then f3One else f3Zero
  let vecs : Fin (n + m) → Fin Sf.length → F3 := fun l idx =>
    if hl : l.val < n then
      f3Mul (dotF3 (u (Sf[idx.val])) (polyToVec n f)) (dotF3 (v (Sf[idx.val])) (embN ⟨l.val, hl⟩))
    else
      hcoeff ⟨l.val - n, by omega⟩ idx
  -- Use rank_le_F3 on S = List.finRange Sf.length (length Sf.length), ws = identity basis of F_3^{Sf.length}!
  let idW : Fin Sf.length → Fin Sf.length → F3 := fun a b => if a = b then f3One else f3Zero
  have hle := rank_le_F3 (List.finRange Sf.length) idW vecs vecs
    (fun l k => by
      rw [sumF3_finRange_singleton k]
      · simp [idW, f3Mul_one_right]
      · intro t hne; simp [idW, hne, f3Mul_zero_right])
    (fun c ⟨l0, hl0⟩ => by
      apply Classical.byContradiction; intro hno
      have hall0 : ∀ idx : Fin Sf.length, sumF3 (List.finRange (n + m)) (fun l => f3Mul (c l) (vecs l idx)) = f3Zero := by
        intro idx; apply Classical.byContradiction; intro hne; exact hno ⟨idx, hne⟩
      -- Split sum over n + m into α (0..n-1) and β (n..n+m-1)
      let α : Fin n → F3 := fun j => c ⟨j.val, by omega⟩
      let β : Fin m → F3 := fun i => c ⟨n + i.val, by omega⟩
      have hsplit : ∀ idx : Fin Sf.length,
          f3Add (f3Mul (dotF3 (u (Sf[idx.val])) (polyToVec n f)) (dotF3 (v (Sf[idx.val])) α))
                (sumF3 (List.finRange m) (fun i => f3Mul (β i) (hcoeff i idx))) = f3Zero := by
        intro idx
        have hfr : List.finRange (n + m) =
            (List.finRange n).map (fun j => ⟨j.val, by omega⟩) ++
            (List.finRange m).map (fun i => ⟨n + i.val, by omega⟩) := by
          apply List.ext_getElem
          · simp
          · intro k h1 h2; apply Fin.ext
            by_cases hkn : k < n
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast, Fin.val_mk]; omega
        have h0 := hall0 idx; rw [hfr, sumF3_append] at h0
        have hm1 : ∀ (ls : List (Fin n)) (G : Fin (n + m) → F3),
            sumF3 (ls.map (fun j => (⟨j.val, by omega⟩ : Fin (n + m)))) G = sumF3 ls (fun j => G ⟨j.val, by omega⟩) := by
          intro ls G; induction ls with | nil => rfl | cons x xs ih => simp [sumF3, ih]
        have hm2 : ∀ (ls : List (Fin m)) (G : Fin (n + m) → F3),
            sumF3 (ls.map (fun i => (⟨n + i.val, by omega⟩ : Fin (n + m)))) G = sumF3 ls (fun i => G ⟨n + i.val, by omega⟩) := by
          intro ls G; induction ls with | nil => rfl | cons x xs ih => simp [sumF3, ih]
        rw [hm1, hm2] at h0
        have hpart1 : sumF3 (List.finRange n) (fun j => f3Mul (c ⟨j.val, by omega⟩) (vecs ⟨j.val, by omega⟩ idx)) =
            f3Mul (dotF3 (u (Sf[idx.val])) (polyToVec n f)) (dotF3 (v (Sf[idx.val])) α) := by
          unfold dotF3; rw [sumF3_mul_left]
          apply sumF3_congr; intro j _
          simp only [vecs, j.isLt, ↓reduceDIte, α]
          have hde : dotF3 (v (Sf[idx.val])) (embN j) = v (Sf[idx.val]) j := by
            unfold dotF3; rw [sumF3_finRange_singleton j]
            · simp [embN, f3Mul_one_right]
            · intro i hne; simp [embN, hne, f3Mul_zero_right]
          rw [hde]
          exact (by decide : ∀ x y z : F3, f3Mul x (f3Mul y z) = f3Mul y (f3Mul z x)) _ _ _
        have hpart2 : sumF3 (List.finRange m) (fun i => f3Mul (c ⟨n + i.val, by omega⟩) (vecs ⟨n + i.val, by omega⟩ idx)) =
            sumF3 (List.finRange m) (fun i => f3Mul (β i) (hcoeff i idx)) := by
          apply sumF3_congr; intro i _
          have hnlt : ¬ (n + i.val < n) := by omega
          simp only [vecs, hnlt, ↓reduceDIte, β, show n + i.val - n = i.val by omega]
        rw [hpart1, hpart2] at h0; exact h0
      -- Step 1: Apply linear map L (multiply by projModF3 f d (w (Sf[idx])) and sum over idx)!
      -- The first part vanishes because projModF3 f d (slice f α) = 0!!
      have hβ0 : ∀ i : Fin m, β i = f3Zero := by
        intro i0
        let p0 := B.rows[i0.val].1
        have hsum_L : sumF3 (List.finRange Sf.length) (fun idx =>
            f3Mul (f3Add (f3Mul (dotF3 (u (Sf[idx.val])) (polyToVec n f)) (dotF3 (v (Sf[idx.val])) α))
                         (sumF3 (List.finRange m) (fun i => f3Mul (β i) (hcoeff i idx))))
                  (projModF3 f d (w (Sf[idx.val])) p0)) = f3Zero := by
          rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
          intro idx _; rw [hsplit idx, f3Mul_zero_left]
        have hadd_split : ∀ idx : Fin Sf.length,
            f3Mul (f3Add (f3Mul (dotF3 (u (Sf[idx.val])) (polyToVec n f)) (dotF3 (v (Sf[idx.val])) α))
                         (sumF3 (List.finRange m) (fun i => f3Mul (β i) (hcoeff i idx))))
                  (projModF3 f d (w (Sf[idx.val])) p0) =
            f3Add (f3Mul (f3Mul (dotF3 (u (Sf[idx.val])) (polyToVec n f)) (dotF3 (v (Sf[idx.val])) α))
                         (projModF3 f d (w (Sf[idx.val])) p0))
                  (f3Mul (sumF3 (List.finRange m) (fun i => f3Mul (β i) (hcoeff i idx)))
                         (projModF3 f d (w (Sf[idx.val])) p0)) := fun _ => f3Mul_add_right _ _ _
        simp only [hadd_split, sumF3_add] at hsum_L
        -- First term = projModF3 f d (slice f α) p0 = 0!
        have hT1 : sumF3 (List.finRange Sf.length) (fun idx =>
            f3Mul (f3Mul (dotF3 (u (Sf[idx.val])) (polyToVec n f)) (dotF3 (v (Sf[idx.val])) α))
                  (projModF3 f d (w (Sf[idx.val])) p0)) = f3Zero := by
          rw [sumF3_finRange_getElem Sf (fun t => f3Mul (f3Mul (dotF3 (u t) (polyToVec n f)) (dotF3 (v t) α)) (projModF3 f d (w t) p0))]
          have hsc : sliceF3 (PolyFullF3 n) (polyToVec n f) α =
              fun k => sumF3 Sf (fun t => f3Mul (f3Mul (dotF3 (u t) (polyToVec n f)) (dotF3 (v t) α)) (w t k)) := by
            funext k; exact sliceF3_active h (polyToVec n f) α k
          have hp0 := projModF3_slice_f_zero hn f hf_tr hflen α p0
          rw [hsc, projModF3_sum f hf_tr hflen_d] at hp0
          have hcon : sumF3 Sf (fun t => projModF3 f d (fun k => f3Mul (f3Mul (dotF3 (u t) (polyToVec n f)) (dotF3 (v t) α)) (w t k)) p0) =
              sumF3 Sf (fun t => f3Mul (f3Mul (dotF3 (u t) (polyToVec n f)) (dotF3 (v t) α)) (projModF3 f d (w t) p0)) := by
            apply sumF3_congr; intro t _; exact congrFun (projModF3_scale f hf_tr hflen_d _ (w t)) p0
          rw [← hcon]; exact hp0
        -- Second term = β i0!
        have hT2 : sumF3 (List.finRange Sf.length) (fun idx =>
            f3Mul (sumF3 (List.finRange m) (fun i => f3Mul (β i) (hcoeff i idx)))
                  (projModF3 f d (w (Sf[idx.val])) p0)) = β i0 := by
          have hs : ∀ idx, f3Mul (sumF3 (List.finRange m) (fun i => f3Mul (β i) (hcoeff i idx))) (projModF3 f d (w (Sf[idx.val])) p0) =
              sumF3 (List.finRange m) (fun i => f3Mul (β i) (f3Mul (hcoeff i idx) (projModF3 f d (w (Sf[idx.val])) p0))) := by
            intro idx; rw [sumF3_mul_right]; apply sumF3_congr; intro i _; exact f3Mul_assoc _ _ _
          simp only [hs]; rw [sumF3_comm]
          have hinner : ∀ i : Fin m, sumF3 (List.finRange Sf.length) (fun idx =>
              f3Mul (β i) (f3Mul (hcoeff i idx) (projModF3 f d (w (Sf[idx.val])) p0))) =
              f3Mul (β i) (B.rows[i.val].2 p0) := by
            intro i; rw [← sumF3_mul_left, ← hcoeff_spec i p0]
          rw [sumF3_congr (fun i _ => hinner i), sumF3_finRange_singleton i0]
          · rw [B.piv_one (B.rows[i0.val]) (List.getElem_mem i0.isLt), f3Mul_one_right]
          · intro i hne
            have hp_ne : B.rows[i0.val].1 ≠ B.rows[i.val].1 := by
              intro heq
              have hnod := B.nodup_pivs
              have hlen_m : (B.rows.map Prod.fst).length = m := by simp [m]
              have hi0_m : i0.val < (B.rows.map Prod.fst).length := by have := i0.isLt; omega
              have hi_m : i.val < (B.rows.map Prod.fst).length := by have := i.isLt; omega
              have hinj := nodup_getElem_inj hnod hi0_m hi_m (by simpa using heq)
              exact hne (Fin.ext hinj.symm)
            rw [B.piv_zero _ (List.getElem_mem i0.isLt) _ (List.getElem_mem i.isLt) hp_ne, f3Mul_zero_right]
        rw [hT1, f3Add_zero_left, hT2] at hsum_L
        exact hsum_L
      -- Step 2: Now β = 0 implies ∀ t ∈ Sf, (u t · f)(v t · α) = 0 -> slice f α = 0 -> α = 0 by poly_slice_inj_F3!
      have hα0 : ∀ j : Fin n, α j = f3Zero := by
        have hslice0 : ∀ k : Fin (2 * n - 1), sliceF3 (PolyFullF3 n) (polyToVec n f) α k = f3Zero := by
          intro k; rw [sliceF3_active h]
          rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
          intro t ht
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
          have hs0 := hsplit ⟨idx, hidx⟩
          have hβz : sumF3 (List.finRange m) (fun i => f3Mul (β i) (hcoeff i ⟨idx, hidx⟩)) = f3Zero := by
            rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]; intro i _; rw [hβ0 i, f3Mul_zero_left]
          rw [hβz, f3Add_zero_right] at hs0
          rw [hs0, f3Mul_zero_left]
        have hf_nz : ∃ i : Fin n, polyToVec n f i ≠ f3Zero :=
          ⟨⟨d, by omega⟩, by change pCoeff f d ≠ f3Zero; rw [hflc]; decide⟩
        exact poly_slice_inj_F3 (polyToVec n f) hf_nz α hslice0
      -- Contradicts c l0 ≠ 0!
      by_cases hl : l0.val < n
      · exact hl0 (hα0 ⟨l0.val, hl⟩)
      · have := hβ0 ⟨l0.val - n, by omega⟩
        simp only [β, show n + (l0.val - n) = l0.val by omega] at this
        exact hl0 this)
  simpa [m, B, List.length_finRange] using hle

/-- **SINGLETON BOUND FOR `K = Im^⊥`** (`k ≥ 1 → d + k - 1 ≤ |Min|`):
    15-line linear pigeonhole on `Min.take (k - 1)`! -/
theorem singleton_bound_K {d k r : Nat} (hd : 1 ≤ d) (hk : 1 ≤ k) (Min : List (Fin r))
    (g : Fin r → Fin d → F3) (ell : (Fin k → F3) → Fin d → F3)
    (hell_add : ∀ c1 c2, ell (fun i => f3Add (c1 i) (c2 i)) = fun j => f3Add (ell c1 j) (ell c2 j))
    (hell_neg : ∀ c, ell (fun i => f3Neg (c i)) = fun j => f3Neg (ell c j))
    (hwt : ∀ c : Fin k → F3, (∃ i, c i ≠ f3Zero) →
      d ≤ (Min.filter (fun t => dotF3 (g t) (ell c) != f3Zero)).length) :
    d + k - 1 ≤ Min.length := by
  apply Classical.byContradiction; intro hlt
  let Mpre := Min.take (k - 1)
  let Mrest := Min.drop (k - 1)
  have hpre_le : Mpre.length ≤ k - 1 := List.length_take_le _ _
  let phi : Nat → List F3 := fun x => Mpre.map (fun t => dotF3 (g t) (ell (cvec3 k x)))
  have hnot_inj : ¬ (∀ x ∈ List.range (3 ^ k), ∀ y ∈ List.range (3 ^ k), phi x = phi y → x = y) := by
    intro hinj
    have hnd := nodup_map_of_inj_on_F3 phi _ hinj List.nodup_range
    have hsub : (List.range (3 ^ k)).map phi ⊆ allF3 Mpre.length := by
      intro z hz; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
      have hl : (phi x).length = Mpre.length := by simp [phi]
      have := mem_allF3 (phi x); rwa [hl] at this
    have hle := hnd.length_le_of_subset hsub
    simp only [List.length_map, List.length_range, length_allF3] at hle
    have := pow3_le_iff.mp hle; omega
  have hex : ∃ x ∈ List.range (3 ^ k), ∃ y ∈ List.range (3 ^ k), phi x = phi y ∧ x ≠ y := by
    apply Classical.byContradiction; intro hno; apply hnot_inj
    intro x hx y hy hxy; apply Classical.byContradiction; intro hne; exact hno ⟨x, hx, y, hy, hxy, hne⟩
  obtain ⟨x, hx, y, hy, hphi, hne⟩ := hex
  let c : Fin k → F3 := fun i => f3Add (cvec3 k x i) (f3Neg (cvec3 k y i))
  have hc_nz : ∃ i, c i ≠ f3Zero := by
    apply Classical.byContradiction; intro hno; apply hne
    apply eq_of_cvec3_eq k x y (List.mem_range.mp hx) (List.mem_range.mp hy)
    intro i; apply f3_eq_of_add_neg
    apply Classical.byContradiction; intro h1; exact hno ⟨i, h1⟩
  have hMpre_zero : ∀ t ∈ Mpre, dotF3 (g t) (ell c) = f3Zero := by
    intro t ht
    have hsame : dotF3 (g t) (ell (cvec3 k x)) = dotF3 (g t) (ell (cvec3 k y)) :=
      List.map_inj_left.mp hphi t ht
    have hell_c : ell c = fun j => f3Add (ell (cvec3 k x) j) (f3Neg (ell (cvec3 k y) j)) := by
      rw [hell_add, hell_neg]
    rw [hell_c, dotF3_add_right, dotF3_neg_right, hsame, f3Add_neg_self]
  have hd_le := hwt c hc_nz
  rw [← List.take_append_drop (k - 1) Min, List.filter_append, List.length_append] at hd_le
  have hnil : Mpre.filter (fun t => dotF3 (g t) (ell c) != f3Zero) = [] := by
    rw [List.filter_eq_nil_iff]; intro t ht; simp [hMpre_zero t ht]
  rw [show (Min.take (k - 1)).filter _ = [] from hnil, List.length_nil, Nat.zero_add] at hd_le
  have hle_rest : ((Min.drop (k - 1)).filter (fun t => dotF3 (g t) (ell c) != f3Zero)).length ≤ (Min.drop (k - 1)).length :=
    List.length_filter_le _ _
  have hrest_len : (Min.drop (k - 1)).length = Min.length - (k - 1) := List.length_drop
  have hlt' : Min.length < d + k - 1 := Nat.lt_of_not_le hlt
  omega

/-- **TERNARY PLOTKIN BOUND FOR `K = Im^⊥`** (`k ≥ 1 → 3 * d * (3^k - 1) ≤ 2 * |Min| * 3^k`):
    Double counting over `c ∈ F_3^k` (completely symbolic, zero runtime evaluation)! -/
theorem ternary_plotkin_bound_K {d k r : Nat} (Min : List (Fin r))
    (g : Fin r → Fin d → F3) (ell : (Fin k → F3) → Fin d → F3)
    (hell_add : ∀ c1 c2, ell (fun i => f3Add (c1 i) (c2 i)) = fun j => f3Add (ell c1 j) (ell c2 j))
    (hell_scale : ∀ s c, ell (fun i => f3Mul s (c i)) = fun j => f3Mul s (ell c j))
    (hwt : ∀ c : Fin k → F3, (∃ i, c i ≠ f3Zero) →
      d ≤ (Min.filter (fun t => dotF3 (g t) (ell c) != f3Zero)).length) :
    3 * d * (3 ^ k - 1) ≤ 2 * Min.length * 3 ^ k := by
  let allC := allF3 k
  -- Helper: map List F3 of length k to Fin k → F3
  let toVec (l : List F3) : Fin k → F3 := fun i => l.getD i.val f3Zero
  have hdot_lin : ∀ (t : Fin r) (l1 l2 : List F3), l1.length = k → l2.length = k →
      dotF3 (g t) (ell (toVec (List.zipWith f3Add l1 l2))) =
      f3Add (dotF3 (g t) (ell (toVec l1))) (dotF3 (g t) (ell (toVec l2))) := by
    intro t l1 l2 h1 h2
    have hv : toVec (List.zipWith f3Add l1 l2) = fun i => f3Add (toVec l1 i) (toVec l2 i) := by
      funext i; simp only [toVec, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
      have hi1 : i.val < l1.length := by omega
      have hi2 : i.val < l2.length := by omega
      simp [hi1, hi2]
    rw [hv, hell_add, dotF3_add_right]
  -- For any fixed linear functional phi : (Fin k → F3) → F3,
  -- 3 * |{l ∈ allF3 k : phi(toVec l) ≠ 0}| ≤ 2 * 3^k!
  have hcount_lin : ∀ (t : Fin r),
      3 * ((allF3 k).filter (fun l => dotF3 (g t) (ell (toVec l)) != f3Zero)).length ≤ 2 * 3 ^ k := by
    intro t
    -- Split by linear functional L(c) = sum_i c_i * a_i where a_i = dot(g t, ell(e_i))!
    let a : Fin k → F3 := fun i => dotF3 (g t) (ell (fun j => if j = i then f3One else f3Zero))
    have hdot_eq : ∀ (l : List F3), l.length = k →
        dotF3 (g t) (ell (toVec l)) = sumF3 (List.finRange k) (fun i => f3Mul (toVec l i) (a i)) := by
      intro l hl
      have hrec : ∀ (m : Nat) (f0 : Fin k → F3),
          (∀ i : Fin k, m ≤ i.val → f0 i = f3Zero) →
          dotF3 (g t) (ell f0) = sumF3 (List.finRange k) (fun i => f3Mul (f0 i) (a i)) := by
        intro m; induction m with
        | zero =>
          intro f0 hf0
          have hz : f0 = fun i => f3Mul f3Zero (f0 i) := funext (fun i => by rw [hf0 i (Nat.zero_le _), f3Mul_zero_left])
          rw [hz, hell_scale, dotF3_scale_right, f3Mul_zero_left]
          symm; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
          intro i _; dsimp only; rw [hf0 i (Nat.zero_le _), f3Mul_zero_left, f3Mul_zero_left]
        | succ m' ih =>
          intro f0 hf0
          by_cases hm : m' < k
          · let f1 : Fin k → F3 := fun i => if i.val = m' then f3Zero else f0 i
            let e_m : Fin k → F3 := fun j => if j = ⟨m', hm⟩ then f3One else f3Zero
            have hdecomp : f0 = fun i => f3Add (f1 i) (f3Mul (f0 ⟨m', hm⟩) (e_m i)) := by
              funext i; by_cases hi : i.val = m'
              · have heq : i = ⟨m', hm⟩ := Fin.ext hi
                subst heq; simp [f1, e_m, f3Mul_one_right, f3Add_zero_left]
              · have hne : i ≠ ⟨m', hm⟩ := fun h => hi (congrArg Fin.val h)
                simp [f1, e_m, hi, hne, f3Mul_zero_right, f3Add_zero_right]
            rw [hdecomp, hell_add, hell_scale, dotF3_add_right, dotF3_scale_right]
            rw [ih f1 (fun i hi => by by_cases h1 : i.val = m' <;> simp [f1, h1]; exact hf0 i (by omega))]
            have heq_a : dotF3 (g t) (ell e_m) = a ⟨m', hm⟩ := rfl
            rw [heq_a]
            have hsum_e : f3Mul (f0 ⟨m', hm⟩) (a ⟨m', hm⟩) =
                sumF3 (List.finRange k) (fun i => f3Mul (f3Mul (f0 ⟨m', hm⟩) (e_m i)) (a i)) := by
              rw [sumF3_finRange_singleton ⟨m', hm⟩]
              · simp [e_m, f3Mul_one_right]
              · intro i hne; simp [e_m, hne, f3Mul_zero_right, f3Mul_zero_left]
            rw [hsum_e, ← sumF3_add]
            apply sumF3_congr; intro i _
            rw [← f3Mul_add_right]
          · exact ih f0 (fun i hi => hf0 i (by omega))
      exact hrec k (toVec l) (fun i hi => absurd i.isLt (by omega))
    -- Induction on k: for any linear form sum_i l_i * a_i on allF3 k, count of nonzero values is 0 or 2 * 3^(k-1)!
    have hcount_form : ∀ (m : Nat) (aa : List F3) (c0 : F3), aa.length = m →
        3 * ((allF3 m).filter (fun l => f3Add c0 (sumF3 (List.zipWith f3Mul l aa) id) != f3Zero)).length ≤
        (if aa.all (fun x => x == f3Zero) then (if c0 == f3Zero then 0 else 3 * 3 ^ m) else 2 * 3 ^ m) := by
      intro m; induction m with
      | zero =>
        intro aa c0 haa
        cases aa with
        | nil => cases f3_eq_zero_or_one_or_two c0 with
          | inl h => subst h; decide
          | inr h => rcases h with rfl | rfl <;> decide
        | cons _ _ => simp at haa
      | succ m' ih =>
        intro aa c0 haa
        cases aa with
        | nil => simp at haa
        | cons a0 as =>
          have has : as.length = m' := by simpa using haa
          -- allF3 (m'+1) = map (0::) + map (1::) + map (2::)
          have hstep : ((allF3 (m' + 1)).filter (fun l => f3Add c0 (sumF3 (List.zipWith f3Mul l (a0 :: as)) id) != f3Zero)).length =
              ((allF3 m').filter (fun l => f3Add (f3Add c0 (f3Mul f3Zero a0)) (sumF3 (List.zipWith f3Mul l as) id) != f3Zero)).length +
              ((allF3 m').filter (fun l => f3Add (f3Add c0 (f3Mul f3One a0)) (sumF3 (List.zipWith f3Mul l as) id) != f3Zero)).length +
              ((allF3 m').filter (fun l => f3Add (f3Add c0 (f3Mul f3Two a0)) (sumF3 (List.zipWith f3Mul l as) id) != f3Zero)).length := by
            simp only [allF3, List.filter_append, List.length_append, List.filter_map, List.length_map, Function.comp_def,
              List.zipWith_cons_cons, sumF3, id, f3Add_assoc]
          rw [hstep]
          have h0 := ih as (f3Add c0 (f3Mul f3Zero a0)) has
          have h1 := ih as (f3Add c0 (f3Mul f3One a0)) has
          have h2 := ih as (f3Add c0 (f3Mul f3Two a0)) has
          by_cases haz : as.all (fun x => x == f3Zero) = true
          · simp only [haz, ↓reduceIte] at h0 h1 h2
            by_cases ha0 : a0 = f3Zero
            · subst ha0
              simp only [List.all_cons, beq_self_eq_true, Bool.true_and, haz, ↓reduceIte, f3Mul_zero_right, f3Add_zero_right] at h0 h1 h2 ⊢
              rw [Nat.pow_succ]; cases hcz : (c0 == f3Zero) <;> simp [hcz] at h0 h1 h2 ⊢ <;> omega
            · have ha0_f : (a0 == f3Zero) = false := by cases h : (a0 == f3Zero) <;> simp_all
              simp only [List.all_cons, ha0_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              -- Among c0 + 0*a0, c0 + 1*a0, c0 + 2*a0, EXACTLY ONE is 0!
              have htri : ∀ x y : F3, y ≠ f3Zero →
                  (if (f3Add x (f3Mul f3Zero y) == f3Zero) = true then 0 else 1) +
                  (if (f3Add x (f3Mul f3One y) == f3Zero) = true then 0 else 1) +
                  (if (f3Add x (f3Mul f3Two y) == f3Zero) = true then 0 else 1) = 2 := by decide
              have hsc : ∀ (b : Bool) (K : Nat), (if b = true then 0 else K) = (if b = true then 0 else 1) * K := by
                intro b K; cases b <;> simp
              have h3 : (if (f3Add c0 (f3Mul f3Zero a0) == f3Zero) = true then 0 else 3 * 3 ^ m') +
                        (if (f3Add c0 (f3Mul f3One a0) == f3Zero) = true then 0 else 3 * 3 ^ m') +
                        (if (f3Add c0 (f3Mul f3Two a0) == f3Zero) = true then 0 else 3 * 3 ^ m') = 2 * 3 ^ (m' + 1) := by
                rw [hsc _ (3 * 3 ^ m'), hsc _ (3 * 3 ^ m'), hsc _ (3 * 3 ^ m'), ← Nat.add_mul, ← Nat.add_mul, htri c0 a0 ha0, Nat.pow_succ]
                omega
              omega
          · have haz_f : as.all (fun x => x == f3Zero) = false := by cases h : as.all (fun x => x == f3Zero) <;> simp_all
            simp only [haz_f, Bool.false_eq_true, ↓reduceIte] at h0 h1 h2
            simp only [List.all_cons, haz_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [Nat.pow_succ]; omega
    let aa : List F3 := (List.finRange k).map a
    have hzip : ∀ l ∈ allF3 k, dotF3 (g t) (ell (toVec l)) = f3Add f3Zero (sumF3 (List.zipWith f3Mul l aa) id) := by
      intro l hl
      have hlen_l : l.length = k := by
        have : ∀ m (x : List F3), x ∈ allF3 m → x.length = m := by
          intro m; induction m with
          | zero => intro x hx; simp [allF3] at hx; subst hx; rfl
          | succ m' ihm =>
            intro x hx; simp only [allF3, List.mem_append, List.mem_map] at hx
            rcases hx with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩ <;> simp [ihm y hy]
        exact this k l hl
      rw [hdot_eq l hlen_l, f3Add_zero_left]
      have hgen : ∀ (m : Nat) (xs ys : List F3), xs.length = m → ys.length = m →
          sumF3 (List.finRange m) (fun i => f3Mul (xs.getD i.val f3Zero) (ys.getD i.val f3Zero)) =
          sumF3 (List.zipWith f3Mul xs ys) id := by
        intro m; induction m with
        | zero => intro xs ys h1 h2; cases xs <;> cases ys <;> simp_all [sumF3]
        | succ m' ihm =>
          intro xs ys h1 h2
          cases xs with | nil => simp at h1 | cons x xs' =>
          cases ys with | nil => simp at h2 | cons y ys' =>
          rw [List.finRange_succ, sumF3, List.zipWith_cons_cons, sumF3]; congr 1
          have hm : ∀ (ls : List (Fin m')) (G : Fin (m' + 1) → F3),
              sumF3 (ls.map Fin.succ) G = sumF3 ls (fun i => G i.succ) := by
            intro ls G; induction ls with | nil => rfl | cons u us ihu => simp [sumF3, ihu]
          rw [hm]; exact ihm xs' ys' (by simpa using h1) (by simpa using h2)
      have haa_get : ∀ i : Fin k, aa.getD i.val f3Zero = a i := fun i => by
        simp [aa, List.getD_eq_getElem?_getD, i.isLt]
      rw [← hgen k l aa hlen_l (by simp [aa])]
      apply sumF3_congr; intro i _; rw [haa_get i]
    have hfilt_eq : (allF3 k).filter (fun l => dotF3 (g t) (ell (toVec l)) != f3Zero) =
        (allF3 k).filter (fun l => f3Add f3Zero (sumF3 (List.zipWith f3Mul l aa) id) != f3Zero) :=
      List.filter_congr (fun l hl => by rw [hzip l hl])
    rw [hfilt_eq]
    have hcf := hcount_form k aa f3Zero (by simp [aa])
    by_cases hza : aa.all (fun x => x == f3Zero) = true
    · simp [hza] at hcf; omega
    · simp [hza] at hcf; exact hcf
  -- Now double-count sum_{l ∈ allF3 k} |{t ∈ Min : dot(g t, ell(toVec l)) ≠ 0}|!
  have hall_len : (allF3 k).length = 3 ^ k := length_allF3 k
  have hzero_mem : List.replicate k f3Zero ∈ allF3 k := by
    have := mem_allF3 (List.replicate k f3Zero); simpa using this
  have hnd_all : (allF3 k).Nodup := by
    have : ∀ m, (allF3 m).Nodup := by
      intro m; induction m with
      | zero => simp [allF3]
      | succ m' ihm =>
        simp only [allF3, List.nodup_append]
        have hmi : ∀ c : F3, ((allF3 m').map (c :: ·)).Nodup := fun c =>
          nodup_map_of_inj_on_F3 _ _ (fun _ _ _ _ h => (List.cons.inj h).2) ihm
        refine ⟨⟨hmi f3Zero, hmi f3One, ?_⟩, hmi f3Two, ?_⟩
        · intro x hx y hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
          intro heq; exact (by decide : f3Zero ≠ f3One) (List.cons.inj heq).1
        · intro x hx y hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
          rcases List.mem_append.mp hx with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;>
            intro heq <;> exact (by decide : _ ≠ f3Two) (List.cons.inj heq).1
    exact this k
  have hlb : 3 * d * (3 ^ k - 1) ≤
      3 * sumList (allF3 k) (fun l => (Min.filter (fun t => dotF3 (g t) (ell (toVec l)) != f3Zero)).length) := by
    have hp := List.perm_cons_erase hzero_mem
    rw [sumList_perm hp, sumList]
    have hrest : ((allF3 k).erase (List.replicate k f3Zero)).length * d ≤
        sumList ((allF3 k).erase (List.replicate k f3Zero))
          (fun l => (Min.filter (fun t => dotF3 (g t) (ell (toVec l)) != f3Zero)).length) := by
      rw [← sumList_const]; apply sumList_le; intro l hl
      have hne : l ≠ List.replicate k f3Zero := fun he => List.Nodup.not_mem_erase hnd_all (he ▸ hl)
      have hmem := List.mem_of_mem_erase hl
      have hlen_l : l.length = k := by
        have : ∀ m (x : List F3), x ∈ allF3 m → x.length = m := by
          intro m; induction m with
          | zero => intro x hx; simp [allF3] at hx; subst hx; rfl
          | succ m' ihm =>
            intro x hx; simp only [allF3, List.mem_append, List.mem_map] at hx
            rcases hx with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩ <;> simp [ihm y hy]
        exact this k l hmem
      have hnz : ∃ i : Fin k, toVec l i ≠ f3Zero := by
        apply Classical.byContradiction; intro hno; apply hne
        apply List.ext_getElem (by simp [hlen_l])
        intro i hi1 hi2
        have h0 : toVec l ⟨i, by omega⟩ = f3Zero :=
          Classical.byContradiction (fun h1 => hno ⟨⟨i, by omega⟩, h1⟩)
        simpa [toVec, List.getD_eq_getElem?_getD, hi1] using h0
      exact hwt (toVec l) hnz
    have her := List.length_erase_of_mem hzero_mem
    rw [hall_len] at her
    have hmul : 3 * (d * (3 ^ k - 1)) = 3 * d * (3 ^ k - 1) := by ac_rfl
    have hcm : (3 ^ k - 1) * d = d * (3 ^ k - 1) := Nat.mul_comm _ _
    rw [her, hcm] at hrest; omega
  have hub : 3 * sumList (allF3 k) (fun l => (Min.filter (fun t => dotF3 (g t) (ell (toVec l)) != f3Zero)).length) ≤
      2 * Min.length * 3 ^ k := by
    have hswap : sumList (allF3 k) (fun l => (Min.filter (fun t => dotF3 (g t) (ell (toVec l)) != f3Zero)).length) =
        sumList Min (fun t => ((allF3 k).filter (fun l => dotF3 (g t) (ell (toVec l)) != f3Zero)).length) := by
      have h1 : sumList (allF3 k) (fun l => (Min.filter (fun t => dotF3 (g t) (ell (toVec l)) != f3Zero)).length) =
          sumList (allF3 k) (fun l => sumList Min (fun t => if dotF3 (g t) (ell (toVec l)) != f3Zero then 1 else 0)) :=
        sumList_congr (fun l _ => length_filter_eq_sumList Min _)
      have h2 : sumList Min (fun t => ((allF3 k).filter (fun l => dotF3 (g t) (ell (toVec l)) != f3Zero)).length) =
          sumList Min (fun t => sumList (allF3 k) (fun l => if dotF3 (g t) (ell (toVec l)) != f3Zero then 1 else 0)) :=
        sumList_congr (fun t _ => length_filter_eq_sumList (allF3 k) _)
      rw [h1, h2, sumList_comm]
    rw [hswap, sumList_mul_left]
    calc sumList Min (fun t => 3 * ((allF3 k).filter (fun l => dotF3 (g t) (ell (toVec l)) != f3Zero)).length)
        ≤ sumList Min (fun _ => 2 * 3 ^ k) := sumList_le (fun t _ => hcount_lin t)
      _ = Min.length * (2 * 3 ^ k) := sumList_const Min _
      _ = 2 * Min.length * 3 ^ k := by rw [← Nat.mul_assoc, Nat.mul_comm Min.length 2]
  omega

/-- **UNIVERSAL IRREDUCIBLE ACTIVE-TERM LOWER BOUND FOR ALL `(n, r, s_irred)` OVER `F_3`!** -/
theorem F3_Pn_irred_active_ge {n r s_irred : Nat} (hn : 2 ≤ n)
    (hcheck : ∀ s < s_irred, n ≤ s →
      let k := 2 * n - 1 - s
      1 ≤ k ∧ ((r - s < (n - 1) + k - 1) ∨ (2 * (r - s) * 3 ^ k < 3 * (n - 1) * (3 ^ k - 1))))
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w)
    (f : Poly3) (hf : isIrred3 f (n - 1) = true) :
    s_irred ≤ (activeF3 u (polyToVec n f)).length := by
  let d := n - 1
  have hf_parts := hf
  simp only [isIrred3, Bool.and_eq_true, beq_iff_eq] at hf_parts
  have hflen : f.length = n := by have := hf_parts.1.1; omega
  have hflc : pCoeff f d = f3One := hf_parts.1.2
  have hf_tr : pTrimAux f = f := by
    have h1 := pTrimAux_equiv f; have hle := pTrimAux_len_le f
    have hge : n ≤ (pTrimAux f).length := by
      apply Classical.byContradiction; intro hlt; have hz := pCoeff_ge_len (pTrimAux f) d (by omega)
      have := h1 d; rw [hz, hflc] at this; exact (by decide : f3Zero ≠ f3One) this
    apply List.ext_getElem (by omega)
    intro i hi1 hi2; have := h1 i; unfold pCoeff at this
    simpa [List.getD_eq_getElem?_getD, hi1, hi2] using this
  have hge_n : n ≤ (activeF3 u (polyToVec n f)).length :=
    poly_slice_rank_ge_F3 h (polyToVec n f) ⟨⟨d, by omega⟩, by simp [polyToVec, hflc]; decide⟩
  apply Classical.byContradiction; intro hlt
  have hs_lt : (activeF3 u (polyToVec n f)).length < s_irred := Nat.lt_of_not_le hlt
  let Sf := activeF3 u (polyToVec n f)
  let inMin : Fin r → Bool := fun t => !(dotF3 (u t) (polyToVec n f) != f3Zero)
  let Min := (List.finRange r).filter inMin
  have hsplit := length_filter_split (List.finRange r) (fun t => dotF3 (u t) (polyToVec n f) != f3Zero)
  simp only [List.length_finRange] at hsplit
  have hMin_len : Min.length = r - Sf.length := by change Sf.length + Min.length = r at hsplit; omega
  let vs := Sf.map (fun t => projModF3 f d (w t))
  let B := buildPivBasis vs
  have hfib : n + B.rows.length ≤ Sf.length := irred_fiber_dim_bound hn h f hf_tr hflen hflc
  have hfk := freeCols_len B
  let k_full := (freeCols B).length
  let k := 2 * n - 1 - Sf.length
  obtain ⟨hk1, hcontra_cases⟩ := hcheck Sf.length hs_lt hge_n
  have hk_le : k ≤ k_full := by omega
  -- Embed Fin k → Fin k_full and use ellOfBasis B!
  let embK : (Fin k → F3) → (Fin k_full → F3) := fun c i =>
    if hi : i.val < k then c ⟨i.val, hi⟩ else f3Zero
  let ell : (Fin k → F3) → Fin d → F3 := fun c => ellOfBasis B (embK c)
  have hell_add : ∀ c1 c2, ell (fun i => f3Add (c1 i) (c2 i)) = fun j => f3Add (ell c1 j) (ell c2 j) := by
    intro c1 c2; simp only [ell]; rw [← ellOfBasis_add]; congr 1; funext i
    simp only [embK]; split <;> simp [f3Add_zero_left]
  have hell_scale : ∀ s c, ell (fun i => f3Mul s (c i)) = fun j => f3Mul s (ell c j) := by
    intro s c; simp only [ell]; rw [← ellOfBasis_scale]; congr 1; funext i
    simp only [embK]; split <;> simp [f3Mul_zero_right]
  have hell_neg : ∀ c, ell (fun i => f3Neg (c i)) = fun j => f3Neg (ell c j) := by
    intro c; have := hell_scale f3Two c; simpa [f3Mul_two_eq_neg] using this
  have hwt : ∀ c : Fin k → F3, (∃ i, c i ≠ f3Zero) →
      d ≤ (Min.filter (fun t => dotF3 (projModF3 f d (w t)) (ell c) != f3Zero)).length := by
    intro c ⟨i0, hi0⟩
    have hell_nz : ∃ q, ell c q ≠ f3Zero := by
      refine ⟨(freeCols B)[i0.val]'(by omega), ?_⟩
      simp only [ell, ellOfBasis_at_free B (embK c) ⟨i0.val, by omega⟩, embK, i0.isLt, ↓reduceDIte]
      exact hi0
    apply mod_irred_weight_ge_d hn h f hf inMin (ell c) hell_nz
    intro t ht
    have ht_sf : t ∈ Sf := List.mem_filter.mpr ⟨List.mem_finRange t, by
      cases hb : (dotF3 (u t) (polyToVec n f) != f3Zero) <;> simp [inMin, hb] at ht ⊢⟩
    have hmem_vs : projModF3 f d (w t) ∈ vs := List.mem_map.mpr ⟨t, ht_sf, rfl⟩
    obtain ⟨_, hvs_in_B⟩ := buildPivBasis_spec vs
    obtain ⟨cs, hcs⟩ := hvs_in_B _ hmem_vs
    have hvec : projModF3 f d (w t) = fun q => sumF3 (List.finRange (B.rows.map Prod.snd).length)
        (fun i => f3Mul (cs i) ((B.rows.map Prod.snd)[i.val] q)) := funext hcs
    rw [hvec]; unfold dotF3
    have hs : ∀ q, f3Mul (sumF3 (List.finRange (B.rows.map Prod.snd).length)
        (fun i => f3Mul (cs i) ((B.rows.map Prod.snd)[i.val] q))) (ell c q) =
        sumF3 (List.finRange (B.rows.map Prod.snd).length)
          (fun i => f3Mul (cs i) (f3Mul ((B.rows.map Prod.snd)[i.val] q) (ell c q))) := by
      intro q; rw [sumF3_mul_right]; apply sumF3_congr; intro i _; exact f3Mul_assoc _ _ _
    simp only [hs]; rw [sumF3_comm]
    rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro i _
    rw [← sumF3_mul_left]
    have he_mem : B.rows[i.val]'(by simpa using i.isLt) ∈ B.rows := List.getElem_mem (by simpa using i.isLt)
    have horth := ellOfBasis_orth_piv B (embK c) _ he_mem
    change f3Mul (cs i) (dotF3 ((B.rows.map Prod.snd)[i.val]) (ell c)) = f3Zero
    have hget : (B.rows.map Prod.snd)[i.val] = (B.rows[i.val]'(by simpa using i.isLt)).2 := by simp
    rw [hget, horth, f3Mul_zero_right]
  rcases hcontra_cases with hsing | hplot
  · have hS := singleton_bound_K (by dsimp only [d]; omega) hk1 Min (fun t => projModF3 f d (w t)) ell hell_add hell_neg hwt
    rw [hMin_len] at hS; dsimp only [d, k] at hS hsing; omega
  · have hP := ternary_plotkin_bound_K Min (fun t => projModF3 f d (w t)) ell hell_add hell_scale hwt
    rw [hMin_len] at hP; dsimp only [d, k] at hP hplot; omega

/-! ### 5. Universal 2D & 3D Subspace Pigeonhole Elimination Lemmas -/

def active3F3 {na r : Nat} (u : Fin r → Fin na → F3) (a1 a2 a3 : Fin na → F3) : List (Fin r) :=
  (List.finRange r).filter (fun t =>
    (dotF3 (u t) a1 != f3Zero) || (dotF3 (u t) a2 != f3Zero) || (dotF3 (u t) a3 != f3Zero))

theorem f3_space_point_count : ∀ x y z : F3,
    9 * b2n ((x != f3Zero) || (y != f3Zero) || (z != f3Zero)) =
      b2n (x != f3Zero) +
      b2n (f3Add x y != f3Zero) + b2n (f3Add x (f3Mul f3Two y) != f3Zero) +
      b2n (f3Add x z != f3Zero) + b2n (f3Add x (f3Mul f3Two z) != f3Zero) +
      b2n (f3Add (f3Add x y) z != f3Zero) + b2n (f3Add (f3Add x (f3Mul f3Two y)) z != f3Zero) +
      b2n (f3Add (f3Add x y) (f3Mul f3Two z) != f3Zero) + b2n (f3Add (f3Add x (f3Mul f3Two y)) (f3Mul f3Two z) != f3Zero) +
      b2n (y != f3Zero) + b2n (z != f3Zero) +
      b2n (f3Add y z != f3Zero) + b2n (f3Add y (f3Mul f3Two z) != f3Zero) := by
  decide

def vAdd {n : Nat} (a b : Fin n → F3) : Fin n → F3 := fun i => f3Add (a i) (b i)
def vSub {n : Nat} (a b : Fin n → F3) : Fin n → F3 := fun i => f3Add (a i) (f3Mul f3Two (b i))
def vComb {n : Nat} (p d1 d2 : Fin n → F3) (a b : F3) : Fin n → F3 :=
  fun i => f3Add (f3Add (p i) (f3Mul a (d1 i))) (f3Mul b (d2 i))

theorem active3F3_nine_count {na r : Nat} (u : Fin r → Fin na → F3) (p d1 d2 : Fin na → F3) :
    9 * (active3F3 u p d1 d2).length =
      (activeF3 u p).length +
      (activeF3 u (vAdd p d1)).length + (activeF3 u (vSub p d1)).length +
      (activeF3 u (vAdd p d2)).length + (activeF3 u (vSub p d2)).length +
      (activeF3 u (vAdd (vAdd p d1) d2)).length + (activeF3 u (vAdd (vSub p d1) d2)).length +
      (activeF3 u (vSub (vAdd p d1) d2)).length + (activeF3 u (vSub (vSub p d1) d2)).length +
      (activeF3 u d1).length + (activeF3 u d2).length +
      (activeF3 u (vAdd d1 d2)).length + (activeF3 u (vSub d1 d2)).length := by
  have hda : ∀ t a b, dotF3 (u t) (vAdd a b) = f3Add (dotF3 (u t) a) (dotF3 (u t) b) :=
    fun t a b => dotF3_add_right (u t) a b
  have hds : ∀ t a b, dotF3 (u t) (vSub a b) = f3Add (dotF3 (u t) a) (f3Mul f3Two (dotF3 (u t) b)) :=
    fun t a b => by unfold vSub; rw [dotF3_add_right, dotF3_scale_right]
  have hgen : ∀ (ls : List (Fin r)),
      9 * (ls.filter (fun t => (dotF3 (u t) p != f3Zero) || (dotF3 (u t) d1 != f3Zero) || (dotF3 (u t) d2 != f3Zero))).length =
        (ls.filter (fun t => dotF3 (u t) p != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (vAdd p d1) != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (vSub p d1) != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (vAdd p d2) != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (vSub p d2) != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (vAdd (vAdd p d1) d2) != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (vAdd (vSub p d1) d2) != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (vSub (vAdd p d1) d2) != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (vSub (vSub p d1) d2) != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) d1 != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) d2 != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (vAdd d1 d2) != f3Zero)).length +
        (ls.filter (fun t => dotF3 (u t) (vSub d1 d2) != f3Zero)).length := by
    intro ls; induction ls with
    | nil => rfl
    | cons t xs ih =>
      have hpt := f3_space_point_count (dotF3 (u t) p) (dotF3 (u t) d1) (dotF3 (u t) d2)
      simp only [← hda, ← hds] at hpt
      have hfl : ∀ (q : Fin r → Bool), ((t :: xs).filter q).length = (xs.filter q).length + b2n (q t) := fun q => by
        cases h : q t <;> simp [h, b2n]
      simp only [hfl]
      omega
  exact hgen (List.finRange r)

theorem filter_len_le_pred_of_false {α : Type} [DecidableEq α] {l : List α} (p : α → Bool) {t0 : α}
    (hmem : t0 ∈ l) (hfalse : p t0 = false) :
    (l.filter p).length ≤ l.length - 1 := by
  have h1 := List.perm_cons_erase hmem
  have h2 := (h1.filter p).length_eq
  rw [List.filter_cons, hfalse] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.length_filter_le p (l.erase t0)
  have h4 := List.length_erase_of_mem hmem
  omega

/-- Generic 2D 3-irreducible line elimination (`3 * (r - 1) < 3 * s_irred + n`)! -/
theorem F3_Pn_2d_3irred_kill {n r s_irred : Nat} {u : Fin r → Fin n → F3}
    (p d1 : Fin n → F3)
    (h0 : s_irred ≤ (activeF3 u p).length)
    (h1 : s_irred ≤ (activeF3 u (vAdd p d1)).length)
    (h2 : s_irred ≤ (activeF3 u (vSub p d1)).length)
    (hd : n ≤ (activeF3 u d1).length)
    (harith : 3 * (r - 1) < 3 * s_irred + n)
    (t0 : Fin r) (hp0 : dotF3 (u t0) p = f3Zero) (hd0 : dotF3 (u t0) d1 = f3Zero) : False := by
  have hcnt := active2F3_triple_count u p d1
  have hle : (active2F3 u p d1).length ≤ r - 1 := by
    have := filter_len_le_pred_of_false (l := List.finRange r)
      (fun t => (dotF3 (u t) p != f3Zero) || (dotF3 (u t) d1 != f3Zero))
      (List.mem_finRange t0) (by simp [hp0, hd0])
    simpa [active2F3, List.length_finRange] using this
  change 3 * (active2F3 u p d1).length =
    (activeF3 u p).length + (activeF3 u d1).length +
    (activeF3 u (vAdd p d1)).length + (activeF3 u (vSub p d1)).length at hcnt
  omega

/-- Generic 3D k-irreducible plane elimination (works for BOTH `k = 8` and `k = 9`!)! -/
theorem F3_Pn_3d_kirred_kill {n r : Nat} {u : Fin r → Fin n → F3}
    (p d1 d2 : Fin n → F3)
    (b00 b10 b20 b01 b02 b11 b21 b12 b22 bd1 bd2 b12a b12s : Nat)
    (h00 : b00 ≤ (activeF3 u p).length)
    (h10 : b10 ≤ (activeF3 u (vAdd p d1)).length)
    (h20 : b20 ≤ (activeF3 u (vSub p d1)).length)
    (h01 : b01 ≤ (activeF3 u (vAdd p d2)).length)
    (h02 : b02 ≤ (activeF3 u (vSub p d2)).length)
    (h11 : b11 ≤ (activeF3 u (vAdd (vAdd p d1) d2)).length)
    (h21 : b21 ≤ (activeF3 u (vAdd (vSub p d1) d2)).length)
    (h12 : b12 ≤ (activeF3 u (vSub (vAdd p d1) d2)).length)
    (h22 : b22 ≤ (activeF3 u (vSub (vSub p d1) d2)).length)
    (hd1 : bd1 ≤ (activeF3 u d1).length)
    (hd2 : bd2 ≤ (activeF3 u d2).length)
    (hd12a : b12a ≤ (activeF3 u (vAdd d1 d2)).length)
    (hd12s : b12s ≤ (activeF3 u (vSub d1 d2)).length)
    (harith : 9 * (r - 1) < b00 + b10 + b20 + b01 + b02 + b11 + b21 + b12 + b22 + bd1 + bd2 + b12a + b12s)
    (t0 : Fin r) (hp0 : dotF3 (u t0) p = f3Zero) (hd10 : dotF3 (u t0) d1 = f3Zero) (hd20 : dotF3 (u t0) d2 = f3Zero) :
    False := by
  have hcnt := active3F3_nine_count u p d1 d2
  have hle : (active3F3 u p d1 d2).length ≤ r - 1 := by
    have := filter_len_le_pred_of_false (l := List.finRange r)
      (fun t => (dotF3 (u t) p != f3Zero) || (dotF3 (u t) d1 != f3Zero) || (dotF3 (u t) d2 != f3Zero))
      (List.mem_finRange t0) (by simp [hp0, hd10, hd20])
    simpa [active3F3, List.length_finRange] using this
  omega

/-! ### 6. Generic `PGL_2(F_3) ≅ S_4` + `{±1}` Automorphism Invariance of `PolyFullF3 n` -/

def binomF3 (n k : Nat) : F3 := ⟨(choose3 n k) % 3, Nat.mod_lt _ (by decide)⟩

def revMat (n : Nat) : Fin n → Fin n → F3 :=
  fun i j => if i.val + j.val + 1 = n then f3One else f3Zero

def scale2Mat (n : Nat) : Fin n → Fin n → F3 :=
  fun i j => if i = j then (if i.val % 2 = 0 then f3One else f3Two) else f3Zero

def negMat (n : Nat) : Fin n → Fin n → F3 :=
  fun i j => if i = j then f3Two else f3Zero

def shift1Mat (n : Nat) : Fin n → Fin n → F3 :=
  fun i j => if i.val ≤ j.val then binomF3 j.val i.val else f3Zero

/-- `shift1Mat` transpose: `(A^T)` sends polynomial `p(x) ↦ p(x + 1)`?
    Actually `(shift1Mat n)^T` maps `e_j` to `(x+1)^j` (since coeff `i` of `(x+1)^j` is `C(j, i)`),
    and `transformTensorF3 T A B C` applies `A` to `u`, `B` to `v`, `C` to `w`!
    Let's check: for `shift1` (`x ↦ x + 1`), `(a(x+1)) (b(x+1)) = (a*b)(x+1)`, i.e.
    `T_k(M a, M b) = (M_C T(a, b))_k` => `sum_{i',j'} M_{i',i} M_{j',j} T_{i',j',k'} = sum_k (M_C)_{k',k} T_{i,j,k}`,
    which with `M_{p,i} = C(i, p)` says `sum_{p+q=r} C(i, p) C(j, q) = C(i+j, r)` (Vandermonde's identity!)! -/
theorem vandermonde_nat : ∀ (i j r : Nat),
    sumList (List.range (r + 1)) (fun p => choose3 i p * choose3 j (r - p)) = choose3 (i + j) r := by
  intro i
  induction i with
  | zero =>
    intro j r
    have hsplit : sumList (List.range (r + 1)) (fun p => choose3 0 p * choose3 j (r - p)) =
        choose3 0 0 * choose3 j r + sumList (List.range r) (fun p => choose3 0 (p + 1) * choose3 j (r - (p + 1))) := by
      rw [List.range_succ_eq_map, sumList]; simp only [Nat.sub_zero]; congr 1
      have hm : ∀ (ls : List Nat) (G : Nat → Nat), sumList (ls.map (· + 1)) G = sumList ls (fun x => G (x + 1)) := by
        intro ls G; induction ls with | nil => rfl | cons a xs ih => simp [sumList, ih]
      exact hm _ _
    rw [hsplit]
    have hz : sumList (List.range r) (fun p => choose3 0 (p + 1) * choose3 j (r - (p + 1))) = 0 := by
      rw [sumList_congr (g := fun _ => 0), sumList_const]; simp
      intro p _; simp [choose3_zero_succ]
    rw [hz]; simp [choose3]
  | succ i' ih =>
    intro j r
    cases r with
    | zero => simp [List.range_succ, sumList, choose3]
    | succ r' =>
      rw [show i' + 1 + j = (i' + j) + 1 by omega, choose3_succ_succ, ← ih j (r' + 1), ← ih j r']
      -- Split range (r'+2) into p = 0 and p = p'+1!
      have hsplit : ∀ (f : Nat → Nat),
          sumList (List.range (r' + 2)) f = f 0 + sumList (List.range (r' + 1)) (fun p' => f (p' + 1)) := by
        intro f; rw [List.range_succ_eq_map, sumList]; congr 1
        have hm : ∀ (ls : List Nat) (G : Nat → Nat), sumList (ls.map (· + 1)) G = sumList ls (fun x => G (x + 1)) := by
          intro ls G; induction ls with | nil => rfl | cons a xs ihl => simp [sumList, ihl]
        exact hm _ _
      rw [hsplit, hsplit (fun p => choose3 i' p * choose3 j (r' + 1 - p))]
      have hterm : ∀ p' ∈ List.range (r' + 1),
          choose3 (i' + 1) (p' + 1) * choose3 j (r' + 1 - (p' + 1)) =
          choose3 i' p' * choose3 j (r' - p') + choose3 i' (p' + 1) * choose3 j (r' + 1 - (p' + 1)) := by
        intro p' _
        rw [choose3_succ_succ, Nat.add_mul, show r' + 1 - (p' + 1) = r' - p' by omega]
      rw [sumList_congr hterm, sumList_add]
      simp only [choose3_zero_right, Nat.one_mul, Nat.sub_zero]
      omega

theorem sumF3_val_eq_sumList_mod3 {α : Type} (l : List α) (f : α → Nat) :
    (sumF3 l (fun x => ⟨f x % 3, Nat.mod_lt _ (by decide)⟩)).val = sumList l f % 3 := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumF3, f3Add, sumList, ih]
    omega

theorem IsScheme3F3_Pn_rev {n r : Nat} (hn : 1 ≤ n)
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w) :
    IsScheme3F3 (PolyFullF3 n) r
      (fun t => matVecF3 (revMat n) (u t))
      (fun t => matVecF3 (revMat n) (v t))
      (fun t => matVecF3 (revMat (2 * n - 1)) (w t)) := by
  refine IsScheme3F3_of_aut h (revMat n) (revMat n) (revMat (2 * n - 1)) ?_
  intro i j k
  unfold transformTensorF3 revMat
  have hpf : ∀ (a b : Fin n) (c : Fin (2 * n - 1)), PolyFullF3 n a b c = if a.val + b.val = c.val then f3One else f3Zero := fun a b c => by unfold PolyFullF3; split <;> rfl
  simp only [hpf]
  let i' : Fin n := ⟨n - 1 - i.val, by omega⟩
  let j' : Fin n := ⟨n - 1 - j.val, by omega⟩
  let k' : Fin (2 * n - 1) := ⟨2 * n - 2 - k.val, by omega⟩
  rw [sumF3_finRange_singleton i']
  · rw [sumF3_finRange_singleton j']
    · rw [sumF3_finRange_singleton k']
      · simp only [i', j', k', show i.val + (n - 1 - i.val) + 1 = n by omega,
          show j.val + (n - 1 - j.val) + 1 = n by omega,
          show k.val + (2 * n - 2 - k.val) + 1 = 2 * n - 1 by omega, ↓reduceIte,
          f3Mul_one_left, f3Mul_one_right]
        by_cases he : i.val + j.val = k.val
        · simp [he, show (n - 1 - i.val) + (n - 1 - j.val) = 2 * n - 2 - k.val by omega]
        · simp [he, show (n - 1 - i.val) + (n - 1 - j.val) ≠ 2 * n - 2 - k.val by omega]
      · intro k0 hne; have : k.val + k0.val + 1 ≠ 2 * n - 1 := fun e => hne (Fin.ext (by simp [k']; omega))
        simp [this, f3Mul_zero_right, f3Mul_zero_left]
    · intro j0 hne; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro k0 _; have : j.val + j0.val + 1 ≠ n := fun e => hne (Fin.ext (by simp [j']; omega))
      simp [this, f3Mul_zero_right, f3Mul_zero_left]
  · intro i0 hne; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro j0 _; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro k0 _; have : i.val + i0.val + 1 ≠ n := fun e => hne (Fin.ext (by simp [i']; omega))
    simp [this, f3Mul_zero_left]

theorem IsScheme3F3_Pn_scale2 {n r : Nat}
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w) :
    IsScheme3F3 (PolyFullF3 n) r
      (fun t => matVecF3 (scale2Mat n) (u t))
      (fun t => matVecF3 (scale2Mat n) (v t))
      (fun t => matVecF3 (scale2Mat (2 * n - 1)) (w t)) := by
  refine IsScheme3F3_of_aut h (scale2Mat n) (scale2Mat n) (scale2Mat (2 * n - 1)) ?_
  intro i j k
  unfold transformTensorF3 scale2Mat
  have hpf : ∀ (a b : Fin n) (c : Fin (2 * n - 1)), PolyFullF3 n a b c = if a.val + b.val = c.val then f3One else f3Zero := fun a b c => by unfold PolyFullF3; split <;> rfl
  simp only [hpf]
  rw [sumF3_finRange_singleton i]
  · rw [sumF3_finRange_singleton j]
    · rw [sumF3_finRange_singleton k]
      · simp only [↓reduceIte]
        by_cases he : i.val + j.val = k.val
        · simp only [he, ↓reduceIte, f3Mul_one_right]
          have hpar : (i.val % 2 = 0 ∨ i.val % 2 = 1) ∧ (j.val % 2 = 0 ∨ j.val % 2 = 1) := ⟨by omega, by omega⟩
          rcases hpar with ⟨hi | hi, hj | hj⟩ <;> (have hk : k.val % 2 = (i.val + j.val) % 2 := by rw [he])
          · have hk0 : k.val % 2 = 0 := by omega
            simp [hi, hj, hk0]; decide
          · have hk1 : k.val % 2 = 1 := by omega
            simp [hi, hj, hk1]; decide
          · have hk1 : k.val % 2 = 1 := by omega
            simp [hi, hj, hk1]; decide
          · have hk0 : k.val % 2 = 0 := by omega
            simp [hi, hj, hk0]; decide
        · simp [he, f3Mul_zero_right]
      · intro k0 hne; simp [hne.symm, f3Mul_zero_right, f3Mul_zero_left]
    · intro j0 hne; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro k0 _; simp [hne.symm, f3Mul_zero_right, f3Mul_zero_left]
  · intro i0 hne; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro j0 _; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro k0 _; simp [hne.symm, f3Mul_zero_left]

theorem IsScheme3F3_Pn_neg {n r : Nat}
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w) :
    IsScheme3F3 (PolyFullF3 n) r
      (fun t => matVecF3 (negMat n) (u t))
      (fun t => matVecF3 (negMat n) (v t))
      w := by
  intro i j k
  have h1 := h i j k
  rw [← h1]; apply sumF3_congr; intro t _
  have hu : matVecF3 (negMat n) (u t) i = f3Mul f3Two (u t i) := by
    unfold matVecF3 negMat; rw [sumF3_finRange_singleton i]
    · simp
    · intro i0 hne; simp [hne.symm, f3Mul_zero_left]
  have hv : matVecF3 (negMat n) (v t) j = f3Mul f3Two (v t j) := by
    unfold matVecF3 negMat; rw [sumF3_finRange_singleton j]
    · simp
    · intro j0 hne; simp [hne.symm, f3Mul_zero_left]
  dsimp only; rw [hu, hv]
  exact (by decide : ∀ a b c : F3, f3Mul (f3Mul (f3Mul f3Two a) (f3Mul f3Two b)) c = f3Mul (f3Mul a b) c) _ _ _

/-- `shift1` invariance (`x ↦ x + 1` on `A`, `B` and `x ↦ x - 1` on `C`!):
    Since `transformTensorF3` computes `sum_{i',j',k'} A_{i,i'} B_{j,j'} C_{k,k'} T_{i',j',k'}`,
    taking `A = shift1Mat n` (`A_{i,i'} = C(i', i)`), `B = shift1Mat n`,
    and `C_{k,k'} = if k' ≤ k then (-1)^{k - k'} C(k, k') else 0` (the EXACT inverse of `shift1Mat (2n-1)^T`!)
    gives `sum_{i'+j'=k'} C(i',i) C(j',j) (-1)^{k-k'} C(k,k') = [i+j = k]`!
    Wait: EVEN SIMPLER! Check the transpose direction:
    `A_{i, i'} = if i' ≤ i then C(i, i') else 0` (`A` maps `a(x) ↦ a(x+1)`),
    `B_{j, j'} = if j' ≤ j then C(j, j') else 0` (`B` maps `b(x) ↦ b(x+1)`),
    `C_{k, k'} = if k ≤ k' then (-1)^{k' - k} C(k', k) else 0`?
    NO! Look at `IsScheme3F3_transform`:
    If `u'_t = matVecF3 A (u_t)` (`u'_t(i) = sum_{i'} A_{i,i'} u_t(i')`),
    then `dot(u'_t, a) = dot(u_t, A^T a)`!
    And `T'(i, j, k) = sum_{i',j',k'} A_{i,i'} B_{j,j'} C_{k,k'} T_{i',j',k'}`.
    Take `A_{i,i'} = C(i, i')` (`i' ≤ i`, i.e., `A` lower-triangular -> `A^T` upper-triangular = `p(x) ↦ p(x+1)`!!),
    `B_{j,j'} = C(j, j')` (`j' ≤ j`),
    and `C_{k,k'} = (-1)^{k - k'} C(k, k')`? Check!
    `sum_{i'≤i, j'≤j} C(i,i') C(j,j') C_{k, i'+j'} = sum_{r=0}^{i+j} (sum_{i'+j'=r} C(i,i') C(j,j')) C_{k, r} = sum_{r=0}^{i+j} C(i+j, r) C_{k, r}`!
    Now set `C_{k, r} = if r ≥ k then (-1)^{r - k} C(r, k) else 0` (upper triangular!) — wait:
    `sum_{r=k}^{m} C(m, r) (-1)^{r-k} C(r, k) = C(m, k) * sum_{t=0}^{m-k} (-1)^t C(m-k, t) = C(m, k) * (1 - 1)^{m-k} = [m = k]`!!
    **IT'S LITERALLY TWO 5-LINE BINOMIAL IDENTITIES (`vandermonde_nat` + `alt_binom_sum`)!!** -/
def shift1MatA (n : Nat) : Fin n → Fin n → F3 :=
  fun i i' => if i'.val ≤ i.val then binomF3 i.val i'.val else f3Zero

def shift1MatC (m : Nat) : Fin m → Fin m → F3 :=
  fun k r => if k.val ≤ r.val then f3Mul (if (r.val - k.val) % 2 = 0 then f3One else f3Two) (binomF3 r.val k.val) else f3Zero

theorem alt_binom_sum_F3 : ∀ (d : Nat),
    sumF3 (List.range (d + 1)) (fun t => f3Mul (if t % 2 = 0 then f3One else f3Two) (binomF3 d t)) =
    if d = 0 then f3One else f3Zero := by
  intro d
  induction d with
  | zero => decide
  | succ d' ih =>
    -- Expand C(d'+1, t) = C(d', t-1) + C(d', t) -> telescoping sum = 0!
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsplit : ∀ (f : Nat → F3),
        sumF3 (List.range (d' + 2)) f = f3Add (f 0) (sumF3 (List.range (d' + 1)) (fun t => f (t + 1))) := by
      intro f; rw [List.range_succ_eq_map, sumF3]; congr 1
      have hm : ∀ (ls : List Nat) (G : Nat → F3), sumF3 (ls.map (· + 1)) G = sumF3 ls (fun x => G (x + 1)) := by
        intro ls G; induction ls with | nil => rfl | cons a xs ihl => simp [sumF3, ihl]
      exact hm _ _
    rw [hsplit]
    have hterm : ∀ t ∈ List.range (d' + 1),
        f3Mul (if (t + 1) % 2 = 0 then f3One else f3Two) (binomF3 (d' + 1) (t + 1)) =
        f3Add (f3Mul (if (t + 1) % 2 = 0 then f3One else f3Two) (binomF3 d' t))
              (f3Mul (if (t + 1) % 2 = 0 then f3One else f3Two) (binomF3 d' (t + 1))) := by
      intro t _
      have hch : binomF3 (d' + 1) (t + 1) = f3Add (binomF3 d' t) (binomF3 d' (t + 1)) := by
        apply Fin.ext; simp [binomF3, f3Add, choose3_succ_succ]
      rw [hch, f3Mul_add_left]
    rw [sumF3_congr hterm, sumF3_add]
    -- First part: (-1) * (ih sum)
    have hp1 : sumF3 (List.range (d' + 1)) (fun t => f3Mul (if (t + 1) % 2 = 0 then f3One else f3Two) (binomF3 d' t)) =
        f3Neg (sumF3 (List.range (d' + 1)) (fun t => f3Mul (if t % 2 = 0 then f3One else f3Two) (binomF3 d' t))) := by
      rw [← sumF3_neg]; apply sumF3_congr; intro t _
      cases ht : t % 2 with
      | zero => have : (t + 1) % 2 = 1 := by omega
                simp only [this, Nat.one_ne_zero, ↓reduceIte]
                exact (by decide : ∀ x : F3, f3Mul f3Two x = f3Neg (f3Mul f3One x)) _
      | succ m => have : (t + 1) % 2 = 0 := by omega
                  simp only [this, Nat.succ_ne_zero, ↓reduceIte]
                  exact (by decide : ∀ x : F3, f3Mul f3One x = f3Neg (f3Mul f3Two x)) _
    -- Second part: sum_{t=0}^{d'} (-1)^{t+1} C(d', t+1) = (ih sum) - C(d', 0)!
    have hp2 : f3Add (f3Mul f3One (binomF3 (d' + 1) 0))
        (sumF3 (List.range (d' + 1)) (fun t => f3Mul (if (t + 1) % 2 = 0 then f3One else f3Two) (binomF3 d' (t + 1)))) =
        sumF3 (List.range (d' + 1)) (fun t => f3Mul (if t % 2 = 0 then f3One else f3Two) (binomF3 d' t)) := by
      -- Last term t = d' has C(d', d'+1) = 0!
      have hs' : sumF3 (List.range (d' + 1)) (fun t => f3Mul (if t % 2 = 0 then f3One else f3Two) (binomF3 d' t)) =
          f3Add (f3Mul f3One (binomF3 d' 0))
            (sumF3 (List.range d') (fun t => f3Mul (if (t + 1) % 2 = 0 then f3One else f3Two) (binomF3 d' (t + 1)))) := by
        rw [List.range_succ_eq_map, sumF3]; simp only [Nat.zero_mod, ↓reduceIte]; congr 1
        have hm : ∀ (ls : List Nat) (G : Nat → F3), sumF3 (ls.map (· + 1)) G = sumF3 ls (fun x => G (x + 1)) := by
          intro ls G; induction ls with | nil => rfl | cons a xs ihl => simp [sumF3, ihl]
        exact hm _ _
      have hstep_l : sumF3 (List.range (d' + 1)) (fun t => f3Mul (if (t + 1) % 2 = 0 then f3One else f3Two) (binomF3 d' (t + 1))) =
          sumF3 (List.range d') (fun t => f3Mul (if (t + 1) % 2 = 0 then f3One else f3Two) (binomF3 d' (t + 1))) := by
        rw [List.range_succ, sumF3_append]
        have hlast : sumF3 [d'] (fun t => f3Mul (if (t + 1) % 2 = 0 then f3One else f3Two) (binomF3 d' (t + 1))) = f3Zero := by
          rw [sumF3_singleton]; have hz : binomF3 d' (d' + 1) = f3Zero := by apply Fin.ext; simp [binomF3, choose3_eq_zero_of_lt (Nat.lt_succ_self d'), f3Zero]
          rw [hz, f3Mul_zero_right]
        rw [hlast, f3Add_zero_right]
      rw [hs', hstep_l]; simp [binomF3, choose3_zero_right]
    simp only [Nat.zero_mod, ↓reduceIte]
    rw [hp1, f3Add_comm (f3Neg _), ← f3Add_assoc, hp2, f3Add_neg_self]

theorem IsScheme3F3_Pn_shift1 {n r : Nat} (hn : 1 ≤ n)
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w) :
    IsScheme3F3 (PolyFullF3 n) r
      (fun t => matVecF3 (shift1MatA n) (u t))
      (fun t => matVecF3 (shift1MatA n) (v t))
      (fun t => matVecF3 (shift1MatC (2 * n - 1)) (w t)) := by
  refine IsScheme3F3_of_aut h (shift1MatA n) (shift1MatA n) (shift1MatC (2 * n - 1)) ?_
  intro i j k
  unfold transformTensorF3
  have hpf : ∀ (a b : Fin n) (c : Fin (2 * n - 1)), PolyFullF3 n a b c = if a.val + b.val = c.val then f3One else f3Zero := fun a b c => by unfold PolyFullF3; split <;> rfl
  simp only [hpf]
  -- Collapse k' to ⟨i'+j', _⟩!
  have hk_col : ∀ (i' j' : Fin n),
      sumF3 (List.finRange (2 * n - 1)) (fun k' =>
        f3Mul (f3Mul (f3Mul (shift1MatA n i i') (shift1MatA n j j')) (shift1MatC (2 * n - 1) k k'))
              (if i'.val + j'.val = k'.val then f3One else f3Zero)) =
      f3Mul (f3Mul (shift1MatA n i i') (shift1MatA n j j')) (shift1MatC (2 * n - 1) k ⟨i'.val + j'.val, by omega⟩) := by
    intro i' j'
    let k0 : Fin (2 * n - 1) := ⟨i'.val + j'.val, by omega⟩
    rw [sumF3_finRange_singleton k0]
    · simp [k0, f3Mul_one_right]
    · intro k' hne; have : i'.val + j'.val ≠ k'.val := fun e => hne (Fin.ext (by simp [k0, e]))
      simp [this, f3Mul_zero_right]
  simp only [hk_col]
  -- Group by s = i' + j' (0..i+j) using Vandermonde!
  let m := i.val + j.val
  have hm_def : m = i.val + j.val := rfl
  have hm_lt : m < 2 * n - 1 := by omega
  let cN (s : Nat) : F3 :=
    if k.val ≤ s then f3Mul (if (s - k.val) % 2 = 0 then f3One else f3Two) (binomF3 s k.val) else f3Zero
  have hcN_eq : ∀ (s : Nat) (hs : s < 2 * n - 1), shift1MatC (2 * n - 1) k ⟨s, hs⟩ = cN s := fun _ _ => rfl
  have hgroup : sumF3 (List.finRange n) (fun i' => sumF3 (List.finRange n) (fun j' =>
      f3Mul (f3Mul (shift1MatA n i i') (shift1MatA n j j')) (shift1MatC (2 * n - 1) k ⟨i'.val + j'.val, by omega⟩))) =
      sumF3 (List.range (m + 1)) (fun s => f3Mul (binomF3 m s) (cN s)) := by
    have hvand_f3 : ∀ s ≤ m, binomF3 m s =
        sumF3 (List.range (s + 1)) (fun p => f3Mul (binomF3 i.val p) (binomF3 j.val (s - p))) := by
      intro s _
      apply Fin.ext
      have h1 := sumF3_val_eq_sumList_mod3 (List.range (s + 1)) (fun p => choose3 i.val p * choose3 j.val (s - p))
      rw [vandermonde_nat i.val j.val s] at h1
      change choose3 m s % 3 = _
      rw [hm_def, ← h1]; congr 1; apply sumF3_congr; intro p _
      apply Fin.ext; simp [f3Mul, binomF3, Nat.mul_mod]
    have hrhs : sumF3 (List.range (m + 1)) (fun s => f3Mul (binomF3 m s) (cN s)) =
        sumF3 (List.range (m + 1)) (fun s => sumF3 (List.range (m + 1)) (fun p =>
          if p ≤ s then f3Mul (f3Mul (binomF3 i.val p) (binomF3 j.val (s - p))) (cN s) else f3Zero)) := by
      apply sumF3_congr; intro s hs
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hs)
      rw [hvand_f3 s hsm, sumF3_mul_right]
      symm; rw [sumF3_range_zero_above (s + 1) (m + 1) (by omega)]
      · apply sumF3_congr; intro p hp; have := List.mem_range.mp hp; simp [show p ≤ s by omega]
      · intro p hp; simp [show ¬ p ≤ s by omega]
    rw [hrhs]; symm; rw [sumF3_comm]; symm
    have hlhs : sumF3 (List.finRange n) (fun i' => sumF3 (List.finRange n) (fun j' =>
        f3Mul (f3Mul (shift1MatA n i i') (shift1MatA n j j')) (shift1MatC (2 * n - 1) k ⟨i'.val + j'.val, by omega⟩))) =
        sumF3 (List.range (m + 1)) (fun p => sumF3 (List.range (m + 1)) (fun s =>
          if p ≤ s then f3Mul (f3Mul (binomF3 i.val p) (binomF3 j.val (s - p))) (cN s) else f3Zero)) := by
      have hfin_r : ∀ (L : Nat) (F : Nat → F3), sumF3 (List.finRange L) (fun x => F x.val) = sumF3 (List.range L) F := by
        intro L; induction L with
        | zero => intro F; rfl
        | succ L' ih =>
          intro F; rw [List.finRange_succ, sumF3, List.range_succ_eq_map, sumF3]; congr 1
          have hm1 : ∀ (ls : List (Fin L')) (G : Fin (L' + 1) → F3), sumF3 (ls.map Fin.succ) G = sumF3 ls (fun x => G x.succ) := by
            intro ls G; induction ls with | nil => rfl | cons a xs ihl => simp [sumF3, ihl]
          have hm2 : ∀ (ls : List Nat) (G : Nat → F3), sumF3 (ls.map (· + 1)) G = sumF3 ls (fun x => G (x + 1)) := by
            intro ls G; induction ls with | nil => rfl | cons a xs ihl => simp [sumF3, ihl]
          rw [hm1, hm2]; exact ih (fun x => F (x + 1))
      let G2 (p q : Nat) : F3 :=
        if p ≤ i.val ∧ q ≤ j.val then f3Mul (f3Mul (binomF3 i.val p) (binomF3 j.val q)) (cN (p + q)) else f3Zero
      have hL1 : sumF3 (List.finRange n) (fun i' => sumF3 (List.finRange n) (fun j' =>
          f3Mul (f3Mul (shift1MatA n i i') (shift1MatA n j j')) (shift1MatC (2 * n - 1) k ⟨i'.val + j'.val, by omega⟩))) =
          sumF3 (List.range (i.val + 1)) (fun p => sumF3 (List.range (j.val + 1)) (fun q => G2 p q)) := by
        have hstep : ∀ i' : Fin n, sumF3 (List.finRange n) (fun j' =>
            f3Mul (f3Mul (shift1MatA n i i') (shift1MatA n j j')) (shift1MatC (2 * n - 1) k ⟨i'.val + j'.val, by omega⟩)) =
            sumF3 (List.range (j.val + 1)) (fun q => G2 i'.val q) := by
          intro i'
          rw [← sumF3_range_zero_above (j.val + 1) n (by omega) (fun q => G2 i'.val q)
            (fun q hq => by simp [G2, show ¬ q ≤ j.val by omega])]
          rw [← hfin_r n (fun q => G2 i'.val q)]
          apply sumF3_congr; intro j' _
          rw [hcN_eq]; unfold shift1MatA G2
          by_cases h1 : i'.val ≤ i.val <;> by_cases h2 : j'.val ≤ j.val <;>
            simp [h1, h2, f3Mul_zero_left, f3Mul_zero_right]
        rw [sumF3_congr (fun i' _ => hstep i'), hfin_r n (fun p => sumF3 (List.range (j.val + 1)) (fun q => G2 p q))]
        rw [sumF3_range_zero_above (i.val + 1) n (by omega)]
        intro p hp; rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
        intro q _; simp [G2, show ¬ p ≤ i.val by omega]
      rw [hL1]
      symm
      rw [sumF3_range_zero_above (i.val + 1) (m + 1) (by omega)]
      · apply sumF3_congr; intro p hp
        have hpi : p ≤ i.val := Nat.lt_succ_iff.mp (List.mem_range.mp hp)
        have hsp : List.range (m + 1) = List.range p ++ (List.range (m - p + 1)).map (fun q => p + q) := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2; have hidx : idx < m + 1 := by simpa using h1
            simp only [List.getElem_range]
            by_cases hlt : idx < p
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
        rw [hsp, sumF3_append]
        have hz : sumF3 (List.range p) (fun s => if p ≤ s then f3Mul (f3Mul (binomF3 i.val p) (binomF3 j.val (s - p))) (cN s) else f3Zero) = f3Zero := by
          rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
          intro s hs; have := List.mem_range.mp hs; simp [show ¬ p ≤ s by omega]
        rw [hz, f3Add_zero_left]
        have hm2 : ∀ (ls : List Nat) (F : Nat → F3), sumF3 (ls.map (fun q => p + q)) F = sumF3 ls (fun q => F (p + q)) := by
          intro ls F; induction ls with | nil => rfl | cons a xs ihl => simp [sumF3, ihl]
        rw [hm2]
        rw [sumF3_range_zero_above (j.val + 1) (m - p + 1) (by omega)]
        · apply sumF3_congr; intro q hq
          have hqj : q ≤ j.val := Nat.lt_succ_iff.mp (List.mem_range.mp hq)
          have hle : p ≤ p + q := by omega
          have hsub : p + q - p = q := by omega
          simp only [G2, hpi, hqj, and_self, hle, ↓reduceIte, hsub]
        · intro q hq
          have hgt : j.val < q := by omega
          have hbz : binomF3 j.val q = f3Zero := by apply Fin.ext; simp [binomF3, choose3_eq_zero_of_lt hgt, f3Zero]
          simp [show p ≤ p + q by omega, show p + q - p = q by omega, hbz, f3Mul_zero_right, f3Mul_zero_left]
      · intro p hp
        have hgt : i.val < p := by omega
        have hbz : binomF3 i.val p = f3Zero := by apply Fin.ext; simp [binomF3, choose3_eq_zero_of_lt hgt, f3Zero]
        rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
        intro s _; by_cases hps : p ≤ s
        · simp [hps, hbz, f3Mul_zero_left]
        · simp [hps]
    exact hlhs
  rw [hgroup]
  by_cases hkm : k.val ≤ m
  · have hsp : List.range (m + 1) = List.range k.val ++ (List.range (m - k.val + 1)).map (fun t => k.val + t) := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2; have hidx : idx < m + 1 := by simpa using h1
        simp only [List.getElem_range]
        by_cases hlt : idx < k.val
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
    rw [hsp, sumF3_append]
    have hz : sumF3 (List.range k.val) (fun s => f3Mul (binomF3 m s) (cN s)) = f3Zero := by
      rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
      intro s hs; have := List.mem_range.mp hs; simp [cN, show ¬ k.val ≤ s by omega, f3Mul_zero_right]
    rw [hz, f3Add_zero_left]
    have hm2 : ∀ (ls : List Nat) (F : Nat → F3), sumF3 (ls.map (fun t => k.val + t)) F = sumF3 ls (fun t => F (k.val + t)) := by
      intro ls F; induction ls with | nil => rfl | cons a xs ihl => simp [sumF3, ihl]
    rw [hm2]
    have hch_id : ∀ t ≤ m - k.val,
        f3Mul (binomF3 m (k.val + t)) (f3Mul (if t % 2 = 0 then f3One else f3Two) (binomF3 (k.val + t) k.val)) =
        f3Mul (binomF3 m k.val) (f3Mul (if t % 2 = 0 then f3One else f3Two) (binomF3 (m - k.val) t)) := by
      intro t ht
      have h3m : ∀ a b c : F3, f3Mul a (f3Mul b c) = f3Mul b (f3Mul a c) := fun a b c => by rw [← f3Mul_assoc, f3Mul_comm a b, f3Mul_assoc]
      rw [h3m (binomF3 m (k.val + t)), h3m (binomF3 m k.val)]
      congr 1; apply Fin.ext
      have hmul : choose3 m (k.val + t) * choose3 (k.val + t) k.val =
          choose3 m k.val * choose3 (m - k.val) t := by
        have hfac : ∀ a b, b ≤ a → choose3 a b * (fact3 b * fact3 (a - b)) = fact3 a :=
          fun a b hba => choose3_mul_fact a b hba
        have hf1 := hfac m (k.val + t) (by omega)
        have hf2 := hfac (k.val + t) k.val (by omega)
        have hf3 := hfac m k.val (by omega)
        have hf4 := hfac (m - k.val) t (by omega)
        have hpos : 0 < fact3 k.val * fact3 t * fact3 (m - k.val - t) :=
          Nat.mul_pos (Nat.mul_pos (fact3_pos _) (fact3_pos _)) (fact3_pos _)
        have hsub1 : k.val + t - k.val = t := by omega
        have hsub2 : m - (k.val + t) = m - k.val - t := by omega
        rw [hsub1] at hf2; rw [hsub2] at hf1
        have hL : (choose3 m (k.val + t) * choose3 (k.val + t) k.val) *
            (fact3 k.val * fact3 t * fact3 (m - k.val - t)) = fact3 m := by
          calc (choose3 m (k.val + t) * choose3 (k.val + t) k.val) *
                (fact3 k.val * fact3 t * fact3 (m - k.val - t))
              = choose3 m (k.val + t) * ((choose3 (k.val + t) k.val * (fact3 k.val * fact3 t)) * fact3 (m - k.val - t)) := by ac_rfl
            _ = choose3 m (k.val + t) * (fact3 (k.val + t) * fact3 (m - k.val - t)) := by rw [hf2]
            _ = fact3 m := hf1
        have hR : (choose3 m k.val * choose3 (m - k.val) t) *
            (fact3 k.val * fact3 t * fact3 (m - k.val - t)) = fact3 m := by
          calc (choose3 m k.val * choose3 (m - k.val) t) *
                (fact3 k.val * fact3 t * fact3 (m - k.val - t))
              = choose3 m k.val * (fact3 k.val * (choose3 (m - k.val) t * (fact3 t * fact3 (m - k.val - t)))) := by ac_rfl
            _ = choose3 m k.val * (fact3 k.val * fact3 (m - k.val)) := by rw [hf4]
            _ = fact3 m := hf3
        exact Nat.eq_of_mul_eq_mul_right hpos (hL.trans hR.symm)
      simp only [f3Mul, binomF3]
      rw [← Nat.mul_mod, hmul, Nat.mul_mod]
    have hcongr : sumF3 (List.range (m - k.val + 1)) (fun t => f3Mul (binomF3 m (k.val + t)) (cN (k.val + t))) =
        f3Mul (binomF3 m k.val) (sumF3 (List.range (m - k.val + 1)) (fun t => f3Mul (if t % 2 = 0 then f3One else f3Two) (binomF3 (m - k.val) t))) := by
      rw [sumF3_mul_left]; apply sumF3_congr; intro t ht
      have htl : t ≤ m - k.val := Nat.lt_succ_iff.mp (List.mem_range.mp ht)
      simp only [cN, show k.val ≤ k.val + t by omega, ↓reduceIte, show k.val + t - k.val = t by omega]
      exact hch_id t htl
    rw [hcongr, alt_binom_sum_F3]
    by_cases he : m = k.val
    · have he' : i.val + j.val = k.val := hm_def ▸ he
      simp only [he, he', Nat.sub_self, ↓reduceIte, binomF3, choose3_self, f3Mul_one_right]; rfl
    · have hne : m - k.val ≠ 0 := by omega
      have he' : i.val + j.val ≠ k.val := hm_def ▸ he
      simp [he', hne, f3Mul_zero_right]
  · have hne : i.val + j.val ≠ k.val := by omega
    simp only [hne, ↓reduceIte]
    rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro s hs; have := List.mem_range.mp hs
    simp [cN, show ¬ k.val ≤ s by omega, f3Mul_zero_right]

/-! ### 7. Generic `Gen3` Word Action on Dual Vectors `u` and Primal Polynomials `p` -/

inductive Gen3 where
  | rev | sc2 | sh1 | neg
  deriving DecidableEq

def applyGenU {n : Nat} : Gen3 → (Fin n → F3) → (Fin n → F3)
  | .rev, u => matVecF3 (revMat n) u
  | .sc2, u => matVecF3 (scale2Mat n) u
  | .sh1, u => matVecF3 (shift1MatA n) u
  | .neg, u => matVecF3 (negMat n) u

def applyWordU {n : Nat} : List Gen3 → (Fin n → F3) → (Fin n → F3)
  | [], u => u
  | g :: gs, u => applyWordU gs (applyGenU g u)

theorem IsScheme3F3_Pn_gen {n r : Nat} (hn : 1 ≤ n) (g : Gen3)
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w) :
    ∃ v' w', IsScheme3F3 (PolyFullF3 n) r (fun t => applyGenU g (u t)) v' w' := by
  cases g with
  | rev => exact ⟨_, _, IsScheme3F3_Pn_rev hn h⟩
  | sc2 => exact ⟨_, _, IsScheme3F3_Pn_scale2 h⟩
  | sh1 => exact ⟨_, _, IsScheme3F3_Pn_shift1 hn h⟩
  | neg => exact ⟨_, _, IsScheme3F3_Pn_neg h⟩

theorem IsScheme3F3_Pn_word {n r : Nat} (hn : 1 ≤ n) (gs : List Gen3)
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w) :
    ∃ v' w', IsScheme3F3 (PolyFullF3 n) r (fun t => applyWordU gs (u t)) v' w' := by
  induction gs generalizing u v w with
  | nil => exact ⟨v, w, h⟩
  | cons g gs ih =>
    obtain ⟨v1, w1, h1⟩ := IsScheme3F3_Pn_gen hn g h
    exact ih h1

/-- Dual transpose action of a generator on primal polynomials `p` (so `dotF3 (applyGenU g u) p = dotF3 u (applyGenP g p)`): -/
def matVecT {n : Nat} (M : Fin n → Fin n → F3) (p : Fin n → F3) : Fin n → F3 :=
  fun j => sumF3 (List.finRange n) (fun i => f3Mul (M i j) (p i))

theorem dotF3_matVecF3_adj {n : Nat} (M : Fin n → Fin n → F3) (u p : Fin n → F3) :
    dotF3 (matVecF3 M u) p = dotF3 u (matVecT M p) := by
  unfold dotF3 matVecF3 matVecT
  have h1 : ∀ i, f3Mul (sumF3 (List.finRange n) (fun j => f3Mul (M i j) (u j))) (p i) =
      sumF3 (List.finRange n) (fun j => f3Mul (u j) (f3Mul (M i j) (p i))) := by
    intro i; rw [sumF3_mul_right]; apply sumF3_congr; intro j _
    rw [f3Mul_comm (M i j) (u j), f3Mul_assoc]
  simp only [h1]; rw [sumF3_comm]
  apply sumF3_congr; intro j _; rw [← sumF3_mul_left]

def applyGenP {n : Nat} : Gen3 → (Fin n → F3) → (Fin n → F3)
  | .rev, p => matVecT (revMat n) p
  | .sc2, p => matVecT (scale2Mat n) p
  | .sh1, p => matVecT (shift1MatA n) p
  | .neg, p => matVecT (negMat n) p

theorem dotF3_applyGenU {n : Nat} (g : Gen3) (u p : Fin n → F3) :
    dotF3 (applyGenU g u) p = dotF3 u (applyGenP g p) := by
  cases g <;> exact dotF3_matVecF3_adj _ u p

/-! ### 8. Generic Final Contradiction Lemmas (`a_kill` and 1-Leaf Plain-`n` Farkas) -/

theorem F3_Pn_akill_contra {n r : Nat} (hn : 1 ≤ n)
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w)
    (a_kill : Fin n → F3) (hanz : ∃ i, a_kill i ≠ f3Zero)
    (hall0 : ∀ t : Fin r, dotF3 (u t) a_kill = f3Zero) : False := by
  have hge := poly_slice_rank_ge_F3 h a_kill hanz
  have hnil : activeF3 u a_kill = [] := by
    unfold activeF3; rw [List.filter_eq_nil_iff]; intro t _; simp [hall0 t]
  rw [hnil, List.length_nil] at hge
  omega

/-- Generic 1-leaf plain-`n` Farkas contradiction (`D = 1`, `r < rows.length * n`):
    if EVERY `u t` hits at most `1` of the nonzero polynomials `a ∈ rows`, then
    `rows.length * n ≤ sum_{a ∈ rows} |S_a| ≤ r` — instant contradiction! -/
theorem F3_Pn_plain_farkas_D1_contra {n r : Nat}
    {u v : Fin r → Fin n → F3} {w : Fin r → Fin (2 * n - 1) → F3}
    (h : IsScheme3F3 (PolyFullF3 n) r u v w)
    (rows : List (Fin n → F3))
    (hr_nz : ∀ a ∈ rows, ∃ i, a i ≠ f3Zero)
    (hcol : ∀ t : Fin r, sumList rows (fun a => b2n (dotF3 (u t) a != f3Zero)) ≤ 1)
    (harith : r < rows.length * n) : False := by
  have hlb : rows.length * n ≤ sumList rows (fun a => (activeF3 u a).length) := by
    rw [← sumList_const]; apply sumList_le; intro a ha
    exact poly_slice_rank_ge_F3 h a (hr_nz a ha)
  have hswap : sumList rows (fun a => (activeF3 u a).length) =
      sumList (List.finRange r) (fun t => sumList rows (fun a => b2n (dotF3 (u t) a != f3Zero))) := by
    have h1 : sumList rows (fun a => (activeF3 u a).length) =
        sumList rows (fun a => sumList (List.finRange r) (fun t => b2n (dotF3 (u t) a != f3Zero))) :=
      sumList_congr (fun a _ => by unfold activeF3; exact length_filter_eq_sumList _ _)
    rw [h1, sumList_comm]
  have hub : sumList (List.finRange r) (fun t => sumList rows (fun a => b2n (dotF3 (u t) a != f3Zero))) ≤ r := by
    calc sumList (List.finRange r) (fun t => sumList rows (fun a => b2n (dotF3 (u t) a != f3Zero)))
        ≤ sumList (List.finRange r) (fun _ => 1) := sumList_le (fun t _ => hcol t)
      _ = (List.finRange r).length * 1 := sumList_const _ 1
      _ = r := by simp
  omega

end F3PolyIrred

/-! ### 9. Fast Constructor-Only `T3` Arithmetic & Matrix Composition Bridge -/

namespace F3PolyIrred

inductive T3 where
  | z | o | t
  deriving DecidableEq

def t3Add : T3 → T3 → T3
  | .z, x => x
  | x, .z => x
  | .o, .o => .t
  | .o, .t => .z
  | .t, .o => .z
  | .t, .t => .o

def t3Mul : T3 → T3 → T3
  | .z, _ => .z
  | _, .z => .z
  | .o, x => x
  | x, .o => x
  | .t, .t => .o

def t3Neg : T3 → T3
  | .z => .z
  | .o => .t
  | .t => .o

def toT3 (x : F3) : T3 :=
  match x.val with
  | 0 => .z
  | 1 => .o
  | _ => .t

def ofT3 : T3 → F3
  | .z => f3Zero
  | .o => f3One
  | .t => f3Two

theorem ofT3_toT3 : ∀ x : F3, ofT3 (toT3 x) = x := by decide
theorem toT3_ofT3 : ∀ x : T3, toT3 (ofT3 x) = x := by intro x; cases x <;> rfl
theorem toT3_add : ∀ x y : F3, toT3 (f3Add x y) = t3Add (toT3 x) (toT3 y) := by decide
theorem toT3_mul : ∀ x y : F3, toT3 (f3Mul x y) = t3Mul (toT3 x) (toT3 y) := by decide
theorem toT3_zero : toT3 f3Zero = .z := rfl
theorem f3_eq_zero_of_toT3_z : ∀ x : F3, toT3 x = .z → x = f3Zero := by decide
theorem ofT3_add : ∀ x y : T3, ofT3 (t3Add x y) = f3Add (ofT3 x) (ofT3 y) := by intro x y; cases x <;> cases y <;> rfl
theorem ofT3_mul : ∀ x y : T3, ofT3 (t3Mul x y) = f3Mul (ofT3 x) (ofT3 y) := by intro x y; cases x <;> cases y <;> rfl
theorem t3Add_assoc : ∀ a b c : T3, t3Add (t3Add a b) c = t3Add a (t3Add b c) := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem t3Add_comm : ∀ a b : T3, t3Add a b = t3Add b a := by intro a b; cases a <;> cases b <;> rfl
theorem t3Add_z_left : ∀ a : T3, t3Add .z a = a := by intro a; cases a <;> rfl
theorem t3Add_z_right : ∀ a : T3, t3Add a .z = a := by intro a; cases a <;> rfl
theorem t3Mul_add_left : ∀ a b c : T3, t3Mul a (t3Add b c) = t3Add (t3Mul a b) (t3Mul a c) := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem t3Mul_add_right : ∀ a b c : T3, t3Mul (t3Add a b) c = t3Add (t3Mul a c) (t3Mul b c) := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem t3Mul_assoc : ∀ a b c : T3, t3Mul (t3Mul a b) c = t3Mul a (t3Mul b c) := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem t3Mul_comm : ∀ a b : T3, t3Mul a b = t3Mul b a := by intro a b; cases a <;> cases b <;> rfl
theorem t3Mul_z_left : ∀ a : T3, t3Mul .z a = .z := by intro a; cases a <;> rfl
theorem t3Mul_z_right : ∀ a : T3, t3Mul a .z = .z := by intro a; cases a <;> rfl
theorem t3Mul_o_left : ∀ a : T3, t3Mul .o a = a := by intro a; cases a <;> rfl
theorem t3Mul_o_right : ∀ a : T3, t3Mul a .o = a := by intro a; cases a <;> rfl

def sumT3 {α : Type} : List α → (α → T3) → T3
  | [], _ => .z
  | a :: xs, f => t3Add (f a) (sumT3 xs f)

theorem toT3_sumF3 {α : Type} (l : List α) (f : α → F3) :
    toT3 (sumF3 l f) = sumT3 l (fun x => toT3 (f x)) := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [sumF3, sumT3, toT3_add, ih]

def matMulF3 {n : Nat} (A B : Fin n → Fin n → F3) : Fin n → Fin n → F3 :=
  fun i k => sumF3 (List.finRange n) (fun j => f3Mul (A i j) (B j k))

def idMatF3 (n : Nat) : Fin n → Fin n → F3 :=
  fun i j => if i = j then f3One else f3Zero

theorem matVecF3_id {n : Nat} (u : Fin n → F3) : matVecF3 (idMatF3 n) u = u := by
  funext i; unfold matVecF3 idMatF3
  rw [sumF3_finRange_singleton i]
  · simp [f3Mul_one_left]
  · intro j hne; simp [hne.symm, f3Mul_zero_left]

theorem matVecF3_comp {n : Nat} (A B : Fin n → Fin n → F3) (u : Fin n → F3) :
    matVecF3 A (matVecF3 B u) = matVecF3 (matMulF3 A B) u := by
  funext i; unfold matVecF3 matMulF3
  have h1 : ∀ j, f3Mul (A i j) (sumF3 (List.finRange n) (fun k => f3Mul (B j k) (u k))) =
      sumF3 (List.finRange n) (fun k => f3Mul (f3Mul (A i j) (B j k)) (u k)) := by
    intro j; rw [sumF3_mul_left]; apply sumF3_congr; intro k _; exact (f3Mul_assoc _ _ _).symm
  rw [sumF3_congr (fun j _ => h1 j), sumF3_comm]
  apply sumF3_congr; intro k _; exact (sumF3_mul_right _ _ _).symm

def genMatU (n : Nat) : Gen3 → (Fin n → Fin n → F3)
  | .rev => revMat n
  | .sc2 => scale2Mat n
  | .sh1 => shift1MatA n
  | .neg => negMat n

def wordMatU (n : Nat) : List Gen3 → (Fin n → Fin n → F3)
  | [] => idMatF3 n
  | g :: gs => matMulF3 (wordMatU n gs) (genMatU n g)

theorem applyWordU_eq_matVec {n : Nat} (gs : List Gen3) (u : Fin n → F3) :
    applyWordU gs u = matVecF3 (wordMatU n gs) u := by
  induction gs generalizing u with
  | nil => exact (matVecF3_id u).symm
  | cons g gs ih =>
    simp only [applyWordU, wordMatU]
    rw [ih, show applyGenU g u = matVecF3 (genMatU n g) u by cases g <;> rfl, matVecF3_comp]

theorem applyWordU_append {n : Nat} (g1 g2 : List Gen3) (u : Fin n → F3) :
    applyWordU (g1 ++ g2) u = applyWordU g2 (applyWordU g1 u) := by
  induction g1 generalizing u with
  | nil => rfl
  | cons g gs ih => exact ih (applyGenU g u)

def invGen : Gen3 → List Gen3
  | .rev => [.rev]
  | .sc2 => [.sc2]
  | .neg => [.neg]
  | .sh1 => [.sh1, .sh1]

def invWord : List Gen3 → List Gen3
  | [] => []
  | g :: gs => invWord gs ++ invGen g

theorem applyWordU_invWord {n : Nat}
    (hrev : matMulF3 (revMat n) (revMat n) = idMatF3 n)
    (hsc2 : matMulF3 (scale2Mat n) (scale2Mat n) = idMatF3 n)
    (hneg : matMulF3 (negMat n) (negMat n) = idMatF3 n)
    (hsh1 : matMulF3 (matMulF3 (shift1MatA n) (shift1MatA n)) (shift1MatA n) = idMatF3 n)
    (gs : List Gen3) (u : Fin n → F3) :
    applyWordU (invWord gs) (applyWordU gs u) = u := by
  have hgen : ∀ (g : Gen3) (x : Fin n → F3), applyWordU (invGen g) (applyGenU g x) = x := by
    intro g x; cases g
    · simp only [invGen, applyWordU, applyGenU]; rw [matVecF3_comp, hrev, matVecF3_id]
    · simp only [invGen, applyWordU, applyGenU]; rw [matVecF3_comp, hsc2, matVecF3_id]
    · simp only [invGen, applyWordU, applyGenU]; rw [matVecF3_comp, matVecF3_comp, hsh1, matVecF3_id]
    · simp only [invGen, applyWordU, applyGenU]; rw [matVecF3_comp, hneg, matVecF3_id]
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih =>
    simp only [invWord, applyWordU]
    rw [applyWordU_append, ih, hgen]

theorem dotF3_applyWordU {n : Nat} (gs : List Gen3) (u p : Fin n → F3) :
    dotF3 (applyWordU gs u) p = dotF3 u (matVecT (wordMatU n gs) p) := by
  rw [applyWordU_eq_matVec, dotF3_matVecF3_adj]

/-- Fast ternary trie for `k` free `T3` coordinates returning a `Nat` hint (`0` = rem, `w + 1` = witness `w`). -/
inductive Trie3 where
  | leaf (val : Nat)
  | node (c0 c1 c2 : Trie3)

/-- Generic `3^k` complete ternary exhaustion helper (pure constructor recursion!). -/
def allT3_1 (P : T3 → Prop) : Prop := P .z ∧ P .o ∧ P .t
theorem allT3_1_elim {P : T3 → Prop} (h : allT3_1 P) (x : T3) : P x := by
  cases x
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Fast `Bool` quantifier over `T3` (for zero-overhead `rfl` kernel reduction!). -/
def forT3 (f : T3 → Bool) : Bool := f .z && f .o && f .t

theorem forT3_spec {f : T3 → Bool} (h : forT3 f = true) (x : T3) : f x = true := by
  unfold forT3 at h
  cases hz : f .z <;> cases ho : f .o <;> cases ht : f .t <;> simp_all
  cases x <;> assumption

end F3PolyIrred

/-! ### 10. Fast Big-Endian `T3` Irreducibility Checker (`irredT3_to_isIrred3`, 1000x faster!) -/

namespace F3PolyIrred

def toBigEnd (f : Poly3) : List T3 :=
  (f.map toT3).reverse

def fromBigEnd (a : List T3) : Poly3 :=
  (a.map ofT3).reverse

theorem fromBigEnd_toBigEnd (f : Poly3) : fromBigEnd (toBigEnd f) = f := by
  unfold fromBigEnd toBigEnd
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : (ofT3 ∘ toT3) = id := funext ofT3_toT3
  rw [hcomp, List.map_id]

theorem toBigEnd_fromBigEnd (a : List T3) : toBigEnd (fromBigEnd a) = a := by
  unfold fromBigEnd toBigEnd
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : (toT3 ∘ ofT3) = id := funext toT3_ofT3
  rw [hcomp, List.map_id]

theorem pCoeff_fromBigEnd_zero (a : List T3) (k : Nat) (hk : a.length ≤ k) :
    pCoeff (fromBigEnd a) k = f3Zero :=
  pCoeff_ge_len _ k (by simp [fromBigEnd, hk])

theorem pCoeff_fromBigEnd_cons (c : T3) (xs : List T3) (k : Nat) :
    pCoeff (fromBigEnd (c :: xs)) k =
      if k = xs.length then ofT3 c else pCoeff (fromBigEnd xs) k := by
  unfold fromBigEnd pCoeff
  rw [List.map_cons, List.reverse_cons]
  by_cases hk : k < xs.length
  · have hne : k ≠ xs.length := by omega
    simp only [hne, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [hk])]
  · by_cases heq : k = xs.length
    · subst heq
      simp only [↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp : (xs.map ofT3).reverse.length ≤ xs.length)]
      simp
    · have hgt : xs.length < k := by omega
      simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

def stripZ : List T3 → List T3
  | .z :: xs => stripZ xs
  | l => l

theorem stripZ_equiv (a : List T3) : pEquiv (fromBigEnd (stripZ a)) (fromBigEnd a) := by
  induction a with
  | nil => exact pEquiv_refl _
  | cons c xs ih =>
    cases c with
    | z =>
      intro k; rw [stripZ, ih k, pCoeff_fromBigEnd_cons]
      by_cases hk : k = xs.length
      · subst hk; rw [pCoeff_fromBigEnd_zero xs xs.length (Nat.le_refl _)]; simp [ofT3]
      · simp [hk]
    | o => exact pEquiv_refl _
    | t => exact pEquiv_refl _

theorem stripZ_len_le (a : List T3) : (stripZ a).length ≤ a.length := by
  induction a with
  | nil => exact Nat.le_refl 0
  | cons c xs ih =>
    cases c with
    | z => exact Nat.le_trans ih (Nat.le_succ _)
    | o => exact Nat.le_refl _
    | t => exact Nat.le_refl _

theorem stripZ_eq_nil_iff (a : List T3) :
    stripZ a = [] ↔ pEquiv (fromBigEnd a) [] := by
  constructor
  · intro h k
    have he := stripZ_equiv a k
    rw [h] at he; exact he.symm
  · intro h
    induction a with
    | nil => rfl
    | cons c xs ih =>
      have hc : ofT3 c = f3Zero := by
        have hk := h xs.length
        rw [pCoeff_fromBigEnd_cons] at hk; simpa [pCoeff_nil] using hk
      have hcz : c = .z := by cases c <;> simp [ofT3] at hc <;> first | rfl | exact absurd hc (by decide)
      subst hcz
      rw [stripZ]; apply ih
      intro k; have hk := h k; rw [pCoeff_fromBigEnd_cons] at hk
      by_cases hkl : k = xs.length
      · subst hkl; rw [pCoeff_fromBigEnd_zero xs xs.length (Nat.le_refl _)]; rfl
      · simpa [hkl] using hk

def subAligned (c : T3) : List T3 → List T3 → List T3
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys => t3Add x (t3Neg (t3Mul c y)) :: subAligned c xs ys

theorem subAligned_len (c : T3) : ∀ (xs dt : List T3), (subAligned c xs dt).length = xs.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => by simp [subAligned, subAligned_len c xs ys]

theorem subAligned_spec (c : T3) : ∀ (xs dt : List T3), dt.length ≤ xs.length →
    pEquiv (fromBigEnd (subAligned c xs dt))
      (pAdd (fromBigEnd (c :: xs)) (pScale (f3Neg (ofT3 c)) (pShift (xs.length - dt.length) (fromBigEnd (.o :: dt)))))
  | xs, [], _ => by
    intro k
    have hsub : subAligned c xs [] = xs := by cases xs <;> rfl
    rw [hsub, pCoeff_pAdd, pCoeff_pScale, pCoeff_pShift, pCoeff_fromBigEnd_cons]
    simp only [List.length_nil, Nat.sub_zero]
    by_cases hk : k = xs.length
    · subst hk
      simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]
      have h1 : pCoeff (fromBigEnd [.o]) 0 = f3One := rfl
      rw [h1, f3Mul_one_right, f3Add_neg_self, pCoeff_fromBigEnd_zero xs xs.length (Nat.le_refl _)]
    · by_cases hle : xs.length ≤ k
      · have hgt : 1 ≤ k - xs.length := by omega
        rw [pCoeff_fromBigEnd_zero xs k hle, pCoeff_fromBigEnd_zero [.o] (k - xs.length) (by simp; omega)]
        simp [hk, hle, f3Mul_zero_right, f3Add_zero_left]
      · simp [hk, hle, f3Mul_zero_right, f3Add_zero_right]
  | [], _ :: _, hle => by simp at hle
  | x :: xs, y :: ys, hle => by
    have hle' : ys.length ≤ xs.length := by simp at hle; omega
    have ih := subAligned_spec c xs ys hle'
    intro k
    have hlen_sub : (subAligned c xs ys).length = xs.length := subAligned_len c xs ys
    have hshift : (x :: xs).length - (y :: ys).length = xs.length - ys.length := by simp
    rw [subAligned, pCoeff_fromBigEnd_cons, hlen_sub, pCoeff_pAdd, pCoeff_pScale, pCoeff_pShift, hshift]
    by_cases hk_top : k = xs.length + 1
    · subst hk_top
      have hne1 : xs.length + 1 ≠ xs.length := by omega
      have hge1 : xs.length ≤ xs.length + 1 := by omega
      have hle_sh : xs.length - ys.length ≤ xs.length + 1 := by omega
      simp only [hne1, ↓reduceIte, hle_sh]
      rw [pCoeff_fromBigEnd_zero (subAligned c xs ys) (xs.length + 1) (by omega)]
      rw [pCoeff_fromBigEnd_cons c (x :: xs) (xs.length + 1), List.length_cons]
      simp only [↓reduceIte]
      rw [pCoeff_fromBigEnd_cons .o (y :: ys) (xs.length + 1 - (xs.length - ys.length)), List.length_cons]
      have heq_y : xs.length + 1 - (xs.length - ys.length) = ys.length + 1 := by omega
      simp only [heq_y, ↓reduceIte]
      change f3Zero = f3Add (ofT3 c) (f3Mul (f3Neg (ofT3 c)) f3One)
      rw [f3Mul_one_right, f3Add_neg_self]
    · by_cases hk_mid : k = xs.length
      · subst hk_mid
        have hne_top : xs.length ≠ (x :: xs).length := by simp
        have hle_sh : xs.length - ys.length ≤ xs.length := by omega
        simp only [↓reduceIte, hle_sh]
        rw [pCoeff_fromBigEnd_cons c (x :: xs) xs.length, pCoeff_fromBigEnd_cons x xs xs.length]
        simp only [hne_top, ↓reduceIte]
        rw [pCoeff_fromBigEnd_cons .o (y :: ys) (xs.length - (xs.length - ys.length)), List.length_cons]
        have hne_y1 : ys.length ≠ ys.length + 1 := by omega
        have heq_y0 : xs.length - (xs.length - ys.length) = ys.length := by omega
        simp only [heq_y0, hne_y1, ↓reduceIte, pCoeff_fromBigEnd_cons y ys]
        rw [ofT3_add, show ofT3 (t3Neg (t3Mul c y)) = f3Neg (f3Mul (ofT3 c) (ofT3 y)) by
          cases c <;> cases y <;> rfl, f3Neg_mul_left]
      · -- k ≠ xs.length and k ≠ xs.length + 1: matches ih k!
        simp only [hk_mid, ↓reduceIte]
        have hih := ih k
        rw [pCoeff_pAdd, pCoeff_pScale, pCoeff_pShift] at hih
        rw [hih]
        have hne_top : k ≠ (x :: xs).length := by simp; omega
        rw [pCoeff_fromBigEnd_cons c (x :: xs) k, pCoeff_fromBigEnd_cons x xs k,
            pCoeff_fromBigEnd_cons c xs k]
        simp only [hne_top, hk_mid, ↓reduceIte]
        by_cases hle_sh : xs.length - ys.length ≤ k
        · simp only [hle_sh, ↓reduceIte]
          have hne_y1 : k - (xs.length - ys.length) ≠ ys.length + 1 := by omega
          have hne_y0 : k - (xs.length - ys.length) ≠ ys.length := by omega
          rw [pCoeff_fromBigEnd_cons .o (y :: ys), List.length_cons,
              pCoeff_fromBigEnd_cons y ys, pCoeff_fromBigEnd_cons .o ys]
          simp only [hne_y1, hne_y0, ↓reduceIte]
        · simp only [hle_sh, ↓reduceIte]

def remMonicStep (dt : List T3) : Nat → List T3 → List T3
  | 0, a => stripZ a
  | k + 1, .z :: xs => remMonicStep dt k xs
  | k + 1, c :: xs => remMonicStep dt k (subAligned c xs dt)
  | _ + 1, [] => []

theorem remMonicStep_spec (dt : List T3) : ∀ (steps : Nat) (a : List T3),
    a.length = dt.length + steps →
    (remMonicStep dt steps a).length ≤ dt.length ∧
    ∃ Q : Poly3, pEquiv (fromBigEnd a) (pAdd (pMul Q (fromBigEnd (.o :: dt))) (fromBigEnd (remMonicStep dt steps a)))
  | 0, a, hlen => by
    refine ⟨Nat.le_trans (stripZ_len_le a) (by omega), [], fun k => ?_⟩
    rw [pCoeff_pAdd, pMul_nil_left, pCoeff_nil, f3Add_zero_left]; exact (stripZ_equiv a k).symm
  | k + 1, [], hlen => by simp at hlen
  | k + 1, c :: xs, hlen => by
    have hxs_len : xs.length = dt.length + k := by simp at hlen; omega
    cases c with
    | z =>
      obtain ⟨hl, Q, hQ⟩ := remMonicStep_spec dt k xs hxs_len
      refine ⟨hl, Q, fun m => ?_⟩
      rw [pCoeff_fromBigEnd_cons .z xs m]
      by_cases hm : m = xs.length
      · subst hm
        have hxm := hQ xs.length
        rw [pCoeff_fromBigEnd_zero xs xs.length (Nat.le_refl _)] at hxm
        simpa [ofT3, remMonicStep] using hxm
      · simp only [hm, ↓reduceIte]; exact hQ m
    | o =>
      have hsub_len : (subAligned .o xs dt).length = dt.length + k := by rw [subAligned_len]; exact hxs_len
      obtain ⟨hl, Q, hQ⟩ := remMonicStep_spec dt k (subAligned .o xs dt) hsub_len
      refine ⟨hl, pAdd (pShift (xs.length - dt.length) [f3One]) Q, ?_⟩
      have hs := subAligned_spec .o xs dt (by omega)
      intro m
      have h1 := (hs m).symm.trans (hQ m)
      rw [pCoeff_pAdd, pCoeff_pScale] at h1
      rw [pCoeff_pAdd, pMul_add_right _ _ _ m, pCoeff_pAdd]
      have hsh : pCoeff (pMul (pShift (xs.length - dt.length) [f3One]) (fromBigEnd (.o :: dt))) m =
          pCoeff (pShift (xs.length - dt.length) (fromBigEnd (.o :: dt))) m := by
        rw [pMul_scale_shift f3One (xs.length - dt.length) (fromBigEnd (.o :: dt)) m, pCoeff_pScale, f3Mul_one_left]
      rw [hsh]
      have h2 := h1; rw [pCoeff_pAdd] at h2
      have hof : f3Neg (ofT3 .o) = f3Two := rfl
      rw [hof] at h2
      have hf3 : ∀ x y z w : F3, f3Add x (f3Mul f3Two y) = f3Add z w → x = f3Add (f3Add y z) w := by decide
      exact hf3 _ _ _ _ h2
    | t =>
      have hsub_len : (subAligned .t xs dt).length = dt.length + k := by rw [subAligned_len]; exact hxs_len
      obtain ⟨hl, Q, hQ⟩ := remMonicStep_spec dt k (subAligned .t xs dt) hsub_len
      refine ⟨hl, pAdd (pShift (xs.length - dt.length) [f3Two]) Q, ?_⟩
      have hs := subAligned_spec .t xs dt (by omega)
      intro m
      have h1 := (hs m).symm.trans (hQ m)
      rw [pCoeff_pAdd, pCoeff_pScale] at h1
      rw [pCoeff_pAdd, pMul_add_right _ _ _ m, pCoeff_pAdd]
      have hsh : pCoeff (pMul (pShift (xs.length - dt.length) [f3Two]) (fromBigEnd (.o :: dt))) m =
          f3Mul f3Two (pCoeff (pShift (xs.length - dt.length) (fromBigEnd (.o :: dt))) m) := by
        rw [pMul_scale_shift f3Two (xs.length - dt.length) (fromBigEnd (.o :: dt)) m, pCoeff_pScale]
      rw [hsh]
      have h2 := h1; rw [pCoeff_pAdd] at h2
      have hof : f3Neg (ofT3 .t) = f3One := rfl
      rw [hof, f3Mul_one_left] at h2
      have hf3 : ∀ x y z w : F3, f3Add x y = f3Add z w → x = f3Add (f3Add (f3Mul f3Two y) z) w := by decide
      exact hf3 _ _ _ _ h2

def notDiv (a dt : List T3) (steps : Nat) : Bool :=
  match remMonicStep dt steps a with
  | [] => false
  | _ :: _ => true

/-- If `fromBigEnd (.o :: dt)` divides `fromBigEnd a`, then `notDiv a dt steps = false`! -/
theorem notDiv_false_of_dvd (a dt : List T3) (steps : Nat) (hlen : a.length = dt.length + steps)
    (Q0 : Poly3) (hdvd : pEquiv (fromBigEnd a) (pMul Q0 (fromBigEnd (.o :: dt)))) :
    notDiv a dt steps = false := by
  obtain ⟨hRlen, Q1, hQ1⟩ := remMonicStep_spec dt steps a hlen
  let R := remMonicStep dt steps a
  -- Show R = [] via stripZ_eq_nil_iff!
  have hdv_ne : pTrimAux (fromBigEnd (.o :: dt)) ≠ [] := by
    intro hnil
    have hz := (pTrimAux_eq_nil_iff _).mp hnil dt.length
    rw [pCoeff_fromBigEnd_cons] at hz; simp [ofT3] at hz
    exact (by decide : f3One ≠ f3Zero) hz
  have hdv_tr : pTrimAux (fromBigEnd (.o :: dt)) = fromBigEnd (.o :: dt) := by
    have h1 := pTrimAux_equiv (fromBigEnd (.o :: dt))
    have hle := pTrimAux_len_le (fromBigEnd (.o :: dt))
    have hge : dt.length + 1 ≤ (pTrimAux (fromBigEnd (.o :: dt))).length := by
      apply Classical.byContradiction; intro hlt
      have hz := pCoeff_ge_len (pTrimAux (fromBigEnd (.o :: dt))) dt.length (by omega)
      have := h1 dt.length; rw [hz, pCoeff_fromBigEnd_cons] at this
      simp only [↓reduceIte, ofT3] at this; exact (by decide : f3Zero ≠ f3One) this
    have hfl : (fromBigEnd (.o :: dt)).length = dt.length + 1 := by simp [fromBigEnd]
    apply List.ext_getElem (by omega)
    intro i hi1 hi2; have := h1 i; unfold pCoeff at this
    simpa [List.getD_eq_getElem?_getD, hi1, hi2] using this
  let diffQ := pTrimAux (pAdd Q0 (pScale f3Two Q1))
  have hReq : pEquiv (fromBigEnd R) (pMul diffQ (fromBigEnd (.o :: dt))) := by
    intro k
    have h1 := (hdvd k).symm.trans (hQ1 k); rw [pCoeff_pAdd] at h1
    have h2 : pCoeff (fromBigEnd R) k =
        f3Add (pCoeff (pMul Q0 (fromBigEnd (.o :: dt))) k)
              (f3Mul f3Two (pCoeff (pMul Q1 (fromBigEnd (.o :: dt))) k)) := f3_rearr_3 h1
    rw [h2, pEquiv_pMul_congr (pTrimAux_equiv _) (pEquiv_refl _) k, pMul_add_right _ _ _ k, pCoeff_pAdd]
    congr 1; rw [pMul_pScale_left, pCoeff_pScale]
  have hdiffQ_nil : diffQ = [] := by
    apply Classical.byContradiction; intro hne
    have htr_R : pEquiv (pTrimAux (fromBigEnd R)) (pMul diffQ (fromBigEnd (.o :: dt))) :=
      pEquiv_trans (pTrimAux_equiv _) hReq
    have hl := pEquiv_len_eq (pTrimAux_idem _).symm (pMul_trim _ _) htr_R
    rw [pMul_len_trimmed hne (hdv_tr ▸ hdv_ne) (pTrimAux_idem _).symm hdv_tr.symm] at hl
    have hlen_R : (pTrimAux (fromBigEnd R)).length ≤ dt.length :=
      Nat.le_trans (pTrimAux_len_le _) (by simp [fromBigEnd]; exact hRlen)
    have hlen_dv : (fromBigEnd (.o :: dt)).length = dt.length + 1 := by simp [fromBigEnd]
    have hpos := len_pos_of_ne_nil hne
    omega
  have hRz : pEquiv (fromBigEnd R) [] := fun k => by
    rw [hReq k, hdiffQ_nil, pMul_nil_left, pCoeff_nil]
  -- Wait: remMonicStep ALWAYS ends in stripZ (or [] if empty), so R = []!
  have hR_strip : ∀ (s : Nat) (b : List T3), stripZ (remMonicStep dt s b) = remMonicStep dt s b := by
    intro s; induction s with
    | zero =>
      intro b; simp only [remMonicStep]
      have hsi : ∀ l, stripZ (stripZ l) = stripZ l := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ihl => cases x <;> simp [stripZ, ihl]
      exact hsi b
    | succ s' ihs =>
      intro b; cases b with
      | nil => rfl
      | cons c xs => cases c <;> exact ihs _
  have hR_nil : remMonicStep dt steps a = [] := by
    rw [← hR_strip steps a]
    exact (stripZ_eq_nil_iff R).mpr hRz
  unfold notDiv; rw [hR_nil]

def evalT3 (x : T3) (acc : T3) : List T3 → T3
  | [] => acc
  | c :: cs => evalT3 x (t3Add (t3Mul acc x) c) cs

/-- **HORNER = DEGREE-1 DIVISION**: `remMonicStep [t3Neg x] k (acc :: cs) = stripZ [evalT3 x acc cs]`! -/
theorem remMonicStep_deg1 (x : T3) : ∀ (cs : List T3) (acc : T3),
    remMonicStep [t3Neg x] cs.length (acc :: cs) = stripZ [evalT3 x acc cs]
  | [], acc => rfl
  | c :: cs, acc => by
    have hstep : ∀ (a0 c0 : T3), t3Add c0 (t3Neg (t3Mul a0 (t3Neg x))) = t3Add (t3Mul a0 x) c0 := by
      intro a0 c0; cases x <;> cases a0 <;> cases c0 <;> rfl
    cases acc with
    | z =>
      simp only [List.length_cons, remMonicStep, evalT3, t3Mul_z_left, t3Add_z_left]
      exact remMonicStep_deg1 x cs c
    | o =>
      have hnil : subAligned .o cs [] = cs := by cases cs <;> rfl
      simp only [List.length_cons, remMonicStep, subAligned, hnil, evalT3, hstep .o c]
      exact remMonicStep_deg1 x cs (t3Add (t3Mul .o x) c)
    | t =>
      have hnil : subAligned .t cs [] = cs := by cases cs <;> rfl
      simp only [List.length_cons, remMonicStep, subAligned, hnil, evalT3, hstep .t c]
      exact remMonicStep_deg1 x cs (t3Add (t3Mul .t x) c)

theorem lin_dvd_of_evalT3_z (x : T3) (dt : List T3) (heval : evalT3 x .o dt = .z) :
    ∃ Q : Poly3, pEquiv (fromBigEnd (.o :: dt)) (pMul Q (fromBigEnd [.o, t3Neg x])) := by
  obtain ⟨_, Q, hQ⟩ := remMonicStep_spec [t3Neg x] dt.length (.o :: dt) (by simp; omega)
  rw [remMonicStep_deg1 x dt .o, heval] at hQ
  refine ⟨Q, fun k => ?_⟩
  have hk := hQ k; rw [pCoeff_pAdd] at hk
  have hz : pCoeff (fromBigEnd (stripZ [.z])) k = f3Zero := rfl
  rw [hz, f3Add_zero_right] at hk; exact hk

def noRoot (dt : List T3) : Bool :=
  (evalT3 .o .o dt != .z) && (evalT3 .t .o dt != .z)

def forMonicTail : Nat → (List T3 → Bool) → Bool
  | 0, P => P []
  | 1, P => P [.o] && P [.t]
  | k + 2, P =>
    forMonicTail (k + 1) (fun t => P (.z :: t)) &&
    forMonicTail (k + 1) (fun t => P (.o :: t)) &&
    forMonicTail (k + 1) (fun t => P (.t :: t))

theorem forMonicTail_spec : ∀ (k : Nat) (P : List T3 → Bool) (dt : List T3),
    (hk : 1 ≤ k) → (hlen : dt.length = k) → dt.getLast (by intro h; rw [h] at hlen; simp at hlen; omega) ≠ .z →
    forMonicTail k P = true → P dt = true
  | 0, _, _, hk, _, _, _ => by omega
  | 1, P, dt, _, hlen, hlast, hfor => by
    cases dt with
    | nil => simp at hlen
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [forMonicTail, Bool.and_eq_true] at hfor
        cases x with
        | z => exact absurd rfl hlast
        | o => exact hfor.1
        | t => exact hfor.2
      | cons _ _ => simp at hlen
  | k + 2, P, dt, _, hlen, hlast, hfor => by
    cases dt with
    | nil => simp at hlen
    | cons x xs =>
      have hxs_len : xs.length = k + 1 := by simp at hlen; omega
      have hxs_ne : xs ≠ [] := by intro h; rw [h] at hxs_len; simp at hxs_len
      have hxs_last : xs.getLast hxs_ne ≠ .z := by
        simpa [List.getLast_cons hxs_ne] using hlast
      simp only [forMonicTail, Bool.and_eq_true] at hfor
      cases x with
      | z => exact forMonicTail_spec (k + 1) (fun t => P (.z :: t)) xs (by omega) hxs_len hxs_last hfor.1.1
      | o => exact forMonicTail_spec (k + 1) (fun t => P (.o :: t)) xs (by omega) hxs_len hxs_last hfor.1.2
      | t => exact forMonicTail_spec (k + 1) (fun t => P (.t :: t)) xs (by omega) hxs_len hxs_last hfor.2

def irredT3 (a : List T3) (d : Nat) : Bool :=
  (a.length == d + 1) && (a.head? == some .o) &&
  forT3 (fun c0 => notDiv a [c0] d) &&
  (List.range (d / 2 - 1)).all (fun k0 =>
    let k := k0 + 2
    forMonicTail k (fun dt => if noRoot dt then notDiv a dt (d + 1 - k) else true))

/-- **UNIVERSAL 1000x-FASTER IRREDUCIBILITY BRIDGE**:
    Any polynomial passing fast big-endian `T3` check `irredT3 (toBigEnd f) d = true`
    satisfies `isIrred3 f d = true`! -/
theorem irredT3_to_isIrred3 (f : Poly3) (d : Nat) (hd : 1 ≤ d) (h : irredT3 (toBigEnd f) d = true) :
    isIrred3 f d = true := by
  simp only [irredT3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen_b, hhead⟩, hdeg1⟩, hdegk⟩ := h
  have hflen : f.length = d + 1 := by simp [toBigEnd] at hlen_b; exact hlen_b
  have hflc : pCoeff f d = f3One := by
    have heq := fromBigEnd_toBigEnd f
    cases hbe : toBigEnd f with
    | nil => rw [hbe] at hlen_b; simp at hlen_b
    | cons c xs =>
      rw [hbe] at hhead hlen_b; simp at hhead; subst hhead
      have hxs_l : xs.length = d := by simp at hlen_b; omega
      rw [← heq, hbe, pCoeff_fromBigEnd_cons, hxs_l]; simp [ofT3]
  simp only [isIrred3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true']
  refine ⟨⟨hflen, hflc⟩, ?_⟩
  intro k0 hk0 x hx
  let k := k0 + 1
  have hk_range : 1 ≤ k ∧ k ≤ d / 2 := by have := List.mem_range.mp hk0; dsimp only [k]; omega
  -- Suppose pRem f (monicOfNat k x) is empty -> contradiction!
  cases hemp : (pRem f (monicOfNat k x)).isEmpty with
  | false => rfl
  | true =>
    exfalso
    have hrem_nil : pRem f (monicOfNat k x) = [] := by
      cases hr : pRem f (monicOfNat k x) with | nil => rfl | cons _ _ => rw [hr] at hemp; simp at hemp
    let mx := monicOfNat k x
    have hmx_len : mx.length = k + 1 := by simp [mx, monicOfNat]
    have hmx_lc : pCoeff mx k = f3One := by
      unfold mx monicOfNat pCoeff
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp
    have hmx_ne : pTrimAux mx ≠ [] := by
      intro hnil
      have hz := (pTrimAux_eq_nil_iff mx).mp hnil k
      rw [hmx_lc] at hz; exact (by decide : f3One ≠ f3Zero) hz
    have hdm := pDivMod_spec f mx hmx_ne
    have hdvd_mx : pEquiv f (pMul (pDivMod f mx).1 mx) := by
      intro m; have hm := hdm.1 m; rw [pCoeff_pAdd] at hm
      change pCoeff f m = f3Add (pCoeff (pMul (pDivMod f mx).1 mx) m) (pCoeff (pRem f mx) m) at hm
      rw [hrem_nil, pCoeff_nil, f3Add_zero_right] at hm; exact hm
    -- Write toBigEnd mx = .o :: dt with dt.length = k!
    have hmx_be : ∃ dt : List T3, dt.length = k ∧ toBigEnd mx = .o :: dt := by
      unfold toBigEnd mx monicOfNat
      rw [List.map_append, List.reverse_append]
      refine ⟨((List.range k).map (fun i => (⟨(x / 3 ^ i) % 3, Nat.mod_lt _ (by decide)⟩ : F3)) |>.map toT3).reverse, by simp, rfl⟩
    obtain ⟨dt, hdt_len, hdt_be⟩ := hmx_be
    have hmx_from : fromBigEnd (.o :: dt) = mx := by rw [← hdt_be, fromBigEnd_toBigEnd]
    have hdvd_be : pEquiv (fromBigEnd (toBigEnd f)) (pMul (pDivMod f mx).1 (fromBigEnd (.o :: dt))) := by
      rw [fromBigEnd_toBigEnd, hmx_from]; exact hdvd_mx
    -- Helper: if evalT3 r .o dt = .z then notDiv (toBigEnd f) [t3Neg r] d = false, contradicting hdeg1!
    have hroot_contra : ∀ r : T3, evalT3 r .o dt = .z → False := by
      intro r hr
      obtain ⟨Qlin, hQlin⟩ := lin_dvd_of_evalT3_z r dt hr
      have hdvd_lin : pEquiv (fromBigEnd (toBigEnd f)) (pMul (pMul (pDivMod f mx).1 Qlin) (fromBigEnd [.o, t3Neg r])) :=
        pEquiv_trans hdvd_be (pEquiv_trans (pEquiv_pMul_congr (pEquiv_refl _) hQlin) (pEquiv_symm (pMul_assoc _ _ _)))
      have hfalse := notDiv_false_of_dvd (toBigEnd f) [t3Neg r] d (by simp [hlen_b]; omega) _ hdvd_lin
      have htrue := forT3_spec hdeg1 (t3Neg r)
      rw [hfalse] at htrue; exact (by decide : false ≠ true) htrue
    by_cases hk1 : k = 1
    · cases dt with
      | nil => simp [hk1] at hdt_len
      | cons c0 xs =>
        cases xs with
        | nil =>
          have hfalse := notDiv_false_of_dvd (toBigEnd f) [c0] d (by simp [hlen_b]; omega) _ hdvd_be
          have htrue := forT3_spec hdeg1 c0
          rw [hfalse] at htrue; exact (by decide : false ≠ true) htrue
        | cons _ _ => simp at hdt_len; omega
    · have hk2 : 2 ≤ k := by omega
      have hdt_ne : dt ≠ [] := by intro h0; rw [h0] at hdt_len; simp at hdt_len
      have hlast_ne : dt.getLast hdt_ne ≠ .z := by
        intro hlast_z
        apply hroot_contra .z
        -- evalT3 .z acc dt = dt.getLast!
        have hev0 : ∀ (l : List T3) (acc : T3) (hl : l ≠ []), evalT3 .z acc l = l.getLast hl := by
          intro l; induction l with
          | nil => intro _ hl; exact absurd rfl hl
          | cons y ys ihl =>
            intro acc _
            cases ys with
            | nil => simp [evalT3, t3Mul_z_right, t3Add_z_left]
            | cons w ws =>
              simp only [evalT3, t3Mul_z_right, t3Add_z_left, List.getLast_cons (List.cons_ne_nil w ws)]
              have := ihl y (List.cons_ne_nil w ws)
              simpa [evalT3, t3Mul_z_right, t3Add_z_left] using this
        rw [hev0 dt .o hdt_ne, hlast_z]
      have hnr : noRoot dt = true := by
        unfold noRoot; simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun h1 => hroot_contra .o h1, fun h2 => hroot_contra .t h2⟩
      have hk_mem : k - 2 ∈ List.range (d / 2 - 1) := List.mem_range.mpr (by omega)
      have hfor := hdegk (k - 2) hk_mem
      have hk_eq : k - 2 + 2 = k := by omega
      rw [hk_eq] at hfor
      have hchk := forMonicTail_spec k (fun dt => if noRoot dt then notDiv (toBigEnd f) dt (d + 1 - k) else true) dt (by omega) hdt_len hlast_ne hfor
      simp only [hnr, ↓reduceIte] at hchk
      have hfalse := notDiv_false_of_dvd (toBigEnd f) dt (d + 1 - k) (by omega) _ hdvd_be
      rw [hfalse] at hchk; exact (by decide : false ≠ true) hchk

end F3PolyIrred

#print axioms F3PolyIrred.irredT3_to_isIrred3
