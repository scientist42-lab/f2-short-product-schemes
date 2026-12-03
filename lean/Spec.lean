import Meaning

/-!
# Trusted Specification Definitions (`Spec.lean`)

Minimal, human-auditable mathematical definitions for bilinear complexity of
polynomial multiplication tensors over F_2 and F_3. Zero Mathlib, zero proof data.
All frozen theorem statements in `Challenge.lean` depend ONLY on `Meaning.lean` and `Spec.lean`.
-/

namespace F2Schemata

/-- Full product tensor P_n over F_2: degree-(n-1) × degree-(n-1) → degree-(2n-2). -/
def PolyFullF2 (n : Nat) : Fin n → Fin n → Fin (2 * n - 1) → Bool :=
  fun i j k => decide (i.val + j.val = k.val)

/-- Truncated product tensor T_n = (a * b mod x^n) over F_2. -/
def PolyTruncF2 (n : Nat) : Fin n → Fin n → Fin n → Bool :=
  fun i j k => decide (i.val + j.val = k.val)

/-- Partial product tensor M(n, l) = (a * b mod x^l) over F_2. -/
def PolyPartF2 (n l : Nat) : Fin n → Fin n → Fin l → Bool :=
  fun i j k => decide (i.val + j.val = k.val)

/-- Field F_3 represented as `Fin 3` with arithmetic mod 3. -/
abbrev F3 := Fin 3

def f3Add (a b : F3) : F3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Mul (a b : F3) : F3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

def sumF3 {α : Type} : List α → (α → F3) → F3
  | [], _ => ⟨0, by decide⟩
  | a :: l, f => f3Add (f a) (sumF3 l f)

/-- Bilinear scheme of rank r for an na × nb × nc tensor over F_3. -/
def IsScheme3F3 {na nb nc : Nat} (T : Fin na → Fin nb → Fin nc → F3) (r : Nat)
    (u : Fin r → Fin na → F3) (v : Fin r → Fin nb → F3) (w : Fin r → Fin nc → F3) : Prop :=
  ∀ i j k, sumF3 (List.finRange r) (fun t => f3Mul (f3Mul (u t i) (v t j)) (w t k)) = T i j k

/-- Full product tensor P_n over F_3. -/
def PolyFullF3 (n : Nat) : Fin n → Fin n → Fin (2 * n - 1) → F3 :=
  fun i j k => if i.val + j.val = k.val then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Truncated product tensor T_n over F_3. -/
def PolyTruncF3 (n : Nat) : Fin n → Fin n → Fin n → F3 :=
  fun i j k => if i.val + j.val = k.val then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Partial product tensor M(n, l) over F_3. -/
def PolyPartF3 (n l : Nat) : Fin n → Fin n → Fin l → F3 :=
  fun i j k => if i.val + j.val = k.val then ⟨1, by decide⟩ else ⟨0, by decide⟩

end F2Schemata
