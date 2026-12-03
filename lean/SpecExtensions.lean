import Meaning
import Spec

/-!
# Trusted Extension Specification Definitions (`SpecExtensions.lean`)

Minimal, human-auditable problem specifications (bilinear tensors and algebraic predicates)
for the 44 headline extension theorems checked by `lake comparator --config=comparator_extensions.json`.

Zero Mathlib, zero proof tactics, zero search certificates.
-/

namespace SpecExt

open Meaning F2Schemata

private def z3 : F3 := ⟨0, by decide⟩
private def o3 : F3 := ⟨1, by decide⟩
private def t3 : F3 := ⟨2, by decide⟩

/-- Cyclic polynomial convolution tensor `F_2[x]/(x^n - 1)`. -/
def PolyCycF2 (n : Nat) : Fin n → Fin n → Fin n → Bool :=
  fun i j k => if n = 0 then false else decide ((i.val + j.val) % n = k.val)

/-- Cyclic polynomial convolution tensor `F_3[x]/(x^n - 1)`. -/
def PolyCycF3 (n : Nat) : Fin n → Fin n → Fin n → F3 :=
  fun i j k =>
    if n = 0 then z3
    else if (i.val + j.val) % n = k.val then o3 else z3

/-- Negacyclic polynomial convolution tensor `F_3[x]/(x^n + 1)`. -/
def PolyNegCycF3 (n : Nat) : Fin n → Fin n → Fin n → F3 :=
  fun i j k =>
    if i.val + j.val = k.val then o3
    else if i.val + j.val = k.val + n then t3
    else z3

/-- Direct sum `T1 ⊕ T2` over `F_2`. -/
def DirectSumF2 {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → Bool)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → Bool) :
    Fin (na1 + na2) → Fin (nb1 + nb2) → Fin (nc1 + nc2) → Bool :=
  fun i j k =>
    if hi : i.val < na1 then
      if hj : j.val < nb1 then
        if hk : k.val < nc1 then
          T1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
        else false
      else false
    else
      if hj : j.val < nb1 then false
      else if hk : k.val < nc1 then false
      else T2 ⟨i.val - na1, by omega⟩ ⟨j.val - nb1, by omega⟩ ⟨k.val - nc1, by omega⟩

/-- Direct sum `T1 ⊕ T2` over `F_3`. -/
def DirectSumF3 {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : Fin na1 → Fin nb1 → Fin nc1 → F3)
    (T2 : Fin na2 → Fin nb2 → Fin nc2 → F3) :
    Fin (na1 + na2) → Fin (nb1 + nb2) → Fin (nc1 + nc2) → F3 :=
  fun i j k =>
    if hi : i.val < na1 then
      if hj : j.val < nb1 then
        if hk : k.val < nc1 then
          T1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
        else z3
      else z3
    else
      if hj : j.val < nb1 then z3
      else if hk : k.val < nc1 then z3
      else T2 ⟨i.val - na1, by omega⟩ ⟨j.val - nb1, by omega⟩ ⟨k.val - nc1, by omega⟩

/-- 1×1×1 unit tensor `<1>` over `F_3`. -/
def UnitTensorF3 : Fin 1 → Fin 1 → Fin 1 → F3 :=
  fun _ _ _ => o3

/-- Finite field `F_9 = F_3[x]/(x^2 + 1)` multiplication tensor. -/
def F9Tensor : Fin 2 → Fin 2 → Fin 2 → F3 :=
  PolyNegCycF3 2

/-- Finite field `F_{27} = F_3[z]/(z^3 + 2z + 1)` multiplication tensor. -/
def F27Tensor : Fin 3 → Fin 3 → Fin 3 → F3 :=
  fun i j k =>
    match i.val + j.val, k.val with
    | 0, 0 => o3 | 1, 1 => o3 | 2, 2 => o3
    | 3, 0 => t3 | 3, 1 => o3
    | 4, 1 => t3 | 4, 2 => o3
    | _, _ => z3

/-- Finite field `F_{81} = F_3[z]/(z^4 + z^2 + 2)` multiplication tensor. -/
def F81Tensor : Fin 4 → Fin 4 → Fin 4 → F3 :=
  fun i j k =>
    match i.val + j.val, k.val with
    | 0, 0 => o3 | 1, 1 => o3 | 2, 2 => o3 | 3, 3 => o3
    | 4, 0 => o3 | 4, 2 => t3
    | 5, 1 => o3 | 5, 3 => t3
    | 6, 0 => t3 | 6, 2 => t3
    | _, _ => z3

/-- Finite field `F_{243} = F_3[z]/(z^5 + 2z + 1)` multiplication tensor. -/
def F243Tensor : Fin 5 → Fin 5 → Fin 5 → F3 :=
  fun i j k =>
    match i.val + j.val, k.val with
    | 0, 0 => o3 | 1, 1 => o3 | 2, 2 => o3 | 3, 3 => o3 | 4, 4 => o3
    | 5, 0 => t3 | 5, 1 => o3
    | 6, 1 => t3 | 6, 2 => o3
    | 7, 2 => t3 | 7, 3 => o3
    | 8, 3 => t3 | 8, 4 => o3
    | _, _ => z3

/-- Finite field `F_{729} = F_3[x]/(Φ_7(x))` multiplication tensor. -/
def F729Tensor : Fin 6 → Fin 6 → Fin 6 → F3 :=
  fun i j k =>
    let s := i.val + j.val
    if s < 6 then if s = k.val then o3 else z3
    else if s = 6 then t3
    else if s - 7 = k.val then o3 else z3

/-- Multiplication in `F_{16} = F_2[w]/(w^4 + w + 1)` on 4-bit integers. -/
def mulF16Nat (a b : Nat) : Nat :=
  let r0 := (if a % 2 = 1 then b else 0) ^^^
            (if (a / 2) % 2 = 1 then b * 2 else 0) ^^^
            (if (a / 4) % 2 = 1 then b * 4 else 0) ^^^
            (if (a / 8) % 2 = 1 then b * 8 else 0)
  let r1 := if (r0 / 64) % 2 = 1 then r0 ^^^ (19 * 4) else r0
  let r2 := if (r1 / 32) % 2 = 1 then r1 ^^^ (19 * 2) else r1
  if (r2 / 16) % 2 = 1 then r2 ^^^ 19 else r2

/-- Tangent algebra `F_{16}[y]/(y^2)` multiplication tensor over `F_2`. -/
def F16y2Tensor : Fin 8 → Fin 8 → Fin 8 → Bool :=
  fun i j k =>
    let a0 := if i.val < 4 then 1 <<< i.val else 0
    let a1 := if i.val < 4 then 0 else 1 <<< (i.val - 4)
    let b0 := if j.val < 4 then 1 <<< j.val else 0
    let b1 := if j.val < 4 then 0 else 1 <<< (j.val - 4)
    let c0 := mulF16Nat a0 b0
    let c1 := (mulF16Nat a0 b1) ^^^ (mulF16Nat a1 b0)
    if k.val < 4 then ((c0 / (1 <<< k.val)) % 2) == 1
    else ((c1 / (1 <<< (k.val - 4))) % 2) == 1

/-- Matrix multiplication tensor `⟨m, n, p⟩` over `F_2` (row-major). -/
def MatMulF2 (m n p : Nat) : Fin (m * n) → Fin (n * p) → Fin (m * p) → Bool :=
  fun ia jb kc =>
    ((ia.val / n) == (kc.val / p)) &&
    ((ia.val % n) == (jb.val / p)) &&
    ((jb.val % p) == (kc.val % p))

/-- Matrix multiplication tensor `⟨m, n, p⟩` over `F_3` (row-major). -/
def MatMulF3 (m n p : Nat) : Fin (m * n) → Fin (n * p) → Fin (m * p) → F3 :=
  fun ia jb kc => if MatMulF2 m n p ia jb kc then o3 else z3

/-- A `d`-dimensional bilinear algebra `D` over `F_3` is a division algebra iff `D(a, b) ≠ 0`
    for every nonzero `a, b ∈ F_3^d`. -/
def IsDivAlgF3 (d : Nat) (D : Fin d → Fin d → Fin d → F3) : Prop :=
  ∀ (a b : Fin d → F3), (∃ i : Fin d, a i ≠ z3) → (∃ j : Fin d, b j ≠ z3) →
    ∃ k : Fin d,
      sumF3 (List.finRange d) (fun j =>
        f3Mul (b j) (sumF3 (List.finRange d) (fun i => f3Mul (a i) (D i j k)))) ≠ z3

/-- Group multiplication tables & group-algebra tensors (`V_4, S_3, C_2^3, C_4×C_2, D_4, Q_8`). -/
def v4Mul (i j : Fin 4) : Fin 4 := ⟨i.val ^^^ j.val, by revert i j; decide⟩
def c23Mul (i j : Fin 8) : Fin 8 := ⟨i.val ^^^ j.val, by revert i j; decide⟩
def c4c2Mul (i j : Fin 8) : Fin 8 :=
  ⟨((i.val % 4) + (j.val % 4)) % 4 + 4 * ((i.val / 4) ^^^ (j.val / 4)), by revert i j; decide⟩

def s3Mul : Fin 6 → Fin 6 → Fin 6
  | 0, j => j
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 3 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 4 | 2, 4 => 5 | 2, 5 => 3
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 3 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 1
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0

def q8Mul : Fin 8 → Fin 8 → Fin 8
  | 0, j => j
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 5 | 2, 7 => 4
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 4 | 3, 7 => 5
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 7 | 4, 3 => 6 | 4, 4 => 1 | 4, 5 => 0 | 4, 6 => 2 | 4, 7 => 3
  | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 0 | 5, 5 => 1 | 5, 6 => 3 | 5, 7 => 2
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 3 | 6, 5 => 2 | 6, 6 => 1 | 6, 7 => 0
  | 7, 0 => 7 | 7, 1 => 6 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 2 | 7, 5 => 3 | 7, 6 => 0 | 7, 7 => 1

def d4Mul : Fin 8 → Fin 8 → Fin 8
  | 0, j => j
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 0 | 1, 4 => 7 | 1, 5 => 4 | 1, 6 => 5 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 4 | 2, 7 => 5
  | 3, 0 => 3 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 2 | 3, 4 => 5 | 3, 5 => 6 | 3, 6 => 7 | 3, 7 => 4
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 7 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, 7 => 3
  | 5, 0 => 5 | 5, 1 => 6 | 5, 2 => 7 | 5, 3 => 4 | 5, 4 => 3 | 5, 5 => 0 | 5, 6 => 1 | 5, 7 => 2
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, 7 => 1
  | 7, 0 => 7 | 7, 1 => 4 | 7, 2 => 5 | 7, 3 => 6 | 7, 4 => 1 | 7, 5 => 2 | 7, 6 => 3 | 7, 7 => 0

def groupTensorF3 {n : Nat} (mul : Fin n → Fin n → Fin n) : Fin n → Fin n → Fin n → F3 :=
  fun i j k => if mul i j = k then o3 else z3

def groupTensorF2 {n : Nat} (mul : Fin n → Fin n → Fin n) : Fin n → Fin n → Fin n → Bool :=
  fun i j k => decide (mul i j = k)

def GroupV4F3 : Fin 4 → Fin 4 → Fin 4 → F3 := groupTensorF3 v4Mul
def GroupV4F2 : Fin 4 → Fin 4 → Fin 4 → Bool := groupTensorF2 v4Mul
def GroupC2_3F3 : Fin 8 → Fin 8 → Fin 8 → F3 := groupTensorF3 c23Mul
def GroupC4xC2F3 : Fin 8 → Fin 8 → Fin 8 → F3 := groupTensorF3 c4c2Mul
def GroupD4F3 : Fin 8 → Fin 8 → Fin 8 → F3 := groupTensorF3 d4Mul
def GroupQ8F3 : Fin 8 → Fin 8 → Fin 8 → F3 := groupTensorF3 q8Mul
def GroupS3F2 : Fin 6 → Fin 6 → Fin 6 → Bool := groupTensorF2 s3Mul
def GroupQ8F2 : Fin 8 → Fin 8 → Fin 8 → Bool := groupTensorF2 q8Mul
def GroupD4F2 : Fin 8 → Fin 8 → Fin 8 → Bool := groupTensorF2 d4Mul

/-- Ideal-ladder bitvector helpers (`cardN`, `pi3`, `imMulPred`). -/
def bitsToNat : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat (fun i => f i.succ)

def natToBits (n : Nat) (x : Nat) : Fin n → Bool :=
  fun i => Nat.testBit x i.val

def cardN (n : Nat) (P : Nat → Bool) : Nat :=
  ((List.range (2 ^ n)).filter P).length

def mulMask8 (mul : Fin 8 → Fin 8 → Fin 8) (a b : Nat) : Nat :=
  bitsToNat (fun k : Fin 8 =>
    lx (List.finRange 8) (fun i =>
      lx (List.finRange 8) (fun j =>
        Nat.testBit a i.val && Nat.testBit b j.val && decide (mul i j = k))))

def imMulPred (mul : Fin 8 → Fin 8 → Fin 8) (a y : Nat) : Bool :=
  (List.range 256).any (fun b => decide (mulMask8 mul a b = y))

def par8 (x y : Nat) : Bool :=
  dot (natToBits 8 x) (natToBits 8 y)

def pi3 (m0 m1 m2 : Nat) (x : Nat) : Nat :=
  (if par8 x m0 then 1 else 0) +
  (if par8 x m1 then 2 else 0) +
  (if par8 x m2 then 4 else 0)

/-- `TH` tensor for `F3: M(6, 7)` restricted to `a_5 = 0`. -/
def F3_M67_TH : Fin 5 → Fin 6 → Fin 7 → F3 :=
  fun i j k => if i.val + j.val = k.val then o3 else z3

/-- Canonical Stage-1 restriction `Cneg6_T5 = PolyNegCycF3 6|_{a_5 = 0}` and 4 Stage-2 orbits (`4x6x6`). -/
def Cneg6_T5 : Fin 5 → Fin 6 → Fin 6 → F3 :=
  fun i j k => PolyNegCycF3 6 ⟨i.val, by omega⟩ j k

private def mkOrb5 {r0 r1 r2 r3 : Array F3} (a : Fin 4) (j : Fin 5) : F3 :=
  (#[r0, r1, r2, r3].getD a.val #[]).getD j.val z3

def Cneg6_Orb0 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  let b := mkOrb5
    (r0 := #[o3, z3, z3, z3, z3]) (r1 := #[z3, o3, z3, z3, z3])
    (r2 := #[z3, z3, o3, z3, z3]) (r3 := #[z3, z3, z3, o3, z3])
  fun a b' c => sumF3 (List.finRange 5) (fun i => f3Mul (b a i) (Cneg6_T5 i b' c))

def Cneg6_Orb1 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  let b := mkOrb5
    (r0 := #[o3, z3, z3, z3, z3]) (r1 := #[z3, o3, z3, z3, z3])
    (r2 := #[z3, z3, z3, o3, z3]) (r3 := #[z3, z3, z3, z3, o3])
  fun a b' c => sumF3 (List.finRange 5) (fun i => f3Mul (b a i) (Cneg6_T5 i b' c))

def Cneg6_Orb2 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  let b := mkOrb5
    (r0 := #[o3, z3, z3, z3, z3]) (r1 := #[z3, t3, o3, z3, z3])
    (r2 := #[z3, o3, z3, o3, z3]) (r3 := #[z3, z3, z3, z3, o3])
  fun a b' c => sumF3 (List.finRange 5) (fun i => f3Mul (b a i) (Cneg6_T5 i b' c))

def Cneg6_Orb3 : Fin 4 → Fin 6 → Fin 6 → F3 :=
  let b := mkOrb5
    (r0 := #[t3, o3, z3, z3, z3]) (r1 := #[z3, z3, o3, z3, z3])
    (r2 := #[o3, z3, z3, o3, z3]) (r3 := #[t3, z3, z3, z3, o3])
  fun a b' c => sumF3 (List.finRange 5) (fun i => f3Mul (b a i) (Cneg6_T5 i b' c))

/-- 9 canonical Stage-2 orbits (`4x6x6`) for `F_{729}`. -/
private def mkF729Orb (rows : Array (Array F3)) : Fin 4 → Fin 6 → Fin 6 → F3 :=
  fun a b c => sumF3 (List.finRange 6) (fun i => f3Mul ((rows.getD a.val #[]).getD i.val z3) (F729Tensor i b c))

def F729_Orb0 : Fin 4 → Fin 6 → Fin 6 → F3 := mkF729Orb #[
  #[o3, z3, z3, z3, z3, z3], #[z3, o3, z3, z3, z3, z3],
  #[z3, z3, o3, z3, z3, z3], #[z3, z3, z3, o3, z3, z3]]
def F729_Orb1 : Fin 4 → Fin 6 → Fin 6 → F3 := mkF729Orb #[
  #[o3, z3, z3, z3, z3, z3], #[z3, o3, z3, z3, z3, z3],
  #[z3, z3, o3, z3, z3, z3], #[z3, z3, z3, z3, o3, z3]]
def F729_Orb2 : Fin 4 → Fin 6 → Fin 6 → F3 := mkF729Orb #[
  #[o3, z3, z3, z3, z3, z3], #[z3, o3, z3, z3, z3, z3],
  #[z3, z3, o3, z3, z3, z3], #[z3, z3, z3, t3, o3, z3]]
def F729_Orb3 : Fin 4 → Fin 6 → Fin 6 → F3 := mkF729Orb #[
  #[o3, z3, z3, z3, z3, z3], #[z3, o3, z3, z3, z3, z3],
  #[z3, z3, z3, o3, z3, z3], #[z3, z3, t3, z3, o3, z3]]
def F729_Orb4 : Fin 4 → Fin 6 → Fin 6 → F3 := mkF729Orb #[
  #[o3, z3, z3, z3, z3, z3], #[z3, o3, z3, z3, z3, z3],
  #[z3, z3, z3, o3, z3, z3], #[z3, z3, o3, z3, o3, z3]]
def F729_Orb5 : Fin 4 → Fin 6 → Fin 6 → F3 := mkF729Orb #[
  #[o3, z3, z3, z3, z3, z3], #[z3, o3, z3, z3, z3, z3],
  #[z3, z3, t3, o3, z3, z3], #[z3, z3, z3, z3, o3, z3]]
def F729_Orb6 : Fin 4 → Fin 6 → Fin 6 → F3 := mkF729Orb #[
  #[o3, z3, z3, z3, z3, z3], #[z3, z3, o3, z3, z3, z3],
  #[z3, o3, z3, o3, z3, z3], #[z3, z3, z3, z3, o3, z3]]
def F729_Orb7 : Fin 4 → Fin 6 → Fin 6 → F3 := mkF729Orb #[
  #[o3, z3, z3, z3, z3, z3], #[z3, t3, o3, z3, z3, z3],
  #[z3, z3, z3, o3, z3, z3], #[z3, t3, z3, z3, o3, z3]]
def F729_Orb8 : Fin 4 → Fin 6 → Fin 6 → F3 := mkF729Orb #[
  #[o3, z3, z3, z3, z3, z3], #[z3, o3, o3, z3, z3, z3],
  #[z3, t3, z3, o3, z3, z3], #[z3, z3, z3, z3, o3, z3]]

end SpecExt
