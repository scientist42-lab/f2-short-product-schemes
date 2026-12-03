import Meaning
import Spec

/-!
# Reusable Pure-Kernel Structural Lemmas (`core/CoreLemmas.lean`)

General bilinear-rank lemmas over F_2 (zero Mathlib):
1. `IsScheme3_linear_map`: Linear transformation of all three tensor modes preserves `IsScheme3`.
   Specializing to any explicit automorphism `(A, B, C)` of `T` proves orbit invariance of bilinear rank.
2. `IsScheme3_restrict_u`: Restricting the first tensor mode by a linear map `L : Fin d -> Fin na -> Bool`
   transforms any rank-r scheme of `T` into a rank-r scheme of `T_L`.
-/

open Meaning

namespace F2Schemata

/-- Linear map application `(M x)_i = sum_p M i p && x p` over F_2. -/
def matVec {m n : Nat} (M : Fin m → Fin n → Bool) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => lx (List.finRange n) (fun p => M i p && x p)

/-- Bilinear tensor transformation `(A, B, C) · T`. -/
def transformTensor {na nb nc na' nb' nc' : Nat}
    (T : Fin na → Fin nb → Fin nc → Bool)
    (A : Fin na' → Fin na → Bool)
    (B : Fin nb' → Fin nb → Bool)
    (C : Fin nc' → Fin nc → Bool) :
    Fin na' → Fin nb' → Fin nc' → Bool :=
  fun i' j' k' =>
    lx (List.finRange na) (fun i =>
      lx (List.finRange nb) (fun j =>
        lx (List.finRange nc) (fun k =>
          A i' i && B j' j && C k' k && T i j k)))

/-- Any linear mode-transformation maps a rank-r scheme of T to a rank-r scheme of (A,B,C)·T.
    In particular, any automorphism `(A,B,C)` with `transformTensor T A B C = T` preserves rank. -/
theorem IsScheme3_transform {na nb nc na' nb' nc' r : Nat}
    {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w)
    (A : Fin na' → Fin na → Bool)
    (B : Fin nb' → Fin nb → Bool)
    (C : Fin nc' → Fin nc → Bool) :
    IsScheme3 (transformTensor T A B C) r
      (fun t => matVec A (u t)) (fun t => matVec B (v t)) (fun t => matVec C (w t)) := by
  intro i' j' k'
  unfold transformTensor matVec
  have h1 : ∀ i j k,
      (A i' i && B j' j && C k' k && T i j k) =
      lx (List.finRange r) (fun t => (A i' i && u t i) && (B j' j && v t j) && (C k' k && w t k)) := by
    intro i j k
    rw [← h i j k, lx_and_left]
    apply lx_congr; intro t _
    cases A i' i <;> cases B j' j <;> cases C k' k <;> cases u t i <;> cases v t j <;> cases w t k <;> rfl
  simp only [h1]
  have swap1 : ∀ i j,
      lx (List.finRange nc) (fun k => lx (List.finRange r) (fun t => (A i' i && u t i) && (B j' j && v t j) && (C k' k && w t k))) =
      lx (List.finRange r) (fun t => lx (List.finRange nc) (fun k => (A i' i && u t i) && (B j' j && v t j) && (C k' k && w t k))) :=
    fun i j => lx_comm (List.finRange nc) (List.finRange r) _
  simp only [swap1]
  have swap2 : ∀ i,
      lx (List.finRange nb) (fun j => lx (List.finRange r) (fun t => lx (List.finRange nc) (fun k => (A i' i && u t i) && (B j' j && v t j) && (C k' k && w t k)))) =
      lx (List.finRange r) (fun t => lx (List.finRange nb) (fun j => lx (List.finRange nc) (fun k => (A i' i && u t i) && (B j' j && v t j) && (C k' k && w t k)))) :=
    fun i => lx_comm (List.finRange nb) (List.finRange r) _
  simp only [swap2]
  rw [lx_comm (List.finRange na) (List.finRange r)]
  apply lx_congr; intro t _
  rw [lx_mul2, lx_and_right]
  apply lx_congr; intro i _
  rw [lx_and_right]
  apply lx_congr; intro j _
  rw [lx_and_left]

/-- Automorphism invariance corollary: if `(A,B,C)·T = T`, the transformed vectors are still a valid scheme of `T`. -/
theorem IsScheme3_of_aut {na nb nc r : Nat}
    {T : Fin na → Fin nb → Fin nc → Bool}
    {u : Fin r → Fin na → Bool} {v : Fin r → Fin nb → Bool} {w : Fin r → Fin nc → Bool}
    (h : IsScheme3 T r u v w)
    (A : Fin na → Fin na → Bool) (B : Fin nb → Fin nb → Bool) (C : Fin nc → Fin nc → Bool)
    (haut : ∀ i j k, transformTensor T A B C i j k = T i j k) :
    IsScheme3 T r (fun t => matVec A (u t)) (fun t => matVec B (v t)) (fun t => matVec C (w t)) := by
  intro i j k
  rw [← haut i j k]
  exact IsScheme3_transform h A B C i j k

end F2Schemata

#print axioms F2Schemata.IsScheme3_transform
#print axioms F2Schemata.IsScheme3_of_aut
