import Meaning
import Spec

/-!
# Frozen Challenge Specification (`Challenge.lean`)

This file states the exact main theorems proved in the pure Lean 4 kernel.
It imports ONLY `Meaning` and `Spec` (zero proof code, zero certificates, zero Mathlib).
`lake comparator` verifies that `Solution.lean` proves every frozen statement
below with permitted axioms `["propext", "Quot.sound", "Classical.choice"]`.
-/

open Meaning

namespace F2Schemata

/-! ### Full polynomial multiplication over F_2 (`P_4`, `P_5`, `P_6`, `P_7`) -/

/-- Exact lower bound: rk_{F_2}(P_4) >= 9. -/
theorem P4_no_scheme_8 (u v : Fin 8 → Fin 4 → Bool) (w : Fin 8 → Fin 7 → Bool) :
    ¬ IsScheme (PolyFullF2 4) 8 u v w := by
  sorry

/-- Exact lower bound: rk_{F_2}(P_5) >= 13. -/
theorem P5_no_scheme_12 (u v : Fin 12 → Fin 5 → Bool) (w : Fin 12 → Fin 9 → Bool) :
    ¬ IsScheme (PolyFullF2 5) 12 u v w := by
  sorry

/-- Exact lower bound: rk_{F_2}(P_6) >= 17. -/
theorem P6_no_scheme_16 (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool) :
    ¬ IsScheme (PolyFullF2 6) 16 u v w := by
  sorry

/-- Sharpness witness: rk_{F_2}(P_6) <= 17 (hence rk_{F_2}(P_6) = 17). -/
theorem P6_r17_exists :
    ∃ (u v : Fin 17 → Fin 6 → Bool) (w : Fin 17 → Fin 11 → Bool),
      IsScheme (PolyFullF2 6) 17 u v w := by
  sorry

/-- Pure-kernel lower bound: rk_{F_2}(P_7) >= 20. -/
theorem P7_no_scheme_19 (u v : Fin 19 → Fin 7 → Bool) (w : Fin 19 → Fin 13 → Bool) :
    ¬ IsScheme (PolyFullF2 7) 19 u v w := by
  sorry

/-- Upper-bound witness: rk_{F_2}(P_7) <= 22. -/
theorem P7_r22_exists :
    ∃ (u v : Fin 22 → Fin 7 → Bool) (w : Fin 22 → Fin 13 → Bool),
      IsScheme (PolyFullF2 7) 22 u v w := by
  sorry

/-! ### Full polynomial multiplication over F_3 (`F3: P_6 = 15`) -/

/-- Exact lower bound: rk_{F_3}(P_6) >= 15. -/
theorem F3_P6_no_scheme_14 (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3) :
    ¬ IsScheme3F3 (PolyFullF3 6) 14 u v w := by
  sorry

/-- Sharpness witness: rk_{F_3}(P_6) <= 15 (hence rk_{F_3}(P_6) = 15). -/
theorem F3_P6_r15_exists :
    ∃ (u v : Fin 15 → Fin 6 → F3) (w : Fin 15 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 15 u v w := by
  sorry

/-! ### Partial and truncated multiplication over F_2 (`M(5,6) = 12`, `T_6 = 14`) -/

/-- Exact lower bound: rk_{F_2}(M(5, 6)) >= 12. -/
theorem M56_no_scheme_11 (u v : Fin 11 → Fin 5 → Bool) (w : Fin 11 → Fin 6 → Bool) :
    ¬ IsScheme (PolyPartF2 5 6) 11 u v w := by
  sorry

/-- Sharpness witness: rk_{F_2}(M(5, 6)) <= 12 (hence rk_{F_2}(M(5, 6)) = 12). -/
theorem M56_r12_exists :
    ∃ (u v : Fin 12 → Fin 5 → Bool) (w : Fin 12 → Fin 6 → Bool),
      IsScheme (PolyPartF2 5 6) 12 u v w := by
  sorry

/-- Exact lower bound: rk_{F_2}(T_6) >= 14. -/
theorem T6_no_scheme_13 (u v w : Fin 13 → Fin 6 → Bool) :
    ¬ IsScheme (PolyTruncF2 6) 13 u v w := by
  sorry

/-- Sharpness witness: rk_{F_2}(T_6) <= 14 (hence rk_{F_2}(T_6) = 14). -/
theorem T6_r14_exists :
    ∃ (u v w : Fin 14 → Fin 6 → Bool),
      IsScheme (PolyTruncF2 6) 14 u v w := by
  sorry

/-! ### Universal Lemma 2.3 and Order-32 `M(6,7) -> TH` Reduction + Witnesses -/

/-- Universal Lemma 2.3 over F_2: for all n >= 2, rk(T_n) >= rk(M(n-1, n)) + 2. -/
theorem T_rank_ge_M_add_two_isScheme (n r : Nat) (hn : 2 ≤ n)
    (u v w : Fin r → Fin n → Bool)
    (h : IsScheme (PolyTruncF2 n) r u v w) :
    2 ≤ r ∧ ∃ (u' v' : Fin (r - 2) → Fin (n - 1) → Bool) (w' : Fin (r - 2) → Fin n → Bool),
      IsScheme (PolyPartF2 (n - 1) n) (r - 2) u' v' w' := by
  sorry

/-- End-to-end order-32 automorphism reduction: any rank-r scheme of M(6,7) yields a rank-(r-1) scheme of TH = M(6,7)|_{a_5=0}. -/
theorem M67_reduce_to_TH_isScheme {r : Nat}
    (u v : Fin r → Fin 6 → Bool) (w : Fin r → Fin 7 → Bool)
    (h : IsScheme (PolyPartF2 6 7) r u v w) :
    1 ≤ r ∧ ∃ (u' : Fin (r - 1) → Fin 5 → Bool) (v' : Fin (r - 1) → Fin 6 → Bool)
      (w' : Fin (r - 1) → Fin 7 → Bool),
      IsScheme3 (fun (i : Fin 5) (j : Fin 6) (k : Fin 7) => decide (i.val + j.val = k.val)) (r - 1) u' v' w' := by
  sorry

/-- Sharpness witness: rk_{F_2}(M(6, 7)) <= 16. -/
theorem M67_r16_exists :
    ∃ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 7 → Bool),
      IsScheme (PolyPartF2 6 7) 16 u v w := by
  sorry

/-- Sharpness witness: rk_{F_2}(T_7) <= 18. -/
theorem T7_r18_exists :
    ∃ (u v w : Fin 18 → Fin 7 → Bool),
      IsScheme (PolyTruncF2 7) 18 u v w := by
  sorry

end F2Schemata
