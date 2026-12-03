import Spec
import P7Core
import P7CertData1
import P7CertData2
import P7CheckS1
import P7CheckS2A
import P7CheckS2B
import P7CheckS2C
import P7CheckS2D

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-!
# Pure Lean-4 Kernel Proof of `F_2: rk(P_7) >= 20` (`P7Kernel`)

ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms, ZERO Mathlib.
-/

open Meaning F2Schemata P4Kernel P6Kernel P7Kernel P7CertData1 P7CertData2

namespace P7Kernel

private theorem chk_s2_ok : ∀ oid, oid < orbXs.length →
    orbUs.getD oid [] = expandHist (orbXs.getD oid []) ∧
    (orbUs.getD oid []).length = 19 ∧
    checkS2Tree (orbUs.getD oid []) (List.replicate 19 none) (s2Trees.getD oid (S2Tree.branch 0 0 0 [] [])) = true := by
  intro oid hoid
  match oid, hoid with
  | 0, _ => exact chk_s2_0
  | 1, _ => exact chk_s2_1
  | 2, _ => exact chk_s2_2
  | 3, _ => exact chk_s2_3
  | 4, _ => exact chk_s2_4
  | 5, _ => exact chk_s2_5
  | 6, _ => exact chk_s2_6
  | 7, _ => exact chk_s2_7
  | 8, _ => exact chk_s2_8
  | 9, _ => exact chk_s2_9
  | 10, _ => exact chk_s2_10
  | 11, _ => exact chk_s2_11
  | 12, _ => exact chk_s2_12
  | _ + 13, h => exact False.elim (by simp [orbXs] at h; omega)

/-- MAIN THEOREM (fixed rank 19): No rank-19 bilinear scheme computes `P 7` over F_2. -/
theorem P7_no_scheme_19_fixed
    (u v : Fin 19 → Fin 7 → Bool) (w : Fin 19 → Fin 13 → Bool)
    (h : IsScheme3 (P 7) 19 u v w) : False :=
  P7_no_scheme_19_of_cert nr rowChunks orbXs orbUs subBoxes trunk subTrees s2Trees
    (fun r hr => chk_rows_idx ⟨r, hr⟩)
    chk_rows_ok chk_trunk (by decide) chk_subs_ok (by decide) chk_s2_ok h

/-- MAIN THEOREM (frozen `Meaning.IsScheme` / `Spec.PolyFullF2` interface): `¬ IsScheme (PolyFullF2 7) 19 u v w`. -/
theorem P7_no_scheme_19_isScheme
    (u v : Fin 19 → Fin 7 → Bool) (w : Fin 19 → Fin 13 → Bool) :
    ¬ IsScheme (PolyFullF2 7) 19 u v w := fun h =>
  P7_no_scheme_19_fixed u v w ((isScheme_iff (P 7) 19 u v w).mp h)

/-- MAIN THEOREM (all ranks r <= 19): `rk_{F_2}(P_7) >= 20`. -/
theorem P7_no_scheme_19 (r : Nat) (hr : r ≤ 19)
    (u v : Fin r → Fin 7 → Bool) (w : Fin r → Fin 13 → Bool)
    (h : IsScheme3 (P 7) r u v w) : False := by
  obtain ⟨u', v', w', h19⟩ := IsScheme3_pad h hr
  exact P7_no_scheme_19_fixed u' v' w' h19

end P7Kernel

#print axioms P7Kernel.P7_no_scheme_19
#print axioms P7Kernel.P7_no_scheme_19_fixed
#print axioms P7Kernel.P7_no_scheme_19_isScheme
