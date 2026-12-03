import Spec
import P7Kernel

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

/-!
# Positive & Negative Controls for `P7` (`P7Controls`)

1. Positive control: explicit rank-22 scheme `F2_P7_r22` is a valid `IsScheme (PolyFullF2 7) 22`.
2. Negative control 1: flipping 1 bit of `F2_P7_r22` fails `IsScheme3 (P 7) 22`.
3. Negative control 2: corrupting Stage-1 row RHS fails `checkS1Row`.
4. Negative control 3: sharpness check — Stage-1 subtree 0 FAILS at `S_lim = 20`.
-/

open Meaning F2Schemata P4Kernel P7Kernel P7CertData1

namespace P7Controls

def p7_r22_u_list : List Nat := [109, 114, 54, 46, 2, 57, 127, 80, 6, 127, 3, 92, 91, 32, 7, 16, 1, 23, 64, 42, 101, 96]
def p7_r22_v_list : List Nat := [91, 114, 109, 23, 2, 46, 42, 112, 1, 127, 3, 92, 54, 96, 1, 48, 6, 57, 64, 127, 101, 32]
def p7_r22_w_list : List Nat := [456, 520, 912, 216, 994, 360, 808, 1400, 531, 560, 350, 720, 600, 2800, 175, 1400, 700, 432, 5600, 808, 952, 3976]

def p7_r22_u : Fin 22 → Fin 7 → Bool := fun t => vec7 (p7_r22_u_list.getD t.val 0)
def p7_r22_v : Fin 22 → Fin 7 → Bool := fun t => vec7 (p7_r22_v_list.getD t.val 0)
def p7_r22_w : Fin 22 → Fin 13 → Bool := fun t => vec13 (p7_r22_w_list.getD t.val 0)

theorem P7_r22_valid : IsScheme3 (P 7) 22 p7_r22_u p7_r22_v p7_r22_w := by
  intro i j k; revert i j k; decide

theorem P7_r22_isScheme : IsScheme (PolyFullF2 7) 22 p7_r22_u p7_r22_v p7_r22_w :=
  (isScheme_iff (P 7) 22 p7_r22_u p7_r22_v p7_r22_w).mpr P7_r22_valid

theorem P7_r22_exists : ∃ (u v : Fin 22 → Fin 7 → Bool) (w : Fin 22 → Fin 13 → Bool),
    IsScheme (PolyFullF2 7) 22 u v w :=
  ⟨p7_r22_u, p7_r22_v, p7_r22_w, P7_r22_isScheme⟩

def p7_r22_u_bad : Fin 22 → Fin 7 → Bool := fun t i =>
  if t.val == 0 && i.val == 0 then !p7_r22_u t i else p7_r22_u t i

theorem P7_r22_corrupted_fails : ¬ IsScheme3 (P 7) 22 p7_r22_u_bad p7_r22_v p7_r22_w := by
  intro h
  have hbad : ∃ (i j : Fin 7) (k : Fin 13),
      lx (List.finRange 22) (fun t => p7_r22_u_bad t i && p7_r22_v t j && p7_r22_w t k) ≠ P 7 i j k := by
    decide
  obtain ⟨i, j, k, hne⟩ := hbad
  exact hne (h i j k)

theorem neg_ctrl_s1_row_corrupted : checkS1Row (S1Row.k1 13 0) = false := by decide

theorem neg_ctrl_s1_slim20_fails :
    checkS1Tree 20 nr rowColsP7 orbXs [] (subBoxes.getD 0 ([], [])).1 (subBoxes.getD 0 ([], [])).2 subTree_0 = false := by
  decide

end P7Controls

#print axioms P7Controls.P7_r22_valid
#print axioms P7Controls.P7_r22_isScheme
#print axioms P7Controls.P7_r22_corrupted_fails
#print axioms P7Controls.neg_ctrl_s1_row_corrupted
#print axioms P7Controls.neg_ctrl_s1_slim20_fails
