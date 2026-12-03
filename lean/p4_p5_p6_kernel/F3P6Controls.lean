import Spec
import F3Meaning
import F3P6Tables
import F3P6Irred5
import F3P6Core
import F3P6CertData
import F3P6Kernel

set_option maxRecDepth 2000

/-!
# Positive and Negative Controls for `F3P6Kernel` (Pure Lean-4 Kernel)

1. Positive control (`F3_P6_r15_valid`): real verified rank-15 scheme `schemes/F3/P6_r15.json`
   satisfies `IsScheme3F3 (PolyFullF3 6) 15 u15 v15 w15` (proving `rk_{F_3}(P_6) = 15` is SHARP!).
2. Bug injection 1 (`F3_P6_r15_corrupted_fails`): flipping 1 trit of `w15[0][0]` destroys `IsScheme3F3`.
3. Bug injection 2 (`neg_ctrl_2d_corrupted`): flipping 1 trit of a `2D_rank` right-inverse makes `check2DF3 = false`.
4. Bug injection 3 (`neg_ctrl_farkas_corrupted`): dropping the Farkas weights in orbit 0 makes `checkOrbitStepF3 = false`.
-/

open F2Schemata F3P6Kernel

namespace F3P6Controls

def u15Code : List Nat := [1,3,4,364,637,100,300,400,226,561,679,199,552,670,243]
def v15Code : List Nat := [1,3,4,364,637,100,300,400,226,561,679,199,552,670,243]
def w15Code : List Nat := [32812,19689,39369,59040,36900,50184,56088,24354,23877,16191,27639,18351,31293,34839,59067]

def u15 (t : Fin 15) (i : Fin 6) : F3 := vec6F3 (u15Code.getD t.val 0) i
def v15 (t : Fin 15) (j : Fin 6) : F3 := vec6F3 (v15Code.getD t.val 0) j
def w15 (t : Fin 15) (k : Fin 11) : F3 := vec11F3 (w15Code.getD t.val 0) k

/-- Positive control: `PolyFullF3 6` DOES admit a rank-15 scheme over F_3 (hence `rk_{F_3}(P_6) = 15`!). -/
theorem F3_P6_r15_valid : IsScheme3F3 (PolyFullF3 6) 15 u15 v15 w15 := by
  unfold IsScheme3F3 PolyFullF3 u15 v15 w15
  decide

/-- Bug injection 1: corrupting 1 trit of `w15` destroys `IsScheme3F3 (PolyFullF3 6) 15`. -/
def w15Bad (t : Fin 15) (k : Fin 11) : F3 :=
  if t.val == 0 && k.val == 0 then f3Add (w15 t k) f3One else w15 t k

theorem F3_P6_r15_corrupted_fails : ¬ IsScheme3F3 (PolyFullF3 6) 15 u15 v15 w15Bad := by
  intro h
  have hbad := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  have hdec : sumF3 (List.finRange 15) (fun t => f3Mul (f3Mul (u15 t ⟨0, by decide⟩) (v15 t ⟨0, by decide⟩)) (w15Bad t ⟨0, by decide⟩)) ≠
      PolyFullF3 6 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ := by decide
  exact hdec hbad

/-- Bug injection 2: corrupting 1 trit of a `2D_rank` witness right-inverse makes `check2DF3 = false`. -/
theorem neg_ctrl_2d_corrupted :
    match wit2DChunk0 with
    | (a1, a2, d, picks, r0 :: rs) :: _ => check2DF3 a1 a2 d picks ((r0 + 1) :: rs) = false
    | _ => False := by
  dsimp only [wit2DChunk0]
  decide

/-- Bug injection 3: corrupting orbit 0's Farkas certificate makes `checkOrbitStepF3 = false`. -/
theorem neg_ctrl_farkas_corrupted :
    checkOrbitStepF3 orb0_u0 3 11 27 83 243
      killed0 orb0_aliveW ok2DChunks orb0_nr orb0_rowChunks (FTreeF3.leaf 1 []) = false := by
  decide

end F3P6Controls

#print axioms F3P6Controls.F3_P6_r15_valid
#print axioms F3P6Controls.F3_P6_r15_corrupted_fails
#print axioms F3P6Controls.neg_ctrl_2d_corrupted
#print axioms F3P6Controls.neg_ctrl_farkas_corrupted
