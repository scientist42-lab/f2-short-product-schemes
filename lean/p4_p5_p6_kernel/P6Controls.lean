import Meaning
import P4Kernel
import P6Core
import P6CertData
import P6Kernel

/-!
# Positive and Negative Controls for `P6Kernel` (Pure Lean-4 Kernel)

1. Positive control (`P6_r17_valid`): real verified rank-17 scheme `P6_r17.json` satisfies
   `IsScheme (P 6) 17 u17 v17 w17` (proving `rk(P_6) = 17` is SHARP!).
2. Bug injection 1 (`P6_r17_corrupted_fails`): flipping 1 bit of `w17[0]` makes `IsScheme (P 6) 17` false.
3. Bug injection 2 (`neg_ctrl_k3_corrupted`): flipping 1 bit of a `k=3` inverse witness makes `checkK3 = false`.
4. Bug injection 3 (`neg_ctrl_farkas_corrupted`): dropping the Farkas weights in orbit 0 makes `checkOrbitStep = false`.
-/

open Meaning P4Kernel P6Kernel

namespace P6Controls

def u17Mask : List Nat := [54,57,45,3,32,42,2,38,39,1,25,33,48,63,27,16,21]
def v17Mask : List Nat := [45,57,27,3,32,42,2,38,39,1,25,33,48,63,54,16,21]
def w17Mask : List Nat := [240,360,120,238,1988,72,90,108,180,287,432,476,952,168,136,720,144]

def u17 (t : Fin 17) (i : Fin 6) : Bool := (u17Mask.getD t.val 0).testBit i.val
def v17 (t : Fin 17) (j : Fin 6) : Bool := (v17Mask.getD t.val 0).testBit j.val
def w17 (t : Fin 17) (k : Fin 11) : Bool := (w17Mask.getD t.val 0).testBit k.val

/-- Positive control: `P 6` DOES admit a rank-17 scheme (hence `rk(P_6) = 17` exactly!). -/
theorem P6_r17_valid : IsScheme (P 6) 17 u17 v17 w17 := by
  unfold IsScheme P u17 v17 w17
  decide

/-- Bug injection 1: corrupting 1 bit of `w17` destroys `IsScheme (P 6) 17`. -/
def w17Bad (t : Fin 17) (k : Fin 11) : Bool :=
  if t.val == 0 && k.val == 0 then !w17 t k else w17 t k

theorem P6_r17_corrupted_fails : ¬ IsScheme (P 6) 17 u17 v17 w17Bad := by
  intro h
  have hbad := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  have hdec : (List.finRange 17).foldl (fun acc t => acc ^^ (u17 t ⟨1, by decide⟩ && v17 t ⟨0, by decide⟩ && w17Bad t ⟨0, by decide⟩)) false ≠
      P 6 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ := by decide
  exact hdec hbad

/-- Bug injection 2: corrupting 1 bit of a k=3 witness inverse makes `checkK3` return `false`. -/
theorem neg_ctrl_k3_corrupted :
    match witK3Chunk0 with
    | (a1, a2, a3, sel, y0 :: ys) :: _ => checkK3 a1 a2 a3 sel ((y0 ^^^ 1) :: ys) = false
    | _ => False := by
  dsimp only [witK3Chunk0]
  decide

/-- Bug injection 3: corrupting orbit 0's Farkas certificate makes `checkOrbitStep` return `false`. -/
theorem neg_ctrl_farkas_corrupted :
    checkOrbitStep orb0_u0 3 5 9 17 32
      killed0 orb0_aliveW ok2DList okK3Chunks orb0_nr orb0_rowChunks (FTree.leaf 1 []) = false := by
  decide

end P6Controls

#print axioms P6Controls.P6_r17_valid
#print axioms P6Controls.P6_r17_corrupted_fails
#print axioms P6Controls.neg_ctrl_k3_corrupted
#print axioms P6Controls.neg_ctrl_farkas_corrupted
