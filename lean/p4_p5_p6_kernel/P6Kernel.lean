import Meaning
import P4Kernel
import P5Kernel
import P6Irred5
import P6Core
import P6CertData

/-!
# Complete Pure Lean-4-Kernel Proof of `P6 >= 17` (`P6_no_scheme_16`)

- ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms, ZERO Mathlib.
- Uses `Meaning.IsScheme3` and `IsScheme` verbatim from `Meaning.lean`.
- Proves:
  1. `P6_no_scheme_16`: `∀ u v w, ¬ IsScheme3 (P 6) 16 u v w`
  2. `P6_no_scheme_16_fixed`: `∀ u v w, ¬ IsScheme (P 6) 16 u v w`
  3. `P6_no_scheme_le16`: `∀ r ≤ 16, ∀ u v w, ¬ IsScheme3 (P 6) r u v w`
  4. `P6_no_scheme_15`: `∀ u v w, ¬ IsScheme3 (P 6) 15 u v w`
-/

open Meaning P4Kernel P5Kernel P6Kernel

set_option maxRecDepth 2000
set_option maxHeartbeats 4000000

namespace P6Kernel

/-! ### Step A: Verify all S_3-canonical 2D rank witnesses -/

theorem wit2D_all_ok :
    wit2DList.all (fun e => check2D e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem ok2D_holds : ∀ e ∈ ok2DList,
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → e.2.2 ≤ (active2 u e.1 e.2.1).length := by
  intro e he
  unfold ok2DList at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have hchk := List.all_eq_true.mp wit2D_all_ok x hx
  exact fun u v w hs => P6_2d_cut_of_check hs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 hchk

/-! ### Step B: Verify all S_3-canonical k=3 dim-0 witnesses (chunked for fast kernel reduction) -/

theorem witK3Chunk0_ok :
    witK3Chunk0.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk1_ok :
    witK3Chunk1.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk2_ok :
    witK3Chunk2.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk3_ok :
    witK3Chunk3.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk4_ok :
    witK3Chunk4.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk5_ok :
    witK3Chunk5.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk6_ok :
    witK3Chunk6.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk7_ok :
    witK3Chunk7.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk8_ok :
    witK3Chunk8.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk9_ok :
    witK3Chunk9.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk10_ok :
    witK3Chunk10.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk11_ok :
    witK3Chunk11.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk12_ok :
    witK3Chunk12.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk13_ok :
    witK3Chunk13.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk14_ok :
    witK3Chunk14.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunk15_ok :
    witK3Chunk15.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem witK3Chunks_all_ok :
    witK3Chunks.all (fun ch => ch.all (fun e => checkK3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) = true := by
  unfold witK3Chunks
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨witK3Chunk0_ok, ⟨witK3Chunk1_ok, ⟨witK3Chunk2_ok, ⟨witK3Chunk3_ok, ⟨witK3Chunk4_ok, ⟨witK3Chunk5_ok, ⟨witK3Chunk6_ok, ⟨witK3Chunk7_ok, ⟨witK3Chunk8_ok, ⟨witK3Chunk9_ok, ⟨witK3Chunk10_ok, ⟨witK3Chunk11_ok, ⟨witK3Chunk12_ok, ⟨witK3Chunk13_ok, ⟨witK3Chunk14_ok, witK3Chunk15_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem okK3_holds : ∀ ch ∈ okK3Chunks, ∀ e ∈ ch,
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → 18 ≤ sumList (List.finRange 16) (fun t => k3Term (u t) e.1 e.2.1 e.2.2) := by
  intro ch hch e he
  unfold okK3Chunks at hch
  obtain ⟨wch, hwch, rfl⟩ := List.mem_map.mp hch
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp witK3Chunks_all_ok wch hwch) x hx
  exact fun u v w hs => P6_k3_cut_of_check hs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 hchk

/-! ### Step C: Cascading S_3-orbit elimination (15 orbits, 518 exact Farkas leaves) -/

def killed0 (_ : Nat) : Bool := false
theorem killed0_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed0 (mask6 (u t)) = false := fun _ _ _ _ _ => rfl

theorem orb0_check :
    checkOrbitStep orb0_u0 3 5 9 17 32 killed0 orb0_aliveW ok2DList okK3Chunks orb0_nr orb0_rowChunks orb0_tree = true := by
  decide

theorem orb0_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb0_u0 :=
  kill_orbit_of_check orb0_u0 3 5 9 17 32 killed0 orb0_aliveW ok2DList okK3Chunks orb0_nr orb0_rowChunks orb0_tree
    ok2D_holds okK3_holds killed0_holds orb0_check

def killed1 (x : Nat) : Bool :=
  killed0 x || (List.range 6).any (fun g => s3U g x == orb0_u0)

theorem killed1_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed1 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed1
  rw [killed0_holds u v w hs t, kill_s3_orbit orb0_u0 (fun u' v' w' hs' t' => (orb0_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb1_check :
    checkOrbitStep orb1_u0 2 4 9 16 32 killed1 orb1_aliveW ok2DList okK3Chunks orb1_nr orb1_rowChunks orb1_tree = true := by
  decide

theorem orb1_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb1_u0 :=
  kill_orbit_of_check orb1_u0 2 4 9 16 32 killed1 orb1_aliveW ok2DList okK3Chunks orb1_nr orb1_rowChunks orb1_tree
    ok2D_holds okK3_holds killed1_holds orb1_check

def killed2 (x : Nat) : Bool :=
  killed1 x || (List.range 6).any (fun g => s3U g x == orb1_u0)

theorem killed2_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed2 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed2
  rw [killed1_holds u v w hs t, kill_s3_orbit orb1_u0 (fun u' v' w' hs' t' => (orb1_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb2_check :
    checkOrbitStep orb2_u0 1 4 8 18 32 killed2 orb2_aliveW ok2DList okK3Chunks orb2_nr orb2_rowChunks orb2_tree = true := by
  decide

theorem orb2_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb2_u0 :=
  kill_orbit_of_check orb2_u0 1 4 8 18 32 killed2 orb2_aliveW ok2DList okK3Chunks orb2_nr orb2_rowChunks orb2_tree
    ok2D_holds okK3_holds killed2_holds orb2_check

def killed3 (x : Nat) : Bool :=
  killed2 x || (List.range 6).any (fun g => s3U g x == orb2_u0)

theorem killed3_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed3 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed3
  rw [killed2_holds u v w hs t, kill_s3_orbit orb2_u0 (fun u' v' w' hs' t' => (orb2_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb3_check :
    checkOrbitStep orb3_u0 2 5 8 16 32 killed3 orb3_aliveW ok2DList okK3Chunks orb3_nr orb3_rowChunks orb3_tree = true := by
  decide

theorem orb3_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb3_u0 :=
  kill_orbit_of_check orb3_u0 2 5 8 16 32 killed3 orb3_aliveW ok2DList okK3Chunks orb3_nr orb3_rowChunks orb3_tree
    ok2D_holds okK3_holds killed3_holds orb3_check

def killed4 (x : Nat) : Bool :=
  killed3 x || (List.range 6).any (fun g => s3U g x == orb3_u0)

theorem killed4_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed4 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed4
  rw [killed3_holds u v w hs t, kill_s3_orbit orb3_u0 (fun u' v' w' hs' t' => (orb3_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb4_check :
    checkOrbitStep orb4_u0 3 4 9 16 32 killed4 orb4_aliveW ok2DList okK3Chunks orb4_nr orb4_rowChunks orb4_tree = true := by
  decide

theorem orb4_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb4_u0 :=
  kill_orbit_of_check orb4_u0 3 4 9 16 32 killed4 orb4_aliveW ok2DList okK3Chunks orb4_nr orb4_rowChunks orb4_tree
    ok2D_holds okK3_holds killed4_holds orb4_check

def killed5 (x : Nat) : Bool :=
  killed4 x || (List.range 6).any (fun g => s3U g x == orb4_u0)

theorem killed5_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed5 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed5
  rw [killed4_holds u v w hs t, kill_s3_orbit orb4_u0 (fun u' v' w' hs' t' => (orb4_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb5_check :
    checkOrbitStep orb5_u0 1 4 10 16 32 killed5 orb5_aliveW ok2DList okK3Chunks orb5_nr orb5_rowChunks orb5_tree = true := by
  decide

theorem orb5_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb5_u0 :=
  kill_orbit_of_check orb5_u0 1 4 10 16 32 killed5 orb5_aliveW ok2DList okK3Chunks orb5_nr orb5_rowChunks orb5_tree
    ok2D_holds okK3_holds killed5_holds orb5_check

def killed6 (x : Nat) : Bool :=
  killed5 x || (List.range 6).any (fun g => s3U g x == orb5_u0)

theorem killed6_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed6 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed6
  rw [killed5_holds u v w hs t, kill_s3_orbit orb5_u0 (fun u' v' w' hs' t' => (orb5_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb6_check :
    checkOrbitStep orb6_u0 3 4 8 16 33 killed6 orb6_aliveW ok2DList okK3Chunks orb6_nr orb6_rowChunks orb6_tree = true := by
  decide

theorem orb6_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb6_u0 :=
  kill_orbit_of_check orb6_u0 3 4 8 16 33 killed6 orb6_aliveW ok2DList okK3Chunks orb6_nr orb6_rowChunks orb6_tree
    ok2D_holds okK3_holds killed6_holds orb6_check

def killed7 (x : Nat) : Bool :=
  killed6 x || (List.range 6).any (fun g => s3U g x == orb6_u0)

theorem killed7_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed7 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed7
  rw [killed6_holds u v w hs t, kill_s3_orbit orb6_u0 (fun u' v' w' hs' t' => (orb6_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb7_check :
    checkOrbitStep orb7_u0 3 5 8 16 33 killed7 orb7_aliveW ok2DList okK3Chunks orb7_nr orb7_rowChunks orb7_tree = true := by
  decide

theorem orb7_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb7_u0 :=
  kill_orbit_of_check orb7_u0 3 5 8 16 33 killed7 orb7_aliveW ok2DList okK3Chunks orb7_nr orb7_rowChunks orb7_tree
    ok2D_holds okK3_holds killed7_holds orb7_check

def killed8 (x : Nat) : Bool :=
  killed7 x || (List.range 6).any (fun g => s3U g x == orb7_u0)

theorem killed8_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed8 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed8
  rw [killed7_holds u v w hs t, kill_s3_orbit orb7_u0 (fun u' v' w' hs' t' => (orb7_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb8_check :
    checkOrbitStep orb8_u0 1 6 8 16 32 killed8 orb8_aliveW ok2DList okK3Chunks orb8_nr orb8_rowChunks orb8_tree = true := by
  decide

theorem orb8_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb8_u0 :=
  kill_orbit_of_check orb8_u0 1 6 8 16 32 killed8 orb8_aliveW ok2DList okK3Chunks orb8_nr orb8_rowChunks orb8_tree
    ok2D_holds okK3_holds killed8_holds orb8_check

def killed9 (x : Nat) : Bool :=
  killed8 x || (List.range 6).any (fun g => s3U g x == orb8_u0)

theorem killed9_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed9 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed9
  rw [killed8_holds u v w hs t, kill_s3_orbit orb8_u0 (fun u' v' w' hs' t' => (orb8_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb9_check :
    checkOrbitStep orb9_u0 1 2 8 16 32 killed9 orb9_aliveW ok2DList okK3Chunks orb9_nr orb9_rowChunks orb9_tree = true := by
  decide

theorem orb9_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb9_u0 :=
  kill_orbit_of_check orb9_u0 1 2 8 16 32 killed9 orb9_aliveW ok2DList okK3Chunks orb9_nr orb9_rowChunks orb9_tree
    ok2D_holds okK3_holds killed9_holds orb9_check

def killed10 (x : Nat) : Bool :=
  killed9 x || (List.range 6).any (fun g => s3U g x == orb9_u0)

theorem killed10_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed10 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed10
  rw [killed9_holds u v w hs t, kill_s3_orbit orb9_u0 (fun u' v' w' hs' t' => (orb9_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb10_check :
    checkOrbitStep orb10_u0 1 4 8 16 32 killed10 orb10_aliveW ok2DList okK3Chunks orb10_nr orb10_rowChunks orb10_tree = true := by
  decide

theorem orb10_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb10_u0 :=
  kill_orbit_of_check orb10_u0 1 4 8 16 32 killed10 orb10_aliveW ok2DList okK3Chunks orb10_nr orb10_rowChunks orb10_tree
    ok2D_holds okK3_holds killed10_holds orb10_check

def killed11 (x : Nat) : Bool :=
  killed10 x || (List.range 6).any (fun g => s3U g x == orb10_u0)

theorem killed11_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed11 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed11
  rw [killed10_holds u v w hs t, kill_s3_orbit orb10_u0 (fun u' v' w' hs' t' => (orb10_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb11_check :
    checkOrbitStep orb11_u0 3 4 8 17 32 killed11 orb11_aliveW ok2DList okK3Chunks orb11_nr orb11_rowChunks orb11_tree = true := by
  decide

theorem orb11_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb11_u0 :=
  kill_orbit_of_check orb11_u0 3 4 8 17 32 killed11 orb11_aliveW ok2DList okK3Chunks orb11_nr orb11_rowChunks orb11_tree
    ok2D_holds okK3_holds killed11_holds orb11_check

def killed12 (x : Nat) : Bool :=
  killed11 x || (List.range 6).any (fun g => s3U g x == orb11_u0)

theorem killed12_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed12 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed12
  rw [killed11_holds u v w hs t, kill_s3_orbit orb11_u0 (fun u' v' w' hs' t' => (orb11_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb12_check :
    checkOrbitStep orb12_u0 3 4 9 17 32 killed12 orb12_aliveW ok2DList okK3Chunks orb12_nr orb12_rowChunks orb12_tree = true := by
  decide

theorem orb12_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb12_u0 :=
  kill_orbit_of_check orb12_u0 3 4 9 17 32 killed12 orb12_aliveW ok2DList okK3Chunks orb12_nr orb12_rowChunks orb12_tree
    ok2D_holds okK3_holds killed12_holds orb12_check

def killed13 (x : Nat) : Bool :=
  killed12 x || (List.range 6).any (fun g => s3U g x == orb12_u0)

theorem killed13_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed13 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed13
  rw [killed12_holds u v w hs t, kill_s3_orbit orb12_u0 (fun u' v' w' hs' t' => (orb12_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb13_check :
    checkOrbitStep orb13_u0 1 6 10 18 32 killed13 orb13_aliveW ok2DList okK3Chunks orb13_nr orb13_rowChunks orb13_tree = true := by
  decide

theorem orb13_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb13_u0 :=
  kill_orbit_of_check orb13_u0 1 6 10 18 32 killed13 orb13_aliveW ok2DList okK3Chunks orb13_nr orb13_rowChunks orb13_tree
    ok2D_holds okK3_holds killed13_holds orb13_check

def killed14 (x : Nat) : Bool :=
  killed13 x || (List.range 6).any (fun g => s3U g x == orb13_u0)

theorem killed14_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed14 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed14
  rw [killed13_holds u v w hs t, kill_s3_orbit orb13_u0 (fun u' v' w' hs' t' => (orb13_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb14_check :
    checkOrbitStep orb14_u0 2 4 8 16 32 killed14 orb14_aliveW ok2DList okK3Chunks orb14_nr orb14_rowChunks orb14_tree = true := by
  decide

theorem orb14_elim :
    ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
      IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, mask6 (u t) ≠ 0 ∧ mask6 (u t) ≠ orb14_u0 :=
  kill_orbit_of_check orb14_u0 2 4 8 16 32 killed14 orb14_aliveW ok2DList okK3Chunks orb14_nr orb14_rowChunks orb14_tree
    ok2D_holds okK3_holds killed14_holds orb14_check

def killed15 (x : Nat) : Bool :=
  killed14 x || (List.range 6).any (fun g => s3U g x == orb14_u0)

theorem killed15_holds : ∀ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool),
    IsScheme3 (P 6) 16 u v w → ∀ t : Fin 16, killed15 (mask6 (u t)) = false := by
  intro u v w hs t
  unfold killed15
  rw [killed14_holds u v w hs t, kill_s3_orbit orb14_u0 (fun u' v' w' hs' t' => (orb14_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem killed15_all_nz : (List.range 63).all (fun i => killed15 (i + 1)) = true := by
  decide

/-- MAIN THEOREM: `P 6` admits NO bilinear scheme of rank 16 over F2 (`rk(P_6) >= 17`). -/
theorem P6_no_scheme_16 (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool)
    (h : IsScheme3 (P 6) 16 u v w) : False := by
  let t0 : Fin 16 := ⟨0, by decide⟩
  have hnz : mask6 (u t0) ≠ 0 := (orb0_elim u v w h t0).1
  have hlt : mask6 (u t0) < 64 := mask6_lt (u t0)
  have hpos : 0 < mask6 (u t0) := by omega
  have htrue : killed15 (mask6 (u t0)) = true := by
    have h1 := List.all_eq_true.mp killed15_all_nz (mask6 (u t0) - 1) (List.mem_range.mpr (by omega))
    have heq : mask6 (u t0) - 1 + 1 = mask6 (u t0) := by omega
    rwa [heq] at h1
  have hfalse : killed15 (mask6 (u t0)) = false := killed15_holds u v w h t0
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

theorem P6_no_scheme_16_fixed (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool)
    (h : IsScheme (P 6) 16 u v w) : False :=
  P6_no_scheme_16 u v w ((isScheme_iff _ _ _ _ _).mp h)

theorem P6_no_scheme_le16 {r : Nat} (hr : r ≤ 16)
    (u v : Fin r → Fin 6 → Bool) (w : Fin r → Fin 11 → Bool)
    (h : IsScheme3 (P 6) r u v w) : False := by
  obtain ⟨u', v', w', h16⟩ := IsScheme3_pad h hr
  exact P6_no_scheme_16 u' v' w' h16

theorem P6_no_scheme_15 (u v : Fin 15 → Fin 6 → Bool) (w : Fin 15 → Fin 11 → Bool)
    (h : IsScheme3 (P 6) 15 u v w) : False :=
  P6_no_scheme_le16 (by decide) u v w h

theorem P6_no_scheme_15_fixed (u v : Fin 15 → Fin 6 → Bool) (w : Fin 15 → Fin 11 → Bool)
    (h : IsScheme (P 6) 15 u v w) : False :=
  P6_no_scheme_15 u v w ((isScheme_iff _ _ _ _ _).mp h)

end P6Kernel

#print axioms P6Kernel.P6_no_scheme_16
#print axioms P6Kernel.P6_no_scheme_16_fixed
#print axioms P6Kernel.P6_no_scheme_le16
#print axioms P6Kernel.P6_no_scheme_15
