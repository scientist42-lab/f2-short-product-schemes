import Spec
import F3Meaning
import F3P6Tables
import F3P6Irred5
import F3P6Core
import F3P6CertData

/-!
# Complete Pure Lean-4-Kernel Proof of `F3: P6 >= 15` (`F3_P6_no_scheme_14`)

- ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms, ZERO Mathlib.
- Uses `F2Schemata.IsScheme3F3` and `F2Schemata.PolyFullF3` verbatim from `Spec.lean`.
- Proves:
  1. `F3_P6_no_scheme_14`: `∀ u v w, ¬ IsScheme3F3 (PolyFullF3 6) 14 u v w`
  2. `F3_P6_no_scheme_le14`: `∀ r ≤ 14, ∀ u v w, ¬ IsScheme3F3 (PolyFullF3 6) r u v w`
-/

open F2Schemata

set_option maxRecDepth 2000
set_option maxHeartbeats 8000000

namespace F3P6Kernel

/-! ### Step A: Verify all 245 S_4-canonical 2D rank witnesses (chunked by 32) -/

theorem wit2DChunk0_ok :
    wit2DChunk0.all (fun e => check2DF3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem wit2DChunk1_ok :
    wit2DChunk1.all (fun e => check2DF3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem wit2DChunk2_ok :
    wit2DChunk2.all (fun e => check2DF3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem wit2DChunk3_ok :
    wit2DChunk3.all (fun e => check2DF3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem wit2DChunk4_ok :
    wit2DChunk4.all (fun e => check2DF3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem wit2DChunk5_ok :
    wit2DChunk5.all (fun e => check2DF3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem wit2DChunk6_ok :
    wit2DChunk6.all (fun e => check2DF3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem wit2DChunk7_ok :
    wit2DChunk7.all (fun e => check2DF3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide

theorem wit2DChunks_all_ok :
    wit2DChunks.all (fun ch => ch.all (fun e => check2DF3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) = true := by
  unfold wit2DChunks
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨wit2DChunk0_ok, ⟨wit2DChunk1_ok, ⟨wit2DChunk2_ok, ⟨wit2DChunk3_ok, ⟨wit2DChunk4_ok, ⟨wit2DChunk5_ok, ⟨wit2DChunk6_ok, wit2DChunk7_ok⟩⟩⟩⟩⟩⟩⟩

theorem ok2D_holds : ∀ ch ∈ ok2DChunks, ∀ e ∈ ch,
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → e.2.2 ≤ (active2N u e.1 e.2.1).length := by
  intro ch hch e he
  unfold ok2DChunks at hch
  obtain ⟨wch, hwch, rfl⟩ := List.mem_map.mp hch
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp wit2DChunks_all_ok wch hwch) x hx
  exact fun u v w hs => F3_P6_2d_cut_of_check hs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 hchk

/-! ### Step B: Cascading PGL_2(F_3) ≅ S_4 orbit elimination (23 orbits, 303 exact Farkas leaves) -/

def killed0 (_ : Nat) : Bool := false
theorem killed0_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed0 (canon6 (code6F3 (u t))) = false :=
  fun _ _ _ _ _ => rfl

theorem orb0_check :
    checkOrbitStepF3 orb0_u0 3 11 27 83 243 killed0 orb0_aliveW ok2DChunks orb0_nr orb0_rowChunks orb0_tree = true := by
  decide

theorem orb0_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb0_u0 :=
  kill_orbit_of_check_F3 orb0_u0 3 11 27 83 243 killed0 orb0_aliveW ok2DChunks orb0_nr orb0_rowChunks orb0_tree
    ok2D_holds killed0_holds orb0_check

def killed1 (x : Nat) : Bool :=
  killed0 x || (List.range 24).any (fun g => s4U g x == orb0_u0)

theorem killed1_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed1 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed1
  rw [killed0_holds u v w hs t, kill_s4_orbit orb0_u0 (fun u' v' w' hs' t' => (orb0_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb1_check :
    checkOrbitStepF3 orb1_u0 5 9 29 81 243 killed1 orb1_aliveW ok2DChunks orb1_nr orb1_rowChunks orb1_tree = true := by
  decide

theorem orb1_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb1_u0 :=
  kill_orbit_of_check_F3 orb1_u0 5 9 29 81 243 killed1 orb1_aliveW ok2DChunks orb1_nr orb1_rowChunks orb1_tree
    ok2D_holds killed1_holds orb1_check

def killed2 (x : Nat) : Bool :=
  killed1 x || (List.range 24).any (fun g => s4U g x == orb1_u0)

theorem killed2_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed2 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed2
  rw [killed1_holds u v w hs t, kill_s4_orbit orb1_u0 (fun u' v' w' hs' t' => (orb1_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb2_check :
    checkOrbitStepF3 orb2_u0 4 10 27 82 243 killed2 orb2_aliveW ok2DChunks orb2_nr orb2_rowChunks orb2_tree = true := by
  decide

theorem orb2_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb2_u0 :=
  kill_orbit_of_check_F3 orb2_u0 4 10 27 82 243 killed2 orb2_aliveW ok2DChunks orb2_nr orb2_rowChunks orb2_tree
    ok2D_holds killed2_holds orb2_check

def killed3 (x : Nat) : Bool :=
  killed2 x || (List.range 24).any (fun g => s4U g x == orb2_u0)

theorem killed3_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed3 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed3
  rw [killed2_holds u v w hs t, kill_s4_orbit orb2_u0 (fun u' v' w' hs' t' => (orb2_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb3_check :
    checkOrbitStepF3 orb3_u0 5 9 27 83 243 killed3 orb3_aliveW ok2DChunks orb3_nr orb3_rowChunks orb3_tree = true := by
  decide

theorem orb3_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb3_u0 :=
  kill_orbit_of_check_F3 orb3_u0 5 9 27 83 243 killed3 orb3_aliveW ok2DChunks orb3_nr orb3_rowChunks orb3_tree
    ok2D_holds killed3_holds orb3_check

def killed4 (x : Nat) : Bool :=
  killed3 x || (List.range 24).any (fun g => s4U g x == orb3_u0)

theorem killed4_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed4 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed4
  rw [killed3_holds u v w hs t, kill_s4_orbit orb3_u0 (fun u' v' w' hs' t' => (orb3_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb4_check :
    checkOrbitStepF3 orb4_u0 1 3 45 81 243 killed4 orb4_aliveW ok2DChunks orb4_nr orb4_rowChunks orb4_tree = true := by
  decide

theorem orb4_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb4_u0 :=
  kill_orbit_of_check_F3 orb4_u0 1 3 45 81 243 killed4 orb4_aliveW ok2DChunks orb4_nr orb4_rowChunks orb4_tree
    ok2D_holds killed4_holds orb4_check

def killed5 (x : Nat) : Bool :=
  killed4 x || (List.range 24).any (fun g => s4U g x == orb4_u0)

theorem killed5_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed5 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed5
  rw [killed4_holds u v w hs t, kill_s4_orbit orb4_u0 (fun u' v' w' hs' t' => (orb4_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb5_check :
    checkOrbitStepF3 orb5_u0 3 9 27 82 243 killed5 orb5_aliveW ok2DChunks orb5_nr orb5_rowChunks orb5_tree = true := by
  decide

theorem orb5_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb5_u0 :=
  kill_orbit_of_check_F3 orb5_u0 3 9 27 82 243 killed5 orb5_aliveW ok2DChunks orb5_nr orb5_rowChunks orb5_tree
    ok2D_holds killed5_holds orb5_check

def killed6 (x : Nat) : Bool :=
  killed5 x || (List.range 24).any (fun g => s4U g x == orb5_u0)

theorem killed6_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed6 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed6
  rw [killed5_holds u v w hs t, kill_s4_orbit orb5_u0 (fun u' v' w' hs' t' => (orb5_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb6_check :
    checkOrbitStepF3 orb6_u0 3 10 27 82 243 killed6 orb6_aliveW ok2DChunks orb6_nr orb6_rowChunks orb6_tree = true := by
  decide

theorem orb6_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb6_u0 :=
  kill_orbit_of_check_F3 orb6_u0 3 10 27 82 243 killed6 orb6_aliveW ok2DChunks orb6_nr orb6_rowChunks orb6_tree
    ok2D_holds killed6_holds orb6_check

def killed7 (x : Nat) : Bool :=
  killed6 x || (List.range 24).any (fun g => s4U g x == orb6_u0)

theorem killed7_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed7 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed7
  rw [killed6_holds u v w hs t, kill_s4_orbit orb6_u0 (fun u' v' w' hs' t' => (orb6_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb7_check :
    checkOrbitStepF3 orb7_u0 1 9 33 81 243 killed7 orb7_aliveW ok2DChunks orb7_nr orb7_rowChunks orb7_tree = true := by
  decide

theorem orb7_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb7_u0 :=
  kill_orbit_of_check_F3 orb7_u0 1 9 33 81 243 killed7 orb7_aliveW ok2DChunks orb7_nr orb7_rowChunks orb7_tree
    ok2D_holds killed7_holds orb7_check

def killed8 (x : Nat) : Bool :=
  killed7 x || (List.range 24).any (fun g => s4U g x == orb7_u0)

theorem killed8_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed8 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed8
  rw [killed7_holds u v w hs t, kill_s4_orbit orb7_u0 (fun u' v' w' hs' t' => (orb7_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb8_check :
    checkOrbitStepF3 orb8_u0 5 9 27 81 245 killed8 orb8_aliveW ok2DChunks orb8_nr orb8_rowChunks orb8_tree = true := by
  decide

theorem orb8_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb8_u0 :=
  kill_orbit_of_check_F3 orb8_u0 5 9 27 81 245 killed8 orb8_aliveW ok2DChunks orb8_nr orb8_rowChunks orb8_tree
    ok2D_holds killed8_holds orb8_check

def killed9 (x : Nat) : Bool :=
  killed8 x || (List.range 24).any (fun g => s4U g x == orb8_u0)

theorem killed9_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed9 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed9
  rw [killed8_holds u v w hs t, kill_s4_orbit orb8_u0 (fun u' v' w' hs' t' => (orb8_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb9_check :
    checkOrbitStepF3 orb9_u0 3 10 27 81 244 killed9 orb9_aliveW ok2DChunks orb9_nr orb9_rowChunks orb9_tree = true := by
  decide

theorem orb9_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb9_u0 :=
  kill_orbit_of_check_F3 orb9_u0 3 10 27 81 244 killed9 orb9_aliveW ok2DChunks orb9_nr orb9_rowChunks orb9_tree
    ok2D_holds killed9_holds orb9_check

def killed10 (x : Nat) : Bool :=
  killed9 x || (List.range 24).any (fun g => s4U g x == orb9_u0)

theorem killed10_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed10 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed10
  rw [killed9_holds u v w hs t, kill_s4_orbit orb9_u0 (fun u' v' w' hs' t' => (orb9_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb10_check :
    checkOrbitStepF3 orb10_u0 4 11 27 82 243 killed10 orb10_aliveW ok2DChunks orb10_nr orb10_rowChunks orb10_tree = true := by
  decide

theorem orb10_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb10_u0 :=
  kill_orbit_of_check_F3 orb10_u0 4 11 27 82 243 killed10 orb10_aliveW ok2DChunks orb10_nr orb10_rowChunks orb10_tree
    ok2D_holds killed10_holds orb10_check

def killed11 (x : Nat) : Bool :=
  killed10 x || (List.range 24).any (fun g => s4U g x == orb10_u0)

theorem killed11_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed11 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed11
  rw [killed10_holds u v w hs t, kill_s4_orbit orb10_u0 (fun u' v' w' hs' t' => (orb10_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb11_check :
    checkOrbitStepF3 orb11_u0 3 10 28 81 243 killed11 orb11_aliveW ok2DChunks orb11_nr orb11_rowChunks orb11_tree = true := by
  decide

theorem orb11_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb11_u0 :=
  kill_orbit_of_check_F3 orb11_u0 3 10 28 81 243 killed11 orb11_aliveW ok2DChunks orb11_nr orb11_rowChunks orb11_tree
    ok2D_holds killed11_holds orb11_check

def killed12 (x : Nat) : Bool :=
  killed11 x || (List.range 24).any (fun g => s4U g x == orb11_u0)

theorem killed12_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed12 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed12
  rw [killed11_holds u v w hs t, kill_s4_orbit orb11_u0 (fun u' v' w' hs' t' => (orb11_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb12_check :
    checkOrbitStepF3 orb12_u0 4 9 27 82 243 killed12 orb12_aliveW ok2DChunks orb12_nr orb12_rowChunks orb12_tree = true := by
  decide

theorem orb12_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb12_u0 :=
  kill_orbit_of_check_F3 orb12_u0 4 9 27 82 243 killed12 orb12_aliveW ok2DChunks orb12_nr orb12_rowChunks orb12_tree
    ok2D_holds killed12_holds orb12_check

def killed13 (x : Nat) : Bool :=
  killed12 x || (List.range 24).any (fun g => s4U g x == orb12_u0)

theorem killed13_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed13 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed13
  rw [killed12_holds u v w hs t, kill_s4_orbit orb12_u0 (fun u' v' w' hs' t' => (orb12_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb13_check :
    checkOrbitStepF3 orb13_u0 4 9 29 81 245 killed13 orb13_aliveW ok2DChunks orb13_nr orb13_rowChunks orb13_tree = true := by
  decide

theorem orb13_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb13_u0 :=
  kill_orbit_of_check_F3 orb13_u0 4 9 29 81 245 killed13 orb13_aliveW ok2DChunks orb13_nr orb13_rowChunks orb13_tree
    ok2D_holds killed13_holds orb13_check

def killed14 (x : Nat) : Bool :=
  killed13 x || (List.range 24).any (fun g => s4U g x == orb13_u0)

theorem killed14_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed14 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed14
  rw [killed13_holds u v w hs t, kill_s4_orbit orb13_u0 (fun u' v' w' hs' t' => (orb13_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb14_check :
    checkOrbitStepF3 orb14_u0 3 11 29 81 243 killed14 orb14_aliveW ok2DChunks orb14_nr orb14_rowChunks orb14_tree = true := by
  decide

theorem orb14_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb14_u0 :=
  kill_orbit_of_check_F3 orb14_u0 3 11 29 81 243 killed14 orb14_aliveW ok2DChunks orb14_nr orb14_rowChunks orb14_tree
    ok2D_holds killed14_holds orb14_check

def killed15 (x : Nat) : Bool :=
  killed14 x || (List.range 24).any (fun g => s4U g x == orb14_u0)

theorem killed15_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed15 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed15
  rw [killed14_holds u v w hs t, kill_s4_orbit orb14_u0 (fun u' v' w' hs' t' => (orb14_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb15_check :
    checkOrbitStepF3 orb15_u0 3 11 27 81 243 killed15 orb15_aliveW ok2DChunks orb15_nr orb15_rowChunks orb15_tree = true := by
  decide

theorem orb15_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb15_u0 :=
  kill_orbit_of_check_F3 orb15_u0 3 11 27 81 243 killed15 orb15_aliveW ok2DChunks orb15_nr orb15_rowChunks orb15_tree
    ok2D_holds killed15_holds orb15_check

def killed16 (x : Nat) : Bool :=
  killed15 x || (List.range 24).any (fun g => s4U g x == orb15_u0)

theorem killed16_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed16 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed16
  rw [killed15_holds u v w hs t, kill_s4_orbit orb15_u0 (fun u' v' w' hs' t' => (orb15_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb16_check :
    checkOrbitStepF3 orb16_u0 1 3 27 81 243 killed16 orb16_aliveW ok2DChunks orb16_nr orb16_rowChunks orb16_tree = true := by
  decide

theorem orb16_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb16_u0 :=
  kill_orbit_of_check_F3 orb16_u0 1 3 27 81 243 killed16 orb16_aliveW ok2DChunks orb16_nr orb16_rowChunks orb16_tree
    ok2D_holds killed16_holds orb16_check

def killed17 (x : Nat) : Bool :=
  killed16 x || (List.range 24).any (fun g => s4U g x == orb16_u0)

theorem killed17_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed17 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed17
  rw [killed16_holds u v w hs t, kill_s4_orbit orb16_u0 (fun u' v' w' hs' t' => (orb16_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb17_check :
    checkOrbitStepF3 orb17_u0 1 9 30 81 243 killed17 orb17_aliveW ok2DChunks orb17_nr orb17_rowChunks orb17_tree = true := by
  decide

theorem orb17_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb17_u0 :=
  kill_orbit_of_check_F3 orb17_u0 1 9 30 81 243 killed17 orb17_aliveW ok2DChunks orb17_nr orb17_rowChunks orb17_tree
    ok2D_holds killed17_holds orb17_check

def killed18 (x : Nat) : Bool :=
  killed17 x || (List.range 24).any (fun g => s4U g x == orb17_u0)

theorem killed18_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed18 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed18
  rw [killed17_holds u v w hs t, kill_s4_orbit orb17_u0 (fun u' v' w' hs' t' => (orb17_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb18_check :
    checkOrbitStepF3 orb18_u0 1 9 27 81 243 killed18 orb18_aliveW ok2DChunks orb18_nr orb18_rowChunks orb18_tree = true := by
  decide

theorem orb18_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb18_u0 :=
  kill_orbit_of_check_F3 orb18_u0 1 9 27 81 243 killed18 orb18_aliveW ok2DChunks orb18_nr orb18_rowChunks orb18_tree
    ok2D_holds killed18_holds orb18_check

def killed19 (x : Nat) : Bool :=
  killed18 x || (List.range 24).any (fun g => s4U g x == orb18_u0)

theorem killed19_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed19 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed19
  rw [killed18_holds u v w hs t, kill_s4_orbit orb18_u0 (fun u' v' w' hs' t' => (orb18_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb19_check :
    checkOrbitStepF3 orb19_u0 3 10 27 81 243 killed19 orb19_aliveW ok2DChunks orb19_nr orb19_rowChunks orb19_tree = true := by
  decide

theorem orb19_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb19_u0 :=
  kill_orbit_of_check_F3 orb19_u0 3 10 27 81 243 killed19 orb19_aliveW ok2DChunks orb19_nr orb19_rowChunks orb19_tree
    ok2D_holds killed19_holds orb19_check

def killed20 (x : Nat) : Bool :=
  killed19 x || (List.range 24).any (fun g => s4U g x == orb19_u0)

theorem killed20_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed20 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed20
  rw [killed19_holds u v w hs t, kill_s4_orbit orb19_u0 (fun u' v' w' hs' t' => (orb19_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb20_check :
    checkOrbitStepF3 orb20_u0 3 10 27 83 243 killed20 orb20_aliveW ok2DChunks orb20_nr orb20_rowChunks orb20_tree = true := by
  decide

theorem orb20_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb20_u0 :=
  kill_orbit_of_check_F3 orb20_u0 3 10 27 83 243 killed20 orb20_aliveW ok2DChunks orb20_nr orb20_rowChunks orb20_tree
    ok2D_holds killed20_holds orb20_check

def killed21 (x : Nat) : Bool :=
  killed20 x || (List.range 24).any (fun g => s4U g x == orb20_u0)

theorem killed21_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed21 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed21
  rw [killed20_holds u v w hs t, kill_s4_orbit orb20_u0 (fun u' v' w' hs' t' => (orb20_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb21_check :
    checkOrbitStepF3 orb21_u0 3 9 27 83 243 killed21 orb21_aliveW ok2DChunks orb21_nr orb21_rowChunks orb21_tree = true := by
  decide

theorem orb21_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb21_u0 :=
  kill_orbit_of_check_F3 orb21_u0 3 9 27 83 243 killed21 orb21_aliveW ok2DChunks orb21_nr orb21_rowChunks orb21_tree
    ok2D_holds killed21_holds orb21_check

def killed22 (x : Nat) : Bool :=
  killed21 x || (List.range 24).any (fun g => s4U g x == orb21_u0)

theorem killed22_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed22 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed22
  rw [killed21_holds u v w hs t, kill_s4_orbit orb21_u0 (fun u' v' w' hs' t' => (orb21_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem orb22_check :
    checkOrbitStepF3 orb22_u0 3 9 27 81 243 killed22 orb22_aliveW ok2DChunks orb22_nr orb22_rowChunks orb22_tree = true := by
  decide

theorem orb22_elim :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ orb22_u0 :=
  kill_orbit_of_check_F3 orb22_u0 3 9 27 81 243 killed22 orb22_aliveW ok2DChunks orb22_nr orb22_rowChunks orb22_tree
    ok2D_holds killed22_holds orb22_check

def killed23 (x : Nat) : Bool :=
  killed22 x || (List.range 24).any (fun g => s4U g x == orb22_u0)

theorem killed23_holds : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
    IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed23 (canon6 (code6F3 (u t))) = false := by
  intro u v w hs t
  unfold killed23
  rw [killed22_holds u v w hs t, kill_s4_orbit orb22_u0 (fun u' v' w' hs' t' => (orb22_elim u' v' w' hs' t').2) u v w hs t]
  rfl

theorem killed23_all_P5 : P5List.all killed23 = true := by
  decide

/-- MAIN THEOREM: `PolyFullF3 6` admits NO bilinear scheme of rank 14 over F_3 (`rk_{F_3}(P_6) >= 15`). -/
theorem F3_P6_no_scheme_14 (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3)
    (h : IsScheme3F3 (PolyFullF3 6) 14 u v w) : False := by
  let t0 : Fin 14 := ⟨0, by decide⟩
  have hnz : canon6 (code6F3 (u t0)) ≠ 0 := (orb0_elim u v w h t0).1
  have hmem : canon6 (code6F3 (u t0)) ∈ P5List := canon6_mem_P5 (code6F3 (u t0)) (code6F3_lt (u t0)) hnz
  have htrue : killed23 (canon6 (code6F3 (u t0))) = true := List.all_eq_true.mp killed23_all_P5 _ hmem
  have hfalse : killed23 (canon6 (code6F3 (u t0))) = false := killed23_holds u v w h t0
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

theorem F3_P6_no_scheme_le14 {r : Nat} (hr : r ≤ 14)
    (u v : Fin r → Fin 6 → F3) (w : Fin r → Fin 11 → F3)
    (h : IsScheme3F3 (PolyFullF3 6) r u v w) : False := by
  obtain ⟨u', v', w', h14⟩ := IsScheme3F3_pad h hr
  exact F3_P6_no_scheme_14 u' v' w' h14

end F3P6Kernel

#print axioms F3P6Kernel.F3_P6_no_scheme_14
#print axioms F3P6Kernel.F3_P6_no_scheme_le14
