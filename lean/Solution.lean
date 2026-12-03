import Meaning
import Spec
import Lemma23
import P4Kernel
import P5Kernel
import P6Kernel
import P6Controls
import F3P6Kernel
import F3P6Controls
import M56Kernel
import M67Symmetry
import P7Kernel
import P7Controls

/-!
# Solution Module (`Solution.lean`)

Discharges every frozen theorem in `Challenge.lean` using the pure-kernel proofs
in `P4Kernel`, `P5Kernel`, `P6Kernel`, `P6Controls`, `F3P6Kernel`, `F3P6Controls`,
`M56Kernel`, `P7Kernel`, `P7Controls`, `Lemma23`, and `M67Symmetry`.
-/

open Meaning

namespace F2Schemata

theorem P4_no_scheme_8 (u v : Fin 8 → Fin 4 → Bool) (w : Fin 8 → Fin 7 → Bool) :
    ¬ IsScheme (PolyFullF2 4) 8 u v w :=
  P4Kernel.P4_no_scheme_8_fixed u v w

theorem P5_no_scheme_12 (u v : Fin 12 → Fin 5 → Bool) (w : Fin 12 → Fin 9 → Bool) :
    ¬ IsScheme (PolyFullF2 5) 12 u v w :=
  P5Kernel.P5_no_scheme_12_fixed u v w

theorem P6_no_scheme_16 (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 11 → Bool) :
    ¬ IsScheme (PolyFullF2 6) 16 u v w :=
  P6Kernel.P6_no_scheme_16_fixed u v w

theorem P6_r17_exists :
    ∃ (u v : Fin 17 → Fin 6 → Bool) (w : Fin 17 → Fin 11 → Bool),
      IsScheme (PolyFullF2 6) 17 u v w :=
  ⟨P6Controls.u17, P6Controls.v17, P6Controls.w17, P6Controls.P6_r17_valid⟩

theorem P7_no_scheme_19 (u v : Fin 19 → Fin 7 → Bool) (w : Fin 19 → Fin 13 → Bool) :
    ¬ IsScheme (PolyFullF2 7) 19 u v w :=
  P7Kernel.P7_no_scheme_19_isScheme u v w

theorem P7_r22_exists :
    ∃ (u v : Fin 22 → Fin 7 → Bool) (w : Fin 22 → Fin 13 → Bool),
      IsScheme (PolyFullF2 7) 22 u v w :=
  P7Controls.P7_r22_exists

theorem F3_P6_no_scheme_14 (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3) :
    ¬ IsScheme3F3 (PolyFullF3 6) 14 u v w :=
  F3P6Kernel.F3_P6_no_scheme_14 u v w

theorem F3_P6_r15_exists :
    ∃ (u v : Fin 15 → Fin 6 → F3) (w : Fin 15 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 15 u v w :=
  ⟨F3P6Controls.u15, F3P6Controls.v15, F3P6Controls.w15, F3P6Controls.F3_P6_r15_valid⟩

theorem M56_no_scheme_11 (u v : Fin 11 → Fin 5 → Bool) (w : Fin 11 → Fin 6 → Bool) :
    ¬ IsScheme (PolyPartF2 5 6) 11 u v w :=
  M56Kernel.M56_no_scheme_11 u v w

theorem M56_r12_exists :
    ∃ (u v : Fin 12 → Fin 5 → Bool) (w : Fin 12 → Fin 6 → Bool),
      IsScheme (PolyPartF2 5 6) 12 u v w :=
  ⟨M56Kernel.m56_u12, M56Kernel.m56_v12, M56Kernel.m56_w12, M56Kernel.M56_r12_valid⟩

theorem T6_no_scheme_13 (u v w : Fin 13 → Fin 6 → Bool) :
    ¬ IsScheme (PolyTruncF2 6) 13 u v w :=
  M56Kernel.T6_no_scheme_13 u v w

theorem T6_r14_exists :
    ∃ (u v w : Fin 14 → Fin 6 → Bool),
      IsScheme (PolyTruncF2 6) 14 u v w :=
  ⟨M56Kernel.t6_u14, M56Kernel.t6_v14, M56Kernel.t6_w14, M56Kernel.T6_r14_valid⟩

theorem T_rank_ge_M_add_two_isScheme (n r : Nat) (hn : 2 ≤ n)
    (u v w : Fin r → Fin n → Bool)
    (h : IsScheme (PolyTruncF2 n) r u v w) :
    2 ≤ r ∧ ∃ (u' v' : Fin (r - 2) → Fin (n - 1) → Bool) (w' : Fin (r - 2) → Fin n → Bool),
      IsScheme (PolyPartF2 (n - 1) n) (r - 2) u' v' w' := by
  obtain ⟨hr, u', v', w', hm⟩ :=
    T_rank_ge_M_add_two n r hn u v w ((isScheme_iff (PolyTruncF2 n) r u v w).mp h)
  exact ⟨hr, u', v', w', (isScheme_iff (PolyPartF2 (n - 1) n) (r - 2) u' v' w').mpr hm⟩

theorem M67_reduce_to_TH_isScheme {r : Nat}
    (u v : Fin r → Fin 6 → Bool) (w : Fin r → Fin 7 → Bool)
    (h : IsScheme (PolyPartF2 6 7) r u v w) :
    1 ≤ r ∧ ∃ (u' : Fin (r - 1) → Fin 5 → Bool) (v' : Fin (r - 1) → Fin 6 → Bool)
      (w' : Fin (r - 1) → Fin 7 → Bool),
      IsScheme3 (fun (i : Fin 5) (j : Fin 6) (k : Fin 7) => decide (i.val + j.val = k.val)) (r - 1) u' v' w' :=
  M67Symmetry.M67_reduce_to_TH u v w ((isScheme_iff (PolyPartF2 6 7) r u v w).mp h)

theorem M67_r16_exists :
    ∃ (u v : Fin 16 → Fin 6 → Bool) (w : Fin 16 → Fin 7 → Bool),
      IsScheme (PolyPartF2 6 7) 16 u v w :=
  M67Symmetry.M67_r16_exists

theorem T7_r18_exists :
    ∃ (u v w : Fin 18 → Fin 7 → Bool),
      IsScheme (PolyTruncF2 7) 18 u v w :=
  M67Symmetry.T7_r18_exists

end F2Schemata
