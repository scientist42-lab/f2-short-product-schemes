import Spec
import F3Meaning
import F3P6Tables
import F3P6Irred5

set_option maxRecDepth 2000

/-!
# Core Pure-Kernel Machinery for `F3: P6 >= 15` (`F3P6Core.lean`)

Zero Mathlib, zero `native_decide`, zero `sorry`.
Provides:
1. `2D_alg` bound (`F3_P6_2d_alg`: `3 * |S_E| = |S_a| + |S_b| + |S_{a+b}| + |S_{a+2b}|`).
2. `2D_rank` right-inverse checker (`check2DF3`, `F3_P6_2d_cut_of_check`) via `indep_of_right_inv_F3`.
3. `PGL_2(F_3) ≅ S_4` transport of `2D_rank` cuts (`F3_P6_2d_cut_s4`) and 4-point plane invariance.
4. Canonical 5D projection `proj5F3` & combination `comb5Canon` on `ker(u0)`.
5. Pure-`Nat` Farkas B&B tree verifier (`checkTreeF3_unsat`), cascading orbit eliminator
   (`kill_orbit_of_check_F3`, `kill_s4_orbit`), and zero-padding (`IsScheme3F3_pad`).
-/

open F2Schemata

namespace F3P6Kernel

/-! ### 1. 2D plane active count, `2D_alg`, and `2D_rank` via `indep_of_right_inv_F3` -/

def active2N {r : Nat} (u : Fin r → Fin 6 → F3) (a b : Nat) : List (Fin r) :=
  active2F3 u (vec6F3 a) (vec6F3 b)

theorem F3_P6_2d_alg {r : Nat} (u : Fin r → Fin 6 → F3) (a b la lb lc ld : Nat)
    (ha : la ≤ (activeF3 u (vec6F3 a)).length)
    (hb : lb ≤ (activeF3 u (vec6F3 b)).length)
    (hc : lc ≤ (activeF3 u (vec6F3 (add6N a b))).length)
    (hd : ld ≤ (activeF3 u (vec6F3 (add6N a (scale6N 2 b)))).length) :
    (la + lb + lc + ld + 2) / 3 ≤ (active2N u a b).length := by
  have htrip := active2F3_triple_count u (vec6F3 a) (vec6F3 b)
  have h1 : (fun i => f3Add (vec6F3 a i) (vec6F3 b i)) = vec6F3 (add6N a b) := by
    funext i; exact (vec6F3_add6N a b i).symm
  have h2 : (fun i => f3Add (vec6F3 a i) (f3Mul f3Two (vec6F3 b i))) = vec6F3 (add6N a (scale6N 2 b)) := by
    funext i; rw [vec6F3_add6N, vec6F3_scale6N]; rfl
  rw [h1, h2] at htrip
  change _ ≤ (active2F3 u (vec6F3 a) (vec6F3 b)).length
  omega

private theorem pow3_pos_lt11 : ∀ k : Fin 11, 0 < pow3 k.val := by decide

private theorem pow3_split_6_11 :
    ∀ (j : Fin 6) (k : Fin 11), j.val ≤ k.val → pow3 k.val = pow3 j.val * pow3 (k.val - j.val) := by
  decide

private theorem pow3_shift_gt_6_11 :
    ∀ (j : Fin 6) (k : Fin 11), j.val + 6 ≤ k.val → 729 * pow3 j.val ≤ pow3 k.val := by
  decide

private theorem pow3_lt_div3_6_11 :
    ∀ (j : Fin 6) (k : Fin 11), k.val < j.val →
      pow3 j.val = pow3 k.val * (3 * pow3 (j.val - k.val - 1)) := by
  decide

theorem slice_PolyFullF3_6_basis_eq_shift (a : Nat) (ha : a < 729) (j : Fin 6) (k : Fin 11) :
    sliceF3 (PolyFullF3 6) (vec6F3 a) (basisVecF3 6 j) k = vec11F3 (a * pow3 j.val) k := by
  rw [sliceF3_PolyFull_basis]
  apply Fin.ext
  by_cases hc : j.val ≤ k.val ∧ k.val - j.val < 6
  · rw [dite_eq_left hc]
    simp only [vec6F3, vec11F3, tritF3]
    have hpow : pow3 k.val = pow3 j.val * pow3 (k.val - j.val) := pow3_split_6_11 j k hc.1
    have hpos : 0 < pow3 j.val := pow3_pos_lt11 ⟨j.val, by omega⟩
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel a hpos]
  · rw [dite_eq_right hc]
    simp only [f3Zero, vec11F3, tritF3]
    by_cases hjk : j.val ≤ k.val
    · have hpos : 0 < pow3 j.val := pow3_pos_lt11 ⟨j.val, by omega⟩
      have h1 : 729 * pow3 j.val ≤ pow3 k.val := pow3_shift_gt_6_11 j k (by omega)
      have h2 : a * pow3 j.val < 729 * pow3 j.val := Nat.mul_lt_mul_of_pos_right ha hpos
      have hdiv : a * pow3 j.val < pow3 k.val := Nat.lt_of_lt_of_le h2 h1
      rw [Nat.div_eq_of_lt hdiv]
    · have hlt : k.val < j.val := by omega
      have hpow : pow3 j.val = pow3 k.val * (3 * pow3 (j.val - k.val - 1)) :=
        pow3_lt_div3_6_11 j k hlt
      have hpos : 0 < pow3 k.val := pow3_pos_lt11 k
      have hmul : a * pow3 j.val = pow3 k.val * (3 * (a * pow3 (j.val - k.val - 1))) := by
        rw [hpow]; ac_rfl
      rw [hmul, Nat.mul_div_right _ hpos, Nat.mul_mod_right]

def pickVal2DF3 (a b : Nat) (pk : Bool × Nat) : Nat :=
  (if pk.1 then b else a) * pow3 pk.2

def check2DF3 (a b d : Nat) (picks : List (Bool × Nat)) (R : List Nat) : Bool :=
  (0 < a) && (a < 729) && (0 < b) && (b < 729) &&
  (picks.length == d) && (R.length == d) &&
  picks.all (fun pk => pk.2 < 6) &&
  (List.range d).all (fun i =>
    (List.range d).all (fun j =>
      dot11N (pickVal2DF3 a b (picks.getD i (false, 0))) (R.getD j 0) == (if i == j then 1 else 0)))

theorem F3_P6_2d_cut_of_check {r : Nat} {u v : Fin r → Fin 6 → F3} {w : Fin r → Fin 11 → F3}
    (h : IsScheme3F3 (PolyFullF3 6) r u v w) (a b d : Nat) (picks : List (Bool × Nat)) (R : List Nat)
    (hchk : check2DF3 a b d picks R = true) :
    d ≤ (active2N u a b).length := by
  simp only [check2DF3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨ha0, ha729⟩, hb0⟩, hb729⟩, hpl⟩, hrl⟩, hpk6⟩, hmat⟩ := hchk
  have hpk_lt : ∀ l : Fin d, (picks.getD l.val (false, 0)).2 < 6 := by
    intro l
    have hlt : l.val < picks.length := by omega
    have hget : picks.getD l.val (false, 0) = picks[l.val]'hlt := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget]; exact hpk6 _ (List.getElem_mem hlt)
  let N : Fin d → Fin r → F3 := fun l t =>
    f3Mul (dotF3 (u t) (vec6F3 (if (picks.getD l.val (false, 0)).1 then b else a)))
          (dotF3 (v t) (basisVecF3 6 ⟨(picks.getD l.val (false, 0)).2, hpk_lt l⟩))
  let Y : Fin d → Fin 11 → F3 := fun l k =>
    sliceF3 (PolyFullF3 6) (vec6F3 (if (picks.getD l.val (false, 0)).1 then b else a))
      (basisVecF3 6 ⟨(picks.getD l.val (false, 0)).2, hpk_lt l⟩) k
  refine rank_le_F3 (active2N u a b) w N Y ?_ ?_
  · intro l k
    simp only [Y, N, active2N, active2F3]
    rw [sliceF3_scheme h]
    apply sumF3_filter_nz
    intro t _ hf_or
    simp only [Bool.or_eq_false_iff] at hf_or
    have hza := f3_eq_zero_of_bne_false _ hf_or.1
    have hzb := f3_eq_zero_of_bne_false _ hf_or.2
    cases (picks.getD l.val (false, 0)).1 <;> simp [hza, hzb, f3Mul_zero_left]
  · let Rfn : Fin d → Fin 11 → F3 := fun l k => vec11F3 (R.getD l.val 0) k
    refine indep_of_right_inv_F3 Y Rfn ?_
    intro l l'
    apply Fin.ext
    have hYeq : ∀ k : Fin 11, Y l k = vec11F3 (pickVal2DF3 a b (picks.getD l.val (false, 0))) k := by
      intro k; simp only [Y, pickVal2DF3]
      have hlt729 : (if (picks.getD l.val (false, 0)).1 then b else a) < 729 := by split <;> omega
      exact slice_PolyFullF3_6_basis_eq_shift _ hlt729 _ k
    have hd : (sumF3 (List.finRange 11) (fun k => f3Mul (Y l k) (Rfn l' k))).val =
        dot11N (pickVal2DF3 a b (picks.getD l.val (false, 0))) (R.getD l'.val 0) := by
      rw [dot11N_eq]; unfold dotF3
      congr 1; apply sumF3_congr; intro k _; rw [hYeq k]
    rw [hd]
    have hm := hmat l.val (List.mem_range.mpr l.isLt) l'.val (List.mem_range.mpr l'.isLt)
    rw [hm]
    by_cases he : l = l'
    · subst he; simp [f3One]
    · have hne : l.val ≠ l'.val := fun e => he (Fin.ext e)
      simp [he, hne, f3Zero]

/-! ### 2. `S_4` transport & 4-point 2D plane invariance over F_3 -/

theorem F3_P6_2d_cut_s4 {r : Nat} (a b d : Nat) (ha : a < 729) (hb : b < 729)
    (hbase : ∀ (u v : Fin r → Fin 6 → F3) (w : Fin r → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) r u v w → d ≤ (active2N u a b).length)
    (g : Fin 24) {u v : Fin r → Fin 6 → F3} {w : Fin r → Fin 11 → F3}
    (h : IsScheme3F3 (PolyFullF3 6) r u v w) :
    d ≤ (active2N u (s4A g.val a) (s4A g.val b)).length := by
  have h1 := hbase _ _ _ (IsScheme3F3_P6_s4 h g.val)
  have heq : active2N (s4ApplyU g.val u) a b = active2N u (s4A g.val a) (s4A g.val b) := by
    unfold active2N active2F3
    apply List.filter_congr; intro t _
    rw [dotF3_s4ApplyU_nz g u t a ha, dotF3_s4ApplyU_nz g u t b hb]
  rwa [heq] at h1

theorem active2N_canon6 {r : Nat} (u : Fin r → Fin 6 → F3) (a b : Nat) (ha : a < 729) (hb : b < 729) :
    active2N u (canon6 a) (canon6 b) = active2N u a b := by
  unfold active2N active2F3; apply List.filter_congr; intro t _
  rw [dotF3_nz_iff_dot6N, dotF3_nz_iff_dot6N, dotF3_nz_iff_dot6N, dotF3_nz_iff_dot6N,
      dot6N_canon6_right_nz _ _ ha, dot6N_canon6_right_nz _ _ hb]

theorem active2N_plane_pairs {r : Nat} (u : Fin r → Fin 6 → F3) (a b : Nat) (ha : a < 729) (hb : b < 729) :
    let p0 := a
    let p1 := b
    let p2 := canon6 (add6N a b)
    let p3 := canon6 (add6N a (scale6N 2 b))
    active2N u p0 p1 = active2N u a b ∧ active2N u p1 p0 = active2N u a b ∧
    active2N u p0 p2 = active2N u a b ∧ active2N u p2 p0 = active2N u a b ∧
    active2N u p0 p3 = active2N u a b ∧ active2N u p3 p0 = active2N u a b ∧
    active2N u p1 p2 = active2N u a b ∧ active2N u p2 p1 = active2N u a b ∧
    active2N u p1 p3 = active2N u a b ∧ active2N u p3 p1 = active2N u a b ∧
    active2N u p2 p3 = active2N u a b ∧ active2N u p3 p2 = active2N u a b := by
  have hnz_add : ∀ t : Fin r, (dot6N (code6F3 (u t)) (canon6 (add6N a b)) != 0) =
      ((dot6N (code6F3 (u t)) a + dot6N (code6F3 (u t)) b) % 3 != 0) := by
    intro t; rw [dot6N_canon6_right_nz _ _ (add6N_lt a b), dot6N_add_right]
  have hnz_sub : ∀ t : Fin r, (dot6N (code6F3 (u t)) (canon6 (add6N a (scale6N 2 b))) != 0) =
      ((dot6N (code6F3 (u t)) a + 2 * dot6N (code6F3 (u t)) b) % 3 != 0) := by
    intro t
    rw [dot6N_canon6_right_nz _ _ (add6N_lt _ _), dot6N_add_right, dot6N_scale_right]
    have hmod : (dot6N (code6F3 (u t)) a + 2 * dot6N (code6F3 (u t)) b % 3) % 3 =
        (dot6N (code6F3 (u t)) a + 2 * dot6N (code6F3 (u t)) b) % 3 := by omega
    rw [hmod]
  have hlt3 : ∀ x y : Nat, dot6N x y < 3 := fun x y => by unfold dot6N; omega
  have hor : ∀ x y : Fin 3,
      ((x.val != 0 || y.val != 0) = (y.val != 0 || x.val != 0)) ∧
      ((x.val != 0 || (x.val + y.val) % 3 != 0) = (x.val != 0 || y.val != 0)) ∧
      ((x.val != 0 || (x.val + 2 * y.val) % 3 != 0) = (x.val != 0 || y.val != 0)) ∧
      ((y.val != 0 || (x.val + y.val) % 3 != 0) = (x.val != 0 || y.val != 0)) ∧
      ((y.val != 0 || (x.val + 2 * y.val) % 3 != 0) = (x.val != 0 || y.val != 0)) ∧
      (((x.val + y.val) % 3 != 0 || (x.val + 2 * y.val) % 3 != 0) = (x.val != 0 || y.val != 0)) := by
    decide
  have hfilt : ∀ (p q : Nat),
      (∀ t : Fin r, ((dot6N (code6F3 (u t)) p != 0) || (dot6N (code6F3 (u t)) q != 0)) =
        ((dot6N (code6F3 (u t)) a != 0) || (dot6N (code6F3 (u t)) b != 0))) →
      active2N u p q = active2N u a b := by
    intro p q hiff; unfold active2N active2F3; apply List.filter_congr; intro t _
    simp only [dotF3_nz_iff_dot6N]; exact hiff t
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hfilt _ _ (fun t => Bool.or_comm _ _)
  · exact hfilt _ _ (fun t => by rw [hnz_add t]; exact (hor ⟨dot6N (code6F3 (u t)) a, hlt3 _ _⟩ ⟨dot6N (code6F3 (u t)) b, hlt3 _ _⟩).2.1)
  · exact hfilt _ _ (fun t => by rw [Bool.or_comm, hnz_add t]; exact (hor ⟨dot6N (code6F3 (u t)) a, hlt3 _ _⟩ ⟨dot6N (code6F3 (u t)) b, hlt3 _ _⟩).2.1)
  · exact hfilt _ _ (fun t => by rw [hnz_sub t]; exact (hor ⟨dot6N (code6F3 (u t)) a, hlt3 _ _⟩ ⟨dot6N (code6F3 (u t)) b, hlt3 _ _⟩).2.2.1)
  · exact hfilt _ _ (fun t => by rw [Bool.or_comm, hnz_sub t]; exact (hor ⟨dot6N (code6F3 (u t)) a, hlt3 _ _⟩ ⟨dot6N (code6F3 (u t)) b, hlt3 _ _⟩).2.2.1)
  · exact hfilt _ _ (fun t => by rw [hnz_add t]; exact (hor ⟨dot6N (code6F3 (u t)) a, hlt3 _ _⟩ ⟨dot6N (code6F3 (u t)) b, hlt3 _ _⟩).2.2.2.1)
  · exact hfilt _ _ (fun t => by rw [Bool.or_comm, hnz_add t]; exact (hor ⟨dot6N (code6F3 (u t)) a, hlt3 _ _⟩ ⟨dot6N (code6F3 (u t)) b, hlt3 _ _⟩).2.2.2.1)
  · exact hfilt _ _ (fun t => by rw [hnz_sub t]; exact (hor ⟨dot6N (code6F3 (u t)) a, hlt3 _ _⟩ ⟨dot6N (code6F3 (u t)) b, hlt3 _ _⟩).2.2.2.2.1)
  · exact hfilt _ _ (fun t => by rw [Bool.or_comm, hnz_sub t]; exact (hor ⟨dot6N (code6F3 (u t)) a, hlt3 _ _⟩ ⟨dot6N (code6F3 (u t)) b, hlt3 _ _⟩).2.2.2.2.1)
  · exact hfilt _ _ (fun t => by rw [hnz_add t, hnz_sub t]; exact (hor ⟨dot6N (code6F3 (u t)) a, hlt3 _ _⟩ ⟨dot6N (code6F3 (u t)) b, hlt3 _ _⟩).2.2.2.2.2)
  · exact hfilt _ _ (fun t => by rw [Bool.or_comm, hnz_add t, hnz_sub t]; exact (hor ⟨dot6N (code6F3 (u t)) a, hlt3 _ _⟩ ⟨dot6N (code6F3 (u t)) b, hlt3 _ _⟩).2.2.2.2.2)

/-! ### 3. Projection to canonical 5D projective space `ker(u0)` (`proj5F3` & `comb5Canon`) -/

def rawProj5F3 (b0 b1 b2 b3 b4 x : Nat) : Nat :=
  dot6N x b0 + 3 * dot6N x b1 + 9 * dot6N x b2 + 27 * dot6N x b3 + 81 * dot6N x b4

def proj5F3 (b0 b1 b2 b3 b4 x : Nat) : Nat :=
  canon5 (rawProj5F3 b0 b1 b2 b3 b4 x)

def comb5F3 (b0 b1 b2 b3 b4 c : Nat) : Nat :=
  add6N (scale6N (c % 3) b0)
    (add6N (scale6N (c / 3 % 3) b1)
      (add6N (scale6N (c / 9 % 3) b2)
        (add6N (scale6N (c / 27 % 3) b3)
          (scale6N (c / 81 % 3) b4))))

def comb5Canon (b0 b1 b2 b3 b4 c : Nat) : Nat :=
  canon6 (comb5F3 b0 b1 b2 b3 b4 c)

theorem rawProj5F3_lt (b0 b1 b2 b3 b4 x : Nat) : rawProj5F3 b0 b1 b2 b3 b4 x < 243 := by
  unfold rawProj5F3 dot6N; omega

theorem proj5F3_zero (b0 b1 b2 b3 b4 : Nat) : proj5F3 b0 b1 b2 b3 b4 0 = 0 := by
  have h0 : ∀ b : Nat, dot6N 0 b = 0 := fun b => by unfold dot6N; simp
  unfold proj5F3 rawProj5F3; simp only [h0]; decide

private theorem scale5N_2_digits : ∀ d0 d1 d2 d3 d4 : Fin 3,
    (2 * d0.val) % 3 + 3 * ((2 * d1.val) % 3) + 9 * ((2 * d2.val) % 3) +
      27 * ((2 * d3.val) % 3) + 81 * ((2 * d4.val) % 3) =
    scale5N 2 (d0.val + 3 * d1.val + 9 * d2.val + 27 * d3.val + 81 * d4.val) := by
  decide

theorem proj5F3_canon6 (b0 b1 b2 b3 b4 x : Nat) (hx : x < 729) :
    proj5F3 b0 b1 b2 b3 b4 (canon6 x) = proj5F3 b0 b1 b2 b3 b4 x := by
  have ⟨heq, hs⟩ := canon6_scale_eq x hx
  rw [heq]; unfold proj5F3
  rcases hs with h1 | h2
  · rw [h1]; have hs1 : scale6N 1 x = x := by unfold scale6N; omega
    rw [hs1]
  · rw [h2]
    have hsc : rawProj5F3 b0 b1 b2 b3 b4 (scale6N 2 x) = scale5N 2 (rawProj5F3 b0 b1 b2 b3 b4 x) := by
      have hd : ∀ b, dot6N (scale6N 2 x) b = (2 * dot6N x b) % 3 := fun b => by
        rw [dot6N_comm, dot6N_scale_right, dot6N_comm]
      have hlt : ∀ b, dot6N x b < 3 := fun b => by unfold dot6N; omega
      unfold rawProj5F3; simp only [hd]
      exact scale5N_2_digits ⟨dot6N x b0, hlt b0⟩ ⟨dot6N x b1, hlt b1⟩ ⟨dot6N x b2, hlt b2⟩
        ⟨dot6N x b3, hlt b3⟩ ⟨dot6N x b4, hlt b4⟩
    rw [hsc, canon5_scale2 _ (rawProj5F3_lt _ _ _ _ _ _)]

theorem dot6N_comb5F3 (b0 b1 b2 b3 b4 x c : Nat) :
    dot6N x (comb5F3 b0 b1 b2 b3 b4 c) = dot5N (rawProj5F3 b0 b1 b2 b3 b4 x) c := by
  unfold comb5F3
  simp only [dot6N_add_right, dot6N_scale_right]
  have hlt : ∀ b, dot6N x b < 3 := fun b => by unfold dot6N; omega
  have h0 := hlt b0; have h1 := hlt b1; have h2 := hlt b2; have h3 := hlt b3; have h4 := hlt b4
  let s := rawProj5F3 b0 b1 b2 b3 b4 x
  have hs0 : s % 3 = dot6N x b0 := by unfold s rawProj5F3; omega
  have hs1 : s / 3 % 3 = dot6N x b1 := by unfold s rawProj5F3; omega
  have hs2 : s / 9 % 3 = dot6N x b2 := by unfold s rawProj5F3; omega
  have hs3 : s / 27 % 3 = dot6N x b3 := by unfold s rawProj5F3; omega
  have hs4 : s / 81 % 3 = dot6N x b4 := by unfold s rawProj5F3; omega
  change _ = dot5N s c
  unfold dot5N
  rw [hs0, hs1, hs2, hs3, hs4]
  have hmod5 : ∀ a0 a1 a2 a3 a4 : Nat,
      (a0 % 3 + (a1 % 3 + (a2 % 3 + (a3 % 3 + a4 % 3) % 3) % 3) % 3) % 3 =
      (a0 + a1 + a2 + a3 + a4) % 3 := fun _ _ _ _ _ => by omega
  rw [hmod5]
  simp only [Nat.mul_comm]

theorem dot5N_proj5F3_nz (b0 b1 b2 b3 b4 x c : Nat) :
    (dot5N (proj5F3 b0 b1 b2 b3 b4 x) c != 0) = (dot6N x (comb5Canon b0 b1 b2 b3 b4 c) != 0) := by
  unfold proj5F3 comb5Canon
  have hcomb : comb5F3 b0 b1 b2 b3 b4 c < 729 := add6N_lt _ _
  rw [dot5N_canon5_nz _ _ (rawProj5F3_lt _ _ _ _ _ _),
      dot6N_canon6_right_nz _ _ hcomb,
      dot6N_comb5F3]

/-! ### 4. Generic pure-`Nat` Farkas B&B tree verifier (`sLim = 13`) -/

inductive FTreeF3
  | leaf (D : Nat) (ys : List (Nat × Nat))
  | branch (varIdx : Nat) (split : Nat) (left : FTreeF3) (right : FTreeF3)

def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setAt xs i v

theorem getD_setAt_eq : ∀ (l : List Nat) (i v : Nat), i < l.length → (setAt l i v).getD i 0 = v
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by simp [setAt]
  | _ :: xs, i + 1, v, h => by simp only [setAt, List.getD_cons_succ]; exact getD_setAt_eq xs i v (by simpa using h)

theorem getD_setAt_ne : ∀ (l : List Nat) (i j v : Nat), j ≠ i → (setAt l i v).getD j 0 = l.getD j 0
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => by simp [setAt]
  | _ :: _, _ + 1, 0, _, _ => by simp [setAt]
  | _ :: xs, i + 1, j + 1, v, h => by
    simp only [setAt, List.getD_cons_succ]; exact getD_setAt_ne xs i j v (by omega)

theorem length_setAt : ∀ (l : List Nat) (i v : Nat), (setAt l i v).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, v => by simp [setAt, length_setAt xs i v]

def getChunk {α : Type} (cs : List (List α)) (sz i : Nat) (d : α) : α :=
  (cs.getD (i / sz) []).getD (i % sz) d

def addScaled : List Nat → Nat → List Nat → List Nat
  | [], _, _ => []
  | a :: as, _, [] => a :: as
  | a :: as, w, b :: bs => (a + w * b) :: addScaled as w bs

theorem length_addScaled : ∀ (as bs : List Nat) (w : Nat), (addScaled as w bs).length = as.length
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: as, _ :: bs, w => by simp [addScaled, length_addScaled as bs w]

theorem getD_addScaled : ∀ (as bs : List Nat) (w j : Nat), j < as.length →
    (addScaled as w bs).getD j 0 = as.getD j 0 + w * bs.getD j 0
  | [], _, _, _, h => by simp at h
  | a :: _, [], _, 0, _ => by simp [addScaled]
  | _ :: as, [], w, j + 1, _ => by
    simp only [addScaled, List.getD_cons_succ, List.getD_nil, Nat.mul_zero, Nat.add_zero]
  | a :: _, b :: _, w, 0, _ => by simp [addScaled]
  | _ :: as, _ :: bs, w, j + 1, h => by
    simp only [addScaled, List.getD_cons_succ]; exact getD_addScaled as bs w j (by simpa using h)

def accumCols (rowCols : List (List (Nat × List Nat))) (nv : Nat) : List (Nat × Nat) → List Nat
  | [] => List.replicate nv 0
  | rw :: rest => addScaled (accumCols rowCols nv rest) rw.2 (getChunk rowCols 32 rw.1 (0, [])).2

theorem length_accumCols (rowCols : List (List (Nat × List Nat))) (nv : Nat) :
    ∀ ys : List (Nat × Nat), (accumCols rowCols nv ys).length = nv
  | [] => by simp [accumCols]
  | rw :: rest => by rw [accumCols, length_addScaled, length_accumCols rowCols nv rest]

def colVal (rowCols : List (List (Nat × List Nat))) (ys : List (Nat × Nat)) (j : Nat) : Nat :=
  sumList ys (fun rw => rw.2 * ((getChunk rowCols 32 rw.1 (0, [])).2.getD j 0))

theorem getD_accumCols (rowCols : List (List (Nat × List Nat))) (nv : Nat) :
    ∀ (ys : List (Nat × Nat)) (j : Nat), j < nv →
      (accumCols rowCols nv ys).getD j 0 = colVal rowCols ys j
  | [], j, hj => by simp [accumCols, colVal, sumList, List.getD_eq_getElem?_getD, hj]
  | rw :: rest, j, hj => by
    unfold accumCols colVal
    rw [getD_addScaled _ _ _ j (by rw [length_accumCols]; exact hj),
        getD_accumCols rowCols nv rest j hj]
    unfold colVal; simp only [sumList]; omega

def checkLeafF3 (nv sLim nr : Nat) (rowCols : List (List (Nat × List Nat)))
    (lo hi : List Nat) (D : Nat) (ys : List (Nat × Nat)) : Bool :=
  ys.all (fun rw => rw.1 < nr) &&
  let cols := accumCols rowCols nv ys
  let rhsBase := sumList ys (fun rw => rw.2 * (getChunk rowCols 32 rw.1 (0, [])).1)
  let lhs := D * sLim + sumList (List.range nv) (fun j =>
    let cj := cols.getD j 0
    if D < cj then (cj - D) * hi.getD j 0 else 0)
  let rhs := rhsBase + sumList (List.range nv) (fun j =>
    let cj := cols.getD j 0
    if cj ≤ D then (D - cj) * lo.getD j 0 else 0)
  lhs < rhs

def checkTreeF3 (nv sLim nr : Nat) (rowCols : List (List (Nat × List Nat)))
    (lo hi : List Nat) : FTreeF3 → Bool
  | FTreeF3.leaf D ys => checkLeafF3 nv sLim nr rowCols lo hi D ys
  | FTreeF3.branch j sp l r =>
    (j < nv) &&
    checkTreeF3 nv sLim nr rowCols lo (setAt hi j sp) l &&
    checkTreeF3 nv sLim nr rowCols (setAt lo j (sp + 1)) hi r

theorem checkLeafF3_unsat (nv sLim nr : Nat) (rowCols : List (List (Nat × List Nat)))
    (x : Nat → Nat) (lo hi : List Nat) (D : Nat) (ys : List (Nat × Nat))
    (hsum : sumList (List.range nv) x ≤ sLim)
    (hbounds : ∀ j, j < nv → lo.getD j 0 ≤ x j ∧ x j ≤ hi.getD j 0)
    (hrows : ∀ r, r < nr →
      (getChunk rowCols 32 r (0, [])).1 ≤ sumList (List.range nv) (fun j => (getChunk rowCols 32 r (0, [])).2.getD j 0 * x j))
    (hchk : checkLeafF3 nv sLim nr rowCols lo hi D ys = true) : False := by
  simp only [checkLeafF3, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hys_lt, hstrict⟩ := hchk
  have hcols_l : sumList (List.range nv) (fun j =>
      if D < (accumCols rowCols nv ys).getD j 0 then ((accumCols rowCols nv ys).getD j 0 - D) * hi.getD j 0 else 0) =
      sumList (List.range nv) (fun j => if D < colVal rowCols ys j then (colVal rowCols ys j - D) * hi.getD j 0 else 0) := by
    apply sumList_congr; intro j hj; rw [getD_accumCols rowCols nv ys j (List.mem_range.mp hj)]
  have hcols_r : sumList (List.range nv) (fun j =>
      if (accumCols rowCols nv ys).getD j 0 ≤ D then (D - (accumCols rowCols nv ys).getD j 0) * lo.getD j 0 else 0) =
      sumList (List.range nv) (fun j => if colVal rowCols ys j ≤ D then (D - colVal rowCols ys j) * lo.getD j 0 else 0) := by
    apply sumList_congr; intro j hj; rw [getD_accumCols rowCols nv ys j (List.mem_range.mp hj)]
  rw [hcols_l, hcols_r] at hstrict
  have h1 : sumList ys (fun rw => rw.2 * (getChunk rowCols 32 rw.1 (0, [])).1) ≤
      sumList (List.range nv) (fun j => colVal rowCols ys j * x j) := by
    have hstep : sumList ys (fun rw => rw.2 * (getChunk rowCols 32 rw.1 (0, [])).1) ≤
        sumList ys (fun rw => rw.2 * sumList (List.range nv) (fun j => (getChunk rowCols 32 rw.1 (0, [])).2.getD j 0 * x j)) := by
      apply sumList_le; intro rw hrw
      exact Nat.mul_le_mul_left rw.2 (hrows rw.1 (hys_lt rw hrw))
    have hsw : sumList ys (fun rw => rw.2 * sumList (List.range nv) (fun j => (getChunk rowCols 32 rw.1 (0, [])).2.getD j 0 * x j)) =
        sumList (List.range nv) (fun j => colVal rowCols ys j * x j) := by
      have ha : sumList ys (fun rw => rw.2 * sumList (List.range nv) (fun j => (getChunk rowCols 32 rw.1 (0, [])).2.getD j 0 * x j)) =
          sumList ys (fun rw => sumList (List.range nv) (fun j => (rw.2 * (getChunk rowCols 32 rw.1 (0, [])).2.getD j 0) * x j)) := by
        apply sumList_congr; intro rw _
        rw [sumList_mul_left]; apply sumList_congr; intro j _; rw [Nat.mul_assoc]
      rw [ha, sumList_comm]
      apply sumList_congr; intro j _
      unfold colVal; rw [sumList_mul_right]
    omega
  have h2 : sumList (List.range nv) (fun j => colVal rowCols ys j * x j) +
      sumList (List.range nv) (fun j => if colVal rowCols ys j ≤ D then (D - colVal rowCols ys j) * lo.getD j 0 else 0) ≤
      D * sumList (List.range nv) x +
      sumList (List.range nv) (fun j => if D < colVal rowCols ys j then (colVal rowCols ys j - D) * hi.getD j 0 else 0) := by
    rw [sumList_mul_left, ← sumList_add, ← sumList_add]
    apply sumList_le; intro j hj
    have hjlt : j < nv := List.mem_range.mp hj
    have ⟨hlo, hhi⟩ := hbounds j hjlt
    let cj := colVal rowCols ys j
    change cj * x j + (if cj ≤ D then (D - cj) * lo.getD j 0 else 0) ≤
      D * x j + (if D < cj then (cj - D) * hi.getD j 0 else 0)
    by_cases hle : cj ≤ D
    · have hnot : ¬ (D < cj) := by omega
      simp only [hle, hnot, ↓reduceIte]
      have hmul : (D - cj) * lo.getD j 0 ≤ (D - cj) * x j := Nat.mul_le_mul_left _ hlo
      have hadd : cj * x j + (D - cj) * x j = D * x j := by rw [← Nat.add_mul]; congr 1; omega
      omega
    · have hgt : D < cj := by omega
      simp only [hle, hgt, ↓reduceIte]
      have hmul : (cj - D) * x j ≤ (cj - D) * hi.getD j 0 := Nat.mul_le_mul_left _ hhi
      have hadd : D * x j + (cj - D) * x j = cj * x j := by rw [← Nat.add_mul]; congr 1; omega
      omega
  have h3 : D * sumList (List.range nv) x ≤ D * sLim := Nat.mul_le_mul_left D hsum
  omega

theorem checkTreeF3_unsat (nv sLim nr : Nat) (rowCols : List (List (Nat × List Nat))) (x : Nat → Nat)
    (hsum : sumList (List.range nv) x ≤ sLim)
    (hrows : ∀ r, r < nr →
      (getChunk rowCols 32 r (0, [])).1 ≤ sumList (List.range nv) (fun j => (getChunk rowCols 32 r (0, [])).2.getD j 0 * x j)) :
    ∀ (t : FTreeF3) (lo hi : List Nat),
      lo.length = nv → hi.length = nv →
      (∀ j, j < nv → lo.getD j 0 ≤ x j ∧ x j ≤ hi.getD j 0) →
      checkTreeF3 nv sLim nr rowCols lo hi t = true → False
  | FTreeF3.leaf D ys, lo, hi, _, _, hb, hchk =>
    checkLeafF3_unsat nv sLim nr rowCols x lo hi D ys hsum hb hrows hchk
  | FTreeF3.branch j sp l r, lo, hi, hloL, hhiL, hb, hchk => by
    simp only [checkTreeF3, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hj, hl⟩, hr⟩ := hchk
    by_cases hle : x j ≤ sp
    · refine checkTreeF3_unsat nv sLim nr rowCols x hsum hrows l lo (setAt hi j sp) hloL (by rw [length_setAt, hhiL]) ?_ hl
      intro k hk
      by_cases heq : k = j
      · subst heq; refine ⟨(hb k hk).1, ?_⟩; rw [getD_setAt_eq hi k sp (by omega)]; exact hle
      · rw [getD_setAt_ne hi j k sp heq]; exact hb k hk
    · refine checkTreeF3_unsat nv sLim nr rowCols x hsum hrows r (setAt lo j (sp + 1)) hi (by rw [length_setAt, hloL]) hhiL ?_ hr
      intro k hk
      by_cases heq : k = j
      · subst heq; refine ⟨?_, (hb k hk).2⟩; rw [getD_setAt_eq lo k (sp + 1) (by omega)]; omega
      · rw [getD_setAt_ne lo j k (sp + 1) heq]; exact hb k hk

/-! ### 5. Row representation & Orbit-Elimination Bridge (`kill_orbit_of_check_F3`) -/

structure OrbitRowF3 where
  kind : Nat
  c1 : Nat
  c2 : Nat
  rhs : Nat
  refIdx : Nat
  refG : Nat

def rowCoeff5F3 (row : OrbitRowF3) (w : Nat) : Nat :=
  if row.kind == 1 then
    if dot5N w row.c1 != 0 then 1 else 0
  else
    if (dot5N w row.c1 != 0) || (dot5N w row.c2 != 0) then 1 else 0

def lb1ForF3 (a : Nat) : Nat := if irred5ListF3.contains a then 11 else 6

def match2DF3 (sa sb a b : Nat) : Bool :=
  let sc := canon6 (add6N sa sb)
  let sd := canon6 (add6N sa (scale6N 2 sb))
  (a == sa && b == sb) || (a == sb && b == sa) ||
  (a == sa && b == sc) || (a == sc && b == sa) ||
  (a == sa && b == sd) || (a == sd && b == sa) ||
  (a == sb && b == sc) || (a == sc && b == sb) ||
  (a == sb && b == sd) || (a == sd && b == sb) ||
  (a == sc && b == sd) || (a == sd && b == sc)

def checkOrbitRowF3 (b0 b1 b2 b3 b4 : Nat) (ok2DChunks : List (List (Nat × Nat × Nat)))
    (row : OrbitRowF3) : Bool :=
  let a1 := comb5Canon b0 b1 b2 b3 b4 row.c1
  if row.kind == 1 then
    (0 < a1) && (a1 < 729) && (row.rhs ≤ lb1ForF3 a1)
  else if row.kind == 2 then
    let a2 := comb5Canon b0 b1 b2 b3 b4 row.c2
    let a3 := canon6 (add6N a1 a2)
    let a4 := canon6 (add6N a1 (scale6N 2 a2))
    (0 < a1) && (a1 < 729) && (0 < a2) && (a2 < 729) &&
    (0 < a3) && (a3 < 729) && (0 < a4) && (a4 < 729) &&
    (row.rhs ≤ (lb1ForF3 a1 + lb1ForF3 a2 + lb1ForF3 a3 + lb1ForF3 a4 + 2) / 3)
  else if row.kind == 3 then
    let a2 := comb5Canon b0 b1 b2 b3 b4 row.c2
    let ci := row.refIdx / 32
    let oi := row.refIdx % 32
    (row.refG < 24) && (ci < ok2DChunks.length) && (oi < (ok2DChunks.getD ci []).length) &&
    let e := (ok2DChunks.getD ci []).getD oi (0, 0, 0)
    (e.1 < 729) && (e.2.1 < 729) &&
    (row.rhs ≤ e.2.2) && match2DF3 (s4A row.refG e.1) (s4A row.refG e.2.1) a1 a2
  else false

theorem orbitRowF3_holds {u v : Fin 14 → Fin 6 → F3} {w : Fin 14 → Fin 11 → F3}
    (h : IsScheme3F3 (PolyFullF3 6) 14 u v w) (b0 b1 b2 b3 b4 : Nat)
    (ok2DChunks : List (List (Nat × Nat × Nat)))
    (hok2D : ∀ ch ∈ ok2DChunks, ∀ e ∈ ch,
      ∀ (u' v' : Fin 14 → Fin 6 → F3) (w' : Fin 14 → Fin 11 → F3),
        IsScheme3F3 (PolyFullF3 6) 14 u' v' w' → e.2.2 ≤ (active2N u' e.1 e.2.1).length)
    (row : OrbitRowF3) (hchk : checkOrbitRowF3 b0 b1 b2 b3 b4 ok2DChunks row = true) :
    row.rhs ≤ sumList (List.finRange 14) (fun t => rowCoeff5F3 row (proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)))) := by
  have h1d : ∀ a : Nat, 0 < a → a < 729 → lb1ForF3 a ≤ (activeF3 u (vec6F3 a)).length := by
    intro a ha0 ha729
    unfold lb1ForF3
    cases hc : irred5ListF3.contains a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact F3_P6_slice_rank_ge h a ha0 ha729
    · simp only [↓reduceIte]
      exact F3_P6_irred5_active_ge11 h a (List.elem_iff.mp hc)
  have hdot : ∀ (t : Fin 14) (c : Nat),
      (dot5N (proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t))) c != 0) =
      (dotF3 (u t) (vec6F3 (comb5Canon b0 b1 b2 b3 b4 c)) != f3Zero) := by
    intro t c; rw [dot5N_proj5F3_nz, dotF3_nz_iff_dot6N]
  unfold checkOrbitRowF3 at hchk
  by_cases hk1 : row.kind == 1
  · simp only [hk1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨ha0, ha729⟩, hrhs⟩ := hchk
    have hge := h1d _ ha0 ha729
    have hsum : sumList (List.finRange 14) (fun t => rowCoeff5F3 row (proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)))) =
        (activeF3 u (vec6F3 (comb5Canon b0 b1 b2 b3 b4 row.c1))).length := by
      unfold activeF3; rw [length_filter_eq_sumList]; apply sumList_congr; intro t _
      unfold rowCoeff5F3; simp only [hk1, ↓reduceIte, hdot]
    omega
  · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hk2 : row.kind == 2
    · simp only [hk2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha1_0, ha1_729⟩, ha2_0⟩, ha2_729⟩, ha3_0⟩, ha3_729⟩, ha4_0⟩, ha4_729⟩, hrhs⟩ := hchk
      let a1 := comb5Canon b0 b1 b2 b3 b4 row.c1
      let a2 := comb5Canon b0 b1 b2 b3 b4 row.c2
      have h3' : lb1ForF3 (canon6 (add6N a1 a2)) ≤ (activeF3 u (vec6F3 (add6N a1 a2))).length := by
        rw [← activeF3_canon6 u (add6N a1 a2) (add6N_lt a1 a2)]
        exact h1d _ ha3_0 ha3_729
      have h4' : lb1ForF3 (canon6 (add6N a1 (scale6N 2 a2))) ≤ (activeF3 u (vec6F3 (add6N a1 (scale6N 2 a2)))).length := by
        rw [← activeF3_canon6 u (add6N a1 (scale6N 2 a2)) (add6N_lt _ _)]
        exact h1d _ ha4_0 ha4_729
      have hge := F3_P6_2d_alg u a1 a2 _ _ _ _ (h1d a1 ha1_0 ha1_729) (h1d a2 ha2_0 ha2_729) h3' h4'
      have hsum : sumList (List.finRange 14) (fun t => rowCoeff5F3 row (proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)))) =
          (active2N u a1 a2).length := by
        unfold active2N active2F3; rw [length_filter_eq_sumList]; apply sumList_congr; intro t _
        unfold rowCoeff5F3; simp only [hk1, Bool.false_eq_true, ↓reduceIte, hdot, a1, a2]
      rw [hsum]; exact Nat.le_trans hrhs hge
    · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk3 : row.kind == 3
      · simp only [hk3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨⟨hg24, hci⟩, hoi⟩, ⟨⟨⟨he1, he2⟩, hrhs⟩, hcases⟩⟩ := hchk
        let ch := ok2DChunks.getD (row.refIdx / 32) []
        have hch_mem : ch ∈ ok2DChunks := by
          have hget : ch = ok2DChunks[row.refIdx / 32]'hci := by simp [ch, List.getD_eq_getElem?_getD, hci]
          rw [hget]; exact List.getElem_mem hci
        have hoi' : row.refIdx % 32 < ch.length := hoi
        have he_mem : ch.getD (row.refIdx % 32) (0, 0, 0) ∈ ch := by
          have hget : ch.getD (row.refIdx % 32) (0, 0, 0) = ch[row.refIdx % 32]'hoi' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoi']; rfl
          rw [hget]; exact List.getElem_mem hoi'
        let e := ch.getD (row.refIdx % 32) (0, 0, 0)
        have hgs := F3_P6_2d_cut_s4 e.1 e.2.1 e.2.2 he1 he2 (hok2D _ hch_mem e he_mem) ⟨row.refG, hg24⟩ h
        have hsum : sumList (List.finRange 14) (fun t => rowCoeff5F3 row (proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)))) =
            (active2N u (comb5Canon b0 b1 b2 b3 b4 row.c1) (comb5Canon b0 b1 b2 b3 b4 row.c2)).length := by
          unfold active2N active2F3; rw [length_filter_eq_sumList]; apply sumList_congr; intro t _
          unfold rowCoeff5F3; simp only [hk1, Bool.false_eq_true, ↓reduceIte, hdot]
        rw [hsum]
        have hperm := active2N_plane_pairs u (s4A row.refG e.1) (s4A row.refG e.2.1) (canon6_lt _) (canon6_lt _)
        have hgoal : e.2.2 ≤ (active2N u (comb5Canon b0 b1 b2 b3 b4 row.c1) (comb5Canon b0 b1 b2 b3 b4 row.c2)).length := by
          unfold match2DF3 at hcases
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcases
          rcases hcases with (((((((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) |
            ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
          · rw [h1, h2]; exact hgs
          · rw [h1, h2, hperm.2.1]; exact hgs
          · rw [h1, h2, hperm.2.2.1]; exact hgs
          · rw [h1, h2, hperm.2.2.2.1]; exact hgs
          · rw [h1, h2, hperm.2.2.2.2.1]; exact hgs
          · rw [h1, h2, hperm.2.2.2.2.2.1]; exact hgs
          · rw [h1, h2, hperm.2.2.2.2.2.2.1]; exact hgs
          · rw [h1, h2, hperm.2.2.2.2.2.2.2.1]; exact hgs
          · rw [h1, h2, hperm.2.2.2.2.2.2.2.2.1]; exact hgs
          · rw [h1, h2, hperm.2.2.2.2.2.2.2.2.2.1]; exact hgs
          · rw [h1, h2, hperm.2.2.2.2.2.2.2.2.2.2.1]; exact hgs
          · rw [h1, h2, hperm.2.2.2.2.2.2.2.2.2.2.2]; exact hgs
        exact Nat.le_trans hrhs hgoal
      · simp only [hk3, Bool.false_eq_true, ↓reduceIte] at hchk

def buildRowColsChunksF3 (aliveW : List Nat) (rowChunks : List (List OrbitRowF3)) : List (List (Nat × List Nat)) :=
  rowChunks.map (fun ch => ch.map (fun row => (row.rhs, aliveW.map (fun w => rowCoeff5F3 row w))))

def checkOrbitStepF3 (u0 b0 b1 b2 b3 b4 : Nat) (killed : Nat → Bool)
    (aliveW : List Nat) (ok2DChunks : List (List (Nat × Nat × Nat)))
    (nr : Nat) (rowChunks : List (List OrbitRowF3)) (tree : FTreeF3) : Bool :=
  (proj5F3 b0 b1 b2 b3 b4 u0 == 0) &&
  aliveW.Nodup &&
  aliveW.all (fun w => 0 < w && w < 243) &&
  P5List.all (fun x =>
    let w := proj5F3 b0 b1 b2 b3 b4 x
    (w == 0) || aliveW.contains w || killed x) &&
  (List.range nr).all (fun r => (r / 32 < rowChunks.length) && (r % 32 < (rowChunks.getD (r / 32) []).length)) &&
  rowChunks.all (fun ch => ch.all (checkOrbitRowF3 b0 b1 b2 b3 b4 ok2DChunks)) &&
  let nv := aliveW.length
  let rowCols := buildRowColsChunksF3 aliveW rowChunks
  checkTreeF3 nv 13 nr rowCols (List.replicate nv 0) (List.replicate nv 13) tree

theorem rowCoeff5F3_zero (row : OrbitRowF3) : rowCoeff5F3 row 0 = 0 := by
  unfold rowCoeff5F3
  by_cases h1 : row.kind == 1 <;> simp [h1, dot5N_zero_left]

theorem nodup_getElem_inj {α : Type} : ∀ (l : List α), l.Nodup →
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: xs, hnd, 0, 0, _, _, _ => rfl
  | a :: xs, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    have hm : a ∈ xs := by have h1 : a = xs[j]'(by simpa using hj) := heq; rw [h1]; exact List.getElem_mem _
    exact absurd hm hnd.1
  | a :: xs, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    have hm : a ∈ xs := by have h1 : xs[i]'(by simpa using hi) = a := heq; rw [← h1]; exact List.getElem_mem _
    exact absurd hm hnd.1
  | a :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    have := nodup_getElem_inj xs hnd.2 i j (by simpa using hi) (by simpa using hj) heq
    omega

theorem sumList_cnt_eq_F3 (b0 b1 b2 b3 b4 : Nat) (u : Fin 14 → Fin 6 → F3) (aliveW : List Nat)
    (hnd : aliveW.Nodup) (hpos : ∀ w ∈ aliveW, 0 < w)
    (hkilled : ∀ x ∈ P5List, proj5F3 b0 b1 b2 b3 b4 x ≠ 0 →
      proj5F3 b0 b1 b2 b3 b4 x ∉ aliveW → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ x)
    (f : Nat → Nat) (hf0 : f 0 = 0) :
    sumList (List.finRange 14) (fun t => f (proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)))) =
      sumList (List.range aliveW.length) (fun j =>
        f (aliveW.getD j 0) * ((List.finRange 14).filter (fun t => proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) == aliveW.getD j 0)).length) := by
  have hrhs : sumList (List.range aliveW.length) (fun j =>
        f (aliveW.getD j 0) * ((List.finRange 14).filter (fun t => proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) == aliveW.getD j 0)).length) =
      sumList (List.finRange 14) (fun t =>
        sumList (List.range aliveW.length) (fun j =>
          if proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) == aliveW.getD j 0 then f (aliveW.getD j 0) else 0)) := by
    rw [sumList_comm]
    apply sumList_congr; intro j _; rw [sumList_mul_ite]
  rw [hrhs]
  apply sumList_congr; intro t _
  by_cases hw0 : proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) = 0
  · rw [hw0, hf0]
    have hzero : sumList (List.range aliveW.length) (fun j => if 0 == aliveW.getD j 0 then f (aliveW.getD j 0) else 0) = 0 := by
      have : sumList (List.range aliveW.length) (fun j => if 0 == aliveW.getD j 0 then f (aliveW.getD j 0) else 0) =
          sumList (List.range aliveW.length) (fun _ => 0) := by
        apply sumList_congr; intro j hj
        have hjlt : j < aliveW.length := List.mem_range.mp hj
        have hget : aliveW.getD j 0 = aliveW[j]'hjlt := by simp [List.getD_eq_getElem?_getD, hjlt]
        have hgt0 := hpos _ (hget ▸ List.getElem_mem hjlt)
        have hne : (0 == aliveW.getD j 0) = false := by
          cases h : (0 == aliveW.getD j 0)
          · rfl
          · have := beq_iff_eq.mp h; omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [this, sumList_const]; simp
    exact hzero.symm
  · have hcnz : canon6 (code6F3 (u t)) ≠ 0 := by
      intro hcz
      have h0 := (canon6_nz_iff (code6F3 (u t)) (code6F3_lt (u t))).mp hcz
      apply hw0; rw [h0]; exact proj5F3_zero b0 b1 b2 b3 b4
    have hmemP5 : canon6 (code6F3 (u t)) ∈ P5List := canon6_mem_P5 _ (code6F3_lt (u t)) hcnz
    have hproj_eq : proj5F3 b0 b1 b2 b3 b4 (canon6 (code6F3 (u t))) = proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) :=
      proj5F3_canon6 b0 b1 b2 b3 b4 _ (code6F3_lt (u t))
    have hmem : proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) ∈ aliveW := by
      refine Classical.byContradiction (fun hnot => ?_)
      exact hkilled (canon6 (code6F3 (u t))) hmemP5 (by rwa [hproj_eq]) (by rwa [hproj_eq]) t rfl
    obtain ⟨j0, hj0lt, hj0eq⟩ := List.getElem_of_mem hmem
    have hget0 : aliveW.getD j0 0 = proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) := by
      simp [List.getD_eq_getElem?_getD, hj0lt, hj0eq]
    have hp : (List.range aliveW.length).Perm (j0 :: (List.range aliveW.length).erase j0) :=
      List.perm_cons_erase (List.mem_range.mpr hj0lt)
    rw [sumList_perm hp, sumList, hget0]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hrest : sumList ((List.range aliveW.length).erase j0)
        (fun j => if proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) == aliveW.getD j 0 then f (aliveW.getD j 0) else 0) = 0 := by
      have : sumList ((List.range aliveW.length).erase j0)
          (fun j => if proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) == aliveW.getD j 0 then f (aliveW.getD j 0) else 0) =
          sumList ((List.range aliveW.length).erase j0) (fun _ => 0) := by
        apply sumList_congr; intro j hj
        have hne : j ≠ j0 := fun e => List.Nodup.not_mem_erase List.nodup_range (e ▸ hj)
        have hjlt : j < aliveW.length := List.mem_range.mp (List.mem_of_mem_erase hj)
        have hgetj : aliveW.getD j 0 = aliveW[j]'hjlt := by simp [List.getD_eq_getElem?_getD, hjlt]
        have hneqw : proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) ≠ aliveW.getD j 0 := by
          intro heq; rw [hgetj, ← hj0eq] at heq
          exact hne (nodup_getElem_inj aliveW hnd j0 j hj0lt hjlt heq).symm
        have hbf : (proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) == aliveW.getD j 0) = false := by
          cases h : (proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) == aliveW.getD j 0)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hneqw
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [this, sumList_const]; simp
    rw [hrest]; omega

theorem kill_orbit_of_check_F3 (u0 b0 b1 b2 b3 b4 : Nat) (killed : Nat → Bool)
    (aliveW : List Nat) (ok2DChunks : List (List (Nat × Nat × Nat)))
    (nr : Nat) (rowChunks : List (List OrbitRowF3)) (tree : FTreeF3)
    (hok2D : ∀ ch ∈ ok2DChunks, ∀ e ∈ ch,
      ∀ (u' v' : Fin 14 → Fin 6 → F3) (w' : Fin 14 → Fin 11 → F3),
        IsScheme3F3 (PolyFullF3 6) 14 u' v' w' → e.2.2 ≤ (active2N u' e.1 e.2.1).length)
    (hprev : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, killed (canon6 (code6F3 (u t))) = false)
    (hchk : checkOrbitStepF3 u0 b0 b1 b2 b3 b4 killed aliveW ok2DChunks nr rowChunks tree = true) :
    (∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ 0 ∧ canon6 (code6F3 (u t)) ≠ u0) := by
  simp only [checkOrbitStepF3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hu0_z, hnd⟩, hpos_b⟩, hcov⟩, hr_b⟩, hrows_ok⟩, htree_ok⟩ := hchk
  intro u v w hs t0
  have hkill_not : ∀ x ∈ P5List, proj5F3 b0 b1 b2 b3 b4 x ≠ 0 →
      proj5F3 b0 b1 b2 b3 b4 x ∉ aliveW → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ x := by
    intro x hx hw0 hnot t heq
    have hc := hcov x hx
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with (h1 | h2) | h3
    · exact hw0 h1
    · exact hnot (List.elem_iff.mp h2)
    · have hf := hprev u v w hs t; rw [heq, h3] at hf; exact Bool.noConfusion hf
  have hpos : ∀ w0 ∈ aliveW, 0 < w0 := fun w0 hw0 => (hpos_b w0 hw0).1
  let cnt : Nat → Nat := fun j =>
    ((List.finRange 14).filter (fun t => proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) == aliveW.getD j 0)).length
  have hrefute : proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t0)) = 0 → False := by
    intro hp0
    have hsum13 : sumList (List.range aliveW.length) cnt ≤ 13 := by
      have htot := sumList_cnt_eq_F3 b0 b1 b2 b3 b4 u aliveW hnd hpos hkill_not (fun z => if z == 0 then 0 else 1) (by simp)
      have hlhs : sumList (List.finRange 14) (fun t => if (proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) == 0) then 0 else 1) ≤ 13 := by
        have hp : (List.finRange 14).Perm (t0 :: (List.finRange 14).erase t0) :=
          List.perm_cons_erase (List.mem_finRange t0)
        rw [sumList_perm hp, sumList, hp0]
        simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]
        have hle1 : sumList ((List.finRange 14).erase t0) (fun t => if (proj5F3 b0 b1 b2 b3 b4 (code6F3 (u t)) == 0) then 0 else 1) ≤
            sumList ((List.finRange 14).erase t0) (fun _ => 1) := by
          apply sumList_le; intro t _; split <;> omega
        rw [sumList_const] at hle1
        have hlen := List.length_erase_of_mem (List.mem_finRange t0)
        simp only [List.length_finRange] at hlen; omega
      have hrhs_eq : sumList (List.range aliveW.length) (fun j =>
            (if aliveW.getD j 0 == 0 then 0 else 1) * cnt j) = sumList (List.range aliveW.length) cnt := by
        apply sumList_congr; intro j hj
        have hjlt : j < aliveW.length := List.mem_range.mp hj
        have hget : aliveW.getD j 0 = aliveW[j]'hjlt := by simp [List.getD_eq_getElem?_getD, hjlt]
        have hgt0 := hpos _ (hget ▸ List.getElem_mem hjlt)
        have hne : (aliveW.getD j 0 == 0) = false := by
          cases h : (aliveW.getD j 0 == 0)
          · rfl
          · have := beq_iff_eq.mp h; omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
      change _ = sumList (List.range aliveW.length) (fun j => (if aliveW.getD j 0 == 0 then 0 else 1) * cnt j) at htot
      omega
    have hrow_ineq : ∀ r, r < nr →
        (getChunk (buildRowColsChunksF3 aliveW rowChunks) 32 r (0, [])).1 ≤
          sumList (List.range aliveW.length) (fun j => (getChunk (buildRowColsChunksF3 aliveW rowChunks) 32 r (0, [])).2.getD j 0 * cnt j) := by
      intro r hr
      have ⟨hci, hoi⟩ := hr_b r (List.mem_range.mpr hr)
      let ch := rowChunks[r / 32]'hci
      have hch_eq : rowChunks.getD (r / 32) [] = ch := by simp [List.getD_eq_getElem?_getD, hci, ch]
      rw [hch_eq] at hoi
      let row := ch[r % 32]'hoi
      have hgetR : getChunk (buildRowColsChunksF3 aliveW rowChunks) 32 r (0, []) =
          (row.rhs, aliveW.map (fun w0 => rowCoeff5F3 row w0)) := by
        unfold getChunk buildRowColsChunksF3
        have h1 : (rowChunks.map (fun c => c.map (fun r0 => (r0.rhs, aliveW.map (fun w0 => rowCoeff5F3 r0 w0))))).getD (r / 32) [] =
            ch.map (fun r0 => (r0.rhs, aliveW.map (fun w0 => rowCoeff5F3 r0 w0))) := by
          simp [List.getD_eq_getElem?_getD, hci, ch]
        rw [h1]; simp [List.getD_eq_getElem?_getD, hoi, row]
      rw [hgetR]
      have hrow_chk : checkOrbitRowF3 b0 b1 b2 b3 b4 ok2DChunks row = true :=
        hrows_ok ch (List.getElem_mem hci) row (List.getElem_mem hoi)
      have hhold := orbitRowF3_holds hs b0 b1 b2 b3 b4 ok2DChunks hok2D row hrow_chk
      have hcnt := sumList_cnt_eq_F3 b0 b1 b2 b3 b4 u aliveW hnd hpos hkill_not (rowCoeff5F3 row) (rowCoeff5F3_zero row)
      rw [hcnt] at hhold
      have heq : sumList (List.range aliveW.length) (fun j => (aliveW.map (fun w0 => rowCoeff5F3 row w0)).getD j 0 * cnt j) =
          sumList (List.range aliveW.length) (fun j => rowCoeff5F3 row (aliveW.getD j 0) * cnt j) := by
        apply sumList_congr; intro j hj
        have hjlt : j < aliveW.length := List.mem_range.mp hj
        simp [List.getD_eq_getElem?_getD, hjlt]
      rw [heq]; exact hhold
    refine checkTreeF3_unsat aliveW.length 13 nr (buildRowColsChunksF3 aliveW rowChunks) cnt hsum13 hrow_ineq
      tree (List.replicate aliveW.length 0) (List.replicate aliveW.length 13)
      (by simp) (by simp) ?_ htree_ok
    intro j hj
    have hlo0 : (List.replicate aliveW.length 0).getD j 0 = 0 := by simp [List.getD_eq_getElem?_getD, hj]
    have hhi13 : (List.replicate aliveW.length 13).getD j 0 = 13 := by simp [List.getD_eq_getElem?_getD, hj]
    rw [hlo0, hhi13]
    refine ⟨Nat.zero_le _, ?_⟩
    have hle_sum : cnt j ≤ sumList (List.range aliveW.length) cnt := by
      have hp := List.perm_cons_erase (List.mem_range.mpr hj)
      rw [sumList_perm hp, sumList]; omega
    omega
  refine ⟨fun h0 => hrefute (by
      have h1 := (canon6_nz_iff _ (code6F3_lt (u t0))).mp h0
      rw [h1]; exact proj5F3_zero b0 b1 b2 b3 b4),
    fun hu => hrefute (by
      rw [← proj5F3_canon6 b0 b1 b2 b3 b4 _ (code6F3_lt (u t0)), hu]; exact hu0_z)⟩

/-- Lift `m_{u0} = 0` to the entire `PGL_2(F_3) ≅ S_4` orbit of `u0`! -/
theorem kill_s4_orbit (u0 : Nat)
    (hkill : ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w → ∀ t : Fin 14, canon6 (code6F3 (u t)) ≠ u0) :
    ∀ (u v : Fin 14 → Fin 6 → F3) (w : Fin 14 → Fin 11 → F3),
      IsScheme3F3 (PolyFullF3 6) 14 u v w →
      ∀ t : Fin 14, (List.range 24).any (fun g => s4U g (canon6 (code6F3 (u t))) == u0) = false := by
  intro u v w hs t
  cases h : (List.range 24).any (fun g => s4U g (canon6 (code6F3 (u t))) == u0)
  · rfl
  · exfalso
    rw [List.any_eq_true] at h
    obtain ⟨g, hg, heq⟩ := h
    have hg24 : g < 24 := List.mem_range.mp hg
    have hneq := hkill _ _ _ (IsScheme3F3_P6_s4 hs g) t
    rw [canon6_s4ApplyU ⟨g, hg24⟩ u t] at hneq
    exact hneq (beq_iff_eq.mp heq)

/-- Zero-padding for F_3 schemes (`r <= R`). -/
theorem IsScheme3F3_pad {na nb nc r R : Nat} {T : Fin na → Fin nb → Fin nc → F3}
    {u : Fin r → Fin na → F3} {v : Fin r → Fin nb → F3} {w : Fin r → Fin nc → F3}
    (h : IsScheme3F3 T r u v w) (hle : r ≤ R) :
    ∃ (u' : Fin R → Fin na → F3) (v' : Fin R → Fin nb → F3) (w' : Fin R → Fin nc → F3),
      IsScheme3F3 T R u' v' w' := by
  let u' : Fin R → Fin na → F3 := fun t i => if ht : t.val < r then u ⟨t.val, ht⟩ i else f3Zero
  let v' : Fin R → Fin nb → F3 := fun t j => if ht : t.val < r then v ⟨t.val, ht⟩ j else f3Zero
  let w' : Fin R → Fin nc → F3 := fun t k => if ht : t.val < r then w ⟨t.val, ht⟩ k else f3Zero
  refine ⟨u', v', w', ?_⟩
  intro i j k
  rw [← h i j k]
  let emb : Fin r → Fin R := fun t => ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩
  have hemb_inj : ∀ a ∈ List.finRange r, ∀ b ∈ List.finRange r, emb a = emb b → a = b :=
    fun _ _ _ _ heq => Fin.ext (by have := congrArg Fin.val heq; simpa [emb] using this)
  let L1 : List (Fin R) := (List.finRange r).map emb
  let L2 : List (Fin R) := (List.finRange R).filter (fun t => decide (r ≤ t.val))
  have hL1_nd : L1.Nodup := nodup_map_of_inj_on_F3 emb (List.finRange r) hemb_inj (List.nodup_finRange r)
  have hL1_len : L1.length = r := by simp [L1]
  have hfilt_len : ((List.finRange R).filter (fun t : Fin R => decide (t.val < r))).length = r := by
    have hsub1 : L1 ⊆ (List.finRange R).filter (fun t : Fin R => decide (t.val < r)) := by
      intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [emb, t.isLt]⟩
    have hsub2 : (List.finRange R).filter (fun t : Fin R => decide (t.val < r)) ⊆ L1 := by
      intro x hx
      have hxlt := of_decide_eq_true (List.mem_filter.mp hx).2
      exact List.mem_map.mpr ⟨⟨x.val, hxlt⟩, List.mem_finRange _, by simp [emb]⟩
    have h1 := hL1_nd.length_le_of_subset hsub1
    have hndF : ((List.finRange R).filter (fun t : Fin R => decide (t.val < r))).Nodup :=
      (List.nodup_finRange R).filter _
    have h2 := hndF.length_le_of_subset hsub2
    omega
  have hsplit : (List.finRange R).Perm (L1 ++ L2) := by
    apply perm_of_nodup_subset_eq_length
    · exact List.nodup_finRange R
    · rw [List.nodup_append]
      refine ⟨hL1_nd, (List.nodup_finRange R).filter _, ?_⟩
      intro a ha b hb heq; subst heq
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
      have hge := of_decide_eq_true (List.mem_filter.mp hb).2
      have hlt := t.isLt
      simp only [emb] at hge; omega
    · intro t _
      rw [List.mem_append]
      by_cases ht : t.val < r
      · left; exact List.mem_map.mpr ⟨⟨t.val, ht⟩, List.mem_finRange _, by simp [emb]⟩
      · right; exact List.mem_filter.mpr ⟨List.mem_finRange t, by simp; omega⟩
    · simp only [List.length_finRange, List.length_append, hL1_len]
      have hsp := length_filter_split (List.finRange R) (fun t : Fin R => decide (t.val < r))
      simp only [List.length_finRange] at hsp
      have hge_eq : L2 = (List.finRange R).filter (fun t : Fin R => !decide (t.val < r)) := by
        unfold L2; apply List.filter_congr; intro t _
        by_cases ht : t.val < r <;> simp [ht] <;> omega
      rw [hge_eq]; omega
  rw [sumF3_perm hsplit]
  have sum_app : ∀ (l1 l2 : List (Fin R)) (f : Fin R → F3), sumF3 (l1 ++ l2) f = f3Add (sumF3 l1 f) (sumF3 l2 f) := by
    intro l1 l2 f; induction l1 with
    | nil => exact (f3Add_zero_left _).symm
    | cons a xs ih => simp only [List.cons_append, sumF3, ih, f3Add_assoc]
  rw [sum_app]
  have hzero : sumF3 L2 (fun t => f3Mul (f3Mul (u' t i) (v' t j)) (w' t k)) = f3Zero := by
    rw [sumF3_congr (g := fun _ => f3Zero), sumF3_zero]
    intro t ht
    have hge := of_decide_eq_true (List.mem_filter.mp ht).2
    have hnot : ¬ (t.val < r) := by omega
    simp [u', hnot, f3Mul_zero_left]
  rw [hzero, f3Add_zero_right]
  have sum_mp : ∀ (l : List (Fin r)) (g : Fin r → Fin R) (f : Fin R → F3),
      sumF3 (l.map g) f = sumF3 l (fun t => f (g t)) := by
    intro l g f; induction l with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, sumF3, ih]
  rw [sum_mp]
  apply sumF3_congr; intro t _
  simp [u', v', w', emb, t.isLt]

end F3P6Kernel

#print axioms F3P6Kernel.F3_P6_2d_cut_of_check
#print axioms F3P6Kernel.kill_orbit_of_check_F3
#print axioms F3P6Kernel.kill_s4_orbit
#print axioms F3P6Kernel.IsScheme3F3_pad
