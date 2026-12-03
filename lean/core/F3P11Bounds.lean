import F3Meaning
import F3P6Irred5
import F3P6Core
import F3PolyIrredCore

set_option linter.unusedSimpArgs false

/-!
Pure Lean 4.36.0 lower-bound proof(s) for full polynomial multiplication over `F_3`,
using the generic `F3PolyIrredCore` `k`-irreducible 2D/3D subspace theorem and
rank-6 `PGL_2(F_3) x {±1}` orbit quotients. Zero `sorry`, zero `native_decide`.
-/

namespace F3P11Bound
open F2Schemata F3PolyIrred

structure Vn where
  c0 : T3
  c1 : T3
  c2 : T3
  c3 : T3
  c4 : T3
  c5 : T3
  c6 : T3
  c7 : T3
  c8 : T3
  c9 : T3
  c10 : T3
  deriving DecidableEq

structure V6 where
  y0 : T3
  y1 : T3
  y2 : T3
  y3 : T3
  y4 : T3
  y5 : T3
  deriving DecidableEq

def vToF3 (v : Vn) (i : Fin 11) : F3 := match i.val with
  | 0 => ofT3 v.c0
  | 1 => ofT3 v.c1
  | 2 => ofT3 v.c2
  | 3 => ofT3 v.c3
  | 4 => ofT3 v.c4
  | 5 => ofT3 v.c5
  | 6 => ofT3 v.c6
  | 7 => ofT3 v.c7
  | 8 => ofT3 v.c8
  | 9 => ofT3 v.c9
  | 10 => ofT3 v.c10
  | _ => f3Zero

def f3ToV (u : Fin 11 → F3) : Vn :=
  ⟨toT3 (u ⟨0, by decide⟩), toT3 (u ⟨1, by decide⟩), toT3 (u ⟨2, by decide⟩), toT3 (u ⟨3, by decide⟩), toT3 (u ⟨4, by decide⟩), toT3 (u ⟨5, by decide⟩), toT3 (u ⟨6, by decide⟩), toT3 (u ⟨7, by decide⟩), toT3 (u ⟨8, by decide⟩), toT3 (u ⟨9, by decide⟩), toT3 (u ⟨10, by decide⟩)⟩

theorem vToF3_f3ToV (u : Fin 11 → F3) : vToF3 (f3ToV u) = u := by
  funext i
  rcases i with ⟨val, hlt⟩
  have hcases : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ofT3_toT3 _
  · exact ofT3_toT3 _
  · exact ofT3_toT3 _
  · exact ofT3_toT3 _
  · exact ofT3_toT3 _
  · exact ofT3_toT3 _
  · exact ofT3_toT3 _
  · exact ofT3_toT3 _
  · exact ofT3_toT3 _
  · exact ofT3_toT3 _
  · exact ofT3_toT3 _

theorem f3ToV_vToF3 (v : Vn) : f3ToV (vToF3 v) = v := by
  cases v; simp [f3ToV, vToF3, toT3_ofT3]

def dotVn (a b : Vn) : T3 := t3Add (t3Add (t3Add (t3Add (t3Add (t3Add (t3Add (t3Add (t3Add (t3Add (t3Mul a.c0 b.c0) (t3Mul a.c1 b.c1)) (t3Mul a.c2 b.c2)) (t3Mul a.c3 b.c3)) (t3Mul a.c4 b.c4)) (t3Mul a.c5 b.c5)) (t3Mul a.c6 b.c6)) (t3Mul a.c7 b.c7)) (t3Mul a.c8 b.c8)) (t3Mul a.c9 b.c9)) (t3Mul a.c10 b.c10)

theorem toT3_dotF3_Vn (u p : Fin 11 → F3) : toT3 (dotF3 u p) = dotVn (f3ToV u) (f3ToV p) := by
  unfold dotF3 dotVn f3ToV
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  rw [toT3_sumF3, hfr]; simp only [sumT3, toT3_mul, t3Add_z_right, t3Add_assoc]

theorem dotF3_eq_zero_of_dotVn (u p : Fin 11 → F3) (h : dotVn (f3ToV u) (f3ToV p) = .z) : dotF3 u p = f3Zero :=
  f3_eq_zero_of_toT3_z _ ((toT3_dotF3_Vn u p).trans h)

def Q0 : Vn := ⟨.z, .z, .z, .z, .z, .o, .z, .z, .z, .z, .z⟩
def Q1 : Vn := ⟨.z, .z, .z, .z, .z, .o, .o, .o, .t, .t, .t⟩
def Q2 : Vn := ⟨.z, .z, .z, .z, .z, .o, .t, .o, .o, .t, .o⟩
def Q3 : Vn := ⟨.o, .z, .o, .z, .o, .z, .t, .z, .t, .z, .t⟩
def Q4 : Vn := ⟨.o, .o, .o, .t, .t, .t, .z, .z, .z, .z, .z⟩
def Q5 : Vn := ⟨.o, .t, .o, .o, .t, .o, .z, .z, .z, .z, .z⟩

def dotQ (v : Vn) : V6 :=
  ⟨v.c5,
   (t3Add v.c5 (t3Add v.c6 (t3Add v.c7 (t3Add (t3Neg v.c8) (t3Add (t3Neg v.c9) (t3Neg v.c10)))))),
   (t3Add v.c5 (t3Add (t3Neg v.c6) (t3Add v.c7 (t3Add v.c8 (t3Add (t3Neg v.c9) v.c10))))),
   (t3Add v.c0 (t3Add v.c2 (t3Add v.c4 (t3Add (t3Neg v.c6) (t3Add (t3Neg v.c8) (t3Neg v.c10)))))),
   (t3Add v.c0 (t3Add v.c1 (t3Add v.c2 (t3Add (t3Neg v.c3) (t3Add (t3Neg v.c4) (t3Neg v.c5)))))),
   (t3Add v.c0 (t3Add (t3Neg v.c1) (t3Add v.c2 (t3Add v.c3 (t3Add (t3Neg v.c4) v.c5)))))⟩

theorem dotQ_eq_dotVn (v : Vn) :
    dotQ v = ⟨dotVn v Q0, dotVn v Q1, dotVn v Q2, dotVn v Q3, dotVn v Q4, dotVn v Q5⟩ := by
  unfold dotQ dotVn Q0 Q1 Q2 Q3 Q4 Q5
  simp only [t3Mul_z_right, t3Mul_o_right, t3Add_z_left, t3Add_z_right, t3Add_assoc]
  have hneg : ∀ x : T3, t3Mul x .t = t3Neg x := by intro x; cases x <;> rfl
  simp only [hneg]

def genP6 : Gen3 → V6 → V6
  | .rev, y => ⟨y.y0, (t3Neg y.y4), y.y5, (t3Neg y.y3), (t3Neg y.y1), y.y2⟩
  | .sc2, y => ⟨(t3Neg y.y0), (t3Neg y.y2), (t3Neg y.y1), y.y3, y.y5, y.y4⟩
  | .sh1, y => ⟨y.y5, (t3Neg y.y2), (t3Neg y.y3), y.y1, (t3Neg y.y0), (t3Neg y.y4)⟩
  | .neg, y => ⟨(t3Neg y.y0), (t3Neg y.y1), (t3Neg y.y2), (t3Neg y.y3), (t3Neg y.y4), (t3Neg y.y5)⟩

def wordP6 : List Gen3 → V6 → V6
  | [], y => y
  | g :: gs, y => wordP6 gs (genP6 g y)

def qRowF3 (a : Fin 6) : Fin 11 → F3 := match a.val with
  | 0 => vToF3 Q0
  | 1 => vToF3 Q1
  | 2 => vToF3 Q2
  | 3 => vToF3 Q3
  | 4 => vToF3 Q4
  | 5 => vToF3 Q5
  | _ => fun _ => f3Zero

def genPF3 : Gen3 → Fin 6 → Fin 6 → F3
  | .rev, i, j => match i.val, j.val with
    | 0, 0 => f3One
    | 1, 4 => f3Two
    | 2, 5 => f3One
    | 3, 3 => f3Two
    | 4, 1 => f3Two
    | 5, 2 => f3One
    | _, _ => f3Zero
  | .sc2, i, j => match i.val, j.val with
    | 0, 0 => f3Two
    | 1, 2 => f3Two
    | 2, 1 => f3Two
    | 3, 3 => f3One
    | 4, 5 => f3One
    | 5, 4 => f3One
    | _, _ => f3Zero
  | .sh1, i, j => match i.val, j.val with
    | 0, 5 => f3One
    | 1, 2 => f3Two
    | 2, 3 => f3Two
    | 3, 1 => f3One
    | 4, 0 => f3Two
    | 5, 4 => f3Two
    | _, _ => f3Zero
  | .neg, i, j => match i.val, j.val with
    | 0, 0 => f3Two
    | 1, 1 => f3Two
    | 2, 2 => f3Two
    | 3, 3 => f3Two
    | 4, 4 => f3Two
    | 5, 5 => f3Two
    | _, _ => f3Zero

theorem genPF3_intertwine (g : Gen3) (a : Fin 6) (j : Fin 11) :
    applyGenP g (qRowF3 a) j = sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 g a b) (qRowF3 b j)) := by
  cases g
  · revert a j; decide
  · revert a j; decide
  · rcases a with ⟨val, hlt⟩
    have hcases : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ∀ j : Fin 11, applyGenP .sh1 (qRowF3 ⟨0, by decide⟩) j = sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 .sh1 ⟨0, by decide⟩ b) (qRowF3 b j))) j
    · exact (by decide : ∀ j : Fin 11, applyGenP .sh1 (qRowF3 ⟨1, by decide⟩) j = sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 .sh1 ⟨1, by decide⟩ b) (qRowF3 b j))) j
    · exact (by decide : ∀ j : Fin 11, applyGenP .sh1 (qRowF3 ⟨2, by decide⟩) j = sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 .sh1 ⟨2, by decide⟩ b) (qRowF3 b j))) j
    · exact (by decide : ∀ j : Fin 11, applyGenP .sh1 (qRowF3 ⟨3, by decide⟩) j = sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 .sh1 ⟨3, by decide⟩ b) (qRowF3 b j))) j
    · exact (by decide : ∀ j : Fin 11, applyGenP .sh1 (qRowF3 ⟨4, by decide⟩) j = sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 .sh1 ⟨4, by decide⟩ b) (qRowF3 b j))) j
    · exact (by decide : ∀ j : Fin 11, applyGenP .sh1 (qRowF3 ⟨5, by decide⟩) j = sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 .sh1 ⟨5, by decide⟩ b) (qRowF3 b j))) j
  · revert a j; decide

theorem dotF3_applyGenU_qRow (g : Gen3) (u : Fin 11 → F3) (a : Fin 6) :
    dotF3 (applyGenU g u) (qRowF3 a) = sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 g a b) (dotF3 u (qRowF3 b))) := by
  rw [dotF3_applyGenU]
  have hfun : applyGenP g (qRowF3 a) = fun j => sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 g a b) (qRowF3 b j)) :=
    funext (genPF3_intertwine g a)
  rw [hfun]; unfold dotF3
  have hs : ∀ j, f3Mul (u j) (sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 g a b) (qRowF3 b j))) =
      sumF3 (List.finRange 6) (fun b => f3Mul (genPF3 g a b) (f3Mul (u j) (qRowF3 b j))) := fun j => by
    rw [sumF3_mul_left]; apply sumF3_congr; intro b _; rw [← f3Mul_assoc, f3Mul_comm (u j), f3Mul_assoc]
  rw [sumF3_congr (fun j _ => hs j), sumF3_comm]
  apply sumF3_congr; intro b _; exact (sumF3_mul_left _ _ _).symm

theorem dotQ_applyGenU (g : Gen3) (u : Fin 11 → F3) :
    dotQ (f3ToV (applyGenU g u)) = genP6 g (dotQ (f3ToV u)) := by
  rw [dotQ_eq_dotVn, dotQ_eq_dotVn]
  have hq : ∀ (x : Fin 11 → F3) (a : Fin 6), dotVn (f3ToV x) (match a with | ⟨0,_⟩ => Q0 | ⟨1,_⟩ => Q1 | ⟨2,_⟩ => Q2 | ⟨3,_⟩ => Q3 | ⟨4,_⟩ => Q4 | ⟨5,_⟩ => Q5) = toT3 (dotF3 x (qRowF3 a)) := by
    intro x a; match a with
    | ⟨0, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
    | ⟨1, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
    | ⟨2, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
    | ⟨3, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
    | ⟨4, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
    | ⟨5, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
  have hfr6 : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  have hto0 : toT3 f3Zero = .z := rfl; have hto1 : toT3 f3One = .o := rfl; have hto2 : toT3 f3Two = .t := rfl
  cases g <;> (
    simp only [genP6, hq u ⟨0, by decide⟩, hq u ⟨1, by decide⟩, hq u ⟨2, by decide⟩, hq u ⟨3, by decide⟩, hq u ⟨4, by decide⟩, hq u ⟨5, by decide⟩,
      hq (applyGenU _ u) ⟨0, by decide⟩, hq (applyGenU _ u) ⟨1, by decide⟩, hq (applyGenU _ u) ⟨2, by decide⟩, hq (applyGenU _ u) ⟨3, by decide⟩, hq (applyGenU _ u) ⟨4, by decide⟩, hq (applyGenU _ u) ⟨5, by decide⟩,
      dotF3_applyGenU_qRow, toT3_sumF3, hfr6, sumT3, toT3_mul];
    dsimp only [genPF3];
    simp only [hto0, hto1, hto2, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right, t3Add_assoc])

theorem dotQ_applyWordU (gs : List Gen3) (u : Fin 11 → F3) :
    dotQ (f3ToV (applyWordU gs u)) = wordP6 gs (dotQ (f3ToV u)) := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih => simp only [applyWordU, wordP6, ih, dotQ_applyGenU]

def reconstruct (y : V6) (f0 f1 f2 f3 f4 : T3) : Vn :=
  ⟨(t3Add y.y1 (t3Add (t3Neg y.y2) (t3Add (t3Neg y.y3) (t3Add y.y4 (t3Add y.y5 (t3Add (t3Neg f0) (t3Add f2 f4))))))),
   (t3Add y.y0 (t3Add (t3Neg y.y4) (t3Add y.y5 f1))),
   f0,
   f1,
   (t3Add y.y1 (t3Add (t3Neg y.y2) (t3Add (t3Neg y.y3) (t3Add (t3Neg y.y4) (t3Add (t3Neg y.y5) (t3Add f2 f4)))))),
   y.y0,
   (t3Add (t3Neg y.y1) (t3Add y.y2 (t3Add f2 f4))),
   (t3Add (t3Neg y.y0) (t3Add (t3Neg y.y1) (t3Add (t3Neg y.y2) f3))),
   f2,
   f3,
   f4⟩

def recRF3 (i : Fin 11) (a : Fin 6) : F3 :=
  match i.val, a.val with
  | 0, 1 => f3One
  | 0, 2 => f3Two
  | 0, 3 => f3Two
  | 0, 4 => f3One
  | 0, 5 => f3One
  | 1, 0 => f3One
  | 1, 4 => f3Two
  | 1, 5 => f3One
  | 4, 1 => f3One
  | 4, 2 => f3Two
  | 4, 3 => f3Two
  | 4, 4 => f3Two
  | 4, 5 => f3Two
  | 5, 0 => f3One
  | 6, 1 => f3Two
  | 6, 2 => f3One
  | 7, 0 => f3Two
  | 7, 1 => f3Two
  | 7, 2 => f3Two
  | _, _ => f3Zero

def recKF3 (i : Fin 11) (b : Fin 5) : F3 :=
  match i.val, b.val with
  | 0, 0 => f3Two
  | 0, 2 => f3One
  | 0, 4 => f3One
  | 1, 1 => f3One
  | 2, 0 => f3One
  | 3, 1 => f3One
  | 4, 2 => f3One
  | 4, 4 => f3One
  | 6, 2 => f3One
  | 6, 4 => f3One
  | 7, 3 => f3One
  | 8, 2 => f3One
  | 9, 3 => f3One
  | 10, 4 => f3One
  | _, _ => f3Zero

def freeIdx (b : Fin 5) : Fin 11 := match b.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨8, by decide⟩
  | 3 => ⟨9, by decide⟩
  | 4 => ⟨10, by decide⟩
  | _ => ⟨0, by decide⟩

theorem rec_mat_id (i j : Fin 11) :
    f3Add (sumF3 (List.finRange 6) (fun a => f3Mul (recRF3 i a) (qRowF3 a j)))
          (sumF3 (List.finRange 5) (fun b => f3Mul (recKF3 i b) (if freeIdx b = j then f3One else f3Zero))) =
    if i = j then f3One else f3Zero := by revert i j; decide

theorem rec_vec_F3 (u : Fin 11 → F3) (i : Fin 11) :
    u i = f3Add (sumF3 (List.finRange 6) (fun a => f3Mul (recRF3 i a) (dotF3 u (qRowF3 a))))
                (sumF3 (List.finRange 5) (fun b => f3Mul (recKF3 i b) (u (freeIdx b)))) := by
  have h1 : sumF3 (List.finRange 6) (fun a => f3Mul (recRF3 i a) (dotF3 u (qRowF3 a))) =
      sumF3 (List.finRange 11) (fun j => f3Mul (sumF3 (List.finRange 6) (fun a => f3Mul (recRF3 i a) (qRowF3 a j))) (u j)) := by
    unfold dotF3
    have hs : ∀ a, f3Mul (recRF3 i a) (sumF3 (List.finRange 11) (fun j => f3Mul (u j) (qRowF3 a j))) =
        sumF3 (List.finRange 11) (fun j => f3Mul (f3Mul (recRF3 i a) (qRowF3 a j)) (u j)) := fun a => by
      rw [sumF3_mul_left]; apply sumF3_congr; intro j _; rw [f3Mul_comm (u j), ← f3Mul_assoc]
    rw [sumF3_congr (fun a _ => hs a), sumF3_comm]
    apply sumF3_congr; intro j _; exact (sumF3_mul_right _ _ _).symm
  have h2 : sumF3 (List.finRange 5) (fun b => f3Mul (recKF3 i b) (u (freeIdx b))) =
      sumF3 (List.finRange 11) (fun j => f3Mul (sumF3 (List.finRange 5) (fun b => f3Mul (recKF3 i b) (if freeIdx b = j then f3One else f3Zero))) (u j)) := by
    have hs : ∀ b, f3Mul (recKF3 i b) (u (freeIdx b)) =
        sumF3 (List.finRange 11) (fun j => f3Mul (f3Mul (recKF3 i b) (if freeIdx b = j then f3One else f3Zero)) (u j)) := fun b => by
      rw [sumF3_finRange_singleton (freeIdx b)]
      · simp [f3Mul_one_right]
      · intro j hne; simp [hne.symm, f3Mul_zero_right, f3Mul_zero_left]
    rw [sumF3_congr (fun b _ => hs b), sumF3_comm]
    apply sumF3_congr; intro j _; exact (sumF3_mul_right _ _ _).symm
  rw [h1, h2, ← sumF3_add]
  have hcomb : ∀ j : Fin 11, f3Add (f3Mul (sumF3 (List.finRange 6) (fun a => f3Mul (recRF3 i a) (qRowF3 a j))) (u j))
      (f3Mul (sumF3 (List.finRange 5) (fun b => f3Mul (recKF3 i b) (if freeIdx b = j then f3One else f3Zero))) (u j)) =
      f3Mul (if i = j then f3One else f3Zero) (u j) := fun j => by rw [← f3Mul_add_right, rec_mat_id]
  rw [sumF3_congr (fun j _ => hcomb j), sumF3_finRange_singleton i]
  · simp [f3Mul_one_left]
  · intro j hne; simp [hne.symm, f3Mul_zero_left]

theorem dotQ_coord (u : Fin 11 → F3) (a : Fin 6) : dotVn (f3ToV u) (match a with | ⟨0,_⟩ => Q0 | ⟨1,_⟩ => Q1 | ⟨2,_⟩ => Q2 | ⟨3,_⟩ => Q3 | ⟨4,_⟩ => Q4 | ⟨5,_⟩ => Q5) = toT3 (dotF3 u (qRowF3 a)) := by
  match a with
  | ⟨0, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
  | ⟨1, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
  | ⟨2, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
  | ⟨3, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
  | ⟨4, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
  | ⟨5, _⟩ => rw [toT3_dotF3_Vn]; simp [qRowF3, f3ToV_vToF3]
theorem reconstruct_c0 (u : Fin 11 → F3) :
    (reconstruct ⟨toT3 (dotF3 u (qRowF3 ⟨0, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨1, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨2, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨3, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨4, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨5, by decide⟩))⟩ (toT3 (u ⟨2, by decide⟩)) (toT3 (u ⟨3, by decide⟩)) (toT3 (u ⟨8, by decide⟩)) (toT3 (u ⟨9, by decide⟩)) (toT3 (u ⟨10, by decide⟩))).c0 = toT3 (u ⟨0, by decide⟩) := by
  have hfr6 : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide
  have hfrF : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  have hto0 : toT3 f3Zero = .z := rfl; have hto1 : toT3 f3One = .o := rfl; have hto2 : toT3 f3Two = .t := rfl
  rw [congrArg toT3 (rec_vec_F3 u ⟨0, by decide⟩)]
  simp only [reconstruct, toT3_add, toT3_sumF3, hfr6, hfrF, sumT3, toT3_mul]
  dsimp only [recRF3, recKF3, freeIdx]
  simp only [hto0, hto1, hto2, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right, t3Add_assoc]
theorem reconstruct_c1 (u : Fin 11 → F3) :
    (reconstruct ⟨toT3 (dotF3 u (qRowF3 ⟨0, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨1, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨2, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨3, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨4, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨5, by decide⟩))⟩ (toT3 (u ⟨2, by decide⟩)) (toT3 (u ⟨3, by decide⟩)) (toT3 (u ⟨8, by decide⟩)) (toT3 (u ⟨9, by decide⟩)) (toT3 (u ⟨10, by decide⟩))).c1 = toT3 (u ⟨1, by decide⟩) := by
  have hfr6 : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide
  have hfrF : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  have hto0 : toT3 f3Zero = .z := rfl; have hto1 : toT3 f3One = .o := rfl; have hto2 : toT3 f3Two = .t := rfl
  rw [congrArg toT3 (rec_vec_F3 u ⟨1, by decide⟩)]
  simp only [reconstruct, toT3_add, toT3_sumF3, hfr6, hfrF, sumT3, toT3_mul]
  dsimp only [recRF3, recKF3, freeIdx]
  simp only [hto0, hto1, hto2, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right, t3Add_assoc]
theorem reconstruct_c4 (u : Fin 11 → F3) :
    (reconstruct ⟨toT3 (dotF3 u (qRowF3 ⟨0, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨1, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨2, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨3, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨4, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨5, by decide⟩))⟩ (toT3 (u ⟨2, by decide⟩)) (toT3 (u ⟨3, by decide⟩)) (toT3 (u ⟨8, by decide⟩)) (toT3 (u ⟨9, by decide⟩)) (toT3 (u ⟨10, by decide⟩))).c4 = toT3 (u ⟨4, by decide⟩) := by
  have hfr6 : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide
  have hfrF : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  have hto0 : toT3 f3Zero = .z := rfl; have hto1 : toT3 f3One = .o := rfl; have hto2 : toT3 f3Two = .t := rfl
  rw [congrArg toT3 (rec_vec_F3 u ⟨4, by decide⟩)]
  simp only [reconstruct, toT3_add, toT3_sumF3, hfr6, hfrF, sumT3, toT3_mul]
  dsimp only [recRF3, recKF3, freeIdx]
  simp only [hto0, hto1, hto2, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right, t3Add_assoc]
theorem reconstruct_c5 (u : Fin 11 → F3) :
    (reconstruct ⟨toT3 (dotF3 u (qRowF3 ⟨0, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨1, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨2, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨3, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨4, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨5, by decide⟩))⟩ (toT3 (u ⟨2, by decide⟩)) (toT3 (u ⟨3, by decide⟩)) (toT3 (u ⟨8, by decide⟩)) (toT3 (u ⟨9, by decide⟩)) (toT3 (u ⟨10, by decide⟩))).c5 = toT3 (u ⟨5, by decide⟩) := by
  have hfr6 : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide
  have hfrF : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  have hto0 : toT3 f3Zero = .z := rfl; have hto1 : toT3 f3One = .o := rfl; have hto2 : toT3 f3Two = .t := rfl
  rw [congrArg toT3 (rec_vec_F3 u ⟨5, by decide⟩)]
  simp only [reconstruct, toT3_add, toT3_sumF3, hfr6, hfrF, sumT3, toT3_mul]
  dsimp only [recRF3, recKF3, freeIdx]
  simp only [hto0, hto1, hto2, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right, t3Add_assoc]
theorem reconstruct_c6 (u : Fin 11 → F3) :
    (reconstruct ⟨toT3 (dotF3 u (qRowF3 ⟨0, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨1, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨2, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨3, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨4, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨5, by decide⟩))⟩ (toT3 (u ⟨2, by decide⟩)) (toT3 (u ⟨3, by decide⟩)) (toT3 (u ⟨8, by decide⟩)) (toT3 (u ⟨9, by decide⟩)) (toT3 (u ⟨10, by decide⟩))).c6 = toT3 (u ⟨6, by decide⟩) := by
  have hfr6 : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide
  have hfrF : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  have hto0 : toT3 f3Zero = .z := rfl; have hto1 : toT3 f3One = .o := rfl; have hto2 : toT3 f3Two = .t := rfl
  rw [congrArg toT3 (rec_vec_F3 u ⟨6, by decide⟩)]
  simp only [reconstruct, toT3_add, toT3_sumF3, hfr6, hfrF, sumT3, toT3_mul]
  dsimp only [recRF3, recKF3, freeIdx]
  simp only [hto0, hto1, hto2, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right, t3Add_assoc]
theorem reconstruct_c7 (u : Fin 11 → F3) :
    (reconstruct ⟨toT3 (dotF3 u (qRowF3 ⟨0, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨1, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨2, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨3, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨4, by decide⟩)), toT3 (dotF3 u (qRowF3 ⟨5, by decide⟩))⟩ (toT3 (u ⟨2, by decide⟩)) (toT3 (u ⟨3, by decide⟩)) (toT3 (u ⟨8, by decide⟩)) (toT3 (u ⟨9, by decide⟩)) (toT3 (u ⟨10, by decide⟩))).c7 = toT3 (u ⟨7, by decide⟩) := by
  have hfr6 : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide
  have hfrF : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  have hto0 : toT3 f3Zero = .z := rfl; have hto1 : toT3 f3One = .o := rfl; have hto2 : toT3 f3Two = .t := rfl
  rw [congrArg toT3 (rec_vec_F3 u ⟨7, by decide⟩)]
  simp only [reconstruct, toT3_add, toT3_sumF3, hfr6, hfrF, sumT3, toT3_mul]
  dsimp only [recRF3, recKF3, freeIdx]
  simp only [hto0, hto1, hto2, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right, t3Add_assoc]
theorem reconstruct_eq (u : Fin 11 → F3) :
    reconstruct (dotQ (f3ToV u)) (toT3 (u ⟨2, by decide⟩)) (toT3 (u ⟨3, by decide⟩)) (toT3 (u ⟨8, by decide⟩)) (toT3 (u ⟨9, by decide⟩)) (toT3 (u ⟨10, by decide⟩)) = f3ToV u := by
  rw [dotQ_eq_dotVn]
  simp only [dotQ_coord u ⟨0, by decide⟩, dotQ_coord u ⟨1, by decide⟩, dotQ_coord u ⟨2, by decide⟩, dotQ_coord u ⟨3, by decide⟩, dotQ_coord u ⟨4, by decide⟩, dotQ_coord u ⟨5, by decide⟩]
  have hmk : ∀ a b : Vn, a.c0 = b.c0 → a.c1 = b.c1 → a.c2 = b.c2 → a.c3 = b.c3 → a.c4 = b.c4 → a.c5 = b.c5 → a.c6 = b.c6 → a.c7 = b.c7 → a.c8 = b.c8 → a.c9 = b.c9 → a.c10 = b.c10 → a = b := by intro a b; cases a; cases b; intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; simp_all
  apply hmk
  · exact reconstruct_c0 u
  · exact reconstruct_c1 u
  · rfl
  · rfl
  · exact reconstruct_c4 u
  · exact reconstruct_c5 u
  · exact reconstruct_c6 u
  · exact reconstruct_c7 u
  · rfl
  · rfl
  · rfl

def baseWit (b : Fin 16) : Vn × Vn × Vn := match b.val with
  | 0 => (⟨.o, .z, .t, .z, .t, .z, .t, .t, .z, .o, .o⟩, ⟨.z, .z, .o, .o, .o, .o, .z, .z, .o, .o, .z⟩, ⟨.z, .z, .o, .o, .t, .t, .o, .o, .t, .t, .z⟩)
  | 1 => (⟨.t, .o, .z, .t, .t, .z, .o, .z, .z, .t, .o⟩, ⟨.z, .t, .z, .o, .z, .t, .z, .o, .z, .z, .z⟩, ⟨.z, .t, .z, .t, .o, .o, .z, .t, .t, .t, .z⟩)
  | 2 => (⟨.t, .o, .o, .z, .z, .t, .z, .t, .t, .z, .o⟩, ⟨.z, .t, .z, .z, .z, .o, .t, .t, .o, .o, .z⟩, ⟨.z, .t, .z, .o, .o, .t, .z, .t, .t, .t, .z⟩)
  | 3 => (⟨.o, .o, .z, .t, .t, .z, .o, .z, .o, .t, .o⟩, ⟨.z, .z, .z, .z, .o, .z, .z, .t, .t, .o, .z⟩, ⟨.z, .z, .o, .z, .o, .o, .t, .o, .t, .o, .z⟩)
  | 4 => (⟨.t, .o, .t, .o, .o, .o, .t, .t, .o, .t, .o⟩, ⟨.z, .z, .o, .t, .o, .z, .z, .o, .o, .z, .z⟩, ⟨.z, .z, .o, .z, .o, .o, .t, .z, .t, .t, .z⟩)
  | 5 => (⟨.o, .t, .t, .t, .o, .t, .o, .t, .t, .o, .o⟩, ⟨.z, .o, .o, .z, .t, .z, .t, .z, .o, .t, .z⟩, ⟨.z, .o, .t, .t, .o, .z, .t, .o, .o, .t, .z⟩)
  | 6 => (⟨.t, .o, .z, .o, .o, .t, .z, .z, .t, .o, .o⟩, ⟨.z, .z, .z, .t, .o, .t, .z, .t, .t, .z, .z⟩, ⟨.z, .z, .o, .t, .t, .t, .t, .z, .o, .t, .z⟩)
  | 7 => (⟨.o, .t, .o, .o, .t, .o, .o, .o, .o, .o, .o⟩, ⟨.z, .o, .t, .z, .t, .z, .o, .z, .o, .t, .z⟩, ⟨.z, .o, .z, .z, .o, .z, .t, .z, .z, .t, .z⟩)
  | 8 => (⟨.o, .o, .o, .z, .z, .z, .t, .o, .t, .o, .o⟩, ⟨.z, .t, .z, .z, .t, .z, .t, .z, .t, .o, .z⟩, ⟨.z, .t, .z, .o, .z, .o, .z, .t, .z, .z, .z⟩)
  | 9 => (⟨.o, .z, .o, .z, .o, .t, .z, .o, .t, .o, .o⟩, ⟨.z, .z, .t, .t, .o, .t, .t, .z, .o, .t, .z⟩, ⟨.z, .o, .t, .t, .o, .t, .t, .z, .o, .o, .z⟩)
  | 10 => (⟨.t, .t, .o, .z, .t, .z, .z, .z, .z, .z, .o⟩, ⟨.z, .o, .z, .z, .o, .z, .o, .t, .o, .z, .z⟩, ⟨.z, .o, .z, .o, .o, .o, .z, .t, .t, .o, .z⟩)
  | 11 => (⟨.t, .z, .z, .t, .o, .z, .t, .t, .t, .t, .o⟩, ⟨.z, .z, .z, .z, .t, .t, .o, .z, .z, .o, .z⟩, ⟨.z, .z, .o, .z, .t, .t, .o, .z, .t, .o, .z⟩)
  | 12 => (⟨.o, .z, .o, .t, .t, .t, .t, .t, .o, .z, .o⟩, ⟨.z, .z, .t, .o, .z, .o, .o, .t, .z, .t, .z⟩, ⟨.z, .z, .t, .t, .o, .t, .t, .o, .o, .o, .z⟩)
  | 13 => (⟨.o, .z, .o, .o, .o, .o, .t, .t, .o, .t, .o⟩, ⟨.z, .z, .t, .t, .z, .t, .o, .o, .z, .o, .z⟩, ⟨.z, .z, .t, .z, .z, .z, .o, .z, .z, .z, .z⟩)
  | 14 => (⟨.t, .t, .t, .o, .o, .z, .t, .z, .o, .o, .o⟩, ⟨.z, .z, .o, .t, .z, .z, .t, .z, .z, .o, .z⟩, ⟨.z, .z, .o, .z, .t, .o, .t, .o, .o, .o, .z⟩)
  | 15 => (⟨.t, .t, .z, .o, .o, .t, .t, .t, .t, .t, .o⟩, ⟨.z, .z, .z, .t, .z, .o, .z, .t, .z, .o, .z⟩, ⟨.z, .z, .o, .t, .z, .z, .t, .z, .z, .o, .z⟩)
  | _ => (⟨.o, .z, .t, .z, .t, .z, .t, .t, .z, .o, .o⟩, ⟨.z, .z, .o, .o, .o, .o, .z, .z, .o, .o, .z⟩, ⟨.z, .z, .o, .o, .t, .t, .o, .o, .t, .t, .z⟩)

theorem hcheck_s_irred : ∀ s < 21, 11 ≤ s →
    let k := 2 * 11 - 1 - s
    1 ≤ k ∧ ((26 - s < (11 - 1) + k - 1) ∨ (2 * (26 - s) * 3 ^ k < 3 * (11 - 1) * (3 ^ k - 1))) := by
  intro s hs hge; dsimp only
  have hcases : s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem irred_active_of_v (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (a : List T3)
    (ha : irredT3 a 10 = true) (pv : Fin 11 → F3)
    (hpv : pv = polyToVec 11 (fromBigEnd a)) :
    21 ≤ (activeF3 u pv).length := by
  rw [hpv]
  have his : isIrred3 (fromBigEnd a) 10 = true :=
    irredT3_to_isIrred3 (fromBigEnd a) 10 (by decide) (by rw [toBigEnd_fromBigEnd]; exact ha)
  exact F3_Pn_irred_active_ge (n := 11) (r := 26) (s_irred := 21) (by decide) hcheck_s_irred h (fromBigEnd a) his

theorem baseWit_kill_0 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨0, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨0, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨0, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨0, by decide⟩).1) (vToF3 (baseWit ⟨0, by decide⟩).2.1) (vToF3 (baseWit ⟨0, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .o, .z, .t, .t, .z, .t, .z, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .t, .t, .o, .z, .o, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .t, .t, .t, .o, .t, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .z, .z, .t, .o, .o, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .o, .o, .o, .z, .t, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .z, .z, .z, .t, .t, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .z, .z, .o, .z, .z, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .o, .o, .t, .o, .z, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .o, .o, .z, .t, .o, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_1 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨1, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨1, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨1, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨1, by decide⟩).1) (vToF3 (baseWit ⟨1, by decide⟩).2.1) (vToF3 (baseWit ⟨1, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .t, .z, .z, .o, .z, .t, .t, .z, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .z, .o, .o, .t, .t, .z, .z, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .z, .t, .o, .o, .t, .o, .z, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .t, .o, .o, .z, .o, .z, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .o, .o, .t, .o, .z, .z, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .z, .o, .z, .z, .t, .z, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .o, .o, .t, .z, .z, .z, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .t, .o, .o, .o, .o, .z, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .z, .o, .z, .o, .t, .z, .z, .t] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_2 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨2, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨2, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨2, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨2, by decide⟩).1) (vToF3 (baseWit ⟨2, by decide⟩).2.1) (vToF3 (baseWit ⟨2, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .z, .t, .t, .z, .t, .z, .z, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .o, .t, .z, .z, .z, .o, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .z, .o, .o, .z, .z, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .o, .z, .o, .o, .o, .o, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .z, .z, .z, .t, .t, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .z, .t, .t, .o, .o, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .t, .o, .z, .o, .o, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .t, .t, .o, .t, .t, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .o, .o, .t, .t, .t, .o, .z, .t] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_3 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨3, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨3, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨3, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨3, by decide⟩).1) (vToF3 (baseWit ⟨3, by decide⟩).2.1) (vToF3 (baseWit ⟨3, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .t, .o, .z, .o, .z, .t, .t, .z, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .t, .o, .z, .z, .t, .z, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .o, .o, .z, .o, .t, .z, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .o, .z, .o, .z, .t, .o, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .t, .t, .t, .o, .t, .t, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .z, .z, .o, .o, .t, .o, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .t, .z, .o, .t, .t, .o, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .o, .t, .t, .t, .t, .t, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .z, .t, .t, .z, .t, .t, .o, .o] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_4 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨4, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨4, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨4, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨4, by decide⟩).1) (vToF3 (baseWit ⟨4, by decide⟩).2.1) (vToF3 (baseWit ⟨4, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .t, .o, .t, .t, .o, .o, .o, .t, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .t, .z, .t, .o, .t, .z, .z, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .z, .o, .t, .o, .z, .t, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .t, .o, .t, .t, .o, .z, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .t, .z, .z, .z, .o, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .o, .z, .o, .t, .z, .z, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .o, .o, .t, .o, .t, .t, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .z, .z, .z, .o, .z, .t, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .o, .z, .z, .t, .t, .z, .o, .t] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_5 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨5, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨5, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨5, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨5, by decide⟩).1) (vToF3 (baseWit ⟨5, by decide⟩).2.1) (vToF3 (baseWit ⟨5, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .o, .t, .t, .o, .t, .o, .t, .t, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .t, .z, .t, .z, .t, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .t, .t, .t, .t, .t, .o, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .z, .z, .t, .t, .o, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .o, .t, .t, .z, .z, .z, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .z, .t, .t, .o, .o, .t, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .z, .o, .t, .z, .o, .z, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .o, .o, .t, .t, .z, .o, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .o, .z, .t, .o, .z, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_6 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨6, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨6, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨6, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨6, by decide⟩).1) (vToF3 (baseWit ⟨6, by decide⟩).2.1) (vToF3 (baseWit ⟨6, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .o, .t, .z, .z, .t, .o, .o, .z, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .o, .t, .z, .o, .t, .z, .z, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .o, .z, .z, .z, .t, .z, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .z, .t, .o, .z, .z, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .z, .o, .z, .t, .t, .t, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .t, .t, .z, .o, .t, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .o, .t, .t, .t, .o, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .z, .t, .o, .t, .z, .o, .t, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .t, .o, .o, .o, .o, .z, .t, .o, .t] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_7 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨7, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨7, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨7, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨7, by decide⟩).1) (vToF3 (baseWit ⟨7, by decide⟩).2.1) (vToF3 (baseWit ⟨7, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .o, .o, .o, .o, .o, .t, .o, .o, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .o, .t, .o, .o, .o, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .z, .o, .z, .o, .z, .o, .t, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .o, .z, .o, .z, .o, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .o, .t, .o, .o, .o, .o, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .t, .o, .o, .o, .t, .o, .z, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .o, .t, .o, .o, .o, .t, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .o, .z, .o, .z, .o, .z, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .o, .o, .o, .t, .o, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_8 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨8, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨8, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨8, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨8, by decide⟩).1) (vToF3 (baseWit ⟨8, by decide⟩).2.1) (vToF3 (baseWit ⟨8, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .o, .t, .o, .t, .z, .z, .z, .o, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .o, .o, .z, .t, .z, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .o, .z, .z, .o, .z, .o, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .z, .t, .o, .z, .o, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .t, .t, .t, .z, .t, .o, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .z, .o, .o, .t, .o, .o, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .z, .z, .o, .o, .o, .o, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .t, .o, .t, .t, .t, .o, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .t, .z, .t, .o, .t, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_9 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨9, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨9, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨9, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨9, by decide⟩).1) (vToF3 (baseWit ⟨9, by decide⟩).2.1) (vToF3 (baseWit ⟨9, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .o, .t, .o, .z, .t, .o, .z, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .o, .t, .o, .t, .t, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .o, .o, .z, .z, .o, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .z, .o, .t, .o, .t, .t, .z, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .o, .o, .z, .z, .o, .t, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .o, .o, .o, .z, .z, .o, .t, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .o, .z, .t, .o, .z, .o, .o, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .t, .o, .z, .t, .o, .z, .o, .t, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .o, .t, .o, .t, .t, .z, .t, .o] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_10 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨10, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨10, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨10, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨10, by decide⟩).1) (vToF3 (baseWit ⟨10, by decide⟩).2.1) (vToF3 (baseWit ⟨10, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .z, .z, .z, .z, .z, .t, .z, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .t, .o, .z, .z, .z, .o, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .o, .t, .z, .o, .z, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .t, .z, .o, .z, .o, .o, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .o, .z, .t, .o, .t, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .o, .o, .o, .o, .o, .o, .o, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .o, .z, .t, .o, .t, .o, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .t, .z, .o, .t, .t, .t, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .z, .t, .t, .t, .z, .t, .o, .z, .t] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_11 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨11, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨11, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨11, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨11, by decide⟩).1) (vToF3 (baseWit ⟨11, by decide⟩).2.1) (vToF3 (baseWit ⟨11, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .t, .t, .t, .t, .z, .o, .t, .z, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .t, .z, .t, .z, .t, .z, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .t, .o, .o, .t, .t, .z, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .t, .z, .t, .z, .t, .o, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .t, .o, .o, .t, .t, .t, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .o, .t, .o, .o, .t, .t, .o, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .t, .t, .z, .o, .t, .o, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .z, .t, .t, .z, .o, .t, .t, .z, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .t, .z, .t, .z, .t, .t, .z, .t] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_12 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨12, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨12, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨12, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨12, by decide⟩).1) (vToF3 (baseWit ⟨12, by decide⟩).2.1) (vToF3 (baseWit ⟨12, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .z, .o, .t, .t, .t, .t, .t, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .o, .z, .z, .t, .z, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .o, .z, .o, .o, .t, .o, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .z, .o, .o, .z, .o, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .z, .o, .z, .z, .o, .z, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .t, .t, .t, .z, .t, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .t, .o, .z, .z, .z, .z, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .z, .o, .o, .o, .o, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .t, .t, .t, .o, .t, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_13 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨13, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨13, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨13, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨13, by decide⟩).1) (vToF3 (baseWit ⟨13, by decide⟩).2.1) (vToF3 (baseWit ⟨13, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .t, .o, .t, .t, .o, .o, .o, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .z, .z, .z, .o, .z, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .o, .o, .o, .t, .o, .t, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .t, .z, .o, .o, .o, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .t, .o, .o, .o, .o, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .z, .o, .z, .o, .z, .t, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .o, .o, .t, .t, .o, .t, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .z, .t, .z, .o, .z, .o, .z, .o] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .o, .o, .z, .t, .o, .t, .z, .z, .o] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_14 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨14, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨14, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨14, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨14, by decide⟩).1) (vToF3 (baseWit ⟨14, by decide⟩).2.1) (vToF3 (baseWit ⟨14, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .o, .o, .z, .t, .z, .o, .o, .t, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .o, .z, .o, .z, .o, .z, .z, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .o, .z, .z, .z, .o, .t, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .t, .o, .o, .o, .z, .o, .z, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .z, .t, .z, .t, .t, .o, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .o, .z, .o, .z, .z, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .o, .t, .o, .z, .t, .t, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .z, .t, .t, .t, .t, .z, .t, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .z, .t, .o, .t, .t, .t, .z, .t, .t] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill_15 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit ⟨15, by decide⟩).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit ⟨15, by decide⟩).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit ⟨15, by decide⟩).2.2) = f3Zero) : False :=
  F3_Pn_3d_kirred_kill (vToF3 (baseWit ⟨15, by decide⟩).1) (vToF3 (baseWit ⟨15, by decide⟩).2.1) (vToF3 (baseWit ⟨15, by decide⟩).2.2)
    21 21 21 21 21 21 21 21 21 11 11 11 11
    (irred_active_of_v u v w h [.o, .t, .t, .t, .t, .t, .o, .o, .z, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .o, .t, .z, .o, .z, .z, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .z, .t, .o, .o, .t, .z, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .t, .o, .t, .o, .z, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .t, .z, .t, .o, .t, .t, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .o, .t, .o, .o, .z, .o, .t, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .t, .z, .o, .o, .o, .o, .o, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .t, .t, .o, .z, .z, .o, .o, .t, .t, .t] rfl _ (by funext i; revert i; decide))
    (irred_active_of_v u v w h [.o, .z, .t, .z, .z, .o, .o, .z, .t, .t, .t] rfl _ (by funext i; revert i; decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (F3P6Kernel.poly_slice_rank_ge_F3 h _ (by decide))
    (by decide) t0 hp hd1 hd2
theorem baseWit_kill (b : Fin 16)
    (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26)
    (hp : dotF3 (u t0) (vToF3 (baseWit b).1) = f3Zero)
    (hd1 : dotF3 (u t0) (vToF3 (baseWit b).2.1) = f3Zero)
    (hd2 : dotF3 (u t0) (vToF3 (baseWit b).2.2) = f3Zero) : False := by
  rcases b with ⟨val, hlt⟩
  have hcases : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 ∨ val = 11 ∨ val = 12 ∨ val = 13 ∨ val = 14 ∨ val = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact baseWit_kill_0 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_1 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_2 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_3 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_4 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_5 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_6 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_7 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_8 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_9 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_10 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_11 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_12 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_13 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_14 u v w h t0 hp hd1 hd2
  · exact baseWit_kill_15 u v w h t0 hp hd1 hd2

structure WitData where
  wg : List Gen3
  b : Fin 16
  p : Vn
  d1 : Vn
  d2 : Vn

inductive WTree where
  | leaf (wd : WitData)
  | node (c0 c1 c2 : WTree)

def wtreeLookup : WTree → List T3 → WitData
  | .leaf wd, _ => wd
  | .node c0 c1 c2, tc :: ts => match tc with | .z => wtreeLookup c0 ts | .o => wtreeLookup c1 ts | .t => wtreeLookup c2 ts
  | .node c0 _ _, [] => wtreeLookup c0 []

def wtreeAll (P : WitData → Bool) : WTree → Bool
  | .leaf wd => P wd
  | .node c0 c1 c2 => wtreeAll P c0 && wtreeAll P c1 && wtreeAll P c2

theorem wtreeLookup_spec (P : WitData → Bool) : ∀ (tr : WTree) (path : List T3), wtreeAll P tr = true → P (wtreeLookup tr path) = true
  | .leaf wd, _, h => h
  | .node c0 c1 c2, tc :: ts, h => by
    simp only [wtreeAll, Bool.and_eq_true] at h
    cases tc with
    | z => exact wtreeLookup_spec P c0 ts h.1.1
    | o => exact wtreeLookup_spec P c1 ts h.1.2
    | t => exact wtreeLookup_spec P c2 ts h.2
  | .node c0 _ _, [], h => by
    simp only [wtreeAll, Bool.and_eq_true] at h
    exact wtreeLookup_spec P c0 [] h.1.1

def witTree : WTree := (.node (.node (.node (.node (.node (.leaf ⟨[], ⟨0, by decide⟩, ⟨.o, .z, .t, .z, .t, .z, .t, .t, .z, .o, .o⟩, ⟨.z, .z, .o, .o, .o, .o, .z, .z, .o, .o, .z⟩, ⟨.z, .z, .o, .o, .t, .t, .o, .o, .t, .t, .z⟩⟩) (.leaf ⟨[.sh1], ⟨4, by decide⟩, ⟨.o, .o, .o, .o, .t, .z, .t, .o, .o, .z, .o⟩, ⟨.z, .z, .t, .o, .o, .t, .t, .z, .o, .z, .z⟩, ⟨.z, .z, .o, .o, .t, .t, .o, .o, .t, .t, .z⟩⟩) (.leaf ⟨[], ⟨0, by decide⟩, ⟨.o, .z, .t, .z, .t, .z, .t, .t, .z, .o, .o⟩, ⟨.z, .z, .o, .o, .o, .o, .z, .z, .o, .o, .z⟩, ⟨.z, .z, .o, .o, .t, .t, .o, .o, .t, .t, .z⟩⟩)) (.node (.leaf ⟨[.rev], ⟨3, by decide⟩, ⟨.o, .t, .o, .z, .o, .z, .t, .t, .z, .o, .o⟩, ⟨.z, .o, .t, .t, .z, .z, .o, .z, .z, .z, .z⟩, ⟨.z, .o, .t, .o, .t, .o, .o, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.sc2], ⟨0, by decide⟩, ⟨.o, .z, .t, .z, .t, .z, .t, .o, .z, .t, .o⟩, ⟨.z, .z, .o, .t, .o, .t, .z, .z, .o, .t, .z⟩, ⟨.z, .z, .o, .t, .t, .o, .o, .t, .t, .o, .z⟩⟩) (.leaf ⟨[.rev], ⟨3, by decide⟩, ⟨.o, .t, .o, .z, .o, .z, .t, .t, .z, .o, .o⟩, ⟨.z, .o, .t, .t, .z, .z, .o, .z, .z, .z, .z⟩, ⟨.z, .o, .t, .o, .t, .o, .o, .z, .o, .z, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .sc2], ⟨2, by decide⟩, ⟨.o, .z, .o, .o, .z, .t, .z, .t, .t, .o, .o⟩, ⟨.z, .t, .z, .o, .o, .o, .o, .z, .o, .t, .z⟩, ⟨.z, .z, .z, .o, .o, .t, .z, .t, .t, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨7, by decide⟩, ⟨.o, .o, .z, .o, .t, .z, .t, .o, .o, .z, .o⟩, ⟨.z, .z, .z, .z, .z, .t, .z, .z, .z, .o, .z⟩, ⟨.z, .t, .z, .t, .z, .z, .z, .t, .z, .z, .z⟩⟩) (.leaf ⟨[.sh1, .sc2], ⟨2, by decide⟩, ⟨.o, .z, .o, .o, .z, .t, .z, .t, .t, .o, .o⟩, ⟨.z, .t, .z, .o, .o, .o, .o, .z, .o, .t, .z⟩, ⟨.z, .z, .z, .o, .o, .t, .z, .t, .t, .o, .z⟩⟩))) (.node (.node (.leaf ⟨[.sc2], ⟨3, by decide⟩, ⟨.o, .t, .z, .o, .t, .z, .o, .z, .o, .o, .o⟩, ⟨.z, .z, .z, .z, .o, .z, .z, .o, .t, .t, .z⟩, ⟨.z, .z, .o, .z, .o, .t, .t, .t, .t, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2], ⟨14, by decide⟩, ⟨.o, .t, .o, .z, .t, .z, .o, .t, .t, .o, .t⟩, ⟨.z, .t, .z, .z, .t, .z, .z, .o, .o, .z, .z⟩, ⟨.z, .t, .o, .t, .t, .t, .t, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.sc2], ⟨3, by decide⟩, ⟨.o, .t, .z, .o, .t, .z, .o, .z, .o, .o, .o⟩, ⟨.z, .z, .z, .z, .o, .z, .z, .o, .t, .t, .z⟩, ⟨.z, .z, .o, .z, .o, .t, .t, .t, .t, .t, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .rev], ⟨3, by decide⟩, ⟨.t, .t, .o, .z, .t, .z, .o, .t, .z, .t, .o⟩, ⟨.z, .t, .t, .o, .z, .z, .o, .z, .z, .z, .z⟩, ⟨.z, .t, .o, .t, .t, .z, .t, .t, .o, .z, .z⟩⟩) (.leaf ⟨[], ⟨3, by decide⟩, ⟨.o, .o, .z, .t, .t, .z, .o, .z, .o, .t, .o⟩, ⟨.z, .z, .z, .z, .o, .z, .z, .t, .t, .o, .z⟩, ⟨.z, .z, .o, .z, .o, .o, .t, .o, .t, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev], ⟨3, by decide⟩, ⟨.t, .t, .o, .z, .t, .z, .o, .t, .z, .t, .o⟩, ⟨.z, .t, .t, .o, .z, .z, .o, .z, .z, .z, .z⟩, ⟨.z, .t, .o, .t, .t, .z, .t, .t, .o, .z, .z⟩⟩)) (.node (.leaf ⟨[.rev], ⟨14, by decide⟩, ⟨.o, .o, .o, .z, .t, .z, .o, .o, .t, .t, .t⟩, ⟨.z, .o, .z, .z, .t, .z, .z, .t, .o, .z, .z⟩, ⟨.z, .o, .o, .o, .t, .o, .t, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.sc2, .sh1, .rev], ⟨3, by decide⟩, ⟨.t, .o, .o, .z, .t, .z, .o, .o, .z, .o, .o⟩, ⟨.z, .o, .t, .t, .z, .z, .o, .z, .z, .z, .z⟩, ⟨.z, .o, .o, .o, .t, .z, .t, .o, .o, .z, .z⟩⟩) (.leaf ⟨[.rev], ⟨14, by decide⟩, ⟨.o, .o, .o, .z, .t, .z, .o, .o, .t, .t, .t⟩, ⟨.z, .o, .z, .z, .t, .z, .z, .t, .o, .z, .z⟩, ⟨.z, .o, .o, .o, .t, .o, .t, .z, .o, .z, .z⟩⟩))) (.node (.node (.leaf ⟨[.rev, .sc2], ⟨0, by decide⟩, ⟨.o, .t, .z, .o, .t, .z, .t, .z, .t, .z, .o⟩, ⟨.z, .t, .o, .z, .z, .t, .o, .t, .o, .z, .z⟩, ⟨.z, .o, .t, .t, .o, .o, .t, .t, .o, .z, .z⟩⟩) (.leaf ⟨[.rev], ⟨0, by decide⟩, ⟨.o, .o, .z, .t, .t, .z, .t, .z, .t, .z, .o⟩, ⟨.z, .o, .o, .z, .z, .o, .o, .o, .o, .z, .z⟩, ⟨.z, .t, .t, .o, .o, .t, .t, .o, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sc2], ⟨0, by decide⟩, ⟨.o, .t, .z, .o, .t, .z, .t, .z, .t, .z, .o⟩, ⟨.z, .t, .o, .z, .z, .t, .o, .t, .o, .z, .z⟩, ⟨.z, .o, .t, .t, .o, .o, .t, .t, .o, .z, .z⟩⟩)) (.node (.leaf ⟨[.sc2], ⟨2, by decide⟩, ⟨.t, .t, .o, .z, .z, .o, .z, .o, .t, .z, .o⟩, ⟨.z, .o, .z, .z, .z, .t, .t, .o, .o, .t, .z⟩, ⟨.z, .o, .z, .t, .o, .o, .z, .o, .t, .o, .z⟩⟩) (.leaf ⟨[], ⟨2, by decide⟩, ⟨.t, .o, .o, .z, .z, .t, .z, .t, .t, .z, .o⟩, ⟨.z, .t, .z, .z, .z, .o, .t, .t, .o, .o, .z⟩, ⟨.z, .t, .z, .o, .o, .t, .z, .t, .t, .t, .z⟩⟩) (.leaf ⟨[.sc2], ⟨2, by decide⟩, ⟨.t, .t, .o, .z, .z, .o, .z, .o, .t, .z, .o⟩, ⟨.z, .o, .z, .z, .z, .t, .t, .o, .o, .t, .z⟩, ⟨.z, .o, .z, .t, .o, .o, .z, .o, .t, .o, .z⟩⟩)) (.node (.leaf ⟨[], ⟨12, by decide⟩, ⟨.o, .z, .o, .t, .t, .t, .t, .t, .o, .z, .o⟩, ⟨.z, .z, .t, .o, .z, .o, .o, .t, .z, .t, .z⟩, ⟨.z, .z, .t, .t, .o, .t, .t, .o, .o, .o, .z⟩⟩) (.leaf ⟨[.sh1, .sh1, .rev], ⟨8, by decide⟩, ⟨.o, .o, .z, .z, .z, .o, .o, .o, .o, .z, .o⟩, ⟨.z, .o, .t, .z, .t, .z, .t, .z, .z, .t, .z⟩, ⟨.z, .z, .t, .t, .t, .o, .t, .o, .z, .t, .z⟩⟩) (.leaf ⟨[], ⟨12, by decide⟩, ⟨.o, .z, .o, .t, .t, .t, .t, .t, .o, .z, .o⟩, ⟨.z, .z, .t, .o, .z, .o, .o, .t, .z, .t, .z⟩, ⟨.z, .z, .t, .t, .o, .t, .t, .o, .o, .o, .z⟩⟩)))) (.node (.node (.node (.leaf ⟨[.sh1, .rev, .sc2], ⟨8, by decide⟩, ⟨.o, .t, .z, .z, .z, .t, .o, .t, .o, .z, .o⟩, ⟨.z, .t, .t, .z, .t, .z, .t, .z, .z, .o, .z⟩, ⟨.z, .z, .t, .o, .t, .t, .t, .t, .z, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev, .sh1], ⟨3, by decide⟩, ⟨.o, .t, .o, .z, .t, .o, .z, .o, .o, .t, .t⟩, ⟨.z, .z, .t, .t, .t, .t, .z, .o, .t, .o, .z⟩, ⟨.z, .o, .t, .o, .o, .o, .t, .t, .o, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev, .sc2], ⟨8, by decide⟩, ⟨.o, .t, .z, .z, .z, .t, .o, .t, .o, .z, .o⟩, ⟨.z, .t, .t, .z, .t, .z, .t, .z, .z, .o, .z⟩, ⟨.z, .z, .t, .o, .t, .t, .t, .t, .z, .o, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .rev], ⟨8, by decide⟩, ⟨.o, .o, .z, .t, .z, .t, .o, .t, .o, .t, .o⟩, ⟨.z, .o, .t, .z, .t, .z, .t, .z, .z, .t, .z⟩, ⟨.z, .z, .o, .t, .o, .o, .o, .o, .z, .t, .z⟩⟩) (.leaf ⟨[.rev], ⟨4, by decide⟩, ⟨.o, .t, .o, .t, .t, .o, .o, .o, .t, .o, .t⟩, ⟨.z, .z, .o, .o, .z, .z, .o, .t, .o, .z, .z⟩, ⟨.z, .t, .t, .z, .t, .o, .o, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.sh1, .rev], ⟨8, by decide⟩, ⟨.o, .o, .z, .t, .z, .t, .o, .t, .o, .t, .o⟩, ⟨.z, .o, .t, .z, .t, .z, .t, .z, .z, .t, .z⟩, ⟨.z, .z, .o, .t, .o, .o, .o, .o, .z, .t, .z⟩⟩)) (.node (.leaf ⟨[.sc2, .sh1], ⟨7, by decide⟩, ⟨.o, .z, .z, .t, .o, .z, .z, .z, .o, .o, .o⟩, ⟨.z, .z, .z, .z, .z, .o, .t, .o, .o, .o, .z⟩, ⟨.z, .o, .z, .o, .o, .z, .t, .z, .z, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sc2], ⟨8, by decide⟩, ⟨.o, .z, .t, .z, .z, .o, .z, .z, .z, .t, .o⟩, ⟨.z, .t, .t, .o, .o, .o, .o, .o, .t, .o, .z⟩, ⟨.z, .z, .z, .o, .o, .t, .z, .z, .t, .z, .z⟩⟩) (.leaf ⟨[.sc2, .sh1], ⟨7, by decide⟩, ⟨.o, .z, .z, .t, .o, .z, .z, .z, .o, .o, .o⟩, ⟨.z, .z, .z, .z, .z, .o, .t, .o, .o, .o, .z⟩, ⟨.z, .o, .z, .o, .o, .z, .t, .z, .z, .o, .z⟩⟩))) (.node (.node (.leaf ⟨[.sh1], ⟨7, by decide⟩, ⟨.o, .z, .z, .o, .o, .z, .z, .z, .o, .t, .o⟩, ⟨.z, .z, .z, .z, .z, .t, .t, .t, .o, .t, .z⟩, ⟨.z, .t, .z, .t, .o, .z, .t, .z, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sc2], ⟨2, by decide⟩, ⟨.o, .o, .t, .t, .z, .t, .z, .o, .o, .z, .o⟩, ⟨.z, .t, .o, .z, .o, .o, .o, .o, .z, .t, .z⟩, ⟨.z, .o, .t, .t, .z, .t, .o, .o, .z, .z, .z⟩⟩) (.leaf ⟨[.sh1], ⟨7, by decide⟩, ⟨.o, .z, .z, .o, .o, .z, .z, .z, .o, .t, .o⟩, ⟨.z, .z, .z, .z, .z, .t, .t, .t, .o, .t, .z⟩, ⟨.z, .t, .z, .t, .o, .z, .t, .z, .z, .t, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .rev, .sh1], ⟨7, by decide⟩, ⟨.o, .z, .o, .o, .t, .z, .t, .o, .z, .o, .o⟩, ⟨.z, .o, .z, .z, .z, .t, .z, .z, .z, .z, .z⟩, ⟨.z, .z, .z, .t, .z, .z, .z, .t, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev], ⟨3, by decide⟩, ⟨.o, .o, .z, .o, .o, .z, .t, .z, .o, .o, .t⟩, ⟨.z, .z, .z, .z, .o, .z, .z, .t, .t, .o, .z⟩, ⟨.z, .z, .o, .o, .t, .z, .t, .o, .o, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev, .sh1], ⟨7, by decide⟩, ⟨.o, .z, .o, .o, .t, .z, .t, .o, .z, .o, .o⟩, ⟨.z, .o, .z, .z, .z, .t, .z, .z, .z, .z, .z⟩, ⟨.z, .z, .z, .t, .z, .z, .z, .t, .z, .t, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨3, by decide⟩, ⟨.t, .t, .o, .o, .z, .o, .t, .z, .o, .t, .o⟩, ⟨.z, .o, .t, .o, .z, .t, .t, .t, .t, .z, .z⟩, ⟨.z, .o, .o, .t, .t, .o, .o, .o, .t, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev], ⟨3, by decide⟩, ⟨.o, .t, .z, .t, .o, .z, .t, .z, .o, .t, .t⟩, ⟨.z, .z, .z, .z, .o, .z, .z, .o, .t, .t, .z⟩, ⟨.z, .z, .o, .t, .t, .z, .t, .t, .o, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨3, by decide⟩, ⟨.t, .t, .o, .o, .z, .o, .t, .z, .o, .t, .o⟩, ⟨.z, .o, .t, .o, .z, .t, .t, .t, .t, .z, .z⟩, ⟨.z, .o, .o, .t, .t, .o, .o, .o, .t, .o, .z⟩⟩))) (.node (.node (.leaf ⟨[.rev, .sc2, .sh1, .rev, .sh1], ⟨3, by decide⟩, ⟨.t, .o, .o, .t, .z, .t, .t, .z, .o, .o, .o⟩, ⟨.z, .t, .t, .t, .z, .o, .t, .o, .t, .z, .z⟩, ⟨.z, .t, .o, .o, .t, .t, .o, .t, .t, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sh1, .rev], ⟨3, by decide⟩, ⟨.o, .z, .z, .t, .z, .z, .z, .t, .o, .z, .o⟩, ⟨.z, .z, .z, .z, .o, .z, .z, .z, .t, .z, .z⟩, ⟨.z, .z, .o, .o, .t, .t, .o, .t, .t, .o, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev, .sh1], ⟨3, by decide⟩, ⟨.t, .o, .o, .t, .z, .t, .t, .z, .o, .o, .o⟩, ⟨.z, .t, .t, .t, .z, .o, .t, .o, .t, .z, .z⟩, ⟨.z, .t, .o, .o, .t, .t, .o, .t, .t, .t, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sh1, .rev, .sc2], ⟨3, by decide⟩, ⟨.o, .z, .z, .o, .z, .z, .z, .o, .o, .z, .o⟩, ⟨.z, .z, .z, .z, .o, .z, .z, .z, .t, .z, .z⟩, ⟨.z, .z, .o, .t, .t, .o, .o, .o, .t, .t, .z⟩⟩) (.leaf ⟨[.sh1, .sc2], ⟨3, by decide⟩, ⟨.o, .o, .o, .o, .z, .t, .t, .t, .o, .t, .o⟩, ⟨.z, .z, .t, .o, .t, .o, .z, .t, .t, .t, .z⟩, ⟨.z, .o, .t, .z, .t, .z, .z, .z, .t, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sc2], ⟨3, by decide⟩, ⟨.o, .z, .z, .o, .z, .z, .z, .o, .o, .z, .o⟩, ⟨.z, .z, .z, .z, .o, .z, .z, .z, .t, .z, .z⟩, ⟨.z, .z, .o, .t, .t, .o, .o, .o, .t, .t, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sc2, .sh1], ⟨3, by decide⟩, ⟨.o, .z, .o, .o, .t, .o, .z, .o, .o, .z, .t⟩, ⟨.z, .t, .t, .z, .o, .t, .o, .z, .t, .t, .z⟩, ⟨.z, .t, .t, .o, .t, .o, .o, .z, .o, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sc2], ⟨3, by decide⟩, ⟨.o, .t, .o, .t, .t, .t, .z, .o, .o, .o, .o⟩, ⟨.z, .t, .t, .t, .z, .o, .t, .o, .t, .z, .z⟩, ⟨.z, .t, .t, .z, .z, .z, .t, .z, .t, .o, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1], ⟨3, by decide⟩, ⟨.o, .z, .o, .o, .t, .o, .z, .o, .o, .z, .t⟩, ⟨.z, .t, .t, .z, .o, .t, .o, .z, .t, .t, .z⟩, ⟨.z, .t, .t, .o, .t, .o, .o, .z, .o, .t, .z⟩⟩)))) (.node (.node (.node (.leaf ⟨[.rev, .sh1, .sh1], ⟨3, by decide⟩, ⟨.o, .o, .o, .o, .t, .o, .z, .t, .o, .t, .o⟩, ⟨.z, .o, .t, .o, .z, .t, .t, .t, .t, .z, .z⟩, ⟨.z, .o, .t, .z, .z, .z, .t, .z, .t, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2], ⟨3, by decide⟩, ⟨.o, .o, .o, .z, .o, .z, .t, .o, .z, .t, .o⟩, ⟨.z, .t, .t, .o, .z, .z, .o, .z, .z, .z, .z⟩, ⟨.z, .t, .t, .t, .t, .t, .o, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sh1], ⟨3, by decide⟩, ⟨.o, .o, .o, .o, .t, .o, .z, .t, .o, .t, .o⟩, ⟨.z, .o, .t, .o, .z, .t, .t, .t, .t, .z, .z⟩, ⟨.z, .o, .t, .z, .z, .z, .t, .z, .t, .t, .z⟩⟩)) (.node (.leaf ⟨[.sc2], ⟨14, by decide⟩, ⟨.t, .o, .t, .t, .o, .z, .t, .z, .o, .t, .o⟩, ⟨.z, .z, .o, .o, .z, .z, .t, .z, .z, .t, .z⟩, ⟨.z, .z, .o, .z, .t, .t, .t, .t, .o, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1], ⟨7, by decide⟩, ⟨.o, .o, .o, .z, .z, .z, .o, .t, .z, .z, .o⟩, ⟨.z, .o, .o, .o, .t, .o, .z, .z, .z, .z, .z⟩, ⟨.z, .o, .z, .z, .t, .z, .o, .o, .z, .o, .z⟩⟩) (.leaf ⟨[.sc2], ⟨14, by decide⟩, ⟨.t, .o, .t, .t, .o, .z, .t, .z, .o, .t, .o⟩, ⟨.z, .z, .o, .o, .z, .z, .t, .z, .z, .t, .z⟩, ⟨.z, .z, .o, .z, .t, .t, .t, .t, .o, .t, .z⟩⟩)) (.node (.leaf ⟨[], ⟨4, by decide⟩, ⟨.t, .o, .t, .o, .o, .o, .t, .t, .o, .t, .o⟩, ⟨.z, .z, .o, .t, .o, .z, .z, .o, .o, .z, .z⟩, ⟨.z, .z, .o, .z, .o, .o, .t, .z, .t, .t, .z⟩⟩) (.leaf ⟨[.sc2, .sh1], ⟨3, by decide⟩, ⟨.t, .z, .o, .o, .z, .o, .t, .o, .o, .z, .o⟩, ⟨.z, .t, .t, .z, .o, .t, .o, .z, .t, .t, .z⟩, ⟨.z, .t, .o, .z, .o, .o, .t, .o, .t, .t, .z⟩⟩) (.leaf ⟨[], ⟨4, by decide⟩, ⟨.t, .o, .t, .o, .o, .o, .t, .t, .o, .t, .o⟩, ⟨.z, .z, .o, .t, .o, .z, .z, .o, .o, .z, .z⟩, ⟨.z, .z, .o, .z, .o, .o, .t, .z, .t, .t, .z⟩⟩))) (.node (.node (.leaf ⟨[.sh1, .sh1, .rev], ⟨3, by decide⟩, ⟨.o, .z, .o, .t, .z, .z, .z, .t, .z, .z, .o⟩, ⟨.z, .z, .t, .z, .z, .z, .o, .z, .z, .z, .z⟩, ⟨.z, .o, .t, .t, .o, .t, .t, .o, .o, .z, .z⟩⟩) (.leaf ⟨[.sc2], ⟨7, by decide⟩, ⟨.o, .o, .o, .t, .t, .t, .o, .t, .o, .t, .o⟩, ⟨.z, .t, .t, .z, .t, .z, .o, .z, .o, .o, .z⟩, ⟨.z, .t, .z, .z, .o, .z, .t, .z, .z, .o, .z⟩⟩) (.leaf ⟨[.sh1, .sh1, .rev], ⟨3, by decide⟩, ⟨.o, .z, .o, .t, .z, .z, .z, .t, .z, .z, .o⟩, ⟨.z, .z, .t, .z, .z, .z, .o, .z, .z, .z, .z⟩, ⟨.z, .o, .t, .t, .o, .t, .t, .o, .o, .z, .z⟩⟩)) (.node (.leaf ⟨[.sh1], ⟨14, by decide⟩, ⟨.o, .o, .z, .t, .t, .t, .z, .t, .o, .t, .o⟩, ⟨.z, .t, .o, .z, .z, .z, .t, .z, .z, .o, .z⟩, ⟨.z, .z, .z, .t, .o, .z, .o, .z, .o, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1], ⟨8, by decide⟩, ⟨.o, .t, .t, .t, .t, .o, .o, .o, .z, .z, .o⟩, ⟨.z, .o, .t, .o, .o, .o, .o, .o, .t, .t, .z⟩, ⟨.z, .z, .z, .t, .t, .o, .z, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.sh1], ⟨14, by decide⟩, ⟨.o, .o, .z, .t, .t, .t, .z, .t, .o, .t, .o⟩, ⟨.z, .t, .o, .z, .z, .z, .t, .z, .z, .o, .z⟩, ⟨.z, .z, .z, .t, .o, .z, .o, .z, .o, .o, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .sh1], ⟨3, by decide⟩, ⟨.o, .t, .o, .t, .z, .o, .t, .o, .o, .o, .o⟩, ⟨.z, .z, .t, .t, .t, .t, .z, .o, .t, .o, .z⟩, ⟨.z, .t, .t, .z, .t, .z, .z, .z, .t, .o, .z⟩⟩) (.leaf ⟨[], ⟨8, by decide⟩, ⟨.o, .o, .o, .z, .z, .z, .t, .o, .t, .o, .o⟩, ⟨.z, .t, .z, .z, .t, .z, .t, .z, .t, .o, .z⟩, ⟨.z, .t, .z, .o, .z, .o, .z, .t, .z, .z, .z⟩⟩) (.leaf ⟨[.sh1, .sh1], ⟨3, by decide⟩, ⟨.o, .t, .o, .t, .z, .o, .t, .o, .o, .o, .o⟩, ⟨.z, .z, .t, .t, .t, .t, .z, .o, .t, .o, .z⟩, ⟨.z, .t, .t, .z, .t, .z, .z, .z, .t, .o, .z⟩⟩))) (.node (.node (.leaf ⟨[.rev, .sh1, .sc2], ⟨7, by decide⟩, ⟨.o, .z, .o, .o, .o, .o, .t, .t, .o, .t, .o⟩, ⟨.z, .o, .o, .t, .t, .t, .z, .z, .z, .o, .z⟩, ⟨.z, .o, .z, .z, .t, .z, .o, .t, .z, .z, .z⟩⟩) (.leaf ⟨[.sh1, .sh1], ⟨7, by decide⟩, ⟨.o, .o, .o, .o, .t, .t, .o, .t, .o, .z, .o⟩, ⟨.z, .t, .z, .z, .z, .o, .t, .o, .o, .t, .z⟩, ⟨.z, .z, .z, .o, .o, .z, .t, .z, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sc2], ⟨7, by decide⟩, ⟨.o, .z, .o, .o, .o, .o, .t, .t, .o, .t, .o⟩, ⟨.z, .o, .o, .t, .t, .t, .z, .z, .z, .o, .z⟩, ⟨.z, .o, .z, .z, .t, .z, .o, .t, .z, .z, .z⟩⟩)) (.node (.leaf ⟨[], ⟨14, by decide⟩, ⟨.t, .t, .t, .o, .o, .z, .t, .z, .o, .o, .o⟩, ⟨.z, .z, .o, .t, .z, .z, .t, .z, .z, .o, .z⟩, ⟨.z, .z, .o, .z, .t, .o, .t, .o, .o, .o, .z⟩⟩) (.leaf ⟨[.sh1], ⟨3, by decide⟩, ⟨.t, .z, .o, .t, .z, .t, .t, .t, .o, .z, .o⟩, ⟨.z, .o, .t, .z, .o, .o, .o, .z, .t, .o, .z⟩, ⟨.z, .o, .o, .z, .o, .t, .t, .t, .t, .o, .z⟩⟩) (.leaf ⟨[], ⟨14, by decide⟩, ⟨.t, .t, .t, .o, .o, .z, .t, .z, .o, .o, .o⟩, ⟨.z, .z, .o, .t, .z, .z, .t, .z, .z, .o, .z⟩, ⟨.z, .z, .o, .z, .t, .o, .t, .o, .o, .o, .z⟩⟩)) (.leaf ⟨[.rev, .sh1], ⟨7, by decide⟩, ⟨.o, .t, .o, .z, .z, .z, .o, .o, .z, .z, .o⟩, ⟨.z, .t, .o, .t, .t, .t, .z, .z, .z, .z, .z⟩, ⟨.z, .t, .z, .z, .t, .z, .o, .t, .z, .t, .z⟩⟩)))) (.node (.node (.node (.node (.leaf ⟨[.sh1, .rev, .sc2], ⟨3, by decide⟩, ⟨.o, .z, .o, .o, .z, .z, .z, .o, .z, .z, .o⟩, ⟨.z, .z, .t, .z, .z, .z, .o, .z, .z, .z, .z⟩, ⟨.z, .t, .t, .o, .o, .o, .t, .t, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sh1], ⟨14, by decide⟩, ⟨.o, .t, .o, .t, .z, .t, .t, .t, .z, .o, .o⟩, ⟨.z, .o, .z, .z, .t, .z, .z, .z, .o, .t, .z⟩, ⟨.z, .o, .o, .z, .o, .z, .o, .t, .z, .z, .z⟩⟩) (.leaf ⟨[.sh1, .rev, .sc2], ⟨3, by decide⟩, ⟨.o, .z, .o, .o, .z, .z, .z, .o, .z, .z, .o⟩, ⟨.z, .z, .t, .z, .z, .z, .o, .z, .z, .z, .z⟩, ⟨.z, .t, .t, .o, .o, .o, .t, .t, .o, .z, .z⟩⟩)) (.node (.leaf ⟨[], ⟨7, by decide⟩, ⟨.o, .t, .o, .o, .t, .o, .o, .o, .o, .o, .o⟩, ⟨.z, .o, .t, .z, .t, .z, .o, .z, .o, .t, .z⟩, ⟨.z, .o, .z, .z, .o, .z, .t, .z, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sh1], ⟨7, by decide⟩, ⟨.o, .z, .o, .t, .o, .t, .t, .o, .o, .o, .o⟩, ⟨.z, .t, .o, .o, .t, .o, .z, .z, .z, .t, .z⟩, ⟨.z, .t, .z, .z, .t, .z, .o, .o, .z, .z, .z⟩⟩) (.leaf ⟨[], ⟨7, by decide⟩, ⟨.o, .t, .o, .o, .t, .o, .o, .o, .o, .o, .o⟩, ⟨.z, .o, .t, .z, .t, .z, .o, .z, .o, .t, .z⟩, ⟨.z, .o, .z, .z, .o, .z, .t, .z, .z, .t, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .sc2], ⟨7, by decide⟩, ⟨.o, .t, .o, .t, .t, .o, .o, .o, .o, .z, .o⟩, ⟨.z, .o, .z, .z, .z, .t, .t, .t, .o, .o, .z⟩, ⟨.z, .z, .z, .t, .o, .z, .t, .z, .z, .o, .z⟩⟩) (.leaf ⟨[.sc2, .sh1], ⟨4, by decide⟩, ⟨.o, .t, .o, .t, .t, .z, .t, .t, .o, .z, .o⟩, ⟨.z, .z, .t, .t, .o, .o, .t, .z, .o, .z, .z⟩, ⟨.z, .z, .o, .t, .t, .o, .o, .t, .t, .o, .z⟩⟩) (.leaf ⟨[.sh1, .sc2], ⟨7, by decide⟩, ⟨.o, .t, .o, .t, .t, .o, .o, .o, .o, .z, .o⟩, ⟨.z, .o, .z, .z, .z, .t, .t, .t, .o, .o, .z⟩, ⟨.z, .z, .z, .t, .o, .z, .t, .z, .z, .o, .z⟩⟩))) (.node (.node (.leaf ⟨[.rev, .sh1, .sh1, .rev], ⟨1, by decide⟩, ⟨.t, .t, .z, .t, .z, .z, .z, .t, .z, .o, .o⟩, ⟨.z, .t, .z, .o, .t, .t, .z, .t, .o, .t, .z⟩, ⟨.z, .t, .z, .t, .t, .o, .z, .t, .o, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2], ⟨1, by decide⟩, ⟨.o, .o, .z, .z, .o, .z, .t, .o, .z, .t, .t⟩, ⟨.z, .z, .z, .t, .z, .o, .z, .t, .z, .o, .z⟩, ⟨.z, .o, .t, .o, .z, .t, .o, .o, .z, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sh1, .rev], ⟨1, by decide⟩, ⟨.t, .t, .z, .t, .z, .z, .z, .t, .z, .o, .o⟩, ⟨.z, .t, .z, .o, .t, .t, .z, .t, .o, .t, .z⟩, ⟨.z, .t, .z, .t, .t, .o, .z, .t, .o, .t, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .sc2], ⟨1, by decide⟩, ⟨.o, .t, .z, .t, .t, .z, .o, .z, .z, .t, .o⟩, ⟨.z, .t, .o, .o, .z, .o, .t, .t, .z, .z, .z⟩, ⟨.z, .t, .o, .o, .z, .z, .z, .t, .t, .o, .z⟩⟩) (.leaf ⟨[], ⟨1, by decide⟩, ⟨.t, .o, .z, .t, .t, .z, .o, .z, .z, .t, .o⟩, ⟨.z, .t, .z, .o, .z, .t, .z, .o, .z, .z, .z⟩, ⟨.z, .t, .z, .t, .o, .o, .z, .t, .t, .t, .z⟩⟩) (.leaf ⟨[.sh1, .sc2], ⟨1, by decide⟩, ⟨.o, .t, .z, .t, .t, .z, .o, .z, .z, .t, .o⟩, ⟨.z, .t, .o, .o, .z, .o, .t, .t, .z, .z, .z⟩, ⟨.z, .t, .o, .o, .z, .z, .z, .t, .t, .o, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sh1], ⟨0, by decide⟩, ⟨.o, .t, .z, .t, .o, .z, .z, .o, .t, .z, .t⟩, ⟨.z, .o, .o, .t, .o, .z, .o, .t, .z, .o, .z⟩, ⟨.z, .t, .t, .t, .o, .z, .o, .o, .t, .o, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev, .sh1], ⟨0, by decide⟩, ⟨.t, .o, .t, .o, .z, .t, .t, .z, .t, .t, .t⟩, ⟨.z, .t, .z, .o, .z, .z, .t, .z, .o, .z, .z⟩, ⟨.z, .t, .t, .o, .o, .t, .t, .o, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sh1], ⟨0, by decide⟩, ⟨.o, .t, .z, .t, .o, .z, .z, .o, .t, .z, .t⟩, ⟨.z, .o, .o, .t, .o, .z, .o, .t, .z, .o, .z⟩, ⟨.z, .t, .t, .t, .o, .z, .o, .o, .t, .o, .z⟩⟩))) (.node (.node (.leaf ⟨[.sh1], ⟨0, by decide⟩, ⟨.t, .z, .t, .o, .z, .z, .o, .t, .z, .t, .o⟩, ⟨.z, .o, .z, .t, .o, .z, .o, .t, .o, .o, .z⟩, ⟨.z, .o, .t, .o, .o, .z, .o, .t, .t, .t, .z⟩⟩) (.leaf ⟨[.sh1, .sc2], ⟨0, by decide⟩, ⟨.t, .t, .t, .t, .o, .z, .z, .o, .z, .z, .o⟩, ⟨.z, .z, .o, .o, .z, .o, .o, .t, .o, .t, .z⟩, ⟨.z, .z, .o, .z, .o, .t, .t, .z, .t, .o, .z⟩⟩) (.leaf ⟨[.sh1], ⟨0, by decide⟩, ⟨.t, .z, .t, .o, .z, .z, .o, .t, .z, .t, .o⟩, ⟨.z, .o, .z, .t, .o, .z, .o, .t, .o, .o, .z⟩, ⟨.z, .o, .t, .o, .o, .z, .o, .t, .t, .t, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sh1, .sc2], ⟨1, by decide⟩, ⟨.o, .t, .z, .z, .o, .z, .t, .t, .z, .t, .o⟩, ⟨.z, .z, .z, .t, .t, .o, .z, .o, .o, .t, .z⟩, ⟨.z, .o, .t, .t, .z, .z, .z, .o, .o, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1], ⟨1, by decide⟩, ⟨.o, .z, .z, .z, .o, .z, .t, .z, .z, .o, .t⟩, ⟨.z, .z, .z, .o, .o, .t, .z, .t, .t, .o, .z⟩, ⟨.z, .t, .t, .z, .o, .t, .z, .z, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sc2], ⟨1, by decide⟩, ⟨.o, .t, .z, .z, .o, .z, .t, .t, .z, .t, .o⟩, ⟨.z, .z, .z, .t, .t, .o, .z, .o, .o, .t, .z⟩, ⟨.z, .o, .t, .t, .z, .z, .z, .o, .o, .t, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .sh1], ⟨9, by decide⟩, ⟨.t, .z, .o, .t, .z, .o, .o, .z, .t, .z, .o⟩, ⟨.z, .z, .o, .z, .o, .z, .z, .o, .o, .t, .z⟩, ⟨.z, .o, .o, .z, .o, .z, .z, .o, .o, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sh1], ⟨0, by decide⟩, ⟨.o, .z, .z, .t, .z, .z, .o, .o, .t, .o, .t⟩, ⟨.z, .o, .o, .o, .o, .t, .z, .t, .o, .z, .z⟩, ⟨.z, .t, .t, .z, .t, .o, .o, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.sh1, .sh1], ⟨9, by decide⟩, ⟨.t, .z, .o, .t, .z, .o, .o, .z, .t, .z, .o⟩, ⟨.z, .z, .o, .z, .o, .z, .z, .o, .o, .t, .z⟩, ⟨.z, .o, .o, .z, .o, .z, .z, .o, .o, .o, .z⟩⟩)))) (.node (.node (.node (.leaf ⟨[.sh1, .rev], ⟨0, by decide⟩, ⟨.t, .t, .t, .z, .o, .o, .o, .o, .t, .o, .o⟩, ⟨.z, .t, .z, .o, .t, .z, .z, .z, .o, .z, .z⟩, ⟨.z, .t, .t, .z, .t, .o, .o, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.sc2], ⟨9, by decide⟩, ⟨.o, .z, .o, .z, .o, .o, .z, .t, .t, .t, .o⟩, ⟨.z, .z, .t, .o, .o, .o, .t, .z, .o, .o, .z⟩, ⟨.z, .t, .t, .o, .o, .o, .t, .z, .o, .t, .z⟩⟩) (.leaf ⟨[.sh1, .rev], ⟨0, by decide⟩, ⟨.t, .t, .t, .z, .o, .o, .o, .o, .t, .o, .o⟩, ⟨.z, .t, .z, .o, .t, .z, .z, .z, .o, .z, .z⟩, ⟨.z, .t, .t, .z, .t, .o, .o, .z, .o, .z, .z⟩⟩)) (.node (.leaf ⟨[.sc2, .sh1, .rev], ⟨0, by decide⟩, ⟨.t, .o, .t, .z, .o, .t, .o, .t, .t, .t, .o⟩, ⟨.z, .o, .z, .t, .t, .z, .z, .z, .o, .z, .z⟩, ⟨.z, .o, .t, .z, .t, .t, .o, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sc2], ⟨0, by decide⟩, ⟨.o, .o, .t, .o, .o, .o, .o, .t, .t, .z, .t⟩, ⟨.z, .z, .o, .o, .o, .o, .z, .o, .o, .z, .z⟩, ⟨.z, .z, .o, .o, .t, .z, .t, .t, .o, .z, .z⟩⟩) (.leaf ⟨[.sc2, .sh1, .rev], ⟨0, by decide⟩, ⟨.t, .o, .t, .z, .o, .t, .o, .t, .t, .t, .o⟩, ⟨.z, .o, .z, .t, .t, .z, .z, .z, .o, .z, .z⟩, ⟨.z, .o, .t, .z, .t, .t, .o, .z, .o, .z, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sc2, .sh1, .rev], ⟨1, by decide⟩, ⟨.t, .z, .z, .o, .o, .z, .t, .z, .z, .t, .t⟩, ⟨.z, .o, .z, .t, .o, .o, .z, .o, .t, .o, .z⟩, ⟨.z, .o, .z, .o, .z, .t, .z, .z, .z, .t, .z⟩⟩) (.leaf ⟨[.sh1, .rev, .sc2], ⟨0, by decide⟩, ⟨.t, .z, .t, .t, .o, .o, .o, .o, .t, .o, .o⟩, ⟨.z, .z, .o, .o, .z, .o, .o, .o, .o, .z, .z⟩, ⟨.z, .z, .o, .t, .t, .z, .t, .o, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev], ⟨1, by decide⟩, ⟨.t, .z, .z, .o, .o, .z, .t, .z, .z, .t, .t⟩, ⟨.z, .o, .z, .t, .o, .o, .z, .o, .t, .o, .z⟩, ⟨.z, .o, .z, .o, .z, .t, .z, .z, .z, .t, .z⟩⟩))) (.node (.node (.leaf ⟨[.rev, .sh1, .sh1], ⟨1, by decide⟩, ⟨.o, .o, .z, .z, .o, .z, .t, .o, .z, .o, .o⟩, ⟨.z, .z, .z, .o, .t, .t, .z, .t, .o, .o, .z⟩, ⟨.z, .t, .t, .o, .z, .z, .z, .t, .o, .o, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1], ⟨0, by decide⟩, ⟨.o, .o, .z, .o, .o, .z, .z, .t, .t, .z, .t⟩, ⟨.z, .t, .o, .o, .o, .z, .o, .o, .z, .t, .z⟩, ⟨.z, .o, .t, .o, .o, .z, .o, .t, .t, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sh1], ⟨1, by decide⟩, ⟨.o, .o, .z, .z, .o, .z, .t, .o, .z, .o, .o⟩, ⟨.z, .z, .z, .o, .t, .t, .z, .t, .o, .o, .z⟩, ⟨.z, .t, .t, .o, .z, .z, .z, .t, .o, .o, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sc2, .sh1], ⟨1, by decide⟩, ⟨.o, .z, .z, .z, .o, .z, .t, .z, .z, .t, .t⟩, ⟨.z, .z, .z, .t, .o, .o, .z, .o, .t, .t, .z⟩, ⟨.z, .o, .t, .z, .o, .o, .z, .z, .z, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev, .sh1], ⟨0, by decide⟩, ⟨.t, .o, .t, .z, .t, .o, .z, .t, .t, .t, .t⟩, ⟨.z, .z, .o, .z, .t, .z, .z, .t, .z, .o, .z⟩, ⟨.z, .z, .o, .t, .t, .o, .o, .t, .t, .o, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1], ⟨1, by decide⟩, ⟨.o, .z, .z, .z, .o, .z, .t, .z, .z, .t, .t⟩, ⟨.z, .z, .z, .t, .o, .o, .z, .o, .t, .t, .z⟩, ⟨.z, .o, .t, .z, .o, .o, .z, .z, .z, .o, .z⟩⟩)) (.node (.leaf ⟨[.sc2], ⟨1, by decide⟩, ⟨.t, .t, .z, .o, .t, .z, .o, .z, .z, .o, .o⟩, ⟨.z, .o, .z, .t, .z, .o, .z, .t, .z, .z, .z⟩, ⟨.z, .o, .z, .o, .o, .t, .z, .o, .t, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sc2], ⟨4, by decide⟩, ⟨.t, .o, .t, .z, .t, .z, .z, .z, .t, .t, .t⟩, ⟨.z, .z, .o, .z, .z, .t, .z, .t, .t, .t, .z⟩, ⟨.z, .z, .o, .t, .t, .o, .o, .t, .t, .o, .z⟩⟩) (.leaf ⟨[.sc2], ⟨1, by decide⟩, ⟨.t, .t, .z, .o, .t, .z, .o, .z, .z, .o, .o⟩, ⟨.z, .o, .z, .t, .z, .o, .z, .t, .z, .z, .z⟩, ⟨.z, .o, .z, .o, .o, .t, .z, .o, .t, .o, .z⟩⟩))) (.node (.node (.leaf ⟨[.rev, .sh1, .rev], ⟨5, by decide⟩, ⟨.o, .z, .t, .z, .t, .z, .t, .z, .z, .t, .t⟩, ⟨.z, .o, .o, .t, .z, .t, .z, .t, .t, .t, .z⟩, ⟨.z, .o, .t, .z, .t, .o, .t, .o, .z, .z, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sh1, .rev], ⟨4, by decide⟩, ⟨.t, .t, .t, .z, .t, .z, .z, .z, .t, .o, .t⟩, ⟨.z, .z, .o, .z, .z, .o, .z, .o, .t, .o, .z⟩, ⟨.z, .z, .o, .o, .t, .t, .o, .o, .t, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev], ⟨5, by decide⟩, ⟨.o, .z, .t, .z, .t, .z, .t, .z, .z, .t, .t⟩, ⟨.z, .o, .o, .t, .z, .t, .z, .t, .t, .t, .z⟩, ⟨.z, .o, .t, .z, .t, .o, .t, .o, .z, .z, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .rev], ⟨5, by decide⟩, ⟨.t, .t, .z, .z, .t, .z, .t, .z, .t, .z, .o⟩, ⟨.z, .t, .t, .t, .z, .t, .z, .t, .o, .o, .z⟩, ⟨.z, .z, .z, .o, .t, .o, .t, .z, .t, .o, .z⟩⟩) (.leaf ⟨[.sc2, .sh1, .rev], ⟨5, by decide⟩, ⟨.t, .o, .z, .z, .t, .z, .t, .z, .t, .z, .o⟩, ⟨.z, .o, .t, .o, .z, .o, .z, .o, .o, .t, .z⟩, ⟨.z, .z, .z, .t, .t, .t, .t, .z, .t, .t, .z⟩⟩) (.leaf ⟨[.sh1, .rev], ⟨5, by decide⟩, ⟨.t, .t, .z, .z, .t, .z, .t, .z, .t, .z, .o⟩, ⟨.z, .t, .t, .t, .z, .t, .z, .t, .o, .o, .z⟩, ⟨.z, .z, .z, .o, .t, .o, .t, .z, .t, .o, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sc2], ⟨2, by decide⟩, ⟨.o, .z, .t, .o, .z, .o, .z, .z, .o, .t, .t⟩, ⟨.z, .t, .o, .o, .t, .t, .z, .z, .z, .o, .z⟩, ⟨.z, .o, .t, .o, .z, .o, .o, .t, .z, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨1, by decide⟩, ⟨.t, .z, .z, .z, .t, .z, .o, .t, .z, .z, .o⟩, ⟨.z, .o, .t, .z, .o, .z, .t, .z, .o, .t, .z⟩, ⟨.z, .t, .z, .z, .z, .t, .t, .z, .o, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2], ⟨2, by decide⟩, ⟨.o, .z, .t, .o, .z, .o, .z, .z, .o, .t, .t⟩, ⟨.z, .t, .o, .o, .t, .t, .z, .z, .z, .o, .z⟩, ⟨.z, .o, .t, .o, .z, .o, .o, .t, .z, .o, .z⟩⟩)))) (.node (.node (.node (.leaf ⟨[.sh1, .sc2], ⟨5, by decide⟩, ⟨.t, .t, .t, .t, .o, .t, .o, .t, .t, .z, .o⟩, ⟨.z, .t, .t, .t, .z, .t, .z, .t, .o, .o, .z⟩, ⟨.z, .t, .z, .z, .z, .t, .t, .o, .o, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1], ⟨2, by decide⟩, ⟨.o, .o, .t, .z, .o, .z, .o, .o, .t, .t, .t⟩, ⟨.z, .o, .o, .o, .t, .z, .o, .t, .t, .t, .z⟩, ⟨.z, .t, .t, .z, .o, .z, .t, .z, .o, .o, .z⟩⟩) (.leaf ⟨[.sh1, .sc2], ⟨5, by decide⟩, ⟨.t, .t, .t, .t, .o, .t, .o, .t, .t, .z, .o⟩, ⟨.z, .t, .t, .t, .z, .t, .z, .t, .o, .o, .z⟩, ⟨.z, .t, .z, .z, .z, .t, .t, .o, .o, .o, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sc2, .sh1, .rev, .sh1], ⟨4, by decide⟩, ⟨.o, .o, .o, .z, .o, .o, .t, .o, .t, .o, .t⟩, ⟨.z, .z, .t, .o, .o, .z, .o, .z, .t, .t, .z⟩, ⟨.z, .z, .o, .z, .o, .t, .t, .z, .t, .o, .z⟩⟩) (.leaf ⟨[.sh1, .sh1], ⟨5, by decide⟩, ⟨.t, .o, .t, .o, .o, .o, .o, .o, .t, .z, .o⟩, ⟨.z, .o, .t, .o, .z, .o, .z, .o, .o, .t, .z⟩, ⟨.z, .o, .z, .z, .z, .o, .t, .t, .o, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev, .sh1], ⟨4, by decide⟩, ⟨.o, .o, .o, .z, .o, .o, .t, .o, .t, .o, .t⟩, ⟨.z, .z, .t, .o, .o, .z, .o, .z, .t, .t, .z⟩, ⟨.z, .z, .o, .z, .o, .t, .t, .z, .t, .o, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sh1, .sc2], ⟨0, by decide⟩, ⟨.o, .z, .z, .o, .z, .z, .o, .t, .t, .t, .t⟩, ⟨.z, .t, .o, .t, .o, .o, .z, .o, .o, .z, .z⟩, ⟨.z, .o, .t, .z, .t, .t, .o, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1], ⟨2, by decide⟩, ⟨.o, .t, .t, .z, .o, .z, .o, .t, .t, .o, .t⟩, ⟨.z, .t, .o, .t, .t, .z, .o, .o, .t, .o, .z⟩, ⟨.z, .o, .t, .z, .o, .z, .t, .z, .o, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sc2], ⟨0, by decide⟩, ⟨.o, .z, .z, .o, .z, .z, .o, .t, .t, .t, .t⟩, ⟨.z, .t, .o, .t, .o, .o, .z, .o, .o, .z, .z⟩, ⟨.z, .o, .t, .z, .t, .t, .o, .z, .o, .z, .z⟩⟩))) (.node (.node (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨4, by decide⟩, ⟨.o, .t, .o, .z, .o, .t, .t, .t, .t, .t, .t⟩, ⟨.z, .z, .t, .t, .o, .z, .o, .z, .t, .o, .z⟩, ⟨.z, .z, .o, .z, .o, .o, .t, .z, .t, .t, .z⟩⟩) (.leaf ⟨[.sh1], ⟨2, by decide⟩, ⟨.t, .t, .t, .o, .o, .z, .o, .z, .t, .o, .o⟩, ⟨.z, .t, .t, .t, .o, .z, .t, .o, .o, .o, .z⟩, ⟨.z, .o, .o, .z, .t, .z, .o, .z, .t, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨4, by decide⟩, ⟨.o, .t, .o, .z, .o, .t, .t, .t, .t, .t, .t⟩, ⟨.z, .z, .t, .t, .o, .z, .o, .z, .t, .o, .z⟩, ⟨.z, .z, .o, .z, .o, .o, .t, .z, .t, .t, .z⟩⟩)) (.node (.leaf ⟨[.sh1], ⟨5, by decide⟩, ⟨.t, .z, .z, .z, .t, .z, .t, .z, .t, .t, .o⟩, ⟨.z, .o, .t, .t, .z, .t, .z, .t, .o, .t, .z⟩, ⟨.z, .z, .z, .t, .o, .t, .o, .z, .o, .t, .z⟩⟩) (.leaf ⟨[], ⟨6, by decide⟩, ⟨.t, .o, .z, .o, .o, .t, .z, .z, .t, .o, .o⟩, ⟨.z, .z, .z, .t, .o, .t, .z, .t, .t, .z, .z⟩, ⟨.z, .z, .o, .t, .t, .t, .t, .z, .o, .t, .z⟩⟩) (.leaf ⟨[.sh1], ⟨5, by decide⟩, ⟨.t, .z, .z, .z, .t, .z, .t, .z, .t, .t, .o⟩, ⟨.z, .o, .t, .t, .z, .t, .z, .t, .o, .t, .z⟩, ⟨.z, .z, .z, .t, .o, .t, .o, .z, .o, .t, .z⟩⟩)) (.node (.leaf ⟨[], ⟨5, by decide⟩, ⟨.o, .t, .t, .t, .o, .t, .o, .t, .t, .o, .o⟩, ⟨.z, .o, .o, .z, .t, .z, .t, .z, .o, .t, .z⟩, ⟨.z, .o, .t, .t, .o, .z, .t, .o, .o, .t, .z⟩⟩) (.leaf ⟨[.sc2], ⟨6, by decide⟩, ⟨.t, .t, .z, .t, .o, .o, .z, .z, .t, .t, .o⟩, ⟨.z, .z, .z, .o, .o, .o, .z, .o, .t, .z, .z⟩, ⟨.z, .z, .o, .o, .t, .o, .t, .z, .o, .o, .z⟩⟩) (.leaf ⟨[], ⟨5, by decide⟩, ⟨.o, .t, .t, .t, .o, .t, .o, .t, .t, .o, .o⟩, ⟨.z, .o, .o, .z, .t, .z, .t, .z, .o, .t, .z⟩, ⟨.z, .o, .t, .t, .o, .z, .t, .o, .o, .t, .z⟩⟩))) (.node (.node (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨5, by decide⟩, ⟨.t, .t, .z, .z, .t, .z, .t, .z, .t, .o, .t⟩, ⟨.z, .o, .t, .z, .o, .z, .o, .z, .t, .t, .z⟩, ⟨.z, .z, .z, .t, .z, .t, .z, .z, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨0, by decide⟩, ⟨.t, .t, .t, .t, .z, .o, .t, .z, .t, .o, .t⟩, ⟨.z, .o, .z, .t, .z, .z, .t, .z, .o, .z, .z⟩, ⟨.z, .o, .t, .t, .o, .o, .t, .t, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨5, by decide⟩, ⟨.t, .t, .z, .z, .t, .z, .t, .z, .t, .o, .t⟩, ⟨.z, .o, .t, .z, .o, .z, .o, .z, .t, .t, .z⟩, ⟨.z, .z, .z, .t, .z, .t, .z, .z, .z, .t, .z⟩⟩)) (.node (.leaf ⟨[.sc2, .sh1, .rev, .sh1], ⟨1, by decide⟩, ⟨.o, .z, .z, .o, .o, .z, .t, .z, .z, .z, .t⟩, ⟨.z, .o, .o, .z, .t, .z, .o, .z, .t, .t, .z⟩, ⟨.z, .o, .o, .z, .t, .o, .z, .z, .z, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev, .sh1], ⟨4, by decide⟩, ⟨.t, .t, .t, .t, .t, .t, .o, .z, .o, .t, .o⟩, ⟨.z, .o, .t, .z, .o, .z, .o, .t, .t, .z, .z⟩, ⟨.z, .t, .t, .z, .t, .o, .o, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.sc2, .sh1, .rev, .sh1], ⟨1, by decide⟩, ⟨.o, .z, .z, .o, .o, .z, .t, .z, .z, .z, .t⟩, ⟨.z, .o, .o, .z, .t, .z, .o, .z, .t, .t, .z⟩, ⟨.z, .o, .o, .z, .t, .o, .z, .z, .z, .o, .z⟩⟩)) (.leaf ⟨[.rev, .sh1, .rev], ⟨1, by decide⟩, ⟨.t, .z, .z, .t, .o, .z, .t, .z, .z, .o, .t⟩, ⟨.z, .t, .z, .o, .o, .t, .z, .t, .t, .t, .z⟩, ⟨.z, .t, .z, .t, .z, .o, .z, .z, .z, .o, .z⟩⟩)))) (.node (.node (.node (.node (.leaf ⟨[.sc2, .sh1], ⟨0, by decide⟩, ⟨.t, .z, .t, .t, .z, .z, .o, .o, .z, .o, .o⟩, ⟨.z, .t, .z, .o, .o, .z, .o, .o, .o, .t, .z⟩, ⟨.z, .t, .t, .t, .o, .z, .o, .o, .t, .o, .z⟩⟩) (.leaf ⟨[.sh1, .sh1], ⟨1, by decide⟩, ⟨.o, .o, .z, .o, .t, .z, .o, .z, .z, .o, .o⟩, ⟨.z, .o, .o, .t, .z, .t, .t, .o, .z, .z, .z⟩, ⟨.z, .o, .o, .t, .z, .z, .z, .o, .t, .t, .z⟩⟩) (.leaf ⟨[.sc2, .sh1], ⟨0, by decide⟩, ⟨.t, .z, .t, .t, .z, .z, .o, .o, .z, .o, .o⟩, ⟨.z, .t, .z, .o, .o, .z, .o, .o, .o, .t, .z⟩, ⟨.z, .t, .t, .t, .o, .z, .o, .o, .t, .o, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .sh1], ⟨4, by decide⟩, ⟨.t, .z, .t, .t, .t, .t, .o, .z, .o, .o, .o⟩, ⟨.z, .t, .t, .o, .z, .o, .z, .t, .o, .z, .z⟩, ⟨.z, .o, .t, .o, .o, .z, .o, .t, .t, .t, .z⟩⟩) (.leaf ⟨[.sh1, .sh1], ⟨2, by decide⟩, ⟨.o, .z, .o, .t, .z, .o, .z, .o, .t, .t, .o⟩, ⟨.z, .o, .z, .t, .o, .t, .o, .z, .o, .o, .z⟩, ⟨.z, .z, .z, .t, .o, .o, .z, .o, .t, .t, .z⟩⟩) (.leaf ⟨[.sh1, .sh1], ⟨4, by decide⟩, ⟨.t, .z, .t, .t, .t, .t, .o, .z, .o, .o, .o⟩, ⟨.z, .t, .t, .o, .z, .o, .z, .t, .o, .z, .z⟩, ⟨.z, .o, .t, .o, .o, .z, .o, .t, .t, .t, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sh1], ⟨9, by decide⟩, ⟨.o, .t, .t, .t, .z, .z, .z, .z, .t, .o, .o⟩, ⟨.z, .t, .o, .t, .z, .o, .z, .t, .t, .t, .z⟩, ⟨.z, .o, .o, .t, .z, .o, .z, .t, .t, .z, .z⟩⟩) (.leaf ⟨[.sh1, .sh1, .rev], ⟨0, by decide⟩, ⟨.t, .z, .t, .o, .o, .t, .o, .t, .t, .t, .o⟩, ⟨.z, .z, .o, .t, .z, .t, .o, .t, .o, .z, .z⟩, ⟨.z, .z, .o, .o, .t, .z, .t, .t, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sh1], ⟨9, by decide⟩, ⟨.o, .t, .t, .t, .z, .z, .z, .z, .t, .o, .o⟩, ⟨.z, .t, .o, .t, .z, .o, .z, .t, .t, .t, .z⟩, ⟨.z, .o, .o, .t, .z, .o, .z, .t, .t, .z, .z⟩⟩))) (.node (.node (.leaf ⟨[.sh1, .sc2], ⟨6, by decide⟩, ⟨.o, .o, .z, .t, .t, .t, .t, .o, .t, .z, .o⟩, ⟨.z, .t, .z, .z, .o, .t, .z, .t, .t, .z, .z⟩, ⟨.z, .t, .z, .o, .t, .z, .z, .t, .o, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev], ⟨4, by decide⟩, ⟨.o, .z, .o, .o, .t, .t, .o, .t, .t, .z, .t⟩, ⟨.z, .z, .t, .z, .t, .t, .o, .o, .o, .z, .z⟩, ⟨.z, .z, .o, .o, .t, .z, .t, .t, .o, .z, .z⟩⟩) (.leaf ⟨[.sh1, .sc2], ⟨6, by decide⟩, ⟨.o, .o, .z, .t, .t, .t, .t, .o, .t, .z, .o⟩, ⟨.z, .t, .z, .z, .o, .t, .z, .t, .t, .z, .z⟩, ⟨.z, .t, .z, .o, .t, .z, .z, .t, .o, .o, .z⟩⟩)) (.node (.leaf ⟨[.sc2, .sh1], ⟨2, by decide⟩, ⟨.t, .o, .t, .t, .o, .z, .o, .z, .t, .t, .o⟩, ⟨.z, .o, .t, .o, .o, .z, .t, .t, .o, .t, .z⟩, ⟨.z, .t, .o, .z, .t, .z, .o, .z, .t, .o, .z⟩⟩) (.leaf ⟨[.sh1, .sh1, .rev], ⟨9, by decide⟩, ⟨.t, .o, .o, .t, .z, .z, .t, .o, .o, .t, .o⟩, ⟨.z, .z, .o, .o, .t, .o, .o, .o, .t, .z, .z⟩, ⟨.z, .t, .o, .o, .t, .o, .o, .o, .t, .o, .z⟩⟩) (.leaf ⟨[.sc2, .sh1], ⟨2, by decide⟩, ⟨.t, .o, .t, .t, .o, .z, .o, .z, .t, .t, .o⟩, ⟨.z, .o, .t, .o, .o, .z, .t, .t, .o, .t, .z⟩, ⟨.z, .t, .o, .z, .t, .z, .o, .z, .t, .o, .z⟩⟩)) (.node (.leaf ⟨[.sc2, .sh1, .rev], ⟨1, by decide⟩, ⟨.t, .t, .z, .z, .t, .z, .o, .o, .z, .z, .t⟩, ⟨.z, .o, .t, .o, .z, .o, .o, .t, .z, .o, .z⟩, ⟨.z, .t, .z, .z, .z, .t, .z, .o, .z, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev], ⟨6, by decide⟩, ⟨.t, .z, .o, .z, .z, .t, .t, .o, .z, .z, .t⟩, ⟨.z, .o, .o, .o, .t, .t, .z, .t, .z, .z, .z⟩, ⟨.z, .t, .o, .t, .t, .o, .t, .o, .o, .z, .z⟩⟩) (.leaf ⟨[.sc2, .sh1, .rev], ⟨1, by decide⟩, ⟨.t, .t, .z, .z, .t, .z, .o, .o, .z, .z, .t⟩, ⟨.z, .o, .t, .o, .z, .o, .o, .t, .z, .o, .z⟩, ⟨.z, .t, .z, .z, .z, .t, .z, .o, .z, .o, .z⟩⟩))) (.node (.node (.leaf ⟨[.sh1, .sh1, .rev], ⟨1, by decide⟩, ⟨.o, .o, .z, .t, .z, .z, .z, .t, .z, .t, .t⟩, ⟨.z, .t, .o, .t, .z, .t, .t, .o, .z, .t, .z⟩, ⟨.z, .t, .o, .t, .z, .o, .t, .t, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .sh1, .rev], ⟨0, by decide⟩, ⟨.o, .t, .t, .t, .o, .t, .o, .o, .t, .z, .t⟩, ⟨.z, .z, .o, .t, .o, .t, .z, .t, .o, .z, .z⟩, ⟨.z, .z, .o, .t, .t, .z, .t, .o, .o, .z, .z⟩⟩) (.leaf ⟨[.sh1, .sh1, .rev], ⟨1, by decide⟩, ⟨.o, .o, .z, .t, .z, .z, .z, .t, .z, .t, .t⟩, ⟨.z, .t, .o, .t, .z, .t, .t, .o, .z, .t, .z⟩, ⟨.z, .t, .o, .t, .z, .o, .t, .t, .z, .t, .z⟩⟩)) (.node (.leaf ⟨[.sh1], ⟨1, by decide⟩, ⟨.t, .o, .z, .z, .t, .z, .o, .z, .z, .z, .o⟩, ⟨.z, .o, .t, .t, .z, .t, .o, .o, .z, .z, .z⟩, ⟨.z, .t, .z, .z, .z, .t, .o, .z, .t, .t, .z⟩⟩) (.leaf ⟨[.rev], ⟨1, by decide⟩, ⟨.o, .t, .z, .z, .o, .z, .t, .t, .z, .o, .t⟩, ⟨.z, .z, .z, .o, .z, .t, .z, .o, .z, .t, .z⟩, ⟨.z, .t, .t, .t, .z, .o, .o, .t, .z, .t, .z⟩⟩) (.leaf ⟨[.sh1], ⟨1, by decide⟩, ⟨.t, .o, .z, .z, .t, .z, .o, .z, .z, .z, .o⟩, ⟨.z, .o, .t, .t, .z, .t, .o, .o, .z, .z, .z⟩, ⟨.z, .t, .z, .z, .z, .t, .o, .z, .t, .t, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sc2, .sh1, .rev, .sh1], ⟨2, by decide⟩, ⟨.t, .t, .t, .o, .o, .t, .t, .z, .o, .t, .o⟩, ⟨.z, .o, .t, .z, .t, .t, .t, .t, .z, .o, .z⟩, ⟨.z, .t, .o, .o, .z, .o, .t, .t, .z, .z, .z⟩⟩) (.leaf ⟨[.sh1, .rev], ⟨1, by decide⟩, ⟨.t, .o, .z, .z, .t, .z, .o, .t, .z, .z, .t⟩, ⟨.z, .t, .t, .t, .z, .t, .o, .o, .z, .t, .z⟩, ⟨.z, .o, .z, .z, .z, .o, .z, .t, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev, .sh1], ⟨2, by decide⟩, ⟨.t, .t, .t, .o, .o, .t, .t, .z, .o, .t, .o⟩, ⟨.z, .o, .t, .z, .t, .t, .t, .t, .z, .o, .z⟩, ⟨.z, .t, .o, .o, .z, .o, .t, .t, .z, .z, .z⟩⟩)))) (.node (.node (.node (.leaf ⟨[.rev], ⟨2, by decide⟩, ⟨.o, .z, .t, .t, .z, .t, .z, .z, .o, .o, .t⟩, ⟨.z, .o, .o, .t, .t, .o, .z, .z, .z, .t, .z⟩, ⟨.z, .t, .t, .t, .z, .t, .o, .o, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2], ⟨6, by decide⟩, ⟨.o, .t, .t, .z, .z, .o, .o, .t, .z, .t, .t⟩, ⟨.z, .z, .t, .o, .z, .o, .o, .o, .z, .z, .z⟩, ⟨.z, .o, .o, .z, .t, .o, .t, .o, .o, .z, .z⟩⟩) (.leaf ⟨[.rev], ⟨2, by decide⟩, ⟨.o, .z, .t, .t, .z, .t, .z, .z, .o, .o, .t⟩, ⟨.z, .o, .o, .t, .t, .o, .z, .z, .z, .t, .z⟩, ⟨.z, .t, .t, .t, .z, .t, .o, .o, .z, .t, .z⟩⟩)) (.node (.leaf ⟨[], ⟨11, by decide⟩, ⟨.t, .z, .z, .t, .o, .z, .t, .t, .t, .t, .o⟩, ⟨.z, .z, .z, .z, .t, .t, .o, .z, .z, .o, .z⟩, ⟨.z, .z, .o, .z, .t, .t, .o, .z, .t, .o, .z⟩⟩) (.leaf ⟨[.sc2, .sh1], ⟨11, by decide⟩, ⟨.t, .o, .t, .z, .o, .t, .z, .z, .t, .z, .o⟩, ⟨.z, .z, .t, .z, .z, .o, .o, .z, .z, .t, .z⟩, ⟨.z, .z, .t, .t, .t, .z, .z, .t, .t, .t, .z⟩⟩) (.leaf ⟨[], ⟨11, by decide⟩, ⟨.t, .z, .z, .t, .o, .z, .t, .t, .t, .t, .o⟩, ⟨.z, .z, .z, .z, .t, .t, .o, .z, .z, .o, .z⟩, ⟨.z, .z, .o, .z, .t, .t, .o, .z, .t, .o, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .rev, .sc2], ⟨5, by decide⟩, ⟨.t, .z, .t, .t, .o, .t, .o, .t, .t, .t, .o⟩, ⟨.z, .o, .t, .t, .z, .t, .z, .t, .o, .t, .z⟩, ⟨.z, .o, .z, .z, .z, .o, .o, .t, .t, .t, .z⟩⟩) (.leaf ⟨[.sh1, .rev], ⟨11, by decide⟩, ⟨.t, .z, .t, .o, .z, .z, .z, .t, .z, .t, .t⟩, ⟨.z, .z, .t, .o, .t, .t, .t, .z, .z, .z, .z⟩, ⟨.z, .z, .t, .z, .z, .o, .z, .t, .o, .z, .z⟩⟩) (.leaf ⟨[.sh1, .rev, .sc2], ⟨5, by decide⟩, ⟨.t, .z, .t, .t, .o, .t, .o, .t, .t, .t, .o⟩, ⟨.z, .o, .t, .t, .z, .t, .z, .t, .o, .t, .z⟩, ⟨.z, .o, .z, .z, .z, .o, .o, .t, .t, .t, .z⟩⟩))) (.node (.node (.leaf ⟨[.rev, .sc2, .sh1, .rev], ⟨4, by decide⟩, ⟨.t, .z, .t, .o, .o, .o, .t, .t, .o, .z, .o⟩, ⟨.z, .z, .o, .t, .o, .o, .t, .z, .t, .z, .z⟩, ⟨.z, .z, .o, .o, .t, .z, .t, .t, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sc2], ⟨4, by decide⟩, ⟨.o, .o, .o, .o, .t, .t, .o, .t, .t, .t, .t⟩, ⟨.z, .z, .o, .t, .z, .z, .o, .o, .o, .z, .z⟩, ⟨.z, .o, .t, .z, .t, .t, .o, .z, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev], ⟨4, by decide⟩, ⟨.t, .z, .t, .o, .o, .o, .t, .t, .o, .z, .o⟩, ⟨.z, .z, .o, .t, .o, .o, .t, .z, .t, .z, .z⟩, ⟨.z, .z, .o, .o, .t, .z, .t, .t, .o, .z, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sc2], ⟨10, by decide⟩, ⟨.o, .z, .z, .z, .z, .z, .t, .z, .o, .o, .t⟩, ⟨.z, .z, .o, .o, .o, .z, .o, .z, .z, .t, .z⟩, ⟨.z, .t, .t, .o, .z, .t, .o, .t, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev, .sh1], ⟨1, by decide⟩, ⟨.t, .z, .z, .z, .t, .z, .o, .o, .z, .z, .o⟩, ⟨.z, .t, .t, .z, .o, .z, .t, .z, .o, .o, .z⟩, ⟨.z, .o, .z, .z, .z, .o, .t, .z, .o, .o, .z⟩⟩) (.leaf ⟨[.rev, .sc2], ⟨10, by decide⟩, ⟨.o, .z, .z, .z, .z, .z, .t, .z, .o, .o, .t⟩, ⟨.z, .z, .o, .o, .o, .z, .o, .z, .z, .t, .z⟩, ⟨.z, .t, .t, .o, .z, .t, .o, .t, .z, .t, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨10, by decide⟩, ⟨.t, .z, .o, .o, .t, .t, .t, .o, .o, .o, .o⟩, ⟨.z, .z, .o, .t, .o, .o, .z, .z, .o, .z, .z⟩, ⟨.z, .o, .z, .t, .t, .t, .z, .o, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨2, by decide⟩, ⟨.t, .o, .t, .t, .o, .o, .t, .z, .o, .o, .o⟩, ⟨.z, .t, .t, .z, .t, .o, .t, .o, .z, .t, .z⟩, ⟨.z, .o, .o, .t, .z, .t, .t, .o, .z, .z, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev, .sh1], ⟨10, by decide⟩, ⟨.t, .z, .o, .o, .t, .t, .t, .o, .o, .o, .o⟩, ⟨.z, .z, .o, .t, .o, .o, .z, .z, .o, .z, .z⟩, ⟨.z, .o, .z, .t, .t, .t, .z, .o, .o, .z, .z⟩⟩))) (.node (.node (.leaf ⟨[.sc2, .sh1], ⟨6, by decide⟩, ⟨.t, .o, .o, .o, .o, .z, .t, .t, .t, .o, .o⟩, ⟨.z, .o, .o, .t, .t, .z, .o, .z, .t, .z, .z⟩, ⟨.z, .t, .o, .z, .o, .t, .z, .o, .o, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev], ⟨2, by decide⟩, ⟨.t, .z, .t, .z, .t, .o, .o, .t, .o, .z, .t⟩, ⟨.z, .o, .t, .t, .o, .o, .z, .z, .z, .t, .z⟩, ⟨.z, .t, .o, .t, .z, .t, .t, .o, .z, .t, .z⟩⟩) (.leaf ⟨[.sc2, .sh1], ⟨6, by decide⟩, ⟨.t, .o, .o, .o, .o, .z, .t, .t, .t, .o, .o⟩, ⟨.z, .o, .o, .t, .t, .z, .o, .z, .t, .z, .z⟩, ⟨.z, .t, .o, .z, .o, .t, .z, .o, .o, .o, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sh1, .rev], ⟨6, by decide⟩, ⟨.t, .z, .z, .o, .t, .t, .z, .z, .o, .z, .t⟩, ⟨.z, .z, .z, .t, .z, .t, .t, .o, .o, .o, .z⟩, ⟨.z, .z, .o, .o, .t, .o, .t, .t, .o, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev], ⟨6, by decide⟩, ⟨.t, .z, .z, .t, .t, .o, .z, .z, .o, .z, .t⟩, ⟨.z, .z, .z, .o, .z, .o, .t, .t, .o, .t, .z⟩, ⟨.z, .z, .o, .t, .t, .t, .t, .o, .o, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev], ⟨6, by decide⟩, ⟨.t, .z, .z, .o, .t, .t, .z, .z, .o, .z, .t⟩, ⟨.z, .z, .z, .t, .z, .t, .t, .o, .o, .o, .z⟩, ⟨.z, .z, .o, .o, .t, .o, .t, .t, .o, .t, .z⟩⟩)) (.node (.leaf ⟨[.sh1, .rev, .sc2], ⟨2, by decide⟩, ⟨.o, .o, .o, .o, .z, .z, .o, .t, .o, .o, .t⟩, ⟨.z, .o, .z, .t, .z, .t, .z, .z, .z, .o, .z⟩, ⟨.z, .z, .z, .t, .z, .o, .z, .t, .z, .o, .z⟩⟩) (.leaf ⟨[.sc2, .sh1], ⟨5, by decide⟩, ⟨.t, .z, .z, .z, .t, .z, .t, .z, .t, .o, .o⟩, ⟨.z, .t, .t, .o, .z, .o, .z, .o, .o, .o, .z⟩, ⟨.z, .z, .z, .o, .o, .o, .o, .z, .o, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev, .sc2], ⟨2, by decide⟩, ⟨.o, .o, .o, .o, .z, .z, .o, .t, .o, .o, .t⟩, ⟨.z, .o, .z, .t, .z, .t, .z, .z, .z, .o, .z⟩, ⟨.z, .z, .z, .t, .z, .o, .z, .t, .z, .o, .z⟩⟩)))) (.node (.node (.node (.leaf ⟨[.rev, .sc2, .sh1, .rev], ⟨0, by decide⟩, ⟨.o, .t, .t, .t, .o, .t, .o, .z, .t, .o, .t⟩, ⟨.z, .z, .o, .z, .z, .z, .t, .t, .z, .o, .z⟩, ⟨.z, .z, .o, .z, .o, .t, .t, .z, .t, .o, .z⟩⟩) (.leaf ⟨[], ⟨15, by decide⟩, ⟨.t, .t, .z, .o, .o, .t, .t, .t, .t, .t, .o⟩, ⟨.z, .z, .z, .t, .z, .o, .z, .t, .z, .o, .z⟩, ⟨.z, .z, .o, .t, .z, .z, .t, .z, .z, .o, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev], ⟨0, by decide⟩, ⟨.o, .t, .t, .t, .o, .t, .o, .z, .t, .o, .t⟩, ⟨.z, .z, .o, .z, .z, .z, .t, .t, .z, .o, .z⟩, ⟨.z, .z, .o, .z, .o, .t, .t, .z, .t, .o, .z⟩⟩)) (.node (.leaf ⟨[.rev], ⟨15, by decide⟩, ⟨.o, .t, .t, .t, .t, .t, .o, .o, .z, .t, .t⟩, ⟨.z, .o, .z, .t, .z, .o, .z, .t, .z, .z, .z⟩, ⟨.z, .o, .z, .z, .t, .z, .z, .t, .o, .z, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev], ⟨2, by decide⟩, ⟨.t, .z, .o, .t, .o, .o, .t, .z, .t, .z, .t⟩, ⟨.z, .t, .z, .z, .z, .o, .o, .t, .t, .o, .z⟩, ⟨.z, .t, .z, .o, .t, .t, .z, .t, .o, .t, .z⟩⟩) (.leaf ⟨[.rev], ⟨15, by decide⟩, ⟨.o, .t, .t, .t, .t, .t, .o, .o, .z, .t, .t⟩, ⟨.z, .o, .z, .t, .z, .o, .z, .t, .z, .z, .z⟩, ⟨.z, .o, .z, .z, .t, .z, .z, .t, .o, .z, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sh1, .rev], ⟨4, by decide⟩, ⟨.t, .z, .t, .t, .o, .t, .t, .o, .o, .z, .o⟩, ⟨.z, .z, .o, .o, .o, .t, .t, .z, .t, .z, .z⟩, ⟨.z, .z, .o, .t, .t, .z, .t, .o, .o, .z, .z⟩⟩) (.leaf ⟨[.rev], ⟨10, by decide⟩, ⟨.o, .z, .z, .z, .z, .z, .t, .z, .o, .t, .t⟩, ⟨.z, .z, .o, .t, .o, .z, .o, .z, .z, .o, .z⟩, ⟨.z, .o, .t, .t, .z, .o, .o, .o, .z, .o, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev], ⟨4, by decide⟩, ⟨.t, .z, .t, .t, .o, .t, .t, .o, .o, .z, .o⟩, ⟨.z, .z, .o, .o, .o, .t, .t, .z, .t, .z, .z⟩, ⟨.z, .z, .o, .t, .t, .z, .t, .o, .o, .z, .z⟩⟩))) (.node (.node (.leaf ⟨[.sc2, .sh1, .rev, .sh1], ⟨10, by decide⟩, ⟨.o, .t, .o, .t, .t, .o, .t, .t, .o, .z, .t⟩, ⟨.z, .z, .o, .z, .z, .t, .o, .o, .o, .z, .z⟩, ⟨.z, .z, .o, .t, .z, .o, .t, .o, .z, .t, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1], ⟨9, by decide⟩, ⟨.o, .o, .t, .o, .z, .z, .z, .z, .t, .t, .o⟩, ⟨.z, .o, .o, .o, .z, .t, .z, .o, .t, .o, .z⟩, ⟨.z, .t, .o, .o, .z, .t, .z, .o, .t, .z, .z⟩⟩) (.leaf ⟨[.sc2, .sh1, .rev, .sh1], ⟨10, by decide⟩, ⟨.o, .t, .o, .t, .t, .o, .t, .t, .o, .z, .t⟩, ⟨.z, .z, .o, .z, .z, .t, .o, .o, .o, .z, .z⟩, ⟨.z, .z, .o, .t, .z, .o, .t, .o, .z, .t, .z⟩⟩)) (.node (.leaf ⟨[.sc2], ⟨10, by decide⟩, ⟨.t, .o, .o, .z, .t, .z, .z, .z, .z, .z, .o⟩, ⟨.z, .t, .z, .z, .o, .z, .o, .o, .o, .z, .z⟩, ⟨.z, .t, .z, .t, .o, .t, .z, .o, .t, .t, .z⟩⟩) (.leaf ⟨[.sc2, .sh1], ⟨9, by decide⟩, ⟨.o, .t, .t, .z, .z, .z, .z, .o, .t, .o, .o⟩, ⟨.z, .o, .t, .o, .z, .t, .z, .o, .o, .o, .z⟩, ⟨.z, .z, .t, .o, .z, .t, .z, .o, .o, .t, .z⟩⟩) (.leaf ⟨[.sc2], ⟨10, by decide⟩, ⟨.t, .o, .o, .z, .t, .z, .z, .z, .z, .z, .o⟩, ⟨.z, .t, .z, .z, .o, .z, .o, .o, .o, .z, .z⟩, ⟨.z, .t, .z, .t, .o, .t, .z, .o, .t, .t, .z⟩⟩)) (.node (.leaf ⟨[], ⟨10, by decide⟩, ⟨.t, .t, .o, .z, .t, .z, .z, .z, .z, .z, .o⟩, ⟨.z, .o, .z, .z, .o, .z, .o, .t, .o, .z, .z⟩, ⟨.z, .o, .z, .o, .o, .o, .z, .t, .t, .o, .z⟩⟩) (.leaf ⟨[.rev, .sc2, .sh1, .rev, .sh1], ⟨10, by decide⟩, ⟨.t, .z, .o, .t, .t, .o, .t, .t, .o, .t, .o⟩, ⟨.z, .z, .o, .o, .o, .t, .z, .z, .o, .z, .z⟩, ⟨.z, .t, .z, .o, .t, .o, .z, .t, .o, .z, .z⟩⟩) (.leaf ⟨[], ⟨10, by decide⟩, ⟨.t, .t, .o, .z, .t, .z, .z, .z, .z, .z, .o⟩, ⟨.z, .o, .z, .z, .o, .z, .o, .t, .o, .z, .z⟩, ⟨.z, .o, .z, .o, .o, .o, .z, .t, .t, .o, .z⟩⟩))) (.node (.node (.leaf ⟨[.sh1], ⟨9, by decide⟩, ⟨.o, .o, .t, .z, .z, .z, .z, .t, .t, .t, .o⟩, ⟨.z, .t, .t, .t, .z, .o, .z, .t, .o, .t, .z⟩, ⟨.z, .z, .t, .t, .z, .o, .z, .t, .o, .o, .z⟩⟩) (.leaf ⟨[.sh1, .rev, .sh1], ⟨13, by decide⟩, ⟨.o, .z, .o, .z, .o, .z, .z, .o, .z, .t, .o⟩, ⟨.z, .t, .z, .t, .t, .o, .z, .o, .o, .z, .z⟩, ⟨.z, .o, .t, .z, .o, .o, .o, .z, .t, .o, .z⟩⟩) (.leaf ⟨[.sh1], ⟨9, by decide⟩, ⟨.o, .o, .t, .z, .z, .z, .z, .t, .t, .t, .o⟩, ⟨.z, .t, .t, .t, .z, .o, .z, .t, .o, .t, .z⟩, ⟨.z, .z, .t, .t, .z, .o, .z, .t, .o, .o, .z⟩⟩)) (.node (.leaf ⟨[.rev, .sh1, .rev], ⟨0, by decide⟩, ⟨.o, .o, .t, .o, .o, .o, .o, .z, .t, .t, .t⟩, ⟨.z, .z, .o, .z, .z, .z, .t, .o, .z, .t, .z⟩, ⟨.z, .z, .o, .z, .o, .o, .t, .z, .t, .t, .z⟩⟩) (.leaf ⟨[.sc2, .sh1, .rev, .sh1], ⟨3, by decide⟩, ⟨.o, .o, .o, .z, .t, .t, .z, .t, .o, .o, .t⟩, ⟨.z, .z, .t, .o, .t, .o, .z, .t, .t, .t, .z⟩, ⟨.z, .t, .t, .t, .o, .t, .t, .o, .o, .t, .z⟩⟩) (.leaf ⟨[.rev, .sh1, .rev], ⟨0, by decide⟩, ⟨.o, .o, .t, .o, .o, .o, .o, .z, .t, .t, .t⟩, ⟨.z, .z, .o, .z, .z, .z, .t, .o, .z, .t, .z⟩, ⟨.z, .z, .o, .z, .o, .o, .t, .z, .t, .t, .z⟩⟩)) (.leaf ⟨[.sh1], ⟨10, by decide⟩, ⟨.t, .o, .o, .t, .t, .z, .z, .z, .z, .o, .o⟩, ⟨.z, .z, .o, .z, .z, .t, .o, .o, .o, .z, .z⟩, ⟨.z, .o, .z, .t, .z, .t, .o, .z, .t, .o, .z⟩⟩)))))

def genPV : Gen3 → Vn → Vn
  | .rev, v => ⟨v.c10, v.c9, v.c8, v.c7, v.c6, v.c5, v.c4, v.c3, v.c2, v.c1, v.c0⟩
  | .sc2, v => ⟨v.c0, (t3Neg v.c1), v.c2, (t3Neg v.c3), v.c4, (t3Neg v.c5), v.c6, (t3Neg v.c7), v.c8, (t3Neg v.c9), v.c10⟩
  | .sh1, v => ⟨(t3Add v.c0 (t3Add v.c1 (t3Add v.c2 (t3Add v.c3 (t3Add v.c4 (t3Add v.c5 (t3Add v.c6 (t3Add v.c7 (t3Add v.c8 (t3Add v.c9 v.c10)))))))))), (t3Add v.c1 (t3Add (t3Neg v.c2) (t3Add v.c4 (t3Add (t3Neg v.c5) (t3Add v.c7 (t3Add (t3Neg v.c8) v.c10)))))), (t3Add v.c2 (t3Add v.c5 v.c8)), (t3Add v.c3 (t3Add v.c4 (t3Add v.c5 (t3Add (t3Neg v.c6) (t3Add (t3Neg v.c7) (t3Neg v.c8)))))), (t3Add v.c4 (t3Add (t3Neg v.c5) (t3Add (t3Neg v.c7) v.c8))), (t3Add v.c5 (t3Neg v.c8)), (t3Add v.c6 (t3Add v.c7 v.c8)), (t3Add v.c7 (t3Neg v.c8)), v.c8, (t3Add v.c9 v.c10), v.c10⟩
  | .neg, v => ⟨(t3Neg v.c0), (t3Neg v.c1), (t3Neg v.c2), (t3Neg v.c3), (t3Neg v.c4), (t3Neg v.c5), (t3Neg v.c6), (t3Neg v.c7), (t3Neg v.c8), (t3Neg v.c9), (t3Neg v.c10)⟩

def wordPV : List Gen3 → Vn → Vn
  | [], v => v
  | g :: gs, v => genPV g (wordPV gs v)

def genPMatT3 : Gen3 → Fin 11 → Fin 11 → T3
  | .rev, i, j => match i.val, j.val with
    | 0, 10 => .o
    | 1, 9 => .o
    | 2, 8 => .o
    | 3, 7 => .o
    | 4, 6 => .o
    | 5, 5 => .o
    | 6, 4 => .o
    | 7, 3 => .o
    | 8, 2 => .o
    | 9, 1 => .o
    | 10, 0 => .o
    | _, _ => .z
  | .sc2, i, j => match i.val, j.val with
    | 0, 0 => .o
    | 1, 1 => .t
    | 2, 2 => .o
    | 3, 3 => .t
    | 4, 4 => .o
    | 5, 5 => .t
    | 6, 6 => .o
    | 7, 7 => .t
    | 8, 8 => .o
    | 9, 9 => .t
    | 10, 10 => .o
    | _, _ => .z
  | .sh1, i, j => match i.val, j.val with
    | 0, 0 => .o
    | 0, 1 => .o
    | 0, 2 => .o
    | 0, 3 => .o
    | 0, 4 => .o
    | 0, 5 => .o
    | 0, 6 => .o
    | 0, 7 => .o
    | 0, 8 => .o
    | 0, 9 => .o
    | 0, 10 => .o
    | 1, 1 => .o
    | 1, 2 => .t
    | 1, 4 => .o
    | 1, 5 => .t
    | 1, 7 => .o
    | 1, 8 => .t
    | 1, 10 => .o
    | 2, 2 => .o
    | 2, 5 => .o
    | 2, 8 => .o
    | 3, 3 => .o
    | 3, 4 => .o
    | 3, 5 => .o
    | 3, 6 => .t
    | 3, 7 => .t
    | 3, 8 => .t
    | 4, 4 => .o
    | 4, 5 => .t
    | 4, 7 => .t
    | 4, 8 => .o
    | 5, 5 => .o
    | 5, 8 => .t
    | 6, 6 => .o
    | 6, 7 => .o
    | 6, 8 => .o
    | 7, 7 => .o
    | 7, 8 => .t
    | 8, 8 => .o
    | 9, 9 => .o
    | 9, 10 => .o
    | 10, 10 => .o
    | _, _ => .z
  | .neg, i, j => match i.val, j.val with
    | 0, 0 => .t
    | 1, 1 => .t
    | 2, 2 => .t
    | 3, 3 => .t
    | 4, 4 => .t
    | 5, 5 => .t
    | 6, 6 => .t
    | 7, 7 => .t
    | 8, 8 => .t
    | 9, 9 => .t
    | 10, 10 => .t
    | _, _ => .z

theorem genMatU_eq_rev (i j : Fin 11) : toT3 (genMatU 11 .rev j i) = genPMatT3 .rev i j := by revert i j; decide
theorem genMatU_eq_sc2 (i j : Fin 11) : toT3 (genMatU 11 .sc2 j i) = genPMatT3 .sc2 i j := by revert i j; decide
theorem genMatU_eq_neg (i j : Fin 11) : toT3 (genMatU 11 .neg j i) = genPMatT3 .neg i j := by revert i j; decide
theorem genMatU_eq_sh1 (i j : Fin 11) : toT3 (genMatU 11 .sh1 j i) = genPMatT3 .sh1 i j := by
  rcases j with ⟨val, hlt⟩
  have hcases : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨0, by decide⟩ i) = genPMatT3 .sh1 i ⟨0, by decide⟩) i
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨1, by decide⟩ i) = genPMatT3 .sh1 i ⟨1, by decide⟩) i
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨2, by decide⟩ i) = genPMatT3 .sh1 i ⟨2, by decide⟩) i
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨3, by decide⟩ i) = genPMatT3 .sh1 i ⟨3, by decide⟩) i
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨4, by decide⟩ i) = genPMatT3 .sh1 i ⟨4, by decide⟩) i
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨5, by decide⟩ i) = genPMatT3 .sh1 i ⟨5, by decide⟩) i
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨6, by decide⟩ i) = genPMatT3 .sh1 i ⟨6, by decide⟩) i
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨7, by decide⟩ i) = genPMatT3 .sh1 i ⟨7, by decide⟩) i
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨8, by decide⟩ i) = genPMatT3 .sh1 i ⟨8, by decide⟩) i
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨9, by decide⟩ i) = genPMatT3 .sh1 i ⟨9, by decide⟩) i
  · exact (by decide : ∀ i : Fin 11, toT3 (genMatU 11 .sh1 ⟨10, by decide⟩ i) = genPMatT3 .sh1 i ⟨10, by decide⟩) i
theorem genMatU_eq_genPMatT3 (g : Gen3) (i j : Fin 11) : toT3 (genMatU 11 g j i) = genPMatT3 g i j := by
  cases g
  · exact genMatU_eq_rev i j
  · exact genMatU_eq_sc2 i j
  · exact genMatU_eq_sh1 i j
  · exact genMatU_eq_neg i j

theorem applyGenP_vToF3_rev (v : Vn) : applyGenP .rev (vToF3 v) = vToF3 (genPV .rev v) := by
  funext i; have heq : ∀ x y : F3, toT3 x = toT3 y → x = y := fun x y h => by rw [← ofT3_toT3 x, ← ofT3_toT3 y, h]
  apply heq
  have h1 : toT3 (applyGenP .rev (vToF3 v) i) = sumT3 (List.finRange 11) (fun j => t3Mul (genPMatT3 .rev i j) (toT3 (vToF3 v j))) := by
    have hdef : applyGenP .rev (vToF3 v) i = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .rev j i) (vToF3 v j)) := rfl
    rw [hdef, toT3_sumF3]; congr 1; funext j; rw [toT3_mul, genMatU_eq_genPMatT3]
  rw [h1]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]
  rcases i with ⟨val, hlt⟩
  have hcases : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]

theorem applyGenP_vToF3_sc2 (v : Vn) : applyGenP .sc2 (vToF3 v) = vToF3 (genPV .sc2 v) := by
  funext i; have heq : ∀ x y : F3, toT3 x = toT3 y → x = y := fun x y h => by rw [← ofT3_toT3 x, ← ofT3_toT3 y, h]
  apply heq
  have h1 : toT3 (applyGenP .sc2 (vToF3 v) i) = sumT3 (List.finRange 11) (fun j => t3Mul (genPMatT3 .sc2 i j) (toT3 (vToF3 v j))) := by
    have hdef : applyGenP .sc2 (vToF3 v) i = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sc2 j i) (vToF3 v j)) := rfl
    rw [hdef, toT3_sumF3]; congr 1; funext j; rw [toT3_mul, genMatU_eq_genPMatT3]
  rw [h1]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]
  rcases i with ⟨val, hlt⟩
  have hcases : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]

theorem applyGenP_vToF3_neg (v : Vn) : applyGenP .neg (vToF3 v) = vToF3 (genPV .neg v) := by
  funext i; have heq : ∀ x y : F3, toT3 x = toT3 y → x = y := fun x y h => by rw [← ofT3_toT3 x, ← ofT3_toT3 y, h]
  apply heq
  have h1 : toT3 (applyGenP .neg (vToF3 v) i) = sumT3 (List.finRange 11) (fun j => t3Mul (genPMatT3 .neg i j) (toT3 (vToF3 v j))) := by
    have hdef : applyGenP .neg (vToF3 v) i = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .neg j i) (vToF3 v j)) := rfl
    rw [hdef, toT3_sumF3]; congr 1; funext j; rw [toT3_mul, genMatU_eq_genPMatT3]
  rw [h1]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]
  rcases i with ⟨val, hlt⟩
  have hcases : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
  · dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]

theorem applyGenP_vToF3_sh1_0 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨0, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨0, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨0, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨0, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨0, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨0, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1_1 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨1, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨1, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨1, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨1, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨1, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨1, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1_2 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨2, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨2, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨2, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨2, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨2, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨2, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1_3 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨3, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨3, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨3, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨3, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨3, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨3, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1_4 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨4, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨4, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨4, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨4, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨4, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨4, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1_5 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨5, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨5, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨5, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨5, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨5, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨5, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1_6 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨6, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨6, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨6, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨6, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨6, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨6, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1_7 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨7, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨7, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨7, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨7, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨7, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨7, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1_8 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨8, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨8, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨8, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨8, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨8, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨8, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1_9 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨9, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨9, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨9, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨9, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨9, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨9, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1_10 (v : Vn) : toT3 (applyGenP .sh1 (vToF3 v) ⟨10, by decide⟩) = toT3 (vToF3 (genPV .sh1 v) ⟨10, by decide⟩) := by
  have hdef : applyGenP .sh1 (vToF3 v) ⟨10, by decide⟩ = sumF3 (List.finRange 11) (fun j => f3Mul (genMatU 11 .sh1 j ⟨10, by decide⟩) (vToF3 v j)) := rfl
  rw [hdef, toT3_sumF3]
  have hcon : (fun j => toT3 (f3Mul (genMatU 11 .sh1 j ⟨10, by decide⟩) (vToF3 v j))) = (fun j => t3Mul (genPMatT3 .sh1 ⟨10, by decide⟩ j) (toT3 (vToF3 v j))) := funext (fun j => by rw [toT3_mul, genMatU_eq_genPMatT3])
  rw [hcon]
  have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  have hneg : ∀ x : T3, t3Mul .t x = t3Neg x := by intro x; cases x <;> rfl
  rw [hfr]; dsimp only [sumT3, genPMatT3, vToF3, genPV]; simp only [toT3_ofT3, t3Mul_z_left, t3Mul_o_left, hneg, t3Add_z_left, t3Add_z_right]
theorem applyGenP_vToF3_sh1 (v : Vn) : applyGenP .sh1 (vToF3 v) = vToF3 (genPV .sh1 v) := by
  funext i; have heq : ∀ x y : F3, toT3 x = toT3 y → x = y := fun x y h => by rw [← ofT3_toT3 x, ← ofT3_toT3 y, h]
  apply heq
  rcases i with ⟨val, hlt⟩
  have hcases : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact applyGenP_vToF3_sh1_0 v
  · exact applyGenP_vToF3_sh1_1 v
  · exact applyGenP_vToF3_sh1_2 v
  · exact applyGenP_vToF3_sh1_3 v
  · exact applyGenP_vToF3_sh1_4 v
  · exact applyGenP_vToF3_sh1_5 v
  · exact applyGenP_vToF3_sh1_6 v
  · exact applyGenP_vToF3_sh1_7 v
  · exact applyGenP_vToF3_sh1_8 v
  · exact applyGenP_vToF3_sh1_9 v
  · exact applyGenP_vToF3_sh1_10 v

theorem applyGenP_vToF3 (g : Gen3) (v : Vn) : applyGenP g (vToF3 v) = vToF3 (genPV g v) := by
  cases g
  · exact applyGenP_vToF3_rev v
  · exact applyGenP_vToF3_sc2 v
  · exact applyGenP_vToF3_sh1 v
  · exact applyGenP_vToF3_neg v

theorem dotF3_applyWordU_wordPV (gs : List Gen3) (u : Fin 11 → F3) (p : Vn) :
    dotF3 (applyWordU gs u) (vToF3 p) = dotF3 u (vToF3 (wordPV gs p)) := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih => simp only [applyWordU, wordPV]; rw [ih, dotF3_applyGenU, applyGenP_vToF3]

def checkWitEntry (wd : WitData) : Bool :=
  (wd.p == wordPV wd.wg (baseWit wd.b).1) && (wd.d1 == wordPV wd.wg (baseWit wd.b).2.1) && (wd.d2 == wordPV wd.wg (baseWit wd.b).2.2)

theorem witTree_valid : wtreeAll checkWitEntry witTree = true := rfl

def witKills (wd : WitData) (v : Vn) : Bool := (dotVn v wd.p == .z) && (dotVn v wd.d1 == .z) && (dotVn v wd.d2 == .z)

theorem witKills_contra (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (t0 : Fin 26) (path : List T3)
    (hk : witKills (wtreeLookup witTree path) (f3ToV (u t0)) = true) : False := by
  let wd := wtreeLookup witTree path
  have hval := wtreeLookup_spec checkWitEntry witTree path witTree_valid
  simp only [checkWitEntry, Bool.and_eq_true, beq_iff_eq] at hval
  obtain ⟨v', w', h'⟩ := IsScheme3F3_Pn_word (by decide) wd.wg h
  simp only [witKills, Bool.and_eq_true, beq_iff_eq] at hk
  have hp0 : dotF3 (applyWordU wd.wg (u t0)) (vToF3 (baseWit wd.b).1) = f3Zero := by
    rw [dotF3_applyWordU_wordPV, ← hval.1.1]; exact dotF3_eq_zero_of_dotVn _ _ (by rw [f3ToV_vToF3]; exact hk.1.1)
  have hd10 : dotF3 (applyWordU wd.wg (u t0)) (vToF3 (baseWit wd.b).2.1) = f3Zero := by
    rw [dotF3_applyWordU_wordPV, ← hval.1.2]; exact dotF3_eq_zero_of_dotVn _ _ (by rw [f3ToV_vToF3]; exact hk.1.2)
  have hd20 : dotF3 (applyWordU wd.wg (u t0)) (vToF3 (baseWit wd.b).2.2) = f3Zero := by
    rw [dotF3_applyWordU_wordPV, ← hval.2]; exact dotF3_eq_zero_of_dotVn _ _ (by rw [f3ToV_vToF3]; exact hk.2)
  exact baseWit_kill wd.b _ v' w' h' t0 hp0 hd10 hd20

def remList : List Vn := [
  ⟨.o, .z, .z, .z, .z, .z, .z, .z, .z, .z, .z⟩,
  ⟨.t, .z, .z, .z, .z, .z, .z, .z, .z, .z, .z⟩,
  ⟨.z, .z, .z, .z, .z, .z, .z, .z, .z, .z, .o⟩,
  ⟨.z, .z, .z, .z, .z, .z, .z, .z, .z, .z, .t⟩,
  ⟨.o, .o, .o, .o, .o, .o, .o, .o, .o, .o, .o⟩,
  ⟨.t, .t, .t, .t, .t, .t, .t, .t, .t, .t, .t⟩,
  ⟨.o, .t, .o, .t, .o, .t, .o, .t, .o, .t, .o⟩,
  ⟨.t, .o, .t, .o, .t, .o, .t, .o, .t, .o, .t⟩
]

def isRem (v : Vn) : Bool := remList.any (fun x => x == v)

theorem shift1MatA_eq_ofT3 (i j : Fin 11) : shift1MatA 11 i j = ofT3 (genPMatT3 .sh1 j i) := by
  rw [← genMatU_eq_sh1 j i]; exact (ofT3_toT3 _).symm
theorem isRem_gen_closed (g : Gen3) :
    remList.all (fun v => isRem (f3ToV (applyGenU g (vToF3 v)))) = true := by
  cases g
  · decide
  · decide
  · have hsh : shift1MatA 11 = fun i j => ofT3 (genPMatT3 .sh1 j i) := funext (fun i => funext (shift1MatA_eq_ofT3 i))
    unfold applyGenU; rw [hsh]; decide
  · decide

theorem isRem_applyWordU (gs : List Gen3) (u : Fin 11 → F3) (h : isRem (f3ToV u) = true) :
    isRem (f3ToV (applyWordU gs u)) = true := by
  induction gs generalizing u with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    simp only [isRem, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨v0, hv0, heq⟩ := h
    have hu : u = vToF3 v0 := by rw [← vToF3_f3ToV u, ← heq]
    rw [hu]; exact List.all_eq_true.mp (isRem_gen_closed g) v0 hv0

theorem inv_rev : matMulF3 (revMat 11) (revMat 11) = idMatF3 11 := by funext i j; revert i j; decide
theorem inv_sc2 : matMulF3 (scale2Mat 11) (scale2Mat 11) = idMatF3 11 := by funext i j; revert i j; decide
theorem inv_neg : matMulF3 (negMat 11) (negMat 11) = idMatF3 11 := by funext i j; revert i j; decide
theorem inv_sh1 : matMulF3 (matMulF3 (shift1MatA 11) (shift1MatA 11)) (shift1MatA 11) = idMatF3 11 := by
  have hsh : shift1MatA 11 = fun i j => ofT3 (genPMatT3 .sh1 j i) := funext (fun i => funext (shift1MatA_eq_ofT3 i))
  rw [hsh]; funext i j
  rcases i with ⟨val, hlt⟩
  have hcases : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨0, by decide⟩ j = idMatF3 11 ⟨0, by decide⟩ j) j
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨1, by decide⟩ j = idMatF3 11 ⟨1, by decide⟩ j) j
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨2, by decide⟩ j = idMatF3 11 ⟨2, by decide⟩ j) j
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨3, by decide⟩ j = idMatF3 11 ⟨3, by decide⟩ j) j
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨4, by decide⟩ j = idMatF3 11 ⟨4, by decide⟩ j) j
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨5, by decide⟩ j = idMatF3 11 ⟨5, by decide⟩ j) j
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨6, by decide⟩ j = idMatF3 11 ⟨6, by decide⟩ j) j
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨7, by decide⟩ j = idMatF3 11 ⟨7, by decide⟩ j) j
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨8, by decide⟩ j = idMatF3 11 ⟨8, by decide⟩ j) j
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨9, by decide⟩ j = idMatF3 11 ⟨9, by decide⟩ j) j
  · exact (by decide : ∀ j : Fin 11, matMulF3 (matMulF3 (fun i j => ofT3 (genPMatT3 .sh1 j i)) (fun i j => ofT3 (genPMatT3 .sh1 j i))) (fun i j => ofT3 (genPMatT3 .sh1 j i)) ⟨10, by decide⟩ j = idMatF3 11 ⟨10, by decide⟩ j) j

theorem isRem_of_applyWordU (gs : List Gen3) (u : Fin 11 → F3) (h : isRem (f3ToV (applyWordU gs u)) = true) :
    isRem (f3ToV u) = true := by
  have h1 := isRem_applyWordU (invWord gs) (applyWordU gs u) h
  rwa [applyWordU_invWord inv_rev inv_sc2 inv_neg inv_sh1 gs u] at h1

def orbRep (oid : Fin 30) : V6 := match oid.val with
  | 0 => ⟨.z, .z, .z, .z, .z, .z⟩
  | 1 => ⟨.z, .z, .z, .z, .z, .o⟩
  | 2 => ⟨.z, .z, .z, .z, .o, .o⟩
  | 3 => ⟨.z, .z, .z, .z, .o, .t⟩
  | 4 => ⟨.z, .z, .z, .o, .o, .o⟩
  | 5 => ⟨.z, .z, .z, .o, .o, .t⟩
  | 6 => ⟨.z, .z, .o, .z, .o, .z⟩
  | 7 => ⟨.z, .z, .o, .z, .o, .o⟩
  | 8 => ⟨.z, .z, .o, .z, .o, .t⟩
  | 9 => ⟨.z, .z, .o, .z, .t, .o⟩
  | 10 => ⟨.z, .z, .o, .o, .z, .o⟩
  | 11 => ⟨.z, .z, .o, .o, .z, .t⟩
  | 12 => ⟨.z, .z, .o, .o, .o, .o⟩
  | 13 => ⟨.z, .z, .o, .o, .o, .t⟩
  | 14 => ⟨.z, .z, .o, .o, .t, .o⟩
  | 15 => ⟨.z, .z, .o, .t, .o, .o⟩
  | 16 => ⟨.z, .o, .o, .z, .o, .o⟩
  | 17 => ⟨.z, .o, .o, .z, .o, .t⟩
  | 18 => ⟨.z, .o, .o, .z, .t, .o⟩
  | 19 => ⟨.z, .o, .o, .o, .o, .o⟩
  | 20 => ⟨.z, .o, .o, .o, .o, .t⟩
  | 21 => ⟨.z, .o, .o, .o, .t, .o⟩
  | 22 => ⟨.z, .o, .o, .o, .t, .t⟩
  | 23 => ⟨.z, .o, .t, .z, .t, .t⟩
  | 24 => ⟨.z, .o, .t, .o, .o, .o⟩
  | 25 => ⟨.z, .o, .t, .o, .t, .t⟩
  | 26 => ⟨.z, .o, .t, .t, .o, .o⟩
  | 27 => ⟨.o, .o, .o, .o, .o, .o⟩
  | 28 => ⟨.o, .o, .o, .o, .o, .t⟩
  | 29 => ⟨.o, .o, .t, .o, .o, .o⟩
  | _ => ⟨.z, .z, .z, .z, .z, .z⟩

def yTable (y : V6) : Fin 30 × List Gen3 :=
  match y.y0 with
  | .z =>
    match y.y1 with
    | .z =>
      match y.y2 with
      | .z =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨0, by decide⟩, [])
            | .o => (⟨1, by decide⟩, [])
            | .t => (⟨1, by decide⟩, [.neg])
          | .o =>
            match y.y5 with
            | .z => (⟨1, by decide⟩, [.sc2])
            | .o => (⟨2, by decide⟩, [])
            | .t => (⟨3, by decide⟩, [])
          | .t =>
            match y.y5 with
            | .z => (⟨1, by decide⟩, [.sh1])
            | .o => (⟨3, by decide⟩, [.sc2])
            | .t => (⟨2, by decide⟩, [.neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨1, by decide⟩, [.rev, .sh1, .rev])
            | .o => (⟨2, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨3, by decide⟩, [.rev, .sh1, .rev, .sc2])
          | .o =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .o => (⟨4, by decide⟩, [])
            | .t => (⟨5, by decide⟩, [])
          | .t =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.rev, .sh1, .sh1, .rev])
            | .o => (⟨5, by decide⟩, [.sc2])
            | .t => (⟨5, by decide⟩, [.rev, .sh1, .rev, .neg])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨1, by decide⟩, [.sh1, .rev])
            | .o => (⟨3, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨2, by decide⟩, [.rev, .sh1, .rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .o => (⟨5, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨5, by decide⟩, [.sc2, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.rev, .sc2, .sh1, .rev, .neg])
            | .o => (⟨5, by decide⟩, [.neg])
            | .t => (⟨4, by decide⟩, [.neg])
      | .o =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨1, by decide⟩, [.rev])
            | .o => (⟨2, by decide⟩, [.sh1, .rev, .sh1, .neg])
            | .t => (⟨3, by decide⟩, [.sh1, .rev, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨6, by decide⟩, [])
            | .o => (⟨7, by decide⟩, [])
            | .t => (⟨8, by decide⟩, [])
          | .t =>
            match y.y5 with
            | .z => (⟨6, by decide⟩, [.sh1, .rev])
            | .o => (⟨9, by decide⟩, [])
            | .t => (⟨9, by decide⟩, [.rev, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.sh1, .rev])
            | .o => (⟨10, by decide⟩, [])
            | .t => (⟨11, by decide⟩, [])
          | .o =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨12, by decide⟩, [])
            | .t => (⟨13, by decide⟩, [])
          | .t =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.sh1, .rev])
            | .o => (⟨14, by decide⟩, [])
            | .t => (⟨13, by decide⟩, [.rev, .sc2, .sh1, .rev, .neg])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.sh1, .rev])
            | .o => (⟨10, by decide⟩, [.rev])
            | .t => (⟨10, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sc2, .sh1, .rev, .neg])
            | .o => (⟨15, by decide⟩, [])
            | .t => (⟨14, by decide⟩, [.rev, .sc2, .sh1, .rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.sh1, .rev])
            | .o => (⟨15, by decide⟩, [.rev, .sc2, .sh1, .rev, .neg])
            | .t => (⟨12, by decide⟩, [.rev, .sc2, .sh1, .rev, .neg])
      | .t =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨1, by decide⟩, [.rev, .neg])
            | .o => (⟨3, by decide⟩, [.rev, .sh1, .rev, .sh1])
            | .t => (⟨2, by decide⟩, [.sh1, .rev, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨6, by decide⟩, [.rev, .sh1, .sh1])
            | .o => (⟨9, by decide⟩, [.rev, .sh1, .rev, .sh1, .neg])
            | .t => (⟨9, by decide⟩, [.neg])
          | .t =>
            match y.y5 with
            | .z => (⟨6, by decide⟩, [.neg])
            | .o => (⟨8, by decide⟩, [.neg])
            | .t => (⟨7, by decide⟩, [.neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨10, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨10, by decide⟩, [.rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨12, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨15, by decide⟩, [.rev, .sc2, .sh1, .rev])
          | .t =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .o => (⟨14, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨15, by decide⟩, [.neg])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨11, by decide⟩, [.rev])
            | .t => (⟨10, by decide⟩, [.neg])
          | .o =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨13, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨14, by decide⟩, [.neg])
          | .t =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sh1, .rev])
            | .o => (⟨13, by decide⟩, [.neg])
            | .t => (⟨12, by decide⟩, [.neg])
    | .o =>
      match y.y2 with
      | .z =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨1, by decide⟩, [.rev, .sh1])
            | .o => (⟨6, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨6, by decide⟩, [.rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1])
            | .o => (⟨9, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1, .neg])
            | .t => (⟨8, by decide⟩, [.sc2, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .o => (⟨9, by decide⟩, [.sc2, .neg])
            | .t => (⟨7, by decide⟩, [.sc2, .neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.sc2, .sh1, .rev, .neg])
            | .o => (⟨7, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨9, by decide⟩, [.rev, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.rev, .sh1, .rev])
            | .o => (⟨12, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨14, by decide⟩, [.rev, .sh1, .rev])
          | .t =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.rev, .sh1])
            | .o => (⟨15, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨15, by decide⟩, [.sc2, .neg])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.sh1, .sh1, .rev])
            | .o => (⟨8, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨9, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨11, by decide⟩, [.sh1])
            | .o => (⟨13, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨13, by decide⟩, [.sc2, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.sh1])
            | .o => (⟨14, by decide⟩, [.sc2, .neg])
            | .t => (⟨12, by decide⟩, [.sc2, .neg])
      | .o =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.rev, .sc2])
            | .o => (⟨9, by decide⟩, [.rev])
            | .t => (⟨8, by decide⟩, [.rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.rev, .sc2])
            | .o => (⟨16, by decide⟩, [])
            | .t => (⟨17, by decide⟩, [])
          | .t =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sc2, .neg])
            | .o => (⟨18, by decide⟩, [])
            | .t => (⟨16, by decide⟩, [.sc2, .neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.rev, .neg])
            | .o => (⟨15, by decide⟩, [.sc2, .sh1, .rev, .neg])
            | .t => (⟨13, by decide⟩, [.rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨19, by decide⟩, [])
            | .t => (⟨20, by decide⟩, [])
          | .t =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.rev, .sc2, .neg])
            | .o => (⟨21, by decide⟩, [])
            | .t => (⟨22, by decide⟩, [])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.rev, .sc2])
            | .o => (⟨14, by decide⟩, [.rev])
            | .t => (⟨14, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.rev, .sc2])
            | .o => (⟨22, by decide⟩, [.sc2, .neg])
            | .t => (⟨20, by decide⟩, [.rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sh1, .rev])
            | .o => (⟨21, by decide⟩, [.rev])
            | .t => (⟨19, by decide⟩, [.sc2, .neg])
      | .t =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.rev, .neg])
            | .o => (⟨9, by decide⟩, [.sh1, .rev, .sh1])
            | .t => (⟨7, by decide⟩, [.rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .o => (⟨18, by decide⟩, [.sh1, .rev, .sh1])
            | .t => (⟨16, by decide⟩, [.rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.rev, .sc2, .neg])
            | .o => (⟨16, by decide⟩, [.rev, .sc2, .neg])
            | .t => (⟨23, by decide⟩, [])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨4, by decide⟩, [.rev, .neg])
            | .o => (⟨12, by decide⟩, [.sc2, .sh1, .rev, .neg])
            | .t => (⟨12, by decide⟩, [.rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨24, by decide⟩, [])
            | .t => (⟨19, by decide⟩, [.rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.rev, .sc2, .neg])
            | .o => (⟨19, by decide⟩, [.rev, .sc2, .neg])
            | .t => (⟨25, by decide⟩, [])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨13, by decide⟩, [.sc2, .sh1, .rev, .neg])
            | .t => (⟨15, by decide⟩, [.rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨26, by decide⟩, [])
            | .t => (⟨22, by decide⟩, [.rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.rev, .sc2, .neg])
            | .o => (⟨22, by decide⟩, [.rev])
            | .t => (⟨25, by decide⟩, [.rev])
    | .t =>
      match y.y2 with
      | .z =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨1, by decide⟩, [.rev, .sc2])
            | .o => (⟨6, by decide⟩, [.rev])
            | .t => (⟨6, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.sc2, .sh1, .rev, .sh1, .neg])
            | .o => (⟨7, by decide⟩, [.sc2])
            | .t => (⟨9, by decide⟩, [.sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .o => (⟨8, by decide⟩, [.sc2])
            | .t => (⟨9, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.sc2, .sh1, .rev])
            | .o => (⟨9, by decide⟩, [.sc2, .sh1, .rev, .neg])
            | .t => (⟨8, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.sc2])
            | .o => (⟨12, by decide⟩, [.sc2])
            | .t => (⟨14, by decide⟩, [.sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨11, by decide⟩, [.sc2])
            | .o => (⟨13, by decide⟩, [.sc2])
            | .t => (⟨13, by decide⟩, [.rev, .sh1, .rev, .neg])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.sc2, .sh1, .rev])
            | .o => (⟨9, by decide⟩, [.rev, .sh1, .rev, .neg])
            | .t => (⟨7, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.rev, .sc2])
            | .o => (⟨15, by decide⟩, [.sc2])
            | .t => (⟨15, by decide⟩, [.rev, .sh1, .rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.sh1, .rev])
            | .o => (⟨14, by decide⟩, [.rev, .sh1, .rev, .neg])
            | .t => (⟨12, by decide⟩, [.rev, .sh1, .rev, .neg])
      | .o =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.rev])
            | .o => (⟨7, by decide⟩, [.rev])
            | .t => (⟨9, by decide⟩, [.sh1, .rev, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.rev, .sc2])
            | .o => (⟨23, by decide⟩, [.neg])
            | .t => (⟨16, by decide⟩, [.rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sc2, .sh1, .rev, .sh1, .neg])
            | .o => (⟨16, by decide⟩, [.rev])
            | .t => (⟨18, by decide⟩, [.rev, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.sh1, .rev])
            | .o => (⟨15, by decide⟩, [.rev])
            | .t => (⟨13, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.rev, .sc2])
            | .o => (⟨25, by decide⟩, [.rev, .neg])
            | .t => (⟨22, by decide⟩, [.rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sh1, .rev])
            | .o => (⟨22, by decide⟩, [.rev, .sc2, .neg])
            | .t => (⟨26, by decide⟩, [.rev])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨4, by decide⟩, [.rev])
            | .o => (⟨12, by decide⟩, [.rev])
            | .t => (⟨12, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.rev, .sc2])
            | .o => (⟨25, by decide⟩, [.neg])
            | .t => (⟨19, by decide⟩, [.rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sh1, .rev])
            | .o => (⟨19, by decide⟩, [.rev])
            | .t => (⟨24, by decide⟩, [.rev])
      | .t =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.rev])
            | .o => (⟨8, by decide⟩, [.rev])
            | .t => (⟨9, by decide⟩, [.rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sc2])
            | .o => (⟨16, by decide⟩, [.sc2])
            | .t => (⟨18, by decide⟩, [.sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.rev, .sc2, .neg])
            | .o => (⟨17, by decide⟩, [.rev])
            | .t => (⟨16, by decide⟩, [.neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.rev, .sc2, .neg])
            | .o => (⟨14, by decide⟩, [.sc2, .sh1, .rev, .neg])
            | .t => (⟨14, by decide⟩, [.rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨19, by decide⟩, [.sc2])
            | .t => (⟨21, by decide⟩, [.sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.rev, .sc2, .neg])
            | .o => (⟨20, by decide⟩, [.sc2])
            | .t => (⟨22, by decide⟩, [.sc2])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.rev])
            | .o => (⟨13, by decide⟩, [.rev])
            | .t => (⟨15, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.rev, .sc2])
            | .o => (⟨22, by decide⟩, [.neg])
            | .t => (⟨21, by decide⟩, [.neg])
          | .t =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sh1, .rev])
            | .o => (⟨20, by decide⟩, [.rev])
            | .t => (⟨19, by decide⟩, [.neg])
  | .o =>
    match y.y1 with
    | .z =>
      match y.y2 with
      | .z =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨1, by decide⟩, [.sh1, .sh1])
            | .o => (⟨3, by decide⟩, [.sc2, .sh1])
            | .t => (⟨2, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.sh1, .neg])
            | .o => (⟨10, by decide⟩, [.rev, .sh1, .sh1, .rev])
            | .t => (⟨10, by decide⟩, [.rev, .sh1, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.sh1, .sc2])
            | .o => (⟨11, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨10, by decide⟩, [.rev, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨6, by decide⟩, [.sh1, .neg])
            | .o => (⟨9, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨9, by decide⟩, [.rev, .sh1, .rev, .sc2, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.sh1, .neg])
            | .o => (⟨12, by decide⟩, [.rev, .sh1, .sh1, .rev])
            | .t => (⟨15, by decide⟩, [.rev, .sh1, .sh1, .rev])
          | .t =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.sh1, .neg])
            | .o => (⟨13, by decide⟩, [.rev, .sh1, .sh1, .rev])
            | .t => (⟨14, by decide⟩, [.rev, .sh1, .rev, .sc2, .neg])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨6, by decide⟩, [.sc2, .sh1])
            | .o => (⟨8, by decide⟩, [.sc2, .sh1])
            | .t => (⟨7, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sh1, .sh1, .rev])
            | .o => (⟨14, by decide⟩, [.rev, .sh1, .sh1, .rev])
            | .t => (⟨15, by decide⟩, [.rev, .sh1, .rev, .sc2, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sh1])
            | .o => (⟨13, by decide⟩, [.rev, .sh1, .rev, .sc2, .neg])
            | .t => (⟨12, by decide⟩, [.rev, .sh1, .rev, .sc2, .neg])
      | .o =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.rev, .sc2, .sh1])
            | .o => (⟨5, by decide⟩, [.sh1, .sh1, .neg])
            | .t => (⟨5, by decide⟩, [.rev, .sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sh1, .sh1])
            | .o => (⟨15, by decide⟩, [.rev, .sh1, .rev, .sh1, .neg])
            | .t => (⟨14, by decide⟩, [.rev, .sh1, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.sh1, .sc2])
            | .o => (⟨13, by decide⟩, [.rev, .sh1, .sh1, .neg])
            | .t => (⟨14, by decide⟩, [.rev, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.rev, .sc2, .sh1])
            | .o => (⟨14, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨13, by decide⟩, [.rev, .sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨16, by decide⟩, [.sh1, .neg])
            | .o => (⟨19, by decide⟩, [.rev, .sh1, .sh1, .rev])
            | .t => (⟨22, by decide⟩, [.rev, .sc2, .sh1, .rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨17, by decide⟩, [.sh1, .rev])
            | .o => (⟨20, by decide⟩, [.rev, .sh1, .sh1, .rev])
            | .t => (⟨20, by decide⟩, [.rev, .sc2, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .o => (⟨14, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .t => (⟨15, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨18, by decide⟩, [.rev, .sh1, .sh1])
            | .o => (⟨21, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .t => (⟨21, by decide⟩, [.rev, .sh1, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨16, by decide⟩, [.sh1, .rev])
            | .o => (⟨22, by decide⟩, [.rev, .sh1, .sh1, .rev])
            | .t => (⟨19, by decide⟩, [.rev, .sc2, .sh1, .rev, .neg])
      | .t =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.rev, .sc2, .sh1])
            | .o => (⟨5, by decide⟩, [.sc2, .sh1])
            | .t => (⟨4, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.rev, .sh1, .sh1])
            | .o => (⟨15, by decide⟩, [.rev, .sh1, .sh1])
            | .t => (⟨12, by decide⟩, [.rev, .sh1, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sh1, .sc2, .neg])
            | .o => (⟨13, by decide⟩, [.rev, .sh1, .rev, .sh1])
            | .t => (⟨12, by decide⟩, [.rev, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.rev, .sc2, .sh1])
            | .o => (⟨15, by decide⟩, [.rev, .sc2, .sh1])
            | .t => (⟨12, by decide⟩, [.rev, .sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨23, by decide⟩, [.sh1])
            | .o => (⟨25, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .t => (⟨25, by decide⟩, [.rev, .sc2, .sh1, .rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨16, by decide⟩, [.rev, .sc2, .sh1])
            | .o => (⟨22, by decide⟩, [.rev, .sh1, .sh1, .neg])
            | .t => (⟨19, by decide⟩, [.rev, .sc2, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sh1, .rev, .sc2, .neg])
            | .o => (⟨13, by decide⟩, [.sc2, .sh1])
            | .t => (⟨12, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨16, by decide⟩, [.rev, .sh1, .sh1])
            | .o => (⟨22, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .t => (⟨19, by decide⟩, [.rev, .sh1, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨18, by decide⟩, [.sh1])
            | .o => (⟨26, by decide⟩, [.rev, .sc2, .sh1])
            | .t => (⟨24, by decide⟩, [.rev, .sc2, .sh1])
    | .o =>
      match y.y2 with
      | .z =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.rev, .sh1, .sc2])
            | .o => (⟨8, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨9, by decide⟩, [.rev, .sh1, .sc2, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.rev, .sh1, .neg])
            | .o => (⟨14, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1, .neg])
            | .t => (⟨14, by decide⟩, [.rev, .sh1, .sc2, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.sh1, .sc2])
            | .o => (⟨13, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨15, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sh1])
            | .o => (⟨16, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨18, by decide⟩, [.rev, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sh1, .neg])
            | .o => (⟨19, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨21, by decide⟩, [.rev, .sh1, .rev])
          | .t =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.rev, .sh1])
            | .o => (⟨22, by decide⟩, [.rev, .sh1, .rev, .sc2, .neg])
            | .t => (⟨21, by decide⟩, [.rev, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.rev, .sh1, .neg])
            | .o => (⟨17, by decide⟩, [.sc2, .sh1])
            | .t => (⟨16, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.rev, .sh1, .neg])
            | .o => (⟨20, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨22, by decide⟩, [.rev, .sh1, .rev])
          | .t =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sh1])
            | .o => (⟨20, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨19, by decide⟩, [.rev, .sh1, .rev, .sc2, .neg])
      | .o =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨11, by decide⟩, [.sh1, .sc2])
            | .o => (⟨13, by decide⟩, [.sh1, .sh1, .neg])
            | .t => (⟨13, by decide⟩, [.sh1, .rev, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sc2, .sh1, .rev, .sh1, .neg])
            | .o => (⟨22, by decide⟩, [.sh1, .rev, .sh1])
            | .t => (⟨20, by decide⟩, [.sh1, .rev, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sh1, .sc2])
            | .o => (⟨26, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .t => (⟨22, by decide⟩, [.sc2, .sh1, .rev, .sh1, .neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sh1, .rev, .sc2, .neg])
            | .o => (⟨22, by decide⟩, [.sh1, .sh1, .rev])
            | .t => (⟨26, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨22, by decide⟩, [.sh1, .sc2])
            | .o => (⟨27, by decide⟩, [])
            | .t => (⟨28, by decide⟩, [])
          | .t =>
            match y.y5 with
            | .z => (⟨20, by decide⟩, [.sh1, .sc2])
            | .o => (⟨28, by decide⟩, [.rev, .sh1, .sh1, .rev])
            | .t => (⟨28, by decide⟩, [.sh1, .sc2])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sh1, .sh1, .rev])
            | .o => (⟨20, by decide⟩, [.sh1, .sh1, .rev])
            | .t => (⟨22, by decide⟩, [.sh1, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨26, by decide⟩, [.sh1, .rev])
            | .o => (⟨28, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨28, by decide⟩, [.sc2, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨22, by decide⟩, [.sh1, .rev, .sc2, .neg])
            | .o => (⟨28, by decide⟩, [.sh1, .sh1, .rev])
            | .t => (⟨27, by decide⟩, [.sc2, .neg])
      | .t =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.sh1, .rev, .sh1])
            | .o => (⟨14, by decide⟩, [.sh1, .rev, .sh1])
            | .t => (⟨12, by decide⟩, [.sh1, .rev, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sh1, .sc2, .neg])
            | .o => (⟨21, by decide⟩, [.sh1, .rev, .sh1])
            | .t => (⟨19, by decide⟩, [.sh1, .rev, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .o => (⟨22, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1, .neg])
            | .t => (⟨25, by decide⟩, [.sc2, .sh1, .rev, .sh1, .neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sh1, .rev, .sc2, .neg])
            | .o => (⟨19, by decide⟩, [.sc2, .sh1, .rev, .neg])
            | .t => (⟨24, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨25, by decide⟩, [.sh1])
            | .o => (⟨29, by decide⟩, [])
            | .t => (⟨29, by decide⟩, [.sc2, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨19, by decide⟩, [.sh1, .rev, .sc2, .neg])
            | .o => (⟨27, by decide⟩, [.rev, .sc2, .neg])
            | .t => (⟨29, by decide⟩, [.sh1, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sh1, .rev, .sc2, .neg])
            | .o => (⟨20, by decide⟩, [.sc2, .sh1])
            | .t => (⟨19, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨22, by decide⟩, [.sh1])
            | .o => (⟨28, by decide⟩, [.sc2, .sh1])
            | .t => (⟨27, by decide⟩, [.sc2, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨21, by decide⟩, [.sh1])
            | .o => (⟨28, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨29, by decide⟩, [.rev, .sh1, .sh1])
    | .t =>
      match y.y2 with
      | .z =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.rev, .sh1, .neg])
            | .o => (⟨9, by decide⟩, [.sh1, .sh1])
            | .t => (⟨7, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨4, by decide⟩, [.sh1, .neg])
            | .o => (⟨12, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1, .neg])
            | .t => (⟨12, by decide⟩, [.rev, .sh1, .sc2, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.sh1, .neg])
            | .o => (⟨13, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1, .neg])
            | .t => (⟨15, by decide⟩, [.rev, .sh1, .sc2, .neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sh1, .sh1, .rev])
            | .o => (⟨18, by decide⟩, [.sh1, .sh1])
            | .t => (⟨16, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sh1, .neg])
            | .o => (⟨24, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨19, by decide⟩, [.rev, .sh1, .sc2, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sh1, .neg])
            | .o => (⟨26, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨22, by decide⟩, [.rev, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.rev, .sh1, .neg])
            | .o => (⟨16, by decide⟩, [.rev, .sh1, .neg])
            | .t => (⟨23, by decide⟩, [.rev, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.rev, .sh1, .neg])
            | .o => (⟨19, by decide⟩, [.rev, .sh1, .neg])
            | .t => (⟨25, by decide⟩, [.rev, .sh1, .rev])
          | .t =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.rev, .sh1, .neg])
            | .o => (⟨22, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨25, by decide⟩, [.rev, .sh1])
      | .o =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.sh1, .sh1, .rev])
            | .o => (⟨15, by decide⟩, [.sh1, .rev, .sh1, .neg])
            | .t => (⟨15, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sc2, .sh1, .rev, .sh1, .neg])
            | .o => (⟨25, by decide⟩, [.sh1, .rev, .sh1])
            | .t => (⟨19, by decide⟩, [.sc2, .sh1, .rev, .sh1, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sc2, .sh1, .rev, .sh1, .neg])
            | .o => (⟨22, by decide⟩, [.rev, .sh1, .rev, .sh1])
            | .t => (⟨21, by decide⟩, [.rev, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sh1, .sh1, .rev])
            | .o => (⟨21, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨22, by decide⟩, [.sc2, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨19, by decide⟩, [.sh1, .neg])
            | .o => (⟨29, by decide⟩, [.rev, .sh1, .rev])
            | .t => (⟨27, by decide⟩, [.sh1, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨20, by decide⟩, [.sh1, .rev])
            | .o => (⟨28, by decide⟩, [.sh1, .rev])
            | .t => (⟨28, by decide⟩, [.sh1, .neg])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sh1, .sh1, .rev])
            | .o => (⟨19, by decide⟩, [.sh1, .sh1, .rev])
            | .t => (⟨25, by decide⟩, [.sc2, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨24, by decide⟩, [.sh1, .rev])
            | .o => (⟨29, by decide⟩, [.sh1, .rev])
            | .t => (⟨29, by decide⟩, [.sh1, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨19, by decide⟩, [.sh1, .rev])
            | .o => (⟨27, by decide⟩, [.rev])
            | .t => (⟨29, by decide⟩, [.rev])
      | .t =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.sh1, .sh1])
            | .o => (⟨14, by decide⟩, [.sh1, .sh1])
            | .t => (⟨12, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sh1, .sc2, .neg])
            | .o => (⟨19, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1, .neg])
            | .t => (⟨24, by decide⟩, [.sh1, .rev, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sh1, .sc2, .neg])
            | .o => (⟨20, by decide⟩, [.rev, .sh1, .rev, .sh1])
            | .t => (⟨19, by decide⟩, [.rev, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sh1, .rev, .sc2, .neg])
            | .o => (⟨21, by decide⟩, [.sh1, .sh1])
            | .t => (⟨19, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨25, by decide⟩, [.sh1, .rev])
            | .o => (⟨29, by decide⟩, [.rev, .sh1, .neg])
            | .t => (⟨29, by decide⟩, [.rev, .sh1, .rev, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨22, by decide⟩, [.sh1, .rev])
            | .o => (⟨28, by decide⟩, [.rev, .sc2, .neg])
            | .t => (⟨27, by decide⟩, [.sh1, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sh1, .sh1, .rev])
            | .o => (⟨22, by decide⟩, [.sc2, .sh1, .rev, .neg])
            | .t => (⟨25, by decide⟩, [.sc2, .sh1, .rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨19, by decide⟩, [.sh1, .sc2, .neg])
            | .o => (⟨27, by decide⟩, [.rev, .sh1, .neg])
            | .t => (⟨29, by decide⟩, [.sh1, .rev, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨21, by decide⟩, [.sh1, .rev])
            | .o => (⟨28, by decide⟩, [.rev])
            | .t => (⟨29, by decide⟩, [.rev, .sc2, .sh1])
  | .t =>
    match y.y1 with
    | .z =>
      match y.y2 with
      | .z =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨1, by decide⟩, [.sh1, .sc2])
            | .o => (⟨2, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨3, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.sh1])
            | .o => (⟨10, by decide⟩, [.rev, .sh1, .rev, .sc2])
            | .t => (⟨11, by decide⟩, [.rev, .sh1, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.sh1])
            | .o => (⟨10, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨10, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨6, by decide⟩, [.rev, .sh1])
            | .o => (⟨7, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨8, by decide⟩, [.sc2, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sh1, .neg])
            | .o => (⟨12, by decide⟩, [.rev, .sh1, .rev, .sc2])
            | .t => (⟨13, by decide⟩, [.rev, .sh1, .rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sh1, .sh1, .rev, .neg])
            | .o => (⟨15, by decide⟩, [.rev, .sh1, .rev, .sc2])
            | .t => (⟨14, by decide⟩, [.rev, .sh1, .sh1, .rev, .neg])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨6, by decide⟩, [.sh1])
            | .o => (⟨9, by decide⟩, [.rev, .sh1, .rev, .sc2])
            | .t => (⟨9, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.sh1])
            | .o => (⟨14, by decide⟩, [.rev, .sh1, .rev, .sc2])
            | .t => (⟨13, by decide⟩, [.rev, .sh1, .sh1, .rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.sh1])
            | .o => (⟨15, by decide⟩, [.rev, .sh1, .sh1, .rev, .neg])
            | .t => (⟨12, by decide⟩, [.rev, .sh1, .sh1, .rev, .neg])
      | .o =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .o => (⟨4, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨5, by decide⟩, [.sc2, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sh1, .sc2])
            | .o => (⟨12, by decide⟩, [.rev, .sh1, .rev, .sh1, .neg])
            | .t => (⟨13, by decide⟩, [.rev, .sh1, .rev, .sh1, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.sh1, .sc2])
            | .o => (⟨12, by decide⟩, [.rev, .sh1, .sh1, .neg])
            | .t => (⟨15, by decide⟩, [.rev, .sh1, .sh1, .neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨12, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨13, by decide⟩, [.sc2, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨18, by decide⟩, [.sh1, .sc2])
            | .o => (⟨24, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨26, by decide⟩, [.rev, .sc2, .sh1, .rev])
          | .t =>
            match y.y5 with
            | .z => (⟨16, by decide⟩, [.sh1, .sc2])
            | .o => (⟨19, by decide⟩, [.rev, .sh1, .sh1, .neg])
            | .t => (⟨22, by decide⟩, [.rev, .sc2, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨12, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .t => (⟨15, by decide⟩, [.rev, .sc2, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨16, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨19, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .t => (⟨22, by decide⟩, [.rev, .sh1, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨23, by decide⟩, [.sh1, .neg])
            | .o => (⟨25, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨25, by decide⟩, [.rev, .sc2, .sh1])
      | .t =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.rev, .sh1, .sh1])
            | .o => (⟨5, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .t => (⟨5, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.rev, .sh1, .sh1])
            | .o => (⟨14, by decide⟩, [.rev, .sh1, .rev, .sh1, .neg])
            | .t => (⟨13, by decide⟩, [.rev, .sh1, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sh1, .sh1, .neg])
            | .o => (⟨14, by decide⟩, [.rev, .sh1, .sh1, .neg])
            | .t => (⟨15, by decide⟩, [.rev, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sc2, .sh1])
            | .o => (⟨15, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨14, by decide⟩, [.rev, .sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨16, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨19, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨22, by decide⟩, [.rev, .sh1, .sh1, .rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨18, by decide⟩, [.rev, .sc2, .sh1])
            | .o => (⟨21, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨21, by decide⟩, [.rev, .sc2, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨13, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .t => (⟨14, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨17, by decide⟩, [.sh1])
            | .o => (⟨20, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨20, by decide⟩, [.rev, .sh1, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨16, by decide⟩, [.sh1])
            | .o => (⟨22, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨19, by decide⟩, [.rev, .sh1, .sh1, .rev, .neg])
    | .o =>
      match y.y2 with
      | .z =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨2, by decide⟩, [.rev, .sh1])
            | .o => (⟨7, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨9, by decide⟩, [.sh1, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.sh1])
            | .o => (⟨15, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨13, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨4, by decide⟩, [.sh1])
            | .o => (⟨12, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨12, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨7, by decide⟩, [.rev, .sh1])
            | .o => (⟨23, by decide⟩, [.sc2, .sh1])
            | .t => (⟨16, by decide⟩, [.rev, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.rev, .sh1])
            | .o => (⟨25, by decide⟩, [.rev, .sh1, .neg])
            | .t => (⟨22, by decide⟩, [.rev, .sh1, .sc2, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.rev, .sh1])
            | .o => (⟨25, by decide⟩, [.rev, .sh1, .rev, .neg])
            | .t => (⟨19, by decide⟩, [.rev, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.sh1, .sh1, .rev, .neg])
            | .o => (⟨16, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨18, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sh1])
            | .o => (⟨22, by decide⟩, [.rev, .sh1, .neg])
            | .t => (⟨26, by decide⟩, [.rev, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sh1])
            | .o => (⟨19, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨24, by decide⟩, [.rev, .sh1])
      | .o =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.sh1, .sc2])
            | .o => (⟨12, by decide⟩, [.sh1, .sh1, .neg])
            | .t => (⟨14, by decide⟩, [.sh1, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sh1, .sc2])
            | .o => (⟨19, by decide⟩, [.rev, .sh1, .rev, .sh1, .neg])
            | .t => (⟨20, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sh1, .sc2])
            | .o => (⟨24, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .t => (⟨19, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sh1, .sh1, .rev, .neg])
            | .o => (⟨25, by decide⟩, [.sc2, .sh1, .rev])
            | .t => (⟨22, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨21, by decide⟩, [.sh1, .sc2])
            | .o => (⟨29, by decide⟩, [.rev, .sc2, .sh1, .neg])
            | .t => (⟨28, by decide⟩, [.rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨19, by decide⟩, [.sh1, .sc2])
            | .o => (⟨29, by decide⟩, [.sh1, .rev, .sh1, .neg])
            | .t => (⟨27, by decide⟩, [.rev, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨19, by decide⟩, [.sh1, .sh1, .neg])
            | .t => (⟨21, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨22, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨27, by decide⟩, [.sh1, .sh1, .neg])
            | .t => (⟨28, by decide⟩, [.rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨25, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨29, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .t => (⟨29, by decide⟩, [.rev, .sh1])
      | .t =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .o => (⟨15, by decide⟩, [.sh1, .sh1, .neg])
            | .t => (⟨15, by decide⟩, [.sh1, .rev, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .o => (⟨21, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .t => (⟨22, by decide⟩, [.rev, .sh1, .rev, .sh1, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .o => (⟨19, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .t => (⟨25, by decide⟩, [.sh1, .rev, .sh1, .neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sh1, .sh1, .rev, .neg])
            | .o => (⟨25, by decide⟩, [.sc2, .sh1])
            | .t => (⟨19, by decide⟩, [.sh1, .sh1, .rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨19, by decide⟩, [.sh1, .rev, .neg])
            | .o => (⟨29, by decide⟩, [.sc2])
            | .t => (⟨27, by decide⟩, [.rev, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨24, by decide⟩, [.sh1])
            | .o => (⟨29, by decide⟩, [.sh1])
            | .t => (⟨29, by decide⟩, [.sh1, .sc2])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sh1, .sh1, .rev, .neg])
            | .o => (⟨22, by decide⟩, [.sc2, .sh1])
            | .t => (⟨21, by decide⟩, [.sc2, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨20, by decide⟩, [.sh1])
            | .o => (⟨28, by decide⟩, [.sh1])
            | .t => (⟨28, by decide⟩, [.rev, .sh1, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨19, by decide⟩, [.sh1])
            | .o => (⟨27, by decide⟩, [.sh1])
            | .t => (⟨29, by decide⟩, [.rev, .sh1, .sc2])
    | .t =>
      match y.y2 with
      | .z =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨3, by decide⟩, [.rev, .sh1])
            | .o => (⟨9, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨8, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.sh1, .sc2, .neg])
            | .o => (⟨15, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1, .neg])
            | .t => (⟨13, by decide⟩, [.rev, .sh1, .sc2, .neg])
          | .t =>
            match y.y5 with
            | .z => (⟨5, by decide⟩, [.rev, .sh1])
            | .o => (⟨14, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨14, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨8, by decide⟩, [.rev, .sh1])
            | .o => (⟨16, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨17, by decide⟩, [.rev, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sh1, .neg])
            | .o => (⟨19, by decide⟩, [.rev, .sh1, .rev, .sc2])
            | .t => (⟨20, by decide⟩, [.rev, .sh1, .rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.rev, .sh1])
            | .o => (⟨22, by decide⟩, [.rev, .sh1, .rev, .neg])
            | .t => (⟨20, by decide⟩, [.rev, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨9, by decide⟩, [.rev, .sh1, .neg])
            | .o => (⟨18, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨16, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.rev, .sh1, .neg])
            | .o => (⟨21, by decide⟩, [.rev, .sh1, .neg])
            | .t => (⟨22, by decide⟩, [.rev, .sh1, .rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sh1])
            | .o => (⟨21, by decide⟩, [.rev, .sh1, .sc2])
            | .t => (⟨19, by decide⟩, [.rev, .sh1, .rev, .neg])
      | .o =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨10, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨12, by decide⟩, [.sh1, .rev, .sh1, .neg])
            | .t => (⟨14, by decide⟩, [.sh1, .rev, .sh1, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sc2, .sh1, .rev, .sh1, .neg])
            | .o => (⟨25, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .t => (⟨22, by decide⟩, [.rev, .sc2, .sh1, .rev, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨15, by decide⟩, [.sh1, .sc2])
            | .o => (⟨19, by decide⟩, [.sh1, .rev, .sh1, .neg])
            | .t => (⟨21, by decide⟩, [.sh1, .rev, .sh1, .neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨14, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨19, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨20, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨21, by decide⟩, [.sh1, .neg])
            | .o => (⟨29, by decide⟩, [.rev, .sc2, .sh1, .rev])
            | .t => (⟨28, by decide⟩, [.sc2, .sh1, .rev])
          | .t =>
            match y.y5 with
            | .z => (⟨22, by decide⟩, [.sh1, .neg])
            | .o => (⟨27, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨28, by decide⟩, [.rev, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨12, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨24, by decide⟩, [.sc2, .sh1, .rev])
            | .t => (⟨19, by decide⟩, [.sc2, .sh1, .rev])
          | .o =>
            match y.y5 with
            | .z => (⟨19, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨29, by decide⟩, [.sc2, .sh1, .rev])
            | .t => (⟨27, by decide⟩, [.rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨25, by decide⟩, [.sh1, .neg])
            | .o => (⟨29, by decide⟩, [.sc2, .sh1, .neg])
            | .t => (⟨29, by decide⟩, [.neg])
      | .t =>
        match y.y3 with
        | .z =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨11, by decide⟩, [.sh1, .sh1])
            | .o => (⟨13, by decide⟩, [.sh1, .rev, .sh1, .neg])
            | .t => (⟨13, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sh1, .sc2, .neg])
            | .o => (⟨22, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .t => (⟨26, by decide⟩, [.sh1, .rev, .sh1])
          | .t =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .o => (⟨20, by decide⟩, [.sc2, .sh1, .rev, .sh1])
            | .t => (⟨22, by decide⟩, [.sh1, .rev, .sh1, .neg])
        | .o =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sh1, .sh1, .rev, .neg])
            | .o => (⟨22, by decide⟩, [.sh1, .sh1])
            | .t => (⟨20, by decide⟩, [.sh1, .sh1])
          | .o =>
            match y.y5 with
            | .z => (⟨22, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨27, by decide⟩, [.sc2])
            | .t => (⟨28, by decide⟩, [.rev, .sh1, .rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨26, by decide⟩, [.sh1])
            | .o => (⟨28, by decide⟩, [.sc2])
            | .t => (⟨28, by decide⟩, [.sh1, .sh1])
        | .t =>
          match y.y4 with
          | .z =>
            match y.y5 with
            | .z => (⟨13, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨26, by decide⟩, [.sc2, .sh1, .rev])
            | .t => (⟨22, by decide⟩, [.sh1, .sh1, .rev, .neg])
          | .o =>
            match y.y5 with
            | .z => (⟨20, by decide⟩, [.sh1, .rev, .sc2])
            | .o => (⟨28, by decide⟩, [.sh1, .sc2, .neg])
            | .t => (⟨28, by decide⟩, [.sh1, .rev, .sc2])
          | .t =>
            match y.y5 with
            | .z => (⟨22, by decide⟩, [.sh1, .sc2, .neg])
            | .o => (⟨28, by decide⟩, [.neg])
            | .t => (⟨27, by decide⟩, [.neg])

theorem yTable_ok :
    forT3 (fun y0 => forT3 (fun y1 => forT3 (fun y2 => forT3 (fun y3 => forT3 (fun y4 => forT3 (fun y5 =>
      let y : V6 := ⟨y0, y1, y2, y3, y4, y5⟩
      let res := yTable y
      wordP6 res.2 y == orbRep res.1)))))) = true := rfl

theorem yTable_spec (y : V6) : wordP6 (yTable y).2 y = orbRep (yTable y).1 := by
  cases y with
  | mk y0 y1 y2 y3 y4 y5 =>
    have h := forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec yTable_ok y0) y1) y2) y3) y4) y5
    exact beq_iff_eq.mp h

inductive HTrie where
  | rem
  | wit (path : List T3)
  | node (c0 c1 c2 : HTrie)

def htrieLookup : HTrie → List T3 → Option (List T3)
  | .rem, _ => none
  | .wit p, _ => some p
  | .node c0 c1 c2, tc :: ts => match tc with | .z => htrieLookup c0 ts | .o => htrieLookup c1 ts | .t => htrieLookup c2 ts
  | .node c0 _ _, [] => htrieLookup c0 []

def checkLeaf (tr : HTrie) (y : V6) (f0 f1 f2 f3 f4 : T3) : Bool :=
  let v := reconstruct y f0 f1 f2 f3 f4
  match htrieLookup tr [f0 ,f1 ,f2 ,f3 ,f4] with
  | none => isRem v
  | some path => witKills (wtreeLookup witTree path) v

def orbTrie0 : HTrie := (.node (.node (.node (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .o])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .z, .z, .t, .o]) (.wit [.z, .z, .z, .t, .o])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .o, .z, .o]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .o, .t, .t]) (.wit [.z, .z, .o, .t, .o]))) (.node (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .z, .z, .t, .o]) (.wit [.z, .z, .z, .t, .o])) (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .o, .t, .o]) (.wit [.z, .z, .o, .t, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .z, .o, .z, .o])))) (.node (.node (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.z, .z, .t, .t, .o]) (.wit [.z, .o, .z, .z, .t]))) (.node (.node (.wit [.z, .o, .z, .z, .o]) (.wit [.z, .o, .z, .o, .t]) (.wit [.z, .z, .o, .t, .o])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .o, .z, .o, .o]) (.wit [.z, .o, .z, .t, .t])) (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .o, .z, .z, .t]) (.wit [.z, .z, .o, .o, .t]))) (.node (.node (.wit [.z, .o, .z, .o, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .o, .z, .t, .o])) (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .o, .o, .z, .t]) (.wit [.z, .o, .z, .t, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .o, .t, .o]) (.wit [.z, .z, .t, .t, .o])))) (.node (.node (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.z, .o, .z, .z, .t]) (.wit [.z, .z, .t, .t, .o])) (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .o, .z, .o, .t]) (.wit [.z, .o, .z, .t, .o]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .t, .t, .o]) (.wit [.z, .z, .o, .t, .o])) (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .o, .z, .t, .t]) (.wit [.z, .o, .o, .z, .t]))) (.node (.node (.wit [.z, .o, .z, .z, .o]) (.wit [.z, .z, .o, .t, .o]) (.wit [.z, .o, .z, .o, .t])) (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .o, .z, .z, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .o, .z, .t, .t]) (.wit [.z, .o, .z, .o, .o]))))) (.node (.node (.node (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .o, .o, .o, .t])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .o, .o, .t, .t]) (.wit [.z, .z, .o, .t, .t])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .o, .t, .z, .t]) (.wit [.z, .z, .o, .z, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .o])) (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .o, .o, .z, .o])) (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .z, .o, .z, .o]) (.wit [.z, .o, .t, .t, .o])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .z, .o, .t, .t]) (.wit [.z, .t, .z, .z, .t])))) (.node (.node (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .t, .z, .o, .t])) (.node (.wit [.z, .t, .z, .o, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .t, .z, .t, .t])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .t, .z, .t, .o]))) (.node (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .t, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.z, .t, .o, .o, .t]) (.wit [.z, .t, .o, .o, .o]))) (.node (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.z, .t, .o, .t, .o]) (.wit [.z, .o, .t, .o, .o])) (.node (.wit [.z, .t, .t, .z, .t]) (.wit [.z, .o, .z, .o, .o]) (.wit [.z, .t, .t, .z, .o])) (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.z, .o, .z, .z, .o]) (.wit [.z, .t, .o, .z, .t])))) (.node (.node (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .t, .t, .o, .t])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.z, .t, .t, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .o, .z, .o, .o]))) (.node (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.o, .z, .z, .z, .o]) (.wit [.z, .t, .o, .o, .t])) (.node (.wit [.o, .z, .z, .o, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .t, .z, .o, .t]) (.wit [.z, .t, .z, .t, .o])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .o, .t, .z, .t]) (.wit [.o, .z, .z, .z, .t])) (.node (.wit [.o, .z, .z, .o, .o]) (.wit [.z, .t, .z, .t, .t]) (.wit [.o, .z, .z, .t, .t]))))) (.node (.node (.node (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .o, .o, .o, .t]) (.wit [.z, .o, .o, .z, .o])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .z, .o, .z, .o]) (.wit [.z, .o, .t, .z, .t])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .o, .t, .t]) (.wit [.z, .o, .o, .t, .t]))) (.node (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .o, .t, .o, .o])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .t, .z, .z, .t]) (.wit [.z, .z, .o, .t, .t])) (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .z, .o, .z, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .o])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o])))) (.node (.node (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .t, .t, .o, .t]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.z, .t, .t, .t]) (.wit [.z, .o, .z, .o, .o]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .z, .z, .o, .t]))) (.node (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .t, .z, .t, .o]) (.wit [.z, .t, .z, .o, .t])) (.node (.wit [.o, .z, .z, .o, .o]) (.wit [.o, .z, .z, .t, .t]) (.wit [.z, .t, .z, .t, .t])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.o, .z, .z, .z, .t]) (.wit [.z, .o, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .z, .o, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.z, .t, .o, .o, .t]) (.wit [.o, .z, .z, .z, .o])))) (.node (.node (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .t, .z, .o, .t]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .t, .z, .t, .o]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.z, .t, .z, .o, .o]) (.wit [.z, .t, .z, .t, .t]) (.wit [.z, .t, .z, .z, .o]))) (.node (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .t, .o, .t, .o])) (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.z, .t, .o, .z, .t]) (.wit [.z, .o, .z, .z, .o])) (.node (.wit [.z, .t, .t, .z, .t]) (.wit [.z, .t, .t, .z, .o]) (.wit [.z, .o, .z, .o, .o]))) (.node (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.z, .t, .o, .o, .o]) (.wit [.z, .t, .o, .o, .t])) (.node (.wit [.z, .t, .o, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .t, .o, .t]))))))
def orbTrie1 : HTrie := (.node (.node (.node (.node (.node (.wit [.z, .t, .t, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .o, .z, .o, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .t, .o, .t, .t]))) (.node (.node (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .t, .z, .z, .t])) (.node (.wit [.o, .z, .z, .t, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .z, .z, .t, .o])) (.node (.wit [.z, .t, .z, .t, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.z, .o, .z, .t, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.z, .o, .z, .o, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.z, .o, .t, .z, .t]) (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.z, .t, .z, .t, .o]) (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .t, .t, .o, .t])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .o, .z, .t, .t])) (.node (.wit [.z, .t, .z, .t, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .o, .z, .z, .o]) (.wit [.z, .t, .o, .z, .o])) (.node (.wit [.z, .o, .z, .o, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .z, .z, .o, .t])) (.node (.wit [.z, .o, .z, .t, .o]) (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .o, .z, .o]) (.wit [.o, .z, .z, .t, .t])))) (.node (.node (.node (.wit [.o, .z, .z, .t, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .o, .o, .z, .o])) (.node (.wit [.z, .t, .t, .z, .o]) (.wit [.z, .o, .o, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .t, .t, .t]))) (.node (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .o, .z, .t, .o])) (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .o, .o, .t, .t])) (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .z, .z, .o, .t]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .t, .t, .z, .t]) (.wit [.z, .o, .z, .t, .o])) (.node (.wit [.z, .o, .o, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .o, .o, .t]))))) (.node (.node (.node (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .z, .t, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.z, .t, .z, .o, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .t, .t, .z, .t]) (.wit [.z, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .t, .z, .t, .o])) (.node (.wit [.o, .z, .z, .t, .o]) (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .z, .z, .t, .o])) (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .z, .o, .z, .t])))) (.node (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .t, .z, .t]) (.wit [.z, .t, .z, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .t, .t, .z, .o]) (.wit [.z, .z, .o, .t, .o])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .t, .z, .t, .o])) (.node (.wit [.z, .t, .z, .t, .t]) (.wit [.o, .z, .t, .t, .t]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .o, .t, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .z, .o, .t]) (.wit [.o, .z, .z, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .z, .t, .o, .t])))) (.node (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .o, .z, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .t, .o, .z, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .t, .z, .t, .o]))) (.node (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.z, .o, .t, .z, .t]) (.wit [.z, .o, .o, .z, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .t, .t]))) (.node (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .t, .o, .t, .t]) (.wit [.o, .z, .o, .t, .t]))))) (.node (.node (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .z, .z, .t, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .z, .t, .o])) (.node (.wit [.o, .z, .z, .z, .o]) (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .t, .t]) (.wit [.z, .t, .t, .o, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .t, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .z, .o, .o]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .t, .z, .o]) (.wit [.z, .o, .o, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .t, .t, .z, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.z, .t, .z, .t, .t]) (.wit [.z, .t, .z, .t, .o]) (.wit [.z, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .o, .t, .o, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .t, .o, .t, .t]))) (.node (.node (.wit [.z, .o, .o, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .o, .o, .z, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .t, .t]))))))
def orbTrie2 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .t, .o, .t, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .o, .t, .t, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .z, .t, .t, .o]))) (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .o, .z, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .o, .t, .o])) (.node (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .o]) (.wit [.o, .o, .z, .o, .o])))) (.node (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .z, .t, .t, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .o, .t, .z, .t])) (.node (.wit [.z, .t, .t, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.o, .o, .o, .t, .o]) (.wit [.o, .o, .o, .t, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t])))) (.node (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .o, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .o, .t, .t]))) (.node (.node (.wit [.z, .t, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .t, .t, .z, .t])) (.node (.wit [.z, .t, .o, .o, .o]) (.wit [.o, .o, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .o, .t, .t]))))) (.node (.node (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .t, .t, .t])) (.node (.wit [.z, .t, .z, .z, .t]) (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .o, .z, .o, .o]))) (.node (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .o, .o, .o, .t]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .z, .t, .t, .o])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .t, .t, .t]) (.wit [.z, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .o, .t, .z, .o])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .t, .t])) (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.o, .o, .o, .t, .o]) (.wit [.o, .o, .o, .t, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .o, .t, .o, .t])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .t, .z, .o, .t]) (.wit [.z, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .o, .t, .o, .t])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .t, .t]))) (.node (.node (.wit [.z, .t, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .o, .t, .z, .o])) (.node (.wit [.z, .o, .z, .t, .o]) (.wit [.o, .o, .t, .z, .o]) (.wit [.z, .z, .z, .z, .t]))))) (.node (.node (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .o, .z, .o, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .z, .t, .t, .o]))) (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .o, .o, .o, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .z, .t, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .o]) (.wit [.o, .o, .z, .o, .o]))) (.node (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .o, .z, .o, .t]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.o, .o, .t, .o, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .o, .t, .o, .o]) (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.o, .o, .o, .t, .o]) (.wit [.o, .o, .o, .t, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .o, .o, .t, .o])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .o, .o, .o])) (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .o, .z, .o, .t])))) (.node (.node (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .t, .o, .z, .t])) (.node (.wit [.o, .o, .t, .z, .o]) (.wit [.o, .o, .t, .z, .o]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .t, .o, .z, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .t, .t]) (.wit [.z, .z, .o, .o, .o]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .o, .o, .o, .o])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .o, .z, .t]))))))
def orbTrie3 : HTrie := (.node (.node (.node (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .z, .z, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .o, .t, .o, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .o, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .t, .z, .z, .t])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.z, .z, .z, .t, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .o]))) (.node (.node (.wit [.z, .z, .z, .t, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .t, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])))) (.node (.node (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .t, .o, .z, .o]) (.wit [.o, .z, .z, .o, .t])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .t, .t, .o, .o]))) (.node (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .o, .o, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .t, .o, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .o, .t, .o]))))) (.node (.node (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .o, .t, .t, .o])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .z, .z, .t]) (.wit [.o, .o, .t, .o, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .o, .o])))) (.node (.node (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .o, .t, .t, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .o]))) (.node (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .t, .t, .t])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .o, .o, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .z, .z, .o, .t]) (.wit [.o, .t, .z, .o, .t])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .z, .o, .z, .o]))) (.node (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .t, .o, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .o, .o, .z, .t]))))) (.node (.node (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .t, .z, .z, .t]) (.wit [.z, .t, .o, .z, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .o, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .t, .z, .o, .o])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .z, .z, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o])))) (.node (.node (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .z, .t, .o])) (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .o])))) (.node (.node (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .t, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .o, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .o, .o, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .t])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .t, .o, .z, .t]) (.wit [.o, .t, .z, .o, .t])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .t, .o, .t, .t]))))))
def orbTrie4 : HTrie := (.node (.node (.node (.node (.node .rem (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .t, .o, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .z, .z, .t, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .t, .z, .t, .o]) (.wit [.z, .z, .z, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .t, .o, .o, .t]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .t])))) (.node (.node (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.z, .t, .o, .t, .o]) (.wit [.z, .o, .t, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .t, .z, .z, .o])) (.node (.wit [.o, .t, .o, .o, .o]) (.wit [.o, .t, .o, .t, .t]) (.wit [.o, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .t, .o, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .t, .o, .o, .t]) (.wit [.z, .o, .t, .z, .t])) (.node (.wit [.o, .t, .o, .t, .o]) (.wit [.z, .t, .o, .o, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .o, .t, .t, .o]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .t, .o, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .z, .z, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .z, .t, .t, .t]))))) (.node (.node (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .t, .o, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .o, .z, .o, .o]) (.wit [.z, .o, .z, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .z, .t, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .t, .o, .o, .t]) (.wit [.o, .z, .o, .t, .t])))) (.node (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .o, .o, .t]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .z, .z, .z, .o]) (.wit [.o, .t, .o, .z, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .t, .z, .z, .o])) (.node (.wit [.o, .t, .o, .o, .o]) (.wit [.o, .t, .o, .t, .t]) (.wit [.o, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .t])))) (.node (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .t, .o, .o]) (.wit [.z, .o, .o, .z, .t]))) (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .t, .z, .t, .t])) (.node (.wit [.o, .t, .o, .t, .o]) (.wit [.z, .o, .z, .z, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .o, .t, .t, .o]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .t, .o, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .z, .o, .o]))))) (.node (.node (.node (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .t, .t, .z, .t]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .t, .o, .o, .t]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .t, .o, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .t, .z, .t, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .t, .z, .z, .t]) (.wit [.z, .t, .t, .o, .o])))) (.node (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .o, .o, .t]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .t, .z, .o, .t]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .t, .o, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .t, .z, .z, .o])) (.node (.wit [.o, .t, .o, .o, .o]) (.wit [.o, .t, .o, .t, .t]) (.wit [.o, .z, .t, .o, .t])))) (.node (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .t, .o, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .t, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .t, .o, .o]) (.wit [.z, .t, .z, .o, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .t, .o, .t, .t]) (.wit [.z, .o, .t, .o, .o])) (.node (.wit [.o, .t, .o, .t, .o]) (.wit [.o, .t, .t, .z, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .o, .t, .t, .o]))))))
def orbTrie5 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .o, .t, .z, .t])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .o, .z, .z, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .t, .z, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .o, .z, .z, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .t, .z, .o, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.z, .o, .t, .o, .o])))) (.node (.node (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .o, .t, .o, .t]) (.wit [.o, .t, .z, .t, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .o, .t, .t]))) (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.z, .t, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .o, .o, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .o, .t])))) (.node (.node (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .t, .o, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.z, .o, .o, .z, .t]) (.wit [.o, .o, .t, .z, .t]) (.wit [.z, .t, .o, .o, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .t, .o, .t, .t]) (.wit [.z, .t, .o, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .o, .z, .o, .t]))))) (.node (.node (.node (.node (.wit [.o, .t, .t, .o, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .o, .z, .o, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .t, .o, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .t, .o, .o, .t])) (.node (.wit [.z, .t, .z, .z, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .o, .z, .o, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .o, .o, .t, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .t, .z, .t, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .o, .t, .t]))) (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .t, .t, .z, .o]) (.wit [.z, .t, .o, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.z, .o, .z, .t, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .o, .o, .t])))) (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.o, .z, .z, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .t, .o, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .o, .z, .t, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .z, .z, .z, .t]))))) (.node (.node (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .t, .t, .o, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .t, .z, .o, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .t, .z, .o, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .t, .o, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .o, .t, .t, .o])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .t, .t, .o, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .o])))) (.node (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .o, .z, .z, .o]) (.wit [.o, .t, .t, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .t, .t, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .o, .o, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .t, .z, .o, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .o, .t, .t])))) (.node (.node (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .z, .z, .o, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .o, .o, .o, .t]) (.wit [.t, .z, .z, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .t, .o, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .z, .t, .o]))))))
def orbTrie6 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.o, .t, .t, .o, .t]) (.wit [.o, .t, .t, .t]) (.wit [.z, .o, .t, .o, .o]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .o, .z, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .z, .z, .t])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .o, .o]) (.wit [.t, .z, .z, .t, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .t, .o, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .t, .t, .o, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .t, .z, .t, .o])))) (.node (.node (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .t, .o, .z, .o]) (.wit [.z, .t, .z, .z, .t])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .o, .t, .o, .o]) (.wit [.t, .z, .z, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .t, .z, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .t, .z, .t, .t]) (.wit [.o, .o, .o, .z, .t]))) (.node (.node (.wit [.o, .t, .z, .t, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .o, .o, .t]))))) (.node (.node (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .t, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .o, .z, .z, .o]) (.wit [.t, .z, .o, .z, .t]) (.wit [.t, .z, .o, .z, .o])) (.node (.wit [.o, .t, .t, .o, .t]) (.wit [.o, .t, .t, .t]) (.wit [.z, .t, .o, .t, .t]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .o, .t, .o, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.o, .t, .t, .o, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .o, .o, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .z, .z, .o, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .t, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .t, .o, .z, .o])))) (.node (.node (.node (.wit [.o, .t, .z, .t, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .z, .t, .o]))) (.node (.node (.wit [.o, .t, .o, .z, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .o, .t, .t, .o])) (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.t, .z, .z, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .t, .z, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .t, .z, .t, .t]) (.wit [.o, .o, .o, .z, .t]))))) (.node (.node (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .t, .t, .t]) (.wit [.z, .o, .o, .t, .t]) (.wit [.t, .z, .o, .z, .o])) (.node (.wit [.o, .t, .t, .o, .t]) (.wit [.o, .t, .t, .t]) (.wit [.o, .z, .z, .o, .t])))) (.node (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .o, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .t, .o, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .t, .t, .o, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .o, .o, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .o, .o]) (.wit [.t, .z, .o, .o, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .t, .o]) (.wit [.o, .t, .t, .o, .o]) (.wit [.z, .z, .z, .o, .o])))) (.node (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .t, .z, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .t, .o, .t, .t]) (.wit [.o, .o, .o, .z, .t]))) (.node (.node (.wit [.o, .t, .z, .t, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .z, .t, .o]))) (.node (.node (.wit [.o, .t, .o, .z, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.z, .t, .o, .z, .o])) (.node (.wit [.z, .t, .t, .z, .o]) (.wit [.t, .z, .o, .t, .o]) (.wit [.o, .z, .z, .z, .t]))))))
def orbTrie7 : HTrie := (.node (.node (.node (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.o, .t, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .t, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .o]) (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .o, .t, .o]) (.wit [.o, .o, .o, .z, .o]))) (.node (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .o, .t, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .z, .o, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .o, .o, .t, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.z, .t, .z, .o, .o]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .t, .o, .o, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.z, .t, .t, .z, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .o, .t, .t, .t]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .t, .z, .t, .o]))))) (.node (.node (.node (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o]))) (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .t, .o, .t, .o]) (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .t, .t]))) (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.z, .o, .o, .t, .o]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.o, .z, .z, .t, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .o, .o, .z, .o])))) (.node (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .z, .o, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .o, .o, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .t, .z, .t, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .o, .o, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .z, .t, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.z, .t, .o, .o, .o]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .z, .o, .t, .o]))))) (.node (.node (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.z, .o, .z, .t, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .o, .t, .z, .t]) (.wit [.o, .o, .o, .z, .o]))) (.node (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o]))) (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .t, .t])))) (.node (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .o, .z, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .o, .t, .z, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o])))) (.node (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .o, .t, .t, .o]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .z, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .o, .z, .o, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.o, .o, .z, .z, .o]) (.wit [.z, .o, .z, .o, .t]) (.wit [.z, .z, .t, .z, .o]))))))
def orbTrie8 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.z, .t, .t, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .o, .t, .o, .t]) (.wit [.t, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .t, .o, .t, .t])) (.node (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .o, .o, .o])))) (.node (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .o, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .o, .t, .o, .t]) (.wit [.o, .z, .t, .t, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .t, .z, .z, .o]))) (.node (.node (.wit [.t, .z, .o, .z, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .z, .o, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .t, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .o, .z, .o])))) (.node (.node (.node (.wit [.z, .z, .z, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .t, .t]))) (.node (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .t, .o]) (.wit [.o, .t, .z, .z, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .o, .t, .t, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .t]))))) (.node (.node (.node (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .o, .o, .o]))) (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .t, .o, .z, .t]) (.wit [.t, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .t, .o, .o, .o]) (.wit [.t, .z, .t, .o, .t])))) (.node (.node (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .z, .o, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .t, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .o, .z, .o]))) (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .o, .o, .t, .t]) (.wit [.z, .t, .t, .z, .o]))) (.node (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .t, .z, .t, .o]) (.wit [.z, .o, .z, .z, .o])) (.node (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .z, .o, .z, .t])))) (.node (.node (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .t, .o]) (.wit [.o, .t, .z, .z, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .z, .o, .t]) (.wit [.z, .o, .z, .z, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .t, .t]))))) (.node (.node (.node (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .z, .z, .o]) (.wit [.t, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.t, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .z, .z, .t, .o]) (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .z, .o, .t, .o])) (.node (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .o, .o, .o]))) (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .t, .z, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .z, .o, .t, .t])))) (.node (.node (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .t, .o, .z, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.t, .z, .z, .o, .o]) (.wit [.t, .z, .t, .o, .o]) (.wit [.z, .t, .t, .o, .o]))) (.node (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .z, .o, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .t, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .o, .z, .o]))) (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .z, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .t, .t, .t]) (.wit [.z, .t, .o, .z, .t])))) (.node (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .t, .t]))) (.node (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .t, .o]) (.wit [.o, .t, .z, .z, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .t, .z, .t, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]))))))
def orbTrie9 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .z, .t, .t])))) (.node (.node (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .o, .o, .z, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .o, .z, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .t, .o, .t])))) (.node (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .t, .t, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .t, .o, .t, .t]))) (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .o, .o, .t, .o])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.z, .z, .t, .o, .t]))))) (.node (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.o, .t, .z, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .z, .t, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .o, .z, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t])))) (.node (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .o, .o, .z, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .t, .t, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .o, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o])))) (.node (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.z, .t, .z, .z, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .t, .t, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .z, .z, .z, .o]))) (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .t, .z, .o]))))) (.node (.node (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .o, .z, .z, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .z, .t, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .o, .z, .z, .t])))) (.node (.node (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .t, .t, .z, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .t, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .o, .o, .z, .o])))) (.node (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .t, .t, .z, .t])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .t, .t, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .t, .z, .z, .t]) (.wit [.z, .o, .o, .t, .o]))))))
def orbTrie10 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t]))) (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .o, .t, .o, .o])) (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.z, .t, .o, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .t, .o, .t])))) (.node (.node (.node (.wit [.z, .t, .t, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]))) (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .t, .z, .o]) (.wit [.o, .o, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .z, .z, .o, .t])))) (.node (.node (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .t, .t, .o]))) (.node (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .t, .z, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .t, .z, .t, .t])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t]))))) (.node (.node (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .o, .z, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t]))) (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .o, .o, .t, .t])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .z, .t])))) (.node (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.z, .t, .z, .t, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .z, .o, .t, .o]))) (.node (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]))) (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t])))) (.node (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .o, .t, .o, .o])) (.node (.wit [.z, .t, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .t, .t, .o]))) (.node (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .o]))))) (.node (.node (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .o, .o, .o])) (.node (.wit [.z, .t, .z, .o, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.z, .t, .t, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.z, .t, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t])))) (.node (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.t, .o, .z, .z, .t]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .z, .o, .o, .o]))) (.node (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t])))) (.node (.node (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .o, .z, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .o, .o, .o, .o])) (.node (.wit [.z, .z, .z, .z, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .t, .t, .o]))))))
def orbTrie11 : HTrie := (.node (.node (.node (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .o, .t, .z, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.t, .o, .z, .o, .t]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.o, .t, .z, .o, .t]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .o, .t, .z, .t]) (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .o, .o, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .t, .t, .z, .o])) (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .t])))) (.node (.node (.node (.wit [.o, .t, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .t, .o, .z, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .z, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .t, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .o, .z, .t, .o])))) (.node (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .z, .z, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .z, .z, .o, .t]))) (.node (.node (.wit [.o, .t, .o, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.z, .t, .z, .z, .t]) (.wit [.z, .o, .t, .o, .t]) (.wit [.o, .o, .z, .z, .t]))))) (.node (.node (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .z, .o, .o])) (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.t, .o, .z, .o, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .t, .o, .z, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .o, .o, .o, .t])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .o, .z, .z, .o]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .z, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .t, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o])))) (.node (.node (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.z, .t, .o, .t, .t]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.t, .o, .z, .t, .t]) (.wit [.z, .z, .o, .z, .t]))))) (.node (.node (.node (.node (.wit [.o, .o, .t, .o, .t]) (.wit [.z, .t, .o, .z, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .o, .o, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .o, .t, .z, .t])) (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.t, .o, .z, .t, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .t, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .o, .z, .z, .o]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .t, .z, .t, .o])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .z, .z, .o])))) (.node (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .t, .z, .z, .t]))) (.node (.node (.wit [.o, .t, .o, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o]))))))
def orbTrie12 : HTrie := (.node (.node (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .o, .o, .o, .t]) (.wit [.t, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.t, .z, .o, .z, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .t, .o, .t, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t])))) (.node (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.t, .o, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.t, .o, .o, .z, .o]) (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .t, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .z, .z, .t]))) (.node (.node (.wit [.t, .o, .o, .o, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.t, .z, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .t, .o, .z, .o]))) (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .o])))) (.node (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .z, .t, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.z, .t, .o, .o, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .o, .o, .z, .o]))))) (.node (.node (.node (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.t, .z, .o, .z, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.o, .z, .z, .t, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .o, .o, .o, .o]) (.wit [.t, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .o])))) (.node (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.t, .o, .o, .z, .o]) (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .t, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .t, .z, .z, .o]))) (.node (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.t, .z, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .t, .o, .z, .o])))) (.node (.node (.node (.wit [.z, .t, .z, .z, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .o, .o, .z, .o]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .t, .z, .o]))))) (.node (.node (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.t, .z, .o, .z, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .t, .o, .t, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .o, .o, .t, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .o, .o, .o, .o]) (.wit [.t, .z, .z, .o, .o])))) (.node (.node (.node (.wit [.z, .o, .o, .t, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.t, .z, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .t, .o, .z, .o]))) (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.t, .o, .o, .z, .o]) (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .t, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .o, .o, .t, .t])))) (.node (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .o, .o, .z, .o]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]))))))
def orbTrie13 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .o, .o, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .z, .t])) (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.t, .z, .o, .z, .o])))) (.node (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .t, .z, .t, .o])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .t, .z, .t, .t]))) (.node (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .t, .z, .o, .t]) (.wit [.t, .z, .z, .o, .t]) (.wit [.z, .o, .t, .z, .t])))) (.node (.node (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .t, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .o])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o]))) (.node (.node (.wit [.o, .t, .o, .o, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .o, .z, .z, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .t, .t, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .t, .z, .t, .o]))))) (.node (.node (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .z, .t])) (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.t, .z, .o, .z, .o]))) (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .o, .t, .t, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o])))) (.node (.node (.node (.wit [.t, .o, .o, .t, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.t, .z, .z, .o, .t]) (.wit [.o, .t, .t, .o, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .t, .z, .o, .o])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .t, .z, .t, .t])))) (.node (.node (.node (.wit [.o, .t, .o, .o, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .o, .z, .z, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .t, .t, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.t, .o, .z, .t, .t]))) (.node (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .t, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .o])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.t, .o, .t, .z, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o]))))) (.node (.node (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .z, .t])) (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .z, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .t, .t, .z, .t])))) (.node (.node (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .t, .z, .t, .t]))) (.node (.node (.wit [.t, .o, .o, .t, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .t, .z, .o, .t]) (.wit [.t, .z, .z, .o, .t]) (.wit [.z, .o, .t, .z, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t])))) (.node (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .o])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o]))) (.node (.node (.wit [.o, .t, .o, .o, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .o, .z, .z, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .t, .t, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.t, .o, .z, .t, .t]))) (.node (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .t, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .t, .t, .o]))))))
def orbTrie14 : HTrie := (.node (.node (.node (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .o, .z, .z, .o]) (.wit [.z, .o, .o, .t, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .o, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .t, .t, .o, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .o, .z, .o])))) (.node (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .t, .t, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .z, .t, .o, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .o, .t, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .o, .t]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .o, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .o, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]))))) (.node (.node (.node (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .t, .t, .o, .o]) (.wit [.o, .t, .t, .o, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .t, .z, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .o, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o])))) (.node (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .t, .t, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .z, .t, .o, .o])))) (.node (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .o, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .o, .t]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.t, .o, .t, .o, .t]) (.wit [.o, .z, .z, .t, .t]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .t, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .o, .t, .t, .o]))))) (.node (.node (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .t, .t, .o, .o]) (.wit [.o, .t, .t, .o, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .o, .t, .o, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.z, .o, .o, .o, .o]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .o, .z, .z, .t])))) (.node (.node (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .t, .t, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .z, .t, .o, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .o, .t, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t])))) (.node (.node (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .o, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .o, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .o, .t]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .o, .t, .o, .o]) (.wit [.t, .z, .z, .z, .t]))))))
def orbTrie15 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .o, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .o, .o, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .o, .o, .o, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .t])))) (.node (.node (.node (.wit [.z, .o, .z, .z, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .o, .z, .o, .t]) (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .o, .o, .t]))) (.node (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.t, .o, .z, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .z, .o, .t]) (.wit [.o, .z, .o, .t, .o])))) (.node (.node (.node (.wit [.o, .o, .t, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .o, .t, .o, .t]))) (.node (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .z, .o, .o]))))) (.node (.node (.node (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .o, .t, .o, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.z, .t, .z, .z, .o]))) (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .o, .o, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .t, .o, .t, .o]) (.wit [.o, .o, .o, .o, .o])))) (.node (.node (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .z, .o, .o]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.z, .o, .z, .z, .o]) (.wit [.z, .o, .z, .t, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.o, .z, .z, .o, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .o, .z, .z, .t])))) (.node (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.t, .z, .o, .z, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .o, .o, .o]) (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .o, .t, .t, .o]))) (.node (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]))))) (.node (.node (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .o, .o, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .t, .o, .t, .o]) (.wit [.o, .o, .o, .o, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .t])))) (.node (.node (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.t, .o, .t, .t, .t]) (.wit [.z, .t, .z, .o, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .o, .z, .z, .o]) (.wit [.t, .o, .t, .t, .o])))) (.node (.node (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .o, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .t, .z, .z, .t]))))))
def orbTrie16 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .z, .t]) (.wit [.t, .o, .o, .o, .o]))) (.node (.node (.wit [.t, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .t, .z, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .o, .t, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.o, .t, .o, .t, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .t, .z, .z, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.t, .z, .z, .o, .o])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.t, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .t, .t]) (.wit [.z, .z, .z, .t, .t]))) (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.z, .o, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .z, .o, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .t])))) (.node (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .o, .t, .t, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .o, .t, .z, .o])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .o, .o]))))) (.node (.node (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .o, .t, .z, .t]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .o, .t, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .z, .t]) (.wit [.t, .o, .o, .o, .o]))) (.node (.node (.wit [.t, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .t, .o, .t, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .o, .t, .z, .o])))) (.node (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .o, .o, .z, .o]) (.wit [.t, .z, .z, .o, .o])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .o, .o, .t, .o]) (.wit [.t, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .t, .t]) (.wit [.z, .z, .z, .t, .t])))) (.node (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .o, .o, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .o, .t, .z, .o])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o]))))) (.node (.node (.node (.node (.wit [.t, .o, .o, .z, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .z, .z, .o, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .o, .o, .t, .o]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .z, .t]) (.wit [.t, .t, .z, .z, .t])))) (.node (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .t, .t]) (.wit [.z, .z, .z, .t, .t]))) (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .t, .o, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.z, .o, .o, .z, .o]) (.wit [.t, .z, .z, .o, .o])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .o, .t, .t, .t]) (.wit [.t, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .o, .t, .z, .o])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .o, .o, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t]))))))
def orbTrie17 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .t, .z, .z, .t])) (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .t, .o, .z, .o]) (.wit [.o, .t, .t, .o, .t])) (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .o, .o, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.t, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .t, .o])))) (.node (.node (.node (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.t, .z, .o, .z, .t]) (.wit [.z, .o, .z, .t, .o])) (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.t, .o, .o, .o, .o]) (.wit [.o, .o, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .z, .o]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .o, .t, .t, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .t])))) (.node (.node (.node (.wit [.o, .z, .z, .o, .t]) (.wit [.z, .o, .o, .o, .t]) (.wit [.z, .o, .o, .o, .t])) (.node (.wit [.o, .o, .t, .o, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.t, .o, .t, .z, .o]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]))))) (.node (.node (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .t, .z, .z, .t])) (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .t, .t, .o, .t])) (.node (.wit [.t, .z, .o, .z, .o]) (.wit [.z, .o, .o, .t, .t]) (.wit [.t, .o, .t, .o, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.t, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .t, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.t, .z, .z, .o, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .t, .o, .t, .t])) (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.t, .o, .o, .o, .o]) (.wit [.o, .o, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .z, .o])))) (.node (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.t, .z, .o, .o, .o]) (.wit [.t, .t, .z, .z, .o]) (.wit [.o, .z, .z, .o, .t])) (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.t, .o, .t, .z, .o]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .o]))))) (.node (.node (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.t, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .t, .z, .z, .t])) (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .t, .t, .o, .t])) (.node (.wit [.t, .z, .o, .z, .o]) (.wit [.t, .z, .o, .t, .o]) (.wit [.z, .o, .z, .z, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .z, .o]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .z, .o, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.t, .z, .z, .o, .t]) (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.z, .z, .z, .t, .t]) (.wit [.t, .o, .o, .o, .o]) (.wit [.o, .o, .t, .t, .o])))) (.node (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.t, .o, .t, .z, .o]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.t, .z, .z, .t, .t]) (.wit [.o, .z, .z, .o, .t]) (.wit [.t, .t, .z, .o, .t])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .t, .t, .o, .o]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .z, .t]))))))
def orbTrie18 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .o, .t, .o, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .t, .o, .o, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .t, .t, .z, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .o, .o, .t, .o])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .z, .t, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .o, .t, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t])))) (.node (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .o, .t, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.t, .z, .o, .t, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .z, .z, .z, .o]))) (.node (.node (.wit [.o, .t, .t, .t]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .t]))))) (.node (.node (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .o, .o, .t, .o])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .t, .t, .z, .o])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .o, .t, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t])))) (.node (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .o, .t, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .z, .z, .z, .o]))) (.node (.node (.wit [.o, .t, .t, .t]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .o, .o]))))) (.node (.node (.node (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .t, .t, .z, .o]))) (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .o, .o, .t, .o])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .o, .t, .o, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .o, .t, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .t, .o, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .o])))) (.node (.node (.node (.wit [.o, .t, .t, .t]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .o, .t, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .z, .z, .z, .o]))))))
def orbTrie19 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .z, .z, .t]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .o, .o]))) (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .o])))) (.node (.node (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .t, .z, .z, .t])) (.node (.wit [.z, .t, .z, .z, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .t, .t, .t]))) (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .t, .o, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .o, .o, .t, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .z, .o, .o, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .o, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .o, .t, .z, .o])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .z, .z, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .o, .o, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]))))) (.node (.node (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .t, .o, .t, .o]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .o, .o])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .z, .o, .o, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .t, .z, .z, .t])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .o, .t, .t, .o]) (.wit [.t, .o, .t, .o, .t])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .t, .t, .t]))) (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .t, .o, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .z, .t, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .o, .o, .t, .t])))) (.node (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .o, .o, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .o, .t, .z, .o])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .z, .z, .z, .o]))))) (.node (.node (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .o, .o]))) (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .t, .z, .o, .o]) (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t])))) (.node (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .t, .o, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .z, .t]) (.wit [.o, .o, .o, .t, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .z, .o, .o, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .t, .z, .z, .t])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.t, .o, .t, .o, .t])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .t, .t, .t])))) (.node (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .o, .t, .z, .o])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .z, .z, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .o, .o, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .t, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]))))))
def orbTrie20 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .t, .o, .o]) (.wit [.o, .t, .t, .t])) (.node (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .z, .t, .t, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.t, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .o, .t, .o])))) (.node (.node (.node (.wit [.o, .t, .o, .o, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o]))) (.node (.node (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.t, .z, .o, .t, .t])))) (.node (.node (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .z, .o, .t, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .t, .o, .t, .o]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .o, .o]))) (.node (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .t, .z, .o]))))) (.node (.node (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .t, .t, .t])) (.node (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .z, .t, .t, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.t, .o, .z, .z, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t])))) (.node (.node (.node (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.t, .z, .o, .t, .t]))) (.node (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o])))) (.node (.node (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .z, .o, .o, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .o, .t, .o, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .o, .o]))))) (.node (.node (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .t, .t, .t])) (.node (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .z, .t, .t, .t])))) (.node (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o]))) (.node (.node (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .o, .t, .o, .o]) (.wit [.o, .o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.t, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .t, .t, .o])))) (.node (.node (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .o, .o]))) (.node (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .t, .z, .t, .o]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .t]))))))
def orbTrie21 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .t, .o, .o]))) (.node (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .o, .t, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .t, .t, .t]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .o, .z, .o])))) (.node (.node (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .t, .z, .z, .o]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.t, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .z, .z, .t, .o]))) (.node (.node (.wit [.z, .t, .z, .t, .t]) (.wit [.o, .t, .z, .z, .t]) (.wit [.z, .o, .o, .o, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .t, .o, .o]) (.wit [.z, .z, .o, .o, .o]))) (.node (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .t, .t, .z, .o]))))) (.node (.node (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .o, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .t, .o, .o]))) (.node (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .t, .t, .t])))) (.node (.node (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .t, .z, .z, .t]) (.wit [.z, .o, .z, .o, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.t, .o, .t, .z, .t]) (.wit [.t, .t, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .o, .t, .t, .o]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.t, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .z, .z, .t, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .t, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .o, .o, .t, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .t, .o, .o]) (.wit [.z, .o, .o, .o, .o]))))) (.node (.node (.node (.node (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .t, .t, .t]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .o, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.o, .z, .t, .o, .o])))) (.node (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .o, .t]) (.wit [.t, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .z, .z, .t, .o]))) (.node (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .t, .z, .z, .t]) (.wit [.z, .o, .t, .t, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .o, .z, .t, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.t, .o, .t, .z, .t]) (.wit [.t, .t, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .o, .o, .o, .o])))) (.node (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .t, .o, .o]) (.wit [.z, .t, .z, .o, .t]))) (.node (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .z, .t, .o])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .t, .o, .z, .t]) (.wit [.o, .t, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o]))))))
def orbTrie22 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .t, .z, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .t, .z, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .z, .o, .z, .t])) (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.t, .o, .o, .t, .o]) (.wit [.t, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .o, .t, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .t, .z, .o, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.z, .o, .z, .o, .o]) (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .o, .z, .z, .t])))) (.node (.node (.node (.wit [.t, .o, .t, .t, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .o, .o, .z, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .z, .o, .o]) (.wit [.t, .t, .z, .z, .t]))) (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .o, .t, .o, .t])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .o, .o, .t, .t]))) (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .z, .t, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .t, .t, .o]))))) (.node (.node (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .t, .z, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .z, .o, .z, .t]) (.wit [.o, .z, .o, .z, .t])) (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.t, .o, .o, .t, .o]) (.wit [.t, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .z, .o, .t])))) (.node (.node (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .z, .o, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.z, .o, .z, .o, .o]) (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .o, .t, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .t, .z, .o, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .z, .t])))) (.node (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .z, .t, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .t, .t, .o]))) (.node (.node (.wit [.t, .o, .t, .t, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.t, .t, .z, .t, .t])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .z, .o, .o]) (.wit [.t, .t, .z, .z, .t]))) (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .t, .o, .z, .t])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .o, .o, .t, .t]))))) (.node (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .t, .z, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .t, .z, .t]) (.wit [.o, .z, .o, .z, .t])) (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.t, .o, .o, .t, .o]) (.wit [.t, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .o, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .t, .z, .o, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.z, .o, .z, .o, .o]) (.wit [.t, .z, .o, .o, .o]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .o, .t, .z, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o])))) (.node (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .o, .t])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .o, .t, .z, .t]) (.wit [.o, .o, .o, .t, .t]))) (.node (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .z, .t, .t]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .t, .t, .o]))) (.node (.node (.wit [.t, .o, .t, .t, .t]) (.wit [.z, .z, .z, .t, .t]) (.wit [.z, .t, .z, .t, .o])) (.node (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .z, .o, .o]) (.wit [.t, .t, .z, .z, .t]))))))
def orbTrie23 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .z, .o, .t]) (.wit [.t, .o, .z, .o, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .t, .z, .o, .o])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .o, .t, .t]) (.wit [.z, .t, .z, .z, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .z, .t, .t, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .o, .t, .t]) (.wit [.t, .o, .o, .o, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .o, .z, .o]) (.wit [.t, .t, .z, .t, .o])))) (.node (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .o, .o, .t])) (.node (.wit [.o, .t, .o, .t, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .o, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .t, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .t, .z, .o, .t]) (.wit [.z, .o, .t, .o, .t])) (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.t, .o, .t, .z, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .t, .t, .z, .t]) (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .z, .o, .t, .o])) (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.z, .z, .o, .o, .t]))) (.node (.node (.wit [.z, .t, .z, .o, .t]) (.wit [.z, .z, .o, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .t, .z, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .t, .z, .t, .o]))) (.node (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .t, .o, .t, .o]) (.wit [.z, .o, .z, .z, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.t, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t]))))) (.node (.node (.node (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .o, .t, .t]) (.wit [.z, .o, .t, .t, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .o, .z, .o]) (.wit [.z, .o, .o, .t, .o]))) (.node (.node (.wit [.z, .o, .o, .o, .t]) (.wit [.z, .o, .o, .o, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .t, .t, .z, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .t, .z, .o, .o])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.t, .o, .z, .t, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .o, .t, .t]) (.wit [.t, .t, .o, .z, .t]) (.wit [.o, .z, .o, .t, .o])))) (.node (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .o, .z, .t, .o]) (.wit [.z, .o, .t, .o, .o])) (.node (.wit [.z, .o, .o, .z, .t]) (.wit [.t, .o, .t, .z, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .z, .t, .t, .t])) (.node (.wit [.o, .t, .o, .t, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .o, .z, .t]))) (.node (.node (.wit [.z, .o, .z, .o, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .t, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .t, .o, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .z, .z, .z, .t])))) (.node (.node (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .o, .z, .o, .t]) (.wit [.z, .t, .o, .t, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.t, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .t, .t, .z, .t]) (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .z, .o, .t, .o])) (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .t, .o, .t, .t]))) (.node (.node (.wit [.z, .o, .z, .t, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .t, .z, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .z, .z, .t, .t]))))) (.node (.node (.node (.node (.wit [.o, .t, .t, .z, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .t, .z, .o, .o])) (.node (.wit [.z, .z, .t, .t, .t]) (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .o, .t, .t]) (.wit [.z, .t, .o, .z, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.z, .o, .o, .o, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .o, .t, .t]) (.wit [.z, .z, .o, .o, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .o, .z, .o]) (.wit [.z, .z, .o, .z, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .o]) (.wit [.o, .z, .z, .o, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .t, .o, .t])))) (.node (.node (.node (.wit [.z, .t, .o, .t, .o]) (.wit [.t, .t, .o, .o, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .t, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.z, .t, .z, .o, .t]) (.wit [.t, .o, .o, .t, .t])) (.node (.wit [.t, .t, .o, .o, .o]) (.wit [.t, .o, .t, .z, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .t, .o, .z, .o])) (.node (.wit [.o, .t, .o, .t, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.t, .z, .o, .z, .t])))) (.node (.node (.node (.wit [.z, .t, .z, .o, .t]) (.wit [.t, .t, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .t, .z, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .o, .o, .o]))) (.node (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .t, .t, .o, .t]) (.wit [.t, .t, .o, .t, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .t, .t, .z, .t]) (.wit [.t, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .t, .t, .z, .t]) (.wit [.o, .z, .o, .o, .t]) (.wit [.t, .z, .o, .t, .o])) (.node (.wit [.o, .z, .o, .o, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .t, .o, .t, .t]))))))
def orbTrie24 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .t, .o, .o, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .t, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .t, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.t, .o, .t, .t, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .o, .o, .z, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .o, .z, .o, .o]))) (.node (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.t, .o, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .o, .o, .o])))) (.node (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .o, .z, .o, .o]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .t, .t, .t]) (.wit [.t, .z, .z, .o, .o])))) (.node (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .o, .z, .z, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .t, .o, .z, .t]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.t, .o, .z, .z, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .t, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]))))) (.node (.node (.node (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.t, .o, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .o, .o, .o]))) (.node (.node (.wit [.o, .t, .o, .o, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .t, .z, .z, .t]))) (.node (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.t, .t, .t, .z, .o]) (.wit [.t, .o, .t, .t, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .t, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .o, .t, .t, .o])))) (.node (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .t, .t, .t]) (.wit [.t, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .t, .o, .t, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .o, .o, .o]) (.wit [.o, .o, .z, .o, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .t, .o, .t, .o]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.t, .o, .z, .z, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .t, .t, .z, .o]))))) (.node (.node (.node (.node (.wit [.z, .o, .o, .o, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.t, .o, .t, .t, .t])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .t, .z, .t, .o]))) (.node (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .z, .t, .o, .o])) (.node (.wit [.t, .o, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .o, .o, .o]))) (.node (.node (.wit [.o, .t, .o, .o, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .t, .z, .z, .t])))) (.node (.node (.node (.wit [.z, .t, .z, .t, .t]) (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.z, .o, .t, .o, .t]) (.wit [.o, .o, .z, .o, .o]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .t, .t, .t]) (.wit [.t, .z, .z, .o, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .o, .z, .t])) (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.t, .z, .o, .t, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.o, .t, .z, .o, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .o, .t, .z, .o]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.t, .o, .z, .z, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .t, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .o, .t])) (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .z, .o, .o]))))))
def orbTrie25 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .t, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .t, .z, .o, .o]) (.wit [.t, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .t, .t, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .o, .z, .o, .o]) (.wit [.z, .t, .z, .t, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .z, .z, .t, .o]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .z, .o, .o]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .t, .t, .o, .t]) (.wit [.t, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .z, .t, .t]))) (.node (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .o, .t, .o]) (.wit [.t, .t, .t, .z, .o])) (.node (.wit [.z, .o, .t, .z, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t])))) (.node (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .t, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .t, .o, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .t, .z, .t, .t]))) (.node (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .o, .o, .o]) (.wit [.t, .o, .z, .z, .o]))))) (.node (.node (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .o, .t, .t, .o]) (.wit [.z, .o, .t, .o, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .t, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .t, .z, .o, .o]) (.wit [.t, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .t, .t, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t])))) (.node (.node (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .o, .t, .o]) (.wit [.z, .o, .z, .t, .o])) (.node (.wit [.o, .t, .o, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .z, .z, .t, .o]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .z, .o, .o]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .t, .t, .o, .t]) (.wit [.t, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .z, .t, .t])))) (.node (.node (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .t, .o, .t, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .o, .o, .o]) (.wit [.t, .o, .z, .z, .o]))) (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .t, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .t, .t, .o, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .t, .z, .t, .t]))))) (.node (.node (.node (.node (.wit [.o, .z, .o, .z, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.t, .t, .t, .o, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.z, .o, .z, .o, .o]) (.wit [.z, .t, .z, .t, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .t, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .t, .t, .o])) (.node (.wit [.o, .o, .o, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.z, .o, .t, .t, .o]) (.wit [.t, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.t, .z, .z, .o, .o]) (.wit [.t, .z, .t, .z, .t])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .t, .t, .o, .t]) (.wit [.t, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.o, .o, .z, .t, .t]))) (.node (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .o, .t, .o]) (.wit [.z, .t, .o, .o, .o])) (.node (.wit [.z, .t, .o, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .z, .z, .t, .o])))) (.node (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t]) (.wit [.z, .t, .t, .o, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .t, .t])) (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.t, .t, .z, .t, .t]))) (.node (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .t, .o, .o, .o]) (.wit [.t, .o, .z, .z, .o]))) (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .o, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .t, .t, .o, .t]))))))
def orbTrie26 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .z, .z, .t, .o]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .o, .o, .t]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .o, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .t, .z, .z, .t])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .z, .t, .t, .o]) (.wit [.z, .o, .z, .z, .t]) (.wit [.o, .t, .o, .t, .o]))) (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.z, .o, .o, .t, .t]) (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .t, .o, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .t, .z, .o])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .t, .t, .o, .t])) (.node (.wit [.z, .o, .z, .z, .t]) (.wit [.z, .z, .t, .t, .o]) (.wit [.o, .t, .o, .o, .o])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.z, .o, .t, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .o, .o, .t, .o]) (.wit [.o, .t, .o, .o, .t]) (.wit [.z, .z, .o, .o, .o]))) (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t]))))) (.node (.node (.node (.node (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .o, .o, .o, .t]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .o, .o, .t]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .o, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .t, .o, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .t, .z, .z, .t])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .t, .o, .o, .t]) (.wit [.z, .t, .o, .o, .o]) (.wit [.o, .t, .o, .t, .o]))) (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.t, .o, .t, .t, .o]) (.wit [.o, .o, .t, .z, .t])) (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .z, .o, .t, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .t, .t, .o, .t])) (.node (.wit [.o, .z, .z, .z, .o]) (.wit [.z, .t, .o, .o, .t]) (.wit [.o, .t, .o, .o, .o])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.z, .t, .z, .t, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .o, .o, .t, .o]) (.wit [.o, .t, .o, .o, .t]) (.wit [.o, .z, .z, .o, .o]))))) (.node (.node (.node (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .z, .t, .o, .o]) (.wit [.o, .z, .o, .o, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .o, .t, .o, .o]) (.wit [.z, .z, .t, .o, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .o, .o, .t]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .o, .t, .t, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .z, .o, .t])))) (.node (.node (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.z, .t, .t, .o, .o])) (.node (.wit [.z, .o, .z, .z, .o]) (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .o, .t, .o, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.z, .z, .t, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .t, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .t, .z, .z, .t])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .t, .o, .o, .t]) (.wit [.o, .z, .z, .z, .o]) (.wit [.o, .t, .o, .t, .o])))) (.node (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .o, .t])) (.node (.wit [.t, .t, .t, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .t, .t, .z, .o])) (.node (.wit [.t, .o, .o, .t, .o]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .t, .z, .t, .o]))) (.node (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .t, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .o, .z, .t, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .t, .t, .o, .t])) (.node (.wit [.z, .t, .o, .o, .o]) (.wit [.z, .t, .o, .o, .t]) (.wit [.o, .t, .o, .o, .o])) (.node (.wit [.t, .z, .t, .o, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .o, .t, .t]))))))
def orbTrie27 : HTrie := (.node (.node (.node (.node (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .o, .o, .o, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]))) (.node (.node (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .z, .t, .t, .t])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t])))) (.node (.node (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .o, .t, .t])))) (.node (.node (.node (.wit [.z, .t, .o, .t, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .z, .z, .t])) (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .t, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .o, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .t, .t, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .z, .o, .o, .t]))))) (.node (.node (.node (.node (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .t, .z, .z, .o])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .o]))) (.node (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .o, .t, .o, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o])))) (.node (.node (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .o, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t])))) (.node (.node (.node (.wit [.z, .o, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .z, .o, .o, .t]))) (.node (.node (.wit [.z, .o, .t, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .t])) (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]))) (.node (.node (.wit [.t, .t, .o, .t, .t]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .o, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]))))) (.node (.node (.node (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .t, .o, .z, .o]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .o, .o]))) (.node (.node (.wit [.t, .z, .o, .o, .t]) (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .o, .o, .t])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .t, .t, .t])) (.node (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t]))) (.node (.node (.wit [.t, .z, .t, .t, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.t, .t, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.z, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .o, .t, .o])))) (.node (.node (.node (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.t, .o, .o, .o, .o]) (.wit [.t, .t, .z, .z, .t]) (.wit [.t, .z, .z, .z, .t])) (.node (.wit [.o, .o, .t, .t, .t]) (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .o, .t, .t]))) (.node (.node (.wit [.t, .z, .z, .o, .t]) (.wit [.o, .z, .o, .z, .o]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.o, .z, .o, .z, .o])) (.node (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .o, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t]))) (.node (.node (.wit [.z, .z, .o, .z, .t]) (.wit [.o, .o, .o, .o, .o]) (.wit [.o, .z, .o, .t, .o])) (.node (.wit [.t, .z, .t, .z, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .z, .o, .o, .t]))) (.node (.node (.wit [.o, .t, .o, .o, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .z, .z, .t])) (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .o, .o, .o, .t]) (.wit [.o, .z, .t, .z, .o])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]))))))
def orbTrie28 : HTrie := (.node (.node (.node (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .o, .o]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .o, .o, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .z, .t, .o])))) (.node (.node (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .o, .z, .o, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .z, .o, .z, .t])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .t, .t, .t])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.t, .t, .z, .o, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .o, .o, .t, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .o, .o])))) (.node (.node (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .t, .o, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .z, .t, .z, .t]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .t, .z, .o, .o]) (.wit [.t, .t, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .t]))))) (.node (.node (.node (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .o, .o]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .o, .t, .o, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .z, .t, .o, .t])))) (.node (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .o, .o, .t, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .o, .o]))) (.node (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.z, .o, .z, .z, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .z, .o, .z, .t])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .o]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .z, .t, .t, .t])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.z, .o, .t, .o, .t]) (.wit [.t, .t, .z, .o, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t])))) (.node (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .o, .z, .t]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .t]))) (.node (.node (.wit [.t, .o, .t, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .t, .o, .t]))) (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .z, .t, .z, .t]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .o, .t, .o, .o]) (.wit [.t, .t, .t, .o, .t]))))) (.node (.node (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .o, .o, .z, .o])) (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .t, .t, .o, .o]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .z, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .o, .o, .o, .o])) (.node (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .o, .z, .t, .o]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .o, .t]) (.wit [.o, .o, .z, .z, .t])) (.node (.wit [.o, .o, .o, .o, .t]) (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .z, .t, .o, .o])))) (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.t, .t, .t, .t])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.z, .t, .z, .z, .o]) (.wit [.t, .t, .z, .o, .o])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.t, .z, .t, .t, .o]) (.wit [.o, .o, .z, .z, .t]))) (.node (.node (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .z, .t, .o, .o]) (.wit [.t, .o, .o, .t, .o])) (.node (.wit [.t, .z, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.o, .z, .o, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .o, .z, .o, .o]))) (.node (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .o, .o, .t, .t]) (.wit [.t, .t, .o, .z, .o])) (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .o, .t, .o]) (.wit [.o, .z, .o, .z, .t])) (.node (.wit [.o, .o, .t, .t, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.o, .z, .t, .z, .o])))) (.node (.node (.node (.wit [.o, .z, .o, .o, .o]) (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .z, .t, .z, .t]) (.wit [.t, .z, .z, .t, .o])) (.node (.wit [.t, .z, .z, .t, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.t, .t, .t, .o, .t]))) (.node (.node (.wit [.o, .o, .z, .o, .t]) (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .z, .z, .o])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.z, .z, .o, .o, .o]) (.wit [.z, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.o, .o, .z, .o, .o]) (.wit [.o, .t, .t, .t]))) (.node (.node (.wit [.t, .o, .t, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .o, .o, .t, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o])) (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t]) (.wit [.o, .t, .t, .o, .t]))))))
def orbTrie29 : HTrie := (.node (.node (.node (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.z, .t, .z, .t, .t]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .o, .o, .o, .t]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .o, .o, .t, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.z, .o, .t, .t, .o])))) (.node (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.z, .z, .o, .t, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.o, .t, .z, .o, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .z, .z, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .t, .z, .z, .o]) (.wit [.z, .z, .o, .t, .o])) (.node (.wit [.o, .t, .t, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .z, .t, .t, .o])))) (.node (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .o, .o, .o, .o]))) (.node (.node (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .o, .t, .t, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .t, .o, .z, .t]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]))))) (.node (.node (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .o, .o, .t, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.z, .o, .o, .t, .o]))) (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.z, .o, .t, .t, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .t, .z, .t, .o]))) (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .t])))) (.node (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .t, .t, .o, .o]) (.wit [.z, .t, .o, .t, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .z, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.z, .z, .z, .o, .t]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .z, .t, .o, .t]))) (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .t, .t, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .t])))) (.node (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.t, .z, .o, .z, .o]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .o, .o, .o, .o]))) (.node (.node (.wit [.z, .z, .o, .o, .o]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .o, .t, .t, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .t, .t, .o, .o]) (.wit [.z, .z, .t, .z, .t]))))) (.node (.node (.node (.node (.wit [.o, .t, .z, .t, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .z, .t, .z, .o])) (.node (.wit [.t, .t, .t, .o, .t]) (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .z, .t, .t])) (.node (.wit [.z, .z, .t, .z, .t]) (.wit [.o, .t, .z, .t, .t]) (.wit [.o, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .o, .o, .t, .o])) (.node (.wit [.o, .t, .o, .z, .o]) (.wit [.o, .t, .z, .z, .o]) (.wit [.o, .o, .t, .t, .o])) (.node (.wit [.t, .z, .t, .z, .t]) (.wit [.t, .t, .z, .z, .t]) (.wit [.z, .z, .z, .o, .t]))) (.node (.node (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .o, .t]) (.wit [.t, .z, .t, .t, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.o, .o, .o, .o, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.z, .t, .z, .z, .o]) (.wit [.o, .o, .o, .z, .o]) (.wit [.z, .z, .o, .z, .t])))) (.node (.node (.node (.wit [.z, .z, .z, .z, .t]) (.wit [.z, .o, .t, .o, .t]) (.wit [.t, .z, .t, .o, .t])) (.node (.wit [.o, .o, .o, .z, .o]) (.wit [.o, .z, .o, .t, .o]) (.wit [.z, .z, .z, .z, .t])) (.node (.wit [.z, .o, .o, .z, .o]) (.wit [.z, .z, .z, .z, .t]) (.wit [.o, .z, .o, .z, .t]))) (.node (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.z, .z, .t, .z, .o])) (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.z, .t, .z, .t, .o]) (.wit [.z, .z, .o, .z, .t])) (.node (.wit [.o, .t, .t, .t]) (.wit [.t, .z, .o, .t, .t]) (.wit [.t, .z, .t, .t, .o]))) (.node (.node (.wit [.o, .z, .t, .o, .t]) (.wit [.z, .o, .z, .z, .o]) (.wit [.o, .z, .o, .t, .t])) (.node (.wit [.t, .o, .t, .z, .o]) (.wit [.z, .o, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .z, .t, .o, .o]) (.wit [.t, .o, .z, .z, .t]) (.wit [.z, .z, .t, .o, .t])))) (.node (.node (.node (.wit [.z, .o, .t, .t, .t]) (.wit [.o, .o, .z, .t, .o]) (.wit [.t, .o, .t, .t, .t])) (.node (.wit [.o, .o, .z, .t, .o]) (.wit [.o, .t, .t, .t]) (.wit [.o, .o, .z, .o, .o])) (.node (.wit [.o, .t, .t, .z, .o]) (.wit [.z, .t, .z, .t, .o]) (.wit [.z, .z, .t, .z, .t]))) (.node (.node (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .t, .z, .o]) (.wit [.o, .z, .t, .z, .t])) (.node (.wit [.o, .z, .z, .z, .t]) (.wit [.z, .z, .z, .o, .o]) (.wit [.z, .z, .z, .t, .t])) (.node (.wit [.o, .z, .o, .t, .t]) (.wit [.o, .t, .o, .t, .t]) (.wit [.z, .z, .z, .o, .o]))) (.node (.node (.wit [.o, .o, .z, .z, .t]) (.wit [.o, .z, .t, .z, .o]) (.wit [.o, .z, .t, .t, .o])) (.node (.wit [.o, .z, .t, .t, .o]) (.wit [.t, .z, .o, .t, .t]) (.wit [.o, .z, .o, .o, .t])) (.node (.wit [.t, .z, .z, .z, .o]) (.wit [.t, .z, .z, .z, .t]) (.wit [.t, .o, .o, .o, .o]))))))

def orbTrie (oid : Fin 30) : HTrie := match oid.val with
  | 0 => orbTrie0
  | 1 => orbTrie1
  | 2 => orbTrie2
  | 3 => orbTrie3
  | 4 => orbTrie4
  | 5 => orbTrie5
  | 6 => orbTrie6
  | 7 => orbTrie7
  | 8 => orbTrie8
  | 9 => orbTrie9
  | 10 => orbTrie10
  | 11 => orbTrie11
  | 12 => orbTrie12
  | 13 => orbTrie13
  | 14 => orbTrie14
  | 15 => orbTrie15
  | 16 => orbTrie16
  | 17 => orbTrie17
  | 18 => orbTrie18
  | 19 => orbTrie19
  | 20 => orbTrie20
  | 21 => orbTrie21
  | 22 => orbTrie22
  | 23 => orbTrie23
  | 24 => orbTrie24
  | 25 => orbTrie25
  | 26 => orbTrie26
  | 27 => orbTrie27
  | 28 => orbTrie28
  | 29 => orbTrie29
  | _ => .rem

theorem orbCheck0 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie0 (orbRep ⟨0, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck1 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie1 (orbRep ⟨1, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck2 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie2 (orbRep ⟨2, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck3 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie3 (orbRep ⟨3, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck4 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie4 (orbRep ⟨4, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck5 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie5 (orbRep ⟨5, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck6 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie6 (orbRep ⟨6, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck7 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie7 (orbRep ⟨7, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck8 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie8 (orbRep ⟨8, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck9 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie9 (orbRep ⟨9, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck10 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie10 (orbRep ⟨10, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck11 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie11 (orbRep ⟨11, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck12 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie12 (orbRep ⟨12, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck13 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie13 (orbRep ⟨13, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck14 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie14 (orbRep ⟨14, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck15 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie15 (orbRep ⟨15, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck16 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie16 (orbRep ⟨16, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck17 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie17 (orbRep ⟨17, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck18 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie18 (orbRep ⟨18, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck19 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie19 (orbRep ⟨19, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck20 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie20 (orbRep ⟨20, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck21 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie21 (orbRep ⟨21, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck22 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie22 (orbRep ⟨22, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck23 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie23 (orbRep ⟨23, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck24 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie24 (orbRep ⟨24, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck25 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie25 (orbRep ⟨25, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck26 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie26 (orbRep ⟨26, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck27 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie27 (orbRep ⟨27, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck28 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie28 (orbRep ⟨28, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl
theorem orbCheck29 : forT3 (fun f0 => forT3 (fun f1 => forT3 (fun f2 => forT3 (fun f3 => forT3 (fun f4 => checkLeaf orbTrie29 (orbRep ⟨29, by decide⟩) f0 f1 f2 f3 f4))))) = true := rfl

theorem orbCheck_spec (oid : Fin 30) (f0 f1 f2 f3 f4 : T3) :
    checkLeaf (orbTrie oid) (orbRep oid) f0 f1 f2 f3 f4 = true := by
  rcases oid with ⟨val, hlt⟩
  have hcases : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 ∨ val = 11 ∨ val = 12 ∨ val = 13 ∨ val = 14 ∨ val = 15 ∨ val = 16 ∨ val = 17 ∨ val = 18 ∨ val = 19 ∨ val = 20 ∨ val = 21 ∨ val = 22 ∨ val = 23 ∨ val = 24 ∨ val = 25 ∨ val = 26 ∨ val = 27 ∨ val = 28 ∨ val = 29 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck0) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck1) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck2) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck3) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck4) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck5) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck6) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck7) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck8) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck9) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck10) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck11) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck12) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck13) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck14) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck15) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck16) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck17) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck18) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck19) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck20) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck21) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck22) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck23) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck24) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck25) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck26) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck27) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck28) f0) f1) f2) f3) f4
  · exact forT3_spec (forT3_spec (forT3_spec (forT3_spec (forT3_spec (orbCheck29) f0) f1) f2) f3) f4

theorem term_must_be_rem (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) (tt : Fin 26) : isRem (f3ToV (u tt)) = true := by
  let y := dotQ (f3ToV (u tt))
  let oid := (yTable y).1
  let gs := (yTable y).2
  obtain ⟨v1, w1, h1⟩ := IsScheme3F3_Pn_word (by decide) gs h
  let u' : Fin 26 → Fin 11 → F3 := fun s => applyWordU gs (u s)
  have hy' : dotQ (f3ToV (u' tt)) = orbRep oid := by
    change dotQ (f3ToV (applyWordU gs (u tt))) = orbRep (yTable y).1
    rw [dotQ_applyWordU]; exact yTable_spec y
  let f0 := toT3 (u' tt ⟨2, by decide⟩)
  let f1 := toT3 (u' tt ⟨3, by decide⟩)
  let f2 := toT3 (u' tt ⟨8, by decide⟩)
  let f3 := toT3 (u' tt ⟨9, by decide⟩)
  let f4 := toT3 (u' tt ⟨10, by decide⟩)
  have hrec : reconstruct (orbRep oid) f0 f1 f2 f3 f4 = f3ToV (u' tt) := by
    rw [← hy']; exact reconstruct_eq (u' tt)
  have hleaf := orbCheck_spec oid f0 f1 f2 f3 f4
  unfold checkLeaf at hleaf; rw [hrec] at hleaf
  cases hl : htrieLookup (orbTrie oid) [f0, f1, f2, f3, f4] with
  | none =>
    rw [hl] at hleaf
    exact isRem_of_applyWordU gs (u tt) hleaf
  | some path =>
    rw [hl] at hleaf
    exact False.elim (witKills_contra u' v1 w1 h1 tt path hleaf)

def aKillV : Vn := ⟨.z, .t, .z, .o, .z, .z, .z, .z, .z, .z, .z⟩
theorem aKill_orth_rem : remList.all (fun v => dotVn v aKillV == .z) = true := by decide
theorem aKill_nz : ∃ i : Fin 11, vToF3 aKillV i ≠ f3Zero := by decide

theorem F3_P11_no_scheme_26 (u v : Fin 26 → Fin 11 → F3) (w : Fin 26 → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) 26 u v w) : False := by
  apply F3_Pn_akill_contra (by decide) h (vToF3 aKillV) aKill_nz
  intro tt
  have hr := term_must_be_rem u v w h tt
  simp only [isRem, List.any_eq_true, beq_iff_eq] at hr
  obtain ⟨v0, hv0, heq⟩ := hr
  have hd := beq_iff_eq.mp (List.all_eq_true.mp aKill_orth_rem v0 hv0)
  exact dotF3_eq_zero_of_dotVn (u tt) (vToF3 aKillV) (by rw [← heq, f3ToV_vToF3]; exact hd)

theorem F3_P11_no_scheme_le26 {r' : Nat} (hr : r' ≤ 26)
    (u v : Fin r' → Fin 11 → F3) (w : Fin r' → Fin 21 → F3)
    (h : IsScheme3F3 (PolyFullF3 11) r' u v w) : False := by
  obtain ⟨u', v', w', h'⟩ := F3P6Kernel.IsScheme3F3_pad h hr
  exact F3_P11_no_scheme_26 u' v' w' h'

end F3P11Bound
#print axioms F3P11Bound.F3_P11_no_scheme_26
#print axioms F3P11Bound.F3_P11_no_scheme_le26
