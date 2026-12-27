/-
  Discrete telescoping identities and the difference of consecutive dyadic moving averages.
-/
import FH.SH_TRoll
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

theorem roll_add (x : Pos) (n m : ℕ) (f : Sheet) :
    roll x (n+m) f = roll x n f + slide (n • x) (roll x m f) := by
  simp only [roll_eval,Finset.sum_range_add,map_sum,slide_slide,add_smul]

theorem roll_diff (x : Pos) (n : ℕ) (f : Sheet) :
    roll x n (diff x f) = slide (n • x) f - f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [roll_add,roll_one,ih,diff_eval,map_sub,slide_slide,add_smul,one_smul]
    abel

theorem diff_roll (x y : Pos) (n : ℕ) (f : Sheet) :
    diff x (roll y n f) = roll y n (diff x f) := by
  rw [diff_eval,diff_eval,map_sub,slide_roll]

theorem drift_diff (x : Pos) (hn : 0 < n) (f : Sheet) :
    drift x n (diff x f) = mix x n f - f := by
  rw [drift_eval]
  simp only [roll_diff,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    smul_sub,mix_eval]
  rw [roll_eval,← Nat.cast_smul_eq_nsmul ℝ n f,inv_smul_smul₀ (by positivity)]

theorem drift_roll (x y : Pos) (n m : ℕ) (f : Sheet) :
    drift x n (roll y m f) = roll y m (drift x n f) := by
  rw [drift_eval,drift_eval,map_smul,map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => roll_comm _ _ _ _ _)

theorem slide_drift (x y : Pos) (n : ℕ) (f : Sheet) :
    slide x (drift y n f) = drift y n (slide x f) := by
  rw [drift_eval,drift_eval,map_smul,map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => slide_roll _ _ _ _)

theorem mix_drift (x y : Pos) (n m : ℕ) (f : Sheet) :
    mix x n (drift y m f) = drift y m (mix x n f) := by
  rw [mix_eval,mix_eval,map_smul,drift_roll]

theorem roll_swap (x : Pos) (n m : ℕ) (f : Sheet) :
    roll x n f - slide (m • x) (roll x n f) = roll x m f - slide (n • x) (roll x m f) := by
  have h := roll_add x n m f
  rw [add_comm n m,roll_add] at h
  exact sub_eq_sub_iff_add_eq_add.mpr h.symm

theorem mix_double (x : Pos) (n : ℕ) (f : Sheet) :
    mix x (2*n) f = (1/2:ℝ) • (mix x n f + slide (n•x) (mix x n f)) := by
  rw [mix_eval,mix_eval,map_smul,←smul_add,←roll_add,←two_mul,smul_smul]
  push_cast
  ring_nf

theorem mix_step (x : Pos) (n a : ℕ) (f : Sheet) :
    mix x n (roll x a f) - mix x (2*n) (roll x a f) =
      (1/2:ℝ) • (mix x n (roll x n f) - slide (a•x) (mix x n (roll x n f))) := by
  rw [mix_double,slide_mix,slide_mix,←map_sub,←roll_swap x a, map_sub]
  module

theorem mix_defect (x : Pos) (hn : 0 < n) (a : ℕ) (f : Sheet) :
    mix x n (roll x a f) - roll x a f = slide (a•x) (drift x n f) - drift x n f := by
  rw [←drift_diff x hn,diff_roll,roll_diff,map_sub,←slide_drift]

#print axioms mix_step
#print axioms mix_defect
end FH.QG.SH.MF.Tr
