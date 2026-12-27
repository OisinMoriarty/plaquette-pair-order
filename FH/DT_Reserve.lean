/-
Geometric summation of the scale-dependent pressure costs. Each exponent uses the physical radius of its mesh, including when the period is not a power of two.
-/
import FH.DT_Phase
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

def geom (σ : ℝ) := (2:ℝ)^σ / ((2:ℝ)^σ - 1)

theorem geom_one {σ : ℝ} (hp : 0 < σ) : 1 ≤ geom σ := by
  have g : 1 < (2:ℝ)^σ := Real.one_lt_rpow (by norm_num) hp
  unfold geom
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem half_rj (m j : ℕ) : rj m (j+1) = rj m j / 2 := by
  unfold rj
  rw [pow_succ]
  field_simp

theorem geom_step (a : Rows.Shape P m) (j : ℕ) :
    geom P.σ * (rj m (j+1))^P.σ + (rj m j)^P.σ = geom P.σ * (rj m j)^P.σ := by
  have g : 1 < (2:ℝ)^P.σ := Real.one_lt_rpow (by norm_num) a.σ
  rw [half_rj,Real.div_rpow (Rows.r_pos a j).le (by norm_num)]
  have p : 0 < (2:ℝ)^P.σ - 1 := by linarith
  unfold geom
  field_simp
  ring

theorem geom_le (a : Rows.Shape P m) (e : j+N = Nat.log 2 m) :
    ∑ i ∈ Finset.range (N+1), (rj m (Nat.log 2 m - i))^P.σ ≤
      geom P.σ * (rj m j)^P.σ := by
  induction N generalizing j with
  | zero =>
    have r := Rows.r_pos a j
    simp [← e]
    exact le_mul_of_one_le_left (by positivity) (geom_one a.σ)
  | succ N ih =>
    rw [Finset.sum_range_succ,show Nat.log 2 m - (N+1) = j by omega,← geom_step a]
    exact add_le_add_right (ih (j:=j+1) (by omega)) _

theorem log_level (lv : Level m (binsT m) j N) : j+N = Nat.log 2 m := by
  apply Nat.pow_right_injective (a:=2) (by decide)
  change (2:ℕ)^(j+N) = _
  rw [pow_add]
  exact lv.steps

theorem reserve_nn (a : Rows.Shape P m) (i : ℕ) : 0 ≤ reserve P m i := by
  have := Rows.r_pos a i
  unfold reserve
  positivity

theorem weighted (a : Rows.Shape P m) (hi : i ≤ Nat.log 2 m) :
    (2:ℝ)^i * reserve P m (Nat.log 2 m - i) ≤
      (m:ℝ)^3 * (rj m (Nat.log 2 m - i))^P.σ := by
  have x := Rows.r_pos a (Nat.log 2 m - i)
  have h : (2:ℝ)^Nat.log 2 m ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne m)
  unfold reserve
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hi]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  ring

theorem geom_two (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), (2:ℝ)^i ≤ 2 * (2:ℝ)^N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith

theorem account (a : Rows.Shape P m) (lv : Level m (binsT m) j N) (hA : 0 ≤ A') :
    ∑ i ∈ Finset.range (N+1),
        (2:ℝ)^i * (A' + reserve P m (Nat.log 2 m - i)) ≤
      (2 + geom P.σ) * (m:ℝ) * Rows.share P m A' j := by
  have e := log_level lv
  have r := Rows.r_pos a j
  have g := geom_one a.σ
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  have p : ∑ i ∈ Finset.range (N+1), (2:ℝ)^i * reserve P m (Nat.log 2 m - i) ≤
      (m:ℝ)^3 * (geom P.σ * (rj m j)^P.σ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geom_le a e) (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => weighted a (by have := Finset.mem_range.1 hi; omega)
  refine (add_le_add (mul_le_mul_of_nonneg_right ((geom_two N).trans
    (mul_le_mul_of_nonneg_left lv.small (by norm_num))) hA) p).trans ?_
  have d := a.pos
  have u : (m:ℝ)*Rows.share P m A' j = rj m j * A' + (m:ℝ)^3 * (rj m j)^P.σ := by
    unfold Rows.share
    field_simp
  rw [mul_assoc _ (m:ℝ), u]
  have z : 0 ≤ geom P.σ * (rj m j * A') :=
    mul_nonneg (by linarith) (by positivity)
  linarith [show 0 ≤ (m:ℝ)^3 * (rj m j)^P.σ by positivity]
end Net
end FH.DT
#print axioms FH.DT.Net.account

