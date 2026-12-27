/-
D.9 crowded-cell bound for the same tilted partition function and all positive C₀.
-/
import FH.DT_Half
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

variable {I : Finset (Site × ℕ)} {w : Word} {P : Params} {Φp : State → ℕ → MPot}

variable {Ψ : ℕ → History → ℝ} {b : V3_D}

theorem exp_pair {x y : ℝ≥0∞} {a b r : ℝ}
    (h : x ≤ er (Real.exp a)) (k : y ≤ er (Real.exp b)) (u : a+1 ≤ r) (v : b+1 ≤ r) :
    x + y ≤ er (Real.exp r) := by
  have l : max a b + 1 ≤ r := by rw [← max_add_add_right]; exact max_le u v
  have e := Real.exp_pos (max a b)
  refine (add_le_add h k).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.exp_le_exp.2 l))
  rw [Real.exp_add]
  linarith [Real.exp_le_exp.2 (le_max_left a b),Real.exp_le_exp.2 (le_max_right a b),
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) e.le]

theorem crowd_bound {U C₃ A' : ℝ} (hΨ : MeasT Ψ m) (hm : 0 < m) (hs : 0 < P.σ)
    (a : 4*|C₃| * V3_D.sq b * (m:ℝ)^3 + (m:ℝ)^(2+P.σ) ≤ A')
    (low : lower (P.p * (m:ℝ)^3 - A') (Zper P Ψ m b))
    (hu : upper (Zper P Ψ m ((2:ℝ) • b))
      (P.p * (m:ℝ)^3 + C₃ * V3_D.sq ((2:ℝ) • b) * (m:ℝ)^3 + C * (m:ℝ)^(2+P.σ)))
    (hz : ZperF P Ψ m 0 (moment P m 4) ≤
      er (Real.exp (P.p * (m:ℝ)^3 + (U+114)*(m:ℝ)^(2+P.σ)))) :
    ZperF P Ψ m b (crowdX P m) ≤
      er (8*(|C|+|U|+118)*(m:ℝ)^(2*P.δ)*A') * Zper P Ψ m b := by
  let L := (|C|+|U|+117)*A'
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have u : 0 ≤ V3_D.sq b := by unfold V3_D.sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s : (m:ℝ)^(2+P.σ) ≤ A' := le_trans (le_add_of_nonneg_left (by positivity)) a
  have o : 1 ≤ (m:ℝ)^(2+P.σ) := Real.one_le_rpow m1 (by positivity)
  have o' := o.trans s
  have hA : 0 ≤ A' := by linarith
  have hL : 0 ≤ L := by unfold L; positivity
  have r : ZperF P Ψ m b (moment P m 8) ≤ er (Real.exp (P.p*(m:ℝ)^3-A'+L)) := by
    refine (half_Z hΨ P b).trans (exp_pair (up_iff.1 hu) hz ?_ ?_)
    · rw [sq_smul]
      have z := mul_le_mul (le_abs_self C) s (by positivity) (abs_nonneg _)
      have t := mul_le_mul_of_nonneg_right (le_abs_self C₃)
        (show 0 ≤ V3_D.sq b * (m:ℝ)^3 by positivity)
      unfold L
      linarith [mul_nonneg (abs_nonneg U) hA]
    · have z := mul_le_mul (show U+114 ≤ |U|+114 by linarith [le_abs_self U]) s
        (by positivity) (by positivity)
      unfold L
      linarith [mul_nonneg (abs_nonneg C) hA]
  have t := zf_exp (X := fun h => total P m h / 8) hΨ (low_iff.1 low) r le_rfl
  have z : crowdX P m = fun h => er 8 * er (total P m h/8) := by
    funext h
    rw [total_eq,← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [z,zf_smul _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left' t _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_one,← ENNReal.ofReal_add hL zero_le_one,← ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
  have z := Real.one_le_rpow m1 (show 0 ≤ 2*P.δ by unfold Params.δ; positivity)
  have d := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left z (show 0 ≤ 8*(|C|+|U|+118) by positivity)) hA
  unfold L
  linarith
end Charge
end FH.DT
#print axioms FH.DT.Charge.crowd_bound
