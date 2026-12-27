/-
For crowded cells the factorial supplies a uniformly summable tail after inserting exp(n log n / 4).
-/
import FH.DT_Price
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

theorem rich_term (h : Rates P m) (hm : 0 < m) (hn : threshold P m < n) :
    Real.exp (fee P m n/4) * (price P m ^ n / n.factorial) ≤
      (m:ℝ)⁻¹ * ((2:ℝ)⁻¹)^n := by
  have a := h.gain n hn
  have y := price_pos P m
  have t := lt_of_le_of_lt h.ln hn
  have n0 : (0:ℝ) < n := (Real.log_natCast_nonneg m).trans_lt t
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have v := Real.pow_div_factorial_le_exp n n0.le n
  let e := fee P m n/4 + n * Real.log (price P m) - n * Real.log n
  have b : e + n ≤ -Real.log m + n * (-1) := by
    unfold e fee
    rw [if_pos hn]
    linarith [mul_le_mul_of_nonneg_left a n0.le]
  have f : Real.exp (-1) ≤ (2:ℝ)⁻¹ := by
    rw [Real.exp_neg]
    simpa only [one_div] using (one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]))
  calc
    _ = Real.exp e * ((n:ℝ)^n / n.factorial) := by
      unfold e
      rw [Real.exp_sub,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log y,Real.exp_log n0]
      field_simp
    _ ≤ Real.exp e * Real.exp n := mul_le_mul_of_nonneg_left v (Real.exp_pos _).le
    _ ≤ Real.exp (-Real.log m + n * (-1)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 b
    _ ≤ _ := by
      rw [Real.exp_add,Real.exp_neg (Real.log m),Real.exp_log m0,Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le f _) (by positivity)

theorem cell_term (h : Rates P m) (hm : 0 < m) (z : CellT) (n : ℕ) :
    prize P m z n * er ((price P m)^n / n.factorial) ≤
      er ((m:ℝ)⁻¹) * ((2:ℝ≥0∞)⁻¹)^n + HX.Sh.ind (seam m z) * er ((price P m)^n / n.factorial) := by
  by_cases r : threshold P m < n
  · refine le_add_right ?_
    rw [prize,if_pos (Or.inr r),← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (ENNReal.ofReal_le_ofReal (rich_term h hm r)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (show (0:ℝ) < 2 by norm_num)]
    norm_num
  · refine le_add_left ?_
    by_cases u : seam m z
    · simp [prize,fee,u,r,HX.Sh.ind]
    · simp [prize,u,r]

theorem cell_upper (h : Rates P m) (hm : 0 < m) (z : CellT) :
    oneCell P m (prize P m) z ≤
      er (2/(m:ℝ)) + HX.Sh.ind (seam m z) * er (Real.exp (price P m)) := by
  refine (class_le _ _ _ _).trans ((ENNReal.tsum_le_tsum (cell_term h hm z)).trans ?_)
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,
    FH.DT.exp_sum (price_pos _ _).le,ENNReal.tsum_geometric_two]
  rw [div_eq_inv_mul,ENNReal.ofReal_mul (by positivity)]
  norm_num
end Charge
end FH.DT
#print axioms FH.DT.Charge.cell_upper
