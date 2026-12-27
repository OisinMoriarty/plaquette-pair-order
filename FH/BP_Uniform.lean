/-
FH.BP_Uniform. Uniform large-side estimates for the placement price, the gap threshold and the separation of cap slots.
-/
import FH.BP_Placed
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {k s D : ℝ} {R : Box}

theorem price_eventually (hk : 0 < k) (hs : 0 < s) (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ u, x/k ≤ u → c ≤ u^s := by
  have a := small_pow hs c (show 0 < 1/k^s by positivity)
  filter_upwards [a,eventually_ge_atTop 1] with x hx h u hu
  rw [Real.rpow_zero,mul_one,one_div,inv_mul_eq_div,← Real.div_rpow (by linarith : 0 ≤ x) hk.le] at hx
  exact hx.trans (Real.rpow_le_rpow (by positivity) hu hs.le)

theorem fine_eventually (hk : 0 < k) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, ∀ u, x/k ≤ u → Real.exp (-(u^(4*s))) ≤ gap x := by
  have a := small_pow (show s < 4*s by linarith) (12/s) (show 0 < 1/k^(4*s) by positivity)
  filter_upwards [a,eventually_ge_atTop 1] with x hx h u hu
  have xp : 0 < x := by linarith
  rw [one_div,inv_mul_eq_div,← Real.div_rpow xp.le hk.le] at hx
  have p := hx.trans (Real.rpow_le_rpow (by positivity) hu (by linarith))
  have g := Real.log_le_rpow_div xp.le hs
  have e : 12 * Real.log x ≤ u^(4*s) := calc
    _ ≤ 12 * (x^s / s) := by gcongr
    _ = 12/s*x^s := by ring
    _ ≤ _ := p
  rw [gap,one_div,Real.exp_neg]
  rw [inv_le_inv₀ (Real.exp_pos _) (by positivity)]
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  norm_num;exact e

theorem sep_big (h : 2000 ≤ D) (hr : 2 ≤ R.s) (hs : R.s ≤ D) : gap D ≤ sep R := by
  have d : 1 ≤ D := by linarith
  have a : (Ms R.s : ℝ) ≤ 4*D^3 := (ms_upper hr).trans (by gcongr)
  have b := one_le_pow₀ d (n:=3)
  have t := mul_le_mul_of_nonneg_right h (show 0 ≤ D^3 by positivity)
  have q : 2000*D^3 ≤ D^12 := by
    rw [← pow_succ'] at t
    exact t.trans (pow_le_pow_right₀ d (by decide))
  unfold gap sep η
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [a,b,q]
#print axioms price_eventually
#print axioms fine_eventually
#print axioms sep_big
end FH.BP
