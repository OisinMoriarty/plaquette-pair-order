/-
Uniform estimates for the number of dyadic levels and the trace and bad-volume budgets.
-/
import FH.DT_Moment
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

theorem ev_power {p q B : ℝ} (hp : p < q) (A : ℝ) (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, A * d^p ≤ B * d^q := by
  filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop (sub_pos.mpr hp)).eventually_ge_atTop (A / B)]
    with d d0 h
  rw [Real.rpow_sub d0, div_le_div_iff₀ hB (by positivity)] at h
  exact h.trans_eq (mul_comm _ _)

theorem ev_ln {β : ℝ} (hβ : 0 < β) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ d : ℝ in atTop, 1 + K * Real.log d ≤ d^β := by
  filter_upwards [eventually_ge_atTop 1,ev_power (show β/2 < β by linarith) (1+K/(β/2)) zero_lt_one]
    with d d1 h
  have d0 : 0 ≤ d := by linarith
  have b2 : 0 < β/2 := by positivity
  rw [one_mul,add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc] at h
  exact (add_le_add (Real.one_le_rpow d1 b2.le)
    (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div d0 b2) hK)).trans h

theorem last_pow {d : ℝ} (h : 1 ≤ d) (B : ℕ) : (2 : ℝ) ^ lastLevel B d ≤ d := by
  by_cases k : ⌊d / B⌋₊ = 0
  · simpa [lastLevel,k] using h
  have b : 0 < B := Nat.pos_of_ne_zero fun e => by simp [e] at k
  have h1 : (1 : ℝ) ≤ B := by exact_mod_cast b
  have h0 : 0 ≤ d := by linarith
  calc
    _ ≤ (⌊d / B⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 k
    _ ≤ d/B := Nat.floor_le (by positivity)
    _ ≤ d := div_le_self h0 h1

def dx (σ d : ℝ) : ℝ := d^(-(σ/4))
def zeta (σ : ℝ) : ℝ := 1 - 14*σ
def quota (σ d T r : ℝ) : ℝ := if d^(zeta σ) ≤ r then r^3 else d^(-(9*σ))*T
def trRate (j : ℕ) (σ d : ℝ) : ℝ := (1/2 : ℝ)^j + dx σ d

theorem ev_levels {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ d : ℝ in atTop, ∀ B : ℕ, (lastLevel B d + 1 : ℝ) * dx σ d ≤ 1 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1,ev_ln (show 0 < σ/4 by positivity) (inv_nonneg.mpr l2.le)]
    with d d1 h B
  have d0 : 0 < d := by linarith
  have hj := Real.log_le_log (by positivity) (last_pow d1 B)
  rw [Real.log_pow] at hj
  have k := (le_div_iff₀ l2).2 hj
  rw [div_eq_inv_mul] at k
  unfold dx
  rw [Real.rpow_neg d0.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

theorem quota_pos {σ d T r : ℝ} (hd : 0 < d) (hT : 0 < T) (hr : 0 < r) : 0 < quota σ d T r := by
  unfold quota; split <;> positivity

theorem tr_limit {σ κ R : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hR : 0 ≤ R) :
    ∀ᶠ d : ℝ in atTop, ∀ T, κ^2 * d^(2+20*σ) ≤ T → ∀ j,
      rj d j / d * (R*T) + d^2 * (rj d j)^σ ≤ (R+1) * trRate j σ d * T := by
  filter_upwards [eventually_ge_atTop 1,
    ev_power (show 2+σ < -(σ/4)+(2+20*σ) by linarith) 1 (show 0 < κ^2 by positivity)]
    with d d1 h T lo j
  have d0 : 0 < d := by linarith
  have t0 : 0 ≤ T := le_trans (by positivity) lo
  have r0 : 0 < rj d j := by unfold rj; positivity
  have rle : rj d j ≤ d := div_le_self d0.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have r : rj d j / d = (1/2:ℝ)^j := by unfold rj; rw [div_pow,one_pow]; field_simp
  have e : d^2 * (rj d j)^σ ≤ dx σ d*T := by
    rw [one_mul,Real.rpow_add d0 2 σ,Real.rpow_two,Real.rpow_add d0 (-(σ/4))] at h
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow r0.le rle hσ.le) (sq_nonneg d)).trans (h.trans ?_)
    unfold dx
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  rw [r]
  unfold trRate
  have x : 0 ≤ dx σ d := by unfold dx; positivity
  linarith [show 0 ≤ R*dx σ d*T by positivity,show 0 ≤ (1/2:ℝ)^j*T by positivity]

end FH.DT
#print axioms FH.DT.tr_limit
#print axioms FH.DT.ev_levels

