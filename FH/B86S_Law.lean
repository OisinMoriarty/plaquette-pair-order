import FH.R6_In5
open MeasureTheory FH.C FH.AR
open scoped ENNReal
noncomputable section
namespace FH.B86S

/-- Exact cancellation in the original probability, including the spin reserve.
No bound on the reciprocal of a rare mass is needed. -/
theorem pi_cancel {S : Type} [Fintype S] [LinearOrder S] (Y : Sys S)
    {μ κ Cs τ gt : ℝ} {M : ℕ} {Z : Finset (S × Fin M)} (hτ : 0 ≤ τ)
    (h0 : GamZ Y μ κ Cs τ gt M Z ≠ 0) (ht : GamZ Y μ κ Cs τ gt M Z ≠ ⊤)
    (f : Y.Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, GamZ Y μ κ Cs τ gt M Z * (ENNReal.ofReal (FH.AR.tilt κ Cs τ gt M Z ω))⁻¹ * f ω
      ∂piZ Y μ κ Cs τ gt M Z) = ∫⁻ ω, f ω ∂nu Y μ τ M Z := by
  have hm : Measurable fun ω : Y.Ω => ENNReal.ofReal (FH.AR.tilt κ Cs τ gt M Z ω) :=
    (tilt_meas hτ).ennreal_ofReal
  unfold piZ
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_const.mul hm)
      ((measurable_const.mul hm.inv).mul hf)]
  refine lintegral_congr fun ω => ?_
  rw [Pi.mul_apply, ← mul_assoc, mul_mul_mul_comm, ENNReal.inv_mul_cancel h0 ht,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (tilt_pos ω)) ENNReal.ofReal_ne_top,
    one_mul, one_mul]

/-- A probability bit (the orientation in F0B) disappears for any majorant
independent of the bit. -/
theorem ignore_bit {α : Type} [MeasurableSpace α] (μ : Measure α)
    (ν : Measure Bool) [IsProbabilityMeasure ν] (f : α → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p.1 ∂μ.prod ν) = ∫⁻ a, f a ∂μ := by
  rw [lintegral_prod (fun p : α × Bool => f p.1) (hf.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

/-- No purely numerical implication from the one-sided Γ bound to relative
control of the clock envelope, even at mass one. -/
theorem gap (B a : ℝ) : ∃ Γ : ℝ, 0 < Γ ∧ Γ ≤ Real.exp (-a) ∧ Γ * Real.exp B < Real.exp (-a) := by
  refine ⟨Real.exp (-a) / (1 + Real.exp B), by positivity, div_le_self (by positivity) (by linarith [Real.exp_pos B]), ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-a)]

theorem polynomial (k : ℝ) (hk : 0 ≤ k) :
    (1+k)^4 ≤ 8^4 * Real.exp (k/2) := by
  have e : 1+k ≤ 8 * Real.exp (k/8) := by linarith [Real.add_one_le_exp (k/8)]
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1+k) e 4
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(4:ℕ) : ℝ) * (k/8) = k/2 by norm_num; ring] at h
  exact h

theorem slack {κ k l C Γ A J : ℝ} (hk : 0 ≤ k) (hl : l ≤ k)
    (hκ : 1/2 ≤ κ) (hC : 0 ≤ C) (hΓ : 0 ≤ Γ)
    (hA : 8^4 * C * Γ ≤ A) (hJ : J ≤ C * (1+k)^4 * Γ * Real.exp (-(κ*k))) :
    J ≤ A * Real.exp (-((κ-1/2)*l)) := by
  calc
    _ ≤ C * (8^4 * Real.exp (k/2)) * Γ * Real.exp (-(κ*k)) :=
      hJ.trans (by gcongr; exact polynomial k hk)
    _ = 8^4 * C * Γ * Real.exp (-((κ-1/2)*k)) := by
      rw [show -((κ-1/2)*k) = k/2 + -(κ*k) by ring, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul hA (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left hl (by linarith)))) (Real.exp_pos _).le
      ((by positivity : 0 ≤ 8^4 * C * Γ).trans hA)

theorem slack_ok {c : Cst} (hc : c.Ok) :
    1/2 ≤ c.κ ∧ max c.Ccl 0 + 1/2 ≤ c.κ - 1/2 := by
  constructor <;> linarith [hc.k, le_max_right c.Ccl 0]
end FH.B86S
#print axioms FH.B86S.pi_cancel
#print axioms FH.B86S.ignore_bit
#print axioms FH.B86S.gap
#print axioms FH.B86S.polynomial
#print axioms FH.B86S.slack
#print axioms FH.B86S.slack_ok
