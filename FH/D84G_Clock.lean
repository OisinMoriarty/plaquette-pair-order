import FH.D84G_Depth

/-! The numerical depth needed for (H16). The exact depth-power claim of
H.10 holds for 0 < νt ≤ 4. For νt > 4, using 4 in the depth gives power
one, still below the requested final exponent 1 + 4/νt. -/
noncomputable section
namespace FH.HR.D84G

variable {Cs cs νt δ₀ R₀ δ ρ : ℝ}

/-- Only the numerical upper bound on the modulus is compared. The cutoff
is identical on both sides, including equality. -/
theorem varpi_cap (hCs : 0 ≤ Cs) (hcs : 0 ≤ cs) (hl : 1 ≤ |Real.log δ|) :
    varpi Cs cs νt δ₀ R₀ δ ≤ varpi Cs cs (min νt 4) δ₀ R₀ δ := by
  unfold varpi
  apply add_le_add le_rfl
  apply min_le_min le_rfl
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCs
  exact neg_le_neg (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl (div_le_div_of_nonneg_right
      (min_le_left _ _) (by norm_num))) hcs)

/-- The same numerical choice applies to all positive time exponents if
we allow depth exponent 4/min(νt,4). -/
theorem clock_mesh (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt) (hρ : 1 ≤ ρ) :
    let d := D84C.depth Cs cs (min νt 4) ρ
    ((2:ℝ)^d)⁻¹ ≤ 1/2 ∧
    (d:ℝ) + 1 ≤ D84C.depthCost Cs cs (min νt 4) * Real.log (2 + ρ) ^ (4 / min νt 4) ∧
    ∀ δ₀ R₀ δ : ℝ, 0 < δ → δ ≤ ((2:ℝ)^d)⁻¹ →
      δ + varpi Cs cs νt δ₀ R₀ δ ≤ ((2 + ρ)^4)⁻¹ := by
  have ht : 0 < min νt 4 := lt_min hν (by norm_num)
  obtain ⟨hhalf, hcost, hsmall⟩ :=
    D84C.mesh_uniform hCs hcs ht (min_le_right _ _) hρ
  refine ⟨hhalf, hcost, ?_⟩
  intro δ₀ R₀ δ hδ hd
  have hu : δ ≤ ((2+ρ)^4)⁻¹ :=
    (le_add_of_nonneg_right (D84C.varpi_nonneg hCs.le le_rfl hδ.le)).trans (hsmall 0 R₀ δ hδ hd)
  have hl := Real.log_le_log hδ hu
  rw [Real.log_inv, Real.log_pow] at hl
  have hx : 1 ≤ |Real.log δ| := by
    have hlog := D84C.one_le_log hρ
    norm_num at hl
    linarith [neg_le_abs (Real.log δ)]
  exact (add_le_add le_rfl (varpi_cap hCs.le hcs.le hx)).trans (hsmall δ₀ R₀ δ hδ hd)

/-- The price depends only on the two moment and support coefficients and
the three numerical parameters in H.9. -/
def price (C S Cs cs νt : ℝ) : ℝ :=
  factor C S * D84C.depthCost Cs cs (min νt 4)

theorem price_pos {C S : ℝ} (hC : 0 < C) (hS : 0 ≤ S) (Cs cs νt : ℝ) :
    0 < price C S Cs cs νt := mul_pos (factor_pos hC hS) (D84C.depthCost_pos _ _ _)

theorem exponent_le (hν : 0 < νt) : 4 / min νt 4 ≤ 1 + 4 / νt := by
  rcases le_total νt 4 with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_left zero_le_one
  · rw [min_eq_right h, div_self (by norm_num : (4:ℝ) ≠ 0)]
    exact le_add_of_nonneg_right (by positivity)

#print axioms varpi_cap
#print axioms clock_mesh
#print axioms price_pos
#print axioms exponent_le

end FH.HR.D84G
