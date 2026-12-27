/-
H.9 to H.10(d). A single natural depth works for all R₀ and δ₀ and all
positive intervals up to the selected length, including threshold equality.
-/
import FH.D84C_Sparse
noncomputable section
namespace FH.HR.D84C

/-- The final coefficient in H.10 can be increased after choosing the depth.
This comparison only varies the prefactor, keeping the time length fixed. -/
theorem varpi_mono_Cs {Cs Cs' cs νt δ₀ R₀ δ : ℝ} (h : Cs ≤ Cs') (hδ : 0 ≤ δ) :
    varpi Cs cs νt δ₀ R₀ δ ≤ varpi Cs' cs νt δ₀ R₀ δ := by
  unfold varpi
  refine add_le_add ?_ (min_le_min le_rfl (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le))
  split
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (abs_nonneg _) _))) hδ
  · exact le_rfl

/-- The logarithmic threshold neutralizes the first term in (H12). -/
private theorem three_quarters {C x : ℝ} (hC : 0 < C) (hx : (2 * C) ^ 4 ≤ x) :
    C * x ^ ((3:ℝ)/4) ≤ x / 2 := by
  have hx₀ : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h : 2 * C ≤ x ^ ((1:ℝ)/4) := by
    have h' := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(4:ℕ) : ℝ) * (1/4) = 1 by norm_num,
      Real.rpow_one] at h'
    exact h'
  have e := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx₀.le ((3:ℝ)/4))
  rw [← Real.rpow_add hx₀, show (1:ℝ)/4 + 3/4 = 1 by norm_num, Real.rpow_one] at e
  linarith

/-- A sufficient scale for the two decays in (H12). -/
def scale (Cs cs νt : ℝ) : ℝ :=
  max 12 (max ((2 * Cs)^4) (((6 + Cs) / cs) ^ (4 / νt)))

/-- Once the logarithmic length exceeds the prescribed scale, all three costs
are at most exp(-6 y), where y = log (2+ρ). -/
private theorem exponent_bounds {Cs cs νt x y : ℝ} (hC : 0 < Cs) (hc : 0 < cs)
    (hν : 0 < νt) (hν4 : νt ≤ 4) (hy : 1 ≤ y)
    (hx : scale Cs cs νt * y ^ (4 / νt) ≤ x) :
    -x ≤ -(6 * y) ∧ -x + Cs * x ^ ((3:ℝ)/4) ≤ -(6 * y) ∧
      Cs + -(cs * x ^ (νt / 4)) ≤ -(6 * y) := by
  have hp : 1 ≤ 4 / νt := (one_le_div hν).mpr hν4
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hy' : y ≤ y ^ (4 / νt) :=
    (Real.rpow_one y).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hy hp)
  have h₁ : 12 ≤ scale Cs cs νt := le_max_left _ _
  have h₂ : (2 * Cs) ^ 4 ≤ scale Cs cs νt :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : ((6 + Cs) / cs) ^ (4 / νt) ≤ scale Cs cs νt :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hs : 0 < scale Cs cs νt := lt_of_lt_of_le (by norm_num) h₁
  have hx₁ := (mul_le_mul h₁ hy' hy₀.le hs.le).trans hx
  have hx₂ : (2 * Cs) ^ 4 ≤ x :=
    h₂.trans ((le_mul_of_one_le_right hs.le (hy.trans hy')).trans hx)
  have hx₃ : (((6 + Cs) / cs) * y) ^ (4 / νt) ≤ x := by
    rw [Real.mul_rpow (by positivity) hy₀.le]
    exact (mul_le_mul_of_nonneg_right h₃ (hy₀.le.trans hy')).trans hx
  refine ⟨by linarith, by linarith [three_quarters hC hx₂], ?_⟩
  have hx₄ := Real.rpow_le_rpow (by positivity) hx₃ (by positivity : 0 ≤ νt / 4)
  rw [← Real.rpow_mul (by positivity), show 4 / νt * (νt / 4) = 1 by field_simp,
    Real.rpow_one] at hx₄
  have hx₅ := mul_le_mul_of_nonneg_left hx₄ hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at hx₅
  linarith [le_mul_of_one_le_right hC.le hy]

/-- Pointwise numerical estimate. No sign or smallness condition on δ₀ or R₀
is needed for this upper bound. -/
theorem varpi_small {Cs cs νt ρ δ : ℝ} (hC : 0 < Cs) (hc : 0 < cs)
    (hν : 0 < νt) (hν4 : νt ≤ 4) (hρ : 1 ≤ ρ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hscale : scale Cs cs νt * Real.log (2 + ρ) ^ (4 / νt) ≤ |Real.log δ|)
    (δ₀ R₀ : ℝ) :
    δ + varpi Cs cs νt δ₀ R₀ δ ≤ ((2 + ρ)^4)⁻¹ := by
  let y := Real.log (2 + ρ)
  have hy : 1 ≤ y := one_le_log hρ
  have he : Real.exp (-|Real.log δ|) = δ := by
    rw [abs_of_nonpos (Real.log_nonpos hδ.le hδ'), neg_neg, Real.exp_log hδ]
  obtain ⟨h₁, h₂, h₃⟩ := exponent_bounds hC hc hν hν4 hy hscale
  have a : δ ≤ Real.exp (-(6 * y)) := he.symm.le.trans (Real.exp_le_exp.mpr h₁)
  have b : δ * Real.exp (Cs * |Real.log δ| ^ ((3 : ℝ)/4)) ≤ Real.exp (-(6 * y)) := by
    have h := Real.exp_le_exp.mpr h₂
    rw [Real.exp_add, he] at h
    exact h
  have c : Cs * Real.exp (-(cs * |Real.log δ| ^ (νt/4))) ≤ Real.exp (-(6 * y)) := by
    have h : Cs ≤ Real.exp Cs := by linarith [Real.add_one_le_exp Cs]
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr h₃
  have c' := (min_le_right δ₀ _).trans c
  calc
    δ + varpi Cs cs νt δ₀ R₀ δ ≤ 3 * Real.exp (-(6 * y)) := by
      unfold varpi
      split <;> linarith [Real.exp_pos (-(6 * y))]
    _ ≤ Real.exp (2 * y) * Real.exp (-(6 * y)) := by
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * y)]) (Real.exp_pos _).le
    _ = ((2 + ρ)^4)⁻¹ := by
      rw [← Real.exp_add, show 2 * y + -(6 * y) = -(↑(4:ℕ) * y) by norm_num; ring,
        Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos (by linarith : 0 < 2 + ρ) 4)]

/-- A cost fixed before R₀, ε, the space scale or the law. -/
def depthCost (Cs cs νt : ℝ) : ℝ := scale Cs cs νt / Real.log 2 + 2

theorem depthCost_pos (Cs cs νt : ℝ) : 0 < depthCost Cs cs νt := by
  have hs : 0 < scale Cs cs νt := lt_of_lt_of_le (by norm_num : (0:ℝ) < 12) (le_max_left _ _)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold depthCost
  positivity

/-- A concrete depth rounded up from the required exponent. -/
def depth (Cs cs νt ρ : ℝ) : ℕ :=
  ⌈(scale Cs cs νt * Real.log (2 + ρ) ^ (4 / νt)) / Real.log 2⌉₊

/-- The depth also handles every shorter positive length. Monotonicity of ϖ
in the time length would be false in general because of its threshold. -/
theorem mesh_uniform {Cs cs νt ρ : ℝ} (hC : 0 < Cs) (hc : 0 < cs)
    (hν : 0 < νt) (hν4 : νt ≤ 4) (hρ : 1 ≤ ρ) :
    let d := depth Cs cs νt ρ
    ((2:ℝ)^d)⁻¹ ≤ 1/2 ∧
    (d:ℝ) + 1 ≤ depthCost Cs cs νt * Real.log (2 + ρ) ^ (4 / νt) ∧
    ∀ δ₀ R₀ δ : ℝ, 0 < δ → δ ≤ ((2:ℝ)^d)⁻¹ →
      δ + varpi Cs cs νt δ₀ R₀ δ ≤ ((2 + ρ)^4)⁻¹ := by
  let d := depth Cs cs νt ρ
  let z := Real.log (2 + ρ) ^ (4 / νt)
  have hz : 1 ≤ z := Real.one_le_rpow (one_le_log hρ) (by positivity)
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hs : 0 < scale Cs cs νt := lt_of_lt_of_le (by norm_num : (0:ℝ) < 12) (le_max_left _ _)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₀ : 0 < (scale Cs cs νt * z) / Real.log 2 := by positivity
  have hd : 1 ≤ d := Nat.ceil_pos.mpr h₀
  have hd' : (2:ℝ) ≤ 2^d := by
    exact (pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hd)
  have hhalf : ((2:ℝ)^d)⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr hd'
  refine ⟨hhalf, ?_, ?_⟩
  · have hd'' : (d:ℝ) < (scale Cs cs νt * z) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one h₀.le
    change (d:ℝ) + 1 ≤ (scale Cs cs νt / Real.log 2 + 2) * z
    rw [add_mul, div_mul_eq_mul_div]
    linarith
  · intro δ₀ R₀ δ hδ hδd
    have hδ' : δ ≤ 1 := hδd.trans (hhalf.trans (by norm_num))
    have hlow : scale Cs cs νt * z ≤ (d:ℝ) * Real.log 2 :=
      (div_le_iff₀ hl).mp (Nat.le_ceil _)
    have hlog := Real.log_le_log hδ hδd
    rw [Real.log_inv, Real.log_pow] at hlog
    apply varpi_small hC hc hν hν4 hρ hδ hδ' _ δ₀ R₀
    rw [abs_of_nonpos (Real.log_nonpos hδ.le hδ')]
    exact hlow.trans (by linarith)

/-- Uniform numerical mesh for H.10(d). The upper cost depends only on
  Cs, cs and νt. The depth depends additionally on ρ. -/
theorem mesh {Cs cs νt : ℝ} (hC : 0 < Cs) (hc : 0 < cs) (hν : 0 < νt) (hν4 : νt ≤ 4) :
    ∃ M > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∃ d : ℕ,
      ((2:ℝ)^d)⁻¹ ≤ 1/2 ∧
      (d:ℝ) + 1 ≤ M * Real.log (2 + ρ) ^ (4 / νt) ∧
      ∀ δ₀ R₀ : ℝ,
        ((2:ℝ)^d)⁻¹ + varpi Cs cs νt δ₀ R₀ ((2:ℝ)^d)⁻¹ ≤ ((2 + ρ)^4)⁻¹ := by
  refine ⟨depthCost Cs cs νt, depthCost_pos Cs cs νt, ?_⟩
  intro ρ hρ
  obtain ⟨hhalf, hcost, hδ⟩ := mesh_uniform hC hc hν hν4 hρ
  exact ⟨depth Cs cs νt ρ, hhalf, hcost, fun δ₀ R₀ => hδ δ₀ R₀ _ (by positivity) le_rfl⟩

#print axioms varpi_mono_Cs
#print axioms varpi_small
#print axioms depthCost_pos
#print axioms mesh_uniform
#print axioms mesh
end FH.HR.D84C
