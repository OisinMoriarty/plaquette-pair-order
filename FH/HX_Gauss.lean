/-
FH.HX_Gauss: one Gaussian integration, used for the measurement in Lemma I.8.  Only integrability and integration of derivatives are used;
the value of the Gaussian integral is not needed.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

open MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX

lemma int_exp_abs : Integrable fun y : ℝ => Real.exp (-|y|) := by
  have h1 : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun y => -Real.exp (-y)) (l := 0) (fun x _ => ?_) (fun x _ => (Real.exp_pos _).le) ?_
    · have := ((hasDerivAt_neg x).exp).neg; simpa using this
    · have := (Real.tendsto_exp_neg_atTop_nhds_zero).neg; simpa using this
  have h2 : IntegrableOn (fun y : ℝ => Real.exp (-|y|)) (Ioi 0) :=
    h1.congr_fun (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
  have h3 : IntegrableOn (fun y : ℝ => Real.exp (-|y|)) (Iic 0) := by
    have h : IntegrableOn (fun y : ℝ => Real.exp y) (Iic 0) := by
      have h4 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding (f := fun y : ℝ => Real.exp (-y)) (s := Ici 0)
      have h5 := h4.mpr ((integrableOn_Ici_iff_integrableOn_Ioi).mpr h1)
      have e : (Neg.neg ⁻¹' (Ici (0:ℝ))) = Iic 0 := by ext y; simp
      rw [e] at h5
      exact h5.congr_fun (fun y _ => by simp) measurableSet_Iic
    exact h.congr_fun (fun y hy => by rw [abs_of_nonpos hy, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]; exact h3.union h2
variable {l : ℝ} (hl : 0 < l) (m : ℝ)
/-- the weight -/
def gw' (l m y : ℝ) : ℝ := Real.exp (-(l * (y - m)^2 / 2))
include hl
lemma gw_bd (y : ℝ) : (1 + |y| + y^2) * gw' l m y ≤ 4 * Real.exp (2 * |m| + 2 / l) * Real.exp (-|y|) := by
  have a0 := Real.add_one_le_exp |y|
  have a1 : 1 + |y| + y^2 ≤ 4 * Real.exp |y| := by
    have h := Real.add_one_le_exp (|y|/2)
    have h2 : (|y|/2 + 1)^2 ≤ Real.exp (|y|/2)^2 := pow_le_pow_left₀ (by positivity) h 2
    rw [← Real.exp_nat_mul] at h2; push_cast at h2; rw [show 2 * (|y|/2) = |y| by ring] at h2
    nlinarith [sq_abs y, abs_nonneg y]
  have a2 : |y| + (-(l * (y - m)^2 / 2)) ≤ (2 * |m| + 2 / l) + (-|y|) := by
    have t : |y| ≤ |y - m| + |m| := by have := abs_add_le (y - m) m; rwa [sub_add_cancel] at this
    have : 2 * |y - m| ≤ 2 / l + l * |y - m|^2 / 2 := by
      have : 2 / l + l * |y - m|^2 / 2 - 2 * |y - m| = (l * |y - m| - 2)^2 / (2 * l) := by field_simp; ring
      have h : 0 ≤ (l * |y - m| - 2)^2 / (2 * l) := by positivity
      linarith
    rw [sq_abs] at this; linarith
  unfold gw'
  calc _ ≤ 4 * Real.exp |y| * Real.exp (-(l * (y - m)^2 / 2)) := mul_le_mul_of_nonneg_right a1 (Real.exp_pos _).le
    _ = 4 * Real.exp (|y| + (-(l * (y - m)^2 / 2))) := by rw [Real.exp_add]; ring
    _ ≤ 4 * Real.exp ((2 * |m| + 2 / l) + (-|y|)) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring
lemma gw_int (a b k : ℝ) : Integrable fun y : ℝ => (a + b * y + k * y^2) * gw' l m y := by
  refine Integrable.mono' (int_exp_abs.const_mul ((|a| + |b| + |k|) * (4 * Real.exp (2 * |m| + 2 / l)))) (by unfold gw'; exact Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun y => ?_)
  have h := gw_bd hl m y
  have h0 : 0 < gw' l m y := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos h0]
  have : |a + b * y + k * y^2| ≤ (|a| + |b| + |k|) * (1 + |y| + y^2) := by
    have h1 := abs_add_le (a + b * y) (k * y^2); have h2 := abs_add_le a (b * y)
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)] at h1; rw [abs_mul] at h2
    have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg k; have := abs_nonneg y; have := sq_nonneg y
    nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg y), mul_nonneg (abs_nonneg a) (sq_nonneg y), mul_nonneg (abs_nonneg b) (sq_nonneg y), mul_nonneg (abs_nonneg k) (abs_nonneg y)]
  calc _ ≤ (|a| + |b| + |k|) * (1 + |y| + y^2) * gw' l m y := mul_le_mul_of_nonneg_right this h0.le
    _ = (|a| + |b| + |k|) * ((1 + |y| + y^2) * gw' l m y) := by ring
    _ ≤ (|a| + |b| + |k|) * (4 * Real.exp (2 * |m| + 2 / l) * Real.exp (-|y|)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring
lemma gw_lim (a b : ℝ) : Tendsto (fun y => (a + b * y) * gw' l m y) atTop (𝓝 0) ∧ Tendsto (fun y => (a + b * y) * gw' l m y) atBot (𝓝 0) := by
  have t : ∀ y, ‖(a + b * y) * gw' l m y‖ ≤ (|a| + |b|) * (4 * Real.exp (2 * |m| + 2 / l)) * Real.exp (-|y|) := fun y => by
    have h := gw_bd hl m y
    have h0 : 0 < gw' l m y := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h0]
    have : |a + b * y| ≤ (|a| + |b|) * (1 + |y| + y^2) := by
      have h2 := abs_add_le a (b * y); rw [abs_mul] at h2
      nlinarith [abs_nonneg a, abs_nonneg b, mul_nonneg (abs_nonneg a) (abs_nonneg y), mul_nonneg (abs_nonneg a) (sq_nonneg y), mul_nonneg (abs_nonneg b) (sq_nonneg y)]
    calc _ ≤ (|a| + |b|) * (1 + |y| + y^2) * gw' l m y := mul_le_mul_of_nonneg_right this h0.le
      _ = (|a| + |b|) * ((1 + |y| + y^2) * gw' l m y) := by ring
      _ ≤ (|a| + |b|) * (4 * Real.exp (2 * |m| + 2 / l) * Real.exp (-|y|)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have e1 : Tendsto (fun y : ℝ => (|a| + |b|) * (4 * Real.exp (2 * |m| + 2 / l)) * Real.exp (-|y|)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_abs_atTop_atTop).const_mul ((|a| + |b|) * (4 * Real.exp (2 * |m| + 2 / l)))
    rwa [mul_zero] at this
  have e2 : Tendsto (fun y : ℝ => (|a| + |b|) * (4 * Real.exp (2 * |m| + 2 / l)) * Real.exp (-|y|)) atBot (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_abs_atBot_atTop).const_mul ((|a| + |b|) * (4 * Real.exp (2 * |m| + 2 / l)))
    rwa [mul_zero] at this
  exact ⟨squeeze_zero_norm t e1, squeeze_zero_norm t e2⟩
lemma gw_shift : ∫ y, gw' l m y = ∫ y, gw' l 0 y := by
  have := integral_sub_right_eq_self (μ := volume) (fun y => gw' l 0 y) m
  rw [← this]; congr 1; funext y; simp [gw']
/-- moments of the shifted Gaussian -/
lemma gw_mom (a b k : ℝ) : ∫ y, (a + b * y + k * y^2) * gw' l m y = (a + b * m + k * (m^2 + 1 / l)) * ∫ y, gw' l 0 y := by
  have hd : ∀ y, HasDerivAt (gw' l m) (-(l * (y - m)) * gw' l m y) y := by
    intro y
    have h1 : HasDerivAt (fun y => -(l * (y - m)^2 / 2)) (-(l * (y - m))) y := by
      have := ((((hasDerivAt_id y).sub_const m).pow 2).const_mul l).div_const 2 |>.neg
      refine this.congr_deriv ?_; simp; ring
    have := h1.exp; rw [mul_comm] at this; exact this
  -- derivative of `((b + 2km) + k(y-m)) gw' / (-l)`
  set p := (-(b + 2 * k * m) / l + k * m / l) with hp
  set q := -k / l with hq
  have hD : ∀ y, HasDerivAt (fun y => (p + q * y) * gw' l m y) ((a + b * y + k * y^2) * gw' l m y - (a + b * m + k * (m^2 + 1 / l)) * gw' l m y) y := by
    intro y
    have := ((((hasDerivAt_id y).const_mul q).const_add p).mul (hd y))
    refine this.congr_deriv ?_
    simp only [id, mul_one, hp, hq]; field_simp; ring
  have i1 := gw_int hl m a b k
  have i0 : Integrable (gw' l m) := by have := gw_int hl m 1 0 0; simpa using this
  have i2 := i0.const_mul (a + b * m + k * (m^2 + 1 / l))
  have h := integral_of_hasDerivAt_of_tendsto hD (i1.sub i2) (gw_lim hl m p q).2 (gw_lim hl m p q).1
  rw [integral_sub i1 i2, integral_const_mul, gw_shift hl m, sub_zero] at h; linarith
/-- integrate one outcome -/
theorem gauss_one {ι : Type*} (s : Finset ι) (a b k M : ι → ℝ) (h : ∀ y : ℝ, 0 ≤ ∑ i ∈ s, (a i + b i * y + k i * y^2) * gw' l (M i) y) :
    0 ≤ ∑ i ∈ s, (a i + b i * M i + k i * ((M i)^2 + 1 / l)) := by
  have h1 : 0 ≤ ∫ y, ∑ i ∈ s, (a i + b i * y + k i * y^2) * gw' l (M i) y := integral_nonneg h
  rw [integral_finset_sum _ fun i _ => gw_int hl (M i) (a i) (b i) (k i)] at h1
  simp only [gw_mom hl] at h1
  rw [← Finset.sum_mul] at h1
  have i0 : Integrable (gw' l 0) := by have := gw_int hl 0 1 0 0; simpa using this
  have pos : 0 < ∫ y, gw' l 0 y := by
    rw [integral_pos_iff_support_of_nonneg (f := gw' l 0) (fun y => (Real.exp_pos _).le) i0]
    have : Function.support (gw' l 0) = univ := by ext y; simp [gw', (Real.exp_pos _).ne']
    rw [this]; simp
  exact nonneg_of_mul_nonneg_left h1 pos
#print axioms gauss_one
end FH.HX
