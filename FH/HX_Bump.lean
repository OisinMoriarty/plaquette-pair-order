/-
FH.HX_Bump: a smooth step function (`expNegInvGlue`/`Real.smoothTransition` of Mathlib, whose file has no .olean here).
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Filter Topology
noncomputable section
namespace FH.HX

/-- `x^{-k} e^{-1/x}` for `x > 0`, else 0 -/
def gl (k : ℕ) (x : ℝ) : ℝ := if x ≤ 0 then 0 else (x⁻¹)^k * Real.exp (-x⁻¹)
lemma gl_tend (k : ℕ) : Tendsto (gl k) (𝓝 0) (𝓝 0) := by
  unfold gl
  refine tendsto_const_nhds.if ?_
  simp only [not_le]
  exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_inv_nhdsGT_zero
lemma gl_neg {k : ℕ} {x : ℝ} (h : x ≤ 0) : gl k x = 0 := if_pos h
lemma gl_pos {k : ℕ} {x : ℝ} (h : 0 < x) : gl k x = (x⁻¹)^k * Real.exp (-x⁻¹) := if_neg (not_le.mpr h)
lemma gl_der (k : ℕ) (x : ℝ) : HasDerivAt (gl k) (gl (k+2) x - k * gl (k+1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [gl_neg hx.le, gl_neg hx.le, mul_zero, sub_zero]
    refine (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy using gl_neg hy.le
  · rw [gl_neg le_rfl, gl_neg le_rfl, mul_zero, sub_zero, hasDerivAt_iff_tendsto_slope]
    refine ((gl_tend (k+1)).mono_left inf_le_left).congr fun x => ?_
    rw [slope_def_field, gl_neg (le_refl (0:ℝ)), sub_zero, sub_zero]
    rcases le_or_gt x 0 with h | h
    · rw [gl_neg h, gl_neg h, zero_div]
    · rw [gl_pos h, gl_pos h, pow_succ]; field_simp
  · have h1 := (hasDerivAt_inv hx.ne')
    have h2 := ((hasDerivAt_pow k x⁻¹).comp x h1).mul (h1.neg.exp)
    rw [gl_pos hx, gl_pos hx]
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hx] with y hy; exact gl_pos hy
    · have q : (x^2)⁻¹ = x⁻¹^2 := (inv_pow x 2).symm
      show (k:ℝ) * x⁻¹^(k-1) * -(x^2)⁻¹ * Real.exp (-x⁻¹) + x⁻¹^k * (Real.exp (-x⁻¹) * - -(x^2)⁻¹) = _
      rw [q]
      rcases k with _ | k
      · simp; ring
      · simp only [Nat.add_sub_cancel]; push_cast; ring
lemma gl_smooth (n : ℕ) : ∀ k, ContDiff ℝ n (gl k) := by
  induction n with
  | zero => intro k; exact contDiff_zero.2 (continuous_iff_continuousAt.mpr fun x => (gl_der k x).continuousAt)
  | succ n ih =>
    intro k
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (gl_der k x).differentiableAt, by simp, ?_⟩
    rw [show deriv (gl k) = fun x => gl (k+2) x - k * gl (k+1) x from funext fun x => (gl_der k x).deriv]
    exact (ih _).sub (contDiff_const.mul (ih _))
/-- smooth step -/
def stp (x : ℝ) : ℝ := gl 0 x / (gl 0 x + gl 0 (1 - x))
lemma gl0 (x : ℝ) : 0 ≤ gl 0 x := by
  rcases le_or_gt x 0 with h | h
  · rw [gl_neg h]
  · rw [gl_pos h]; positivity
lemma stp_den (x : ℝ) : 0 < gl 0 x + gl 0 (1 - x) := by
  rcases le_or_gt x 0 with h | h
  · have : 0 < gl 0 (1 - x) := by rw [gl_pos (by linarith)]; positivity
    linarith [gl0 x]
  · have : 0 < gl 0 x := by rw [gl_pos h]; positivity
    linarith [gl0 (1 - x)]
theorem stp_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) stp := by
  have g : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gl k) := fun k => contDiff_infty.2 fun n => gl_smooth n k
  exact (g 0).div ((g 0).add ((g 0).comp (contDiff_const.sub contDiff_id))) fun x => (stp_den x).ne'
lemma stp_zero {x : ℝ} (h : x ≤ 0) : stp x = 0 := by unfold stp; rw [gl_neg h, zero_div]
lemma stp_one {x : ℝ} (h : 1 ≤ x) : stp x = 1 := by
  unfold stp; have := stp_den x; rw [gl_neg (show 1 - x ≤ 0 by linarith), add_zero] at this ⊢; exact div_self this.ne'
lemma stp_nn (x : ℝ) : 0 ≤ stp x := div_nonneg (gl0 x) (stp_den x).le
lemma stp_le (x : ℝ) : stp x ≤ 1 := (div_le_one (stp_den x)).2 (by linarith [gl0 (1 - x)])
#print axioms stp_smooth
end FH.HX
