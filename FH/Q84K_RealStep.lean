/- Uniform steps on the real line before sampling the smooth profile on the torus. -/
import FH.Q84K_Bands
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace FH.Q84

lemma fd_hasDerivAt {f : ℝ → ℂ} (hf : Differentiable ℝ f) (h : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fd h n f) (fd h n (deriv f) x) x := by
  induction n generalizing x with
  | zero => exact (hf x).hasDerivAt
  | succ n ih =>
    exact (HasDerivAt.comp_add_const x h (ih (x + h))).sub (ih x)

/-- For fixed order the constant is independent of the basepoint and the step.
    Compact support is inherited by the derivative at every induction step. -/
theorem smooth_fd_bound (n : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 ≤ h → ∀ x, ‖fd h n f x‖ ≤ C * h^n := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun h _ x => ?_⟩
    simpa only [fd, pow_zero, mul_one] using hC x
  | succ n ih =>
    obtain ⟨hdf, hdf'⟩ := contDiff_infty_iff_deriv.mp hf
    obtain ⟨C, hC, h⟩ := ih hdf' hc.deriv
    refine ⟨C, hC, fun a ha x => ?_⟩
    have hb := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fd a n f) (f' := fd a n (deriv f)) (a := x) (b := x + a)
      (fun t _ => (fd_hasDerivAt hdf a n t).hasDerivWithinAt) (fun t _ => h a ha t)
      (x+a) ⟨le_add_of_nonneg_right ha, le_rfl⟩
    rw [add_sub_cancel_left, mul_assoc, ← pow_succ] at hb
    exact hb

def cutC (x : ℝ) : ℂ := HY.cut1 x

theorem cutC_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 ≤ h → ∀ x, ‖fd h n cutC x‖ ≤ C * h^n := by
  refine smooth_fd_bound n (Complex.ofRealCLM.contDiff.comp HY.cut1_smooth) ?_
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro x hx
  apply abs_le.mp
  by_contra! he
  exact (Function.mem_support.mp hx) (by simp [cutC, HY.cut1_zero he.le])

lemma cutC_le (x : ℝ) : ‖cutC x‖ ≤ 1 := by
  rw [cutC, Complex.norm_real, Real.norm_of_nonneg (HY.cut1_range x).1]
  exact (HY.cut1_range x).2

end FH.Q84

#print axioms FH.Q84.smooth_fd_bound
#print axioms FH.Q84.cutC_bound
