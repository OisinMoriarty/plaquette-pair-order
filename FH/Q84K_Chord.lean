/- The exact chord estimate on the closed half-period. No choice of representative
   at the seam affects this estimate, since only its absolute value appears. -/
import FH.Q84K_Bands

open FH.HI FH.HR FH.HX
open scoped ComplexConjugate
noncomputable section
namespace FH.Q84
variable {L : ℕ} [NeZero L]

/-- The secant slopes on the two subintervals are ordered since cos decreases. -/
lemma sin_chord {x : ℝ} (h₀ : 0 ≤ x) (hπ : x ≤ Real.pi/2) :
    2*x ≤ Real.pi * Real.sin x := by
  rcases h₀.eq_or_lt with e | h₀
  · simp [← e]
  rcases hπ.eq_or_lt with e | hπ
  · rw [e, Real.sin_pi_div_two]
    linarith
  obtain ⟨a, ha, ea⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos h₀
    Real.continuous_sin.continuousOn fun t _ => Real.hasDerivAt_sin t
  obtain ⟨b, hb, eb⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hπ
    Real.continuous_sin.continuousOn fun t _ => Real.hasDerivAt_sin t
  have h := Real.cos_le_cos_of_nonneg_of_le_pi ha.1.le
    (hb.2.le.trans (half_le_self Real.pi_pos.le)) (ha.2.trans hb.1).le
  rw [eb, ea, Real.sin_zero, Real.sin_pi_div_two, sub_zero, sub_zero] at h
  have hh := (div_le_div_iff₀ (sub_pos.mpr hπ) h₀).mp h
  nlinarith

lemma exp_chord {x : ℝ} (hx : |x| ≤ Real.pi) :
    2 * |x| / Real.pi ≤ ‖1 - Complex.exp (Complex.I * (x:ℂ))‖ := by
  have n : ‖1 - Complex.exp (Complex.I * (x:ℂ))‖^2 = 2 * (1 - Real.cos x) := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, Complex.sub_im,
      Complex.one_im, Complex.add_im, Complex.mul_im]
    nlinarith [Real.sin_sq_add_cos_sq x]
  have a := sin_chord (x := |x|/2) (by positivity) (by linarith)
  have b : 2 * |x| / Real.pi ≤ 2 * Real.sin (|x|/2) := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith
  apply b.trans
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have t := Real.sin_sq_eq_half_sub (|x|/2)
  rw [show 2 * (|x|/2) = |x| by ring, Real.cos_abs] at t
  rw [n]
  nlinarith

theorem phase_lower (y : HI.Site L) (j : Bool) :
    4 * ((rep L (co y j)).natAbs : ℝ) / L ≤ ‖conj (HI.chi (e1 L j) y) - 1‖ := by
  have h : ∀ z : ℂ, ‖conj z - 1‖ = ‖1 - z‖ := fun z => by
    rw [norm_sub_rev, ← map_one (starRingEnd ℂ), ← map_sub, RCLike.norm_conj, map_one]
  rw [h, chi_symm, ← Pm.chi_e1]
  refine le_trans (le_of_eq ?_) (exp_chord (pj_bd y j))
  unfold pj mom
  have l : 0 < (L:ℝ) := Lpos
  rw [Int.cast_natAbs, Int.cast_abs, abs_div, abs_mul, abs_of_pos (by positivity :
    0 < 2 * Real.pi), abs_of_pos l]
  field_simp [Real.pi_pos]
  ring

/-- One direction suffices, even if the two coordinates tie. -/
theorem largest_phase (y : HI.Site L) :
    ∃ j, 4 * (dinf y : ℝ) / L ≤ ‖conj (HI.chi (e1 L j) y) - 1‖ := by
  unfold dinf
  rcases le_total (rep L y.1).natAbs (rep L y.2).natAbs with h|h
  · rw [max_eq_right h]
    exact ⟨true, phase_lower y true⟩
  · rw [max_eq_left h]
    exact ⟨false, phase_lower y false⟩

end FH.Q84

#print axioms FH.Q84.exp_chord
#print axioms FH.Q84.largest_phase
