/-
Time integration for the exact-side responses in H.10.  A physical unit
of cell time may correspond to a nonnegative heat time a ≤ β.
-/
import FH.D84P_Heat

open Matrix MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84P

variable {n : Type} [Fintype n] [DecidableEq n] {Y F : Matrix n n ℂ}
variable {β a s t : ℝ}

/-- Time-ordered trace on the whole diagonal rectangle, divided by the
trace of the unperturbed Gibbs factor.  Cell coordinates are used here.
The two factors of the time scale are included later in the response. -/
def rectangle (β a : ℝ) (Y F : Matrix n n ℂ) (s t : ℝ) : ℝ :=
  ∫ u in s..t, ∫ v in s..t, heat β Y F (a * |u-v|)

theorem rectangle_inner (hY : Herm Y) (hF : Herm F) (β a s t u : ℝ) :
    IntervalIntegrable (fun v => heat β Y F (a * |u-v|)) volume s t :=
  Continuous.intervalIntegrable ((heat_continuous hY hF β).comp
    (show Continuous fun v => a * |u-v| by fun_prop)) _ _

theorem rectangle_outer (hY : Herm Y) (hF : Herm F) (β a s t : ℝ) :
    Continuous (fun u => ∫ v in s..t, heat β Y F (a * |u-v|)) := by
  let f := fun (u v : ℝ) => heat β Y F (a * |u-v|)
  have hc : Continuous (Function.uncurry f) := by
    exact (heat_continuous hY hF β).comp
      (show Continuous fun x : ℝ × ℝ => a * |x.1 - x.2| by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc s t

variable [Nonempty n]

theorem rectangle_nonneg (hY : Herm Y) (hF : Herm F) (β a : ℝ) (hst : s ≤ t) :
    0 ≤ rectangle β a Y F s t :=
  intervalIntegral.integral_nonneg hst fun _ _ =>
    intervalIntegral.integral_nonneg hst fun _ _ => heat_nonneg hY hF β _

/-- Uniform throughout the cell, including coincident times. -/
theorem rectangle_le (hY : Herm Y) (hF : Herm F)
    (hβ : 0 < β) (ha : 0 ≤ a) (hab : a ≤ β)
    (hst : s ≤ t) (hw : t-s ≤ 1) :
    rectangle β a Y F s t ≤ (t-s)^2 * opN F ^ 2 := by
  calc
    _ ≤ ∫ _u in s..t, ∫ _v in s..t, opN F ^ 2 := by
      refine intervalIntegral.integral_mono_on hst
        ((rectangle_outer hY hF β a s t).intervalIntegrable _ _) intervalIntegrable_const ?_
      intro u hu
      refine intervalIntegral.integral_mono_on hst (rectangle_inner hY hF β a s t u)
        intervalIntegrable_const ?_
      intro v hv
      have hvu : |u-v| ≤ 1 := abs_le.mpr
        ⟨by linarith [hu.1,hv.2], by linarith [hu.2,hv.1]⟩
      exact heat_le hY hF hβ (mul_nonneg ha (abs_nonneg _))
        ((mul_le_of_le_one_right ha hvu).trans hab)
    _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- In particular, the count insertion costs the square of the interval
width and the square of the ℓ¹ norm of the coefficients. -/
theorem weighted_rectangle {ι : Type*} [Fintype ι] (hY : Herm Y)
    (O : ι → Matrix n n ℂ) (w : ι → ℝ) (hO : ∀ i, Herm (O i))
    {A : ℝ} (hA : ∀ i, opN (O i) ≤ A) (hβ : 0 < β) (ha : 0 ≤ a) (hab : a ≤ β)
    (hst : s ≤ t) (hw : t-s ≤ 1) :
    rectangle β a Y (weighted O w) s t ≤ A ^ 2 * (t-s)^2 * (∑ i, |w i|)^2 := by
  refine (rectangle_le hY (weighted_herm O w hO) hβ ha hab hst hw).trans ?_
  have hle := pow_le_pow_left₀ (opN_nonneg _) (weighted_le O w hA) 2
  exact (mul_le_mul_of_nonneg_left hle (sq_nonneg (t-s))).trans_eq (by ring)

#print axioms rectangle_inner
#print axioms rectangle_outer
#print axioms rectangle_nonneg
#print axioms rectangle_le
#print axioms weighted_rectangle

end FH.HR.D84P
