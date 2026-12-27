/-
FH.TR9_Cx: one complex variable for Theorem C.12(d): two holomorphic functions that are real at the real points and close to each other have close logarithmic
derivatives at 0 (`log_compare`). No axioms, no `sorry`.
-/
import FH.ML.Analysis_Complex_Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
noncomputable section
namespace FH.TR9
open Metric
/-- Cauchy's estimate for the first derivative at the centre -/
theorem cauchy1 {f : ℂ → ℂ} {ρ B : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball 0 ρ))
    (hb : ∀ z ∈ ball (0:ℂ) ρ, ‖f z‖ ≤ B) : ‖deriv f 0‖ ≤ 2 * B / ρ := by
  have m : (0:ℂ) ∈ ball (0:ℂ) ρ := mem_ball_self hρ
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hb 0 m)
  refine le_of_forall_pos_le_add fun η hη => ?_
  have k := Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := 2 * B + η * ρ) hf (fun z hz => by
    rw [mem_ball_iff_norm]
    have := (norm_sub_le (f z) (f 0)).trans (add_le_add (hb z hz) (hb 0 m))
    have : 0 < η * ρ := by positivity
    linarith) hρ
  refine k.trans (le_of_eq ?_); field_simp
/-- a real function that is the restriction of a holomorphic one -/
theorem real_deriv {A : ℂ → ℂ} {f : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hA : DifferentiableOn ℂ A (ball 0 ρ))
    (h : ∀ x : ℝ, |x| < ρ → A x = f x) : HasDerivAt f (deriv A 0).re 0 := by
  have d : HasDerivAt A (deriv A 0) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact (hA.differentiableAt (ball_mem_nhds _ hρ)).hasDerivAt
  refine d.real_of_complex.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0:ℝ) hρ] with x hx
  rw [h x (by simpa using hx), Complex.ofReal_re]
/-- **comparison of the logarithmic derivatives** -/
theorem log_compare {A₀ A₁ : ℂ → ℂ} {F f : ℝ → ℝ} {ρ B Z η : ℝ} (hρ : 0 < ρ) (hZ : 0 < Z) (hB : 0 ≤ B) (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (h0 : DifferentiableOn ℂ A₀ (ball 0 ρ)) (h1 : DifferentiableOn ℂ A₁ (ball 0 ρ))
    (r0 : ∀ x : ℝ, |x| < ρ → A₀ x = F x) (r1 : ∀ x : ℝ, |x| < ρ → A₁ x = f x) (eF : F 0 = Z)
    (b0 : ∀ z ∈ ball (0:ℂ) ρ, ‖A₀ z‖ ≤ B * Z) (b1 : ∀ z ∈ ball (0:ℂ) ρ, ‖A₁ z - A₀ z‖ ≤ B * η * Z) (e : |f 0 - Z| ≤ η * Z) :
    |deriv (fun x => Real.log (f x)) 0 - deriv (fun x => Real.log (F x)) 0| ≤ 8 * B * η / ρ ∧
    |deriv (fun x => Real.log (f x)) 0| ≤ 6 * B / ρ := by
  have d0 := real_deriv hρ h0 r0
  have d1 := real_deriv hρ h1 r1
  set a := (deriv A₀ 0).re with ha
  set b := (deriv A₁ 0).re with hb
  have f2 : Z / 2 ≤ f 0 := by have := (abs_le.1 e).1; nlinarith
  have fp : 0 < f 0 := by linarith
  have D0 : deriv (fun x => Real.log (F x)) 0 = a / Z := by rw [(d0.log (by rw [eF]; exact hZ.ne')).deriv, eF]
  have D1 : deriv (fun x => Real.log (f x)) 0 = b / f 0 := (d1.log fp.ne').deriv
  have ba : |a| ≤ 2 * (B * Z) / ρ := (Complex.abs_re_le_norm _).trans (cauchy1 hρ h0 b0)
  have bd : |b - a| ≤ 2 * (B * η * Z) / ρ := by
    have e1 : b - a = (deriv (fun z => A₁ z - A₀ z) 0).re := by
      rw [deriv_fun_sub (h1.differentiableAt (ball_mem_nhds _ hρ)) (h0.differentiableAt (ball_mem_nhds _ hρ)), Complex.sub_re]
    rw [e1]; exact (Complex.abs_re_le_norm _).trans (cauchy1 hρ (h1.sub h0) b1)
  have q0 : |a / Z| ≤ 2 * B / ρ := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]; refine ba.trans (le_of_eq ?_); ring
  have q1 : |b / f 0 - a / Z| ≤ 8 * B * η / ρ := by
    have e2 : b / f 0 - a / Z = ((b - a) - a / Z * (f 0 - Z)) / f 0 := by field_simp; ring
    rw [e2, abs_div, abs_of_pos fp, div_le_iff₀ fp]
    have t : |a / Z * (f 0 - Z)| ≤ 2 * B / ρ * (η * Z) := by
      rw [abs_mul]; exact mul_le_mul q0 e (abs_nonneg _) (by positivity)
    calc _ ≤ |b - a| + |a / Z * (f 0 - Z)| := abs_sub _ _
      _ ≤ 2 * (B * η * Z) / ρ + 2 * B / ρ * (η * Z) := add_le_add bd t
      _ = 8 * B * η / ρ * (Z / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left f2 (by positivity)
  rw [D0, D1]
  refine ⟨q1, ?_⟩
  have : |b / f 0| ≤ |b / f 0 - a / Z| + |a / Z| := by have := abs_add_le (b / f 0 - a / Z) (a / Z); simpa using this
  refine this.trans ((add_le_add q1 q0).trans ?_)
  rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hρ.le
  nlinarith
#print axioms log_compare
end FH.TR9
