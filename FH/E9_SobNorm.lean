/-
FH.E9_SobNorm. Relate the Sobolev inequality in the installed norm to the coordinate energy on cubes.
-/
import FH.E9_Measure
import FH.E9M.Analysis.FunctionalSpaces.SobolevInequality
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

def mass₄ (U : Set V) (f : V → ℝ) := ∫ x in U, f x ^ 4

theorem eL_four (μ : Measure V) (f : V → ℝ) :
    eLpNorm f 4 μ ^ 4 = ∫⁻ x, er (f x ^4) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,
    Even.pow_abs (by decide : Even 4)]
  rfl

theorem fd_norm (f : V → ℝ) (x : V) : ‖fderiv ℝ f x‖ ≤ 3*‖grad f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [mk_dot, Real.norm_eq_abs]
  change |dot (grad f x) v| ≤ _
  have b : ∀ i, |grad f x i * v i| ≤ ‖grad f x‖ * ‖v‖ := by
    intro i
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm (grad f x) i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_three]
  linarith only [b 0,b 1,b 2]

theorem fd_elp (h : Test U f) (mu : MeasurableSet U) :
    eLpNorm (fderiv ℝ f) 2 volume ≤ er 3 * er (Real.sqrt (en U (grad f))) := by
  have b : ∀ x, ‖fderiv ℝ f x‖ ≤ ‖((3:ℝ) • U.indicator (grad f)) x‖ := by
    intro x
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact fd_norm f x
    · have e := grad_off (f:=f) (x:=x) (fun a => hx (h.2.2 a))
      rw [Set.indicator_of_notMem hx]
      simpa only [e] using fd_norm f x
  refine (eLpNorm_mono_ae (Eventually.of_forall b)).trans (eLpNorm_const_smul_le.trans ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict mu,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  exact mul_le_mul_of_nonneg_left (eL_le h.gr₂) (zero_le _)

theorem test_four_int (h : Test U f) : IntegrableOn (fun x => f x ^ 4) U :=
  ((h.1.continuous.pow 4).integrable_of_hasCompactSupport (h.2.1.comp_left (g:=fun t : ℝ => t^4) (by norm_num))).integrableOn

#print axioms fd_elp
end FHE.Interior
