/-
FH.E9_Sobolev. A local fourth-moment embedding for compactly supported smooth functions. Its constant is used only for qualitative convergence.
-/
import FH.E9_SobNorm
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

open scoped NNReal

theorem fourth_nn (t : ℝ) : 0 ≤ t^4 := by positivity

theorem fourth_er (h : IntegrableOn (fun x => f x ^ 4) U) :
    eLpNorm f 4 (volume.restrict U) ^ 4 = er (mass₄ U f) := by
  rw [eL_four]
  exact (ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall
    fun _ => fourth_nn _)).symm

theorem sob_const (R : ℝ) (x : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, Test (Qs R x) f →
      mass₄ (Qs R x) f ≤ C * en (Qs R x) (grad f) ^ 2 := by
  let k := eLpNormLESNormFDerivOfLeConst ℝ volume (Qs R x) 2 4
  have a : 0 ≤ (k:ℝ) := k.coe_nonneg
  refine ⟨((k:ℝ)*3)^4,by positivity,fun f hf => ?_⟩
  have d : Module.finrank ℝ V = 3 := by simp [V]
  have b := eLpNorm_le_eLpNorm_fderiv_of_le volume (p:=2) (q:=4) (s:=Qs R x)
    (hf.1.of_le (by simp)) ((subset_tsupport _).trans hf.2.2) (by norm_num)
    (by rw [d]; norm_num) (by rw [d];norm_num) (by rw [box_ball];exact Metric.isBounded_ball)
  simp only [ENNReal.coe_ofNat] at b
  have e : eLpNorm f 4 (volume.restrict (Qs R x)) ≤
      er ((k:ℝ) * (3 * Real.sqrt (en (Qs R x) (grad f)))) := by
    refine (eLpNorm_mono_measure f Measure.restrict_le_self).trans (b.trans ?_)
    rw [er, ENNReal.ofReal_mul a,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
      ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_of_nonneg_left (fd_elp hf (meas_Qs R x)) (zero_le _)
  have z := pow_le_pow_left₀ (zero_le _) e 4
  rw [fourth_er (test_four_int hf)] at z
  unfold er at z
  rw [←ENNReal.ofReal_pow (by positivity)] at z
  have g := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp z
  refine g.trans_eq ?_
  rw [←mul_assoc,mul_pow]
  congr 1
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (en_nn _ _)]

#print axioms sob_const
end FHE.Interior
