/-
FH.E9_Force. Vanishing of compactly supported tests by strict monotonicity.
-/
import FH.E9_Step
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

theorem cut_zero (hs : s < R) (hs₀ : 0 < s) (hf : Test (Qs s x) f)
    (h : W12 (Qs R x) u P) (c : ContinuousOn u (Qs s x))
    (e : ∀ᵐ y ∂volume.restrict (Qs s x), cutgrad f u P y = 0) :
    ∀ y ∈ Qs s x, f y*u y = 0 := by
  have a : en (Qs s x) (cutgrad f u P) = 0 := by
    rw [en,integral_congr_ae (g:=fun _ => (0:ℝ)) (e.mono fun y hy => by
      simp only [hy,sq_zero']),integral_zero]
  have d := poincare_cut hs hs₀ hf h
  rw [a,Real.sqrt_zero,mul_zero] at d
  have w := (cut_test hs hf h).fn
  have z := ae_of_mass w ((Real.sqrt_eq_zero (nn₂ _ _)).mp
    (le_antisymm d (Real.sqrt_nonneg _)))
  exact fun _ hy => Measure.eqOn_open_of_ae_eq (f:=fun y => f y*u y)
    (g:=fun _ => 0) z (open_box _ _) (hf.1.continuous.continuousOn.mul c)
    continuousOn_const hy

theorem Balance.forces (b : Balance U (fun y => dot (J y) (P y)))
    (k : MeasurableSet U) (h : ∀ y ∈ U, 0 ≤ dot (J y) (P y) ∧
      (dot (J y) (P y) = 0 → P y = 0)) :
    ∀ᵐ y ∂volume.restrict U, P y = 0 := by
  have p := (ae_restrict_mem k (μ:=volume)).mono (fun y hy => (h y hy).1)
  have a := (integral_eq_zero_iff_of_nonneg_ae p b.int).mp b.zero
  filter_upwards [a,ae_restrict_mem k] with y hy ky using (h y ky).2 hy

theorem cutoff_flat (hr : ρ < s) (hy : y ∈ Qs ρ x) : grad (cutoff ρ s x) y = 0 := by
  have a : cutoff ρ s x =ᶠ[𝓝 y] fun _ => 1 :=
    by filter_upwards [(open_box ρ x).mem_nhds hy] with z hz using cutoff_one hr hz
  funext i
  simp [grad,a.fderiv_eq]

theorem strict_forces (ht : 0 < t) (a : t*sq p ≤ dot z p)
    (b : 0 ≤ α) :
    0 ≤ dot z (α • p) ∧ (dot z (α • p) = 0 → α • p = 0) := by
  rw [dot_smul]
  refine ⟨mul_nonneg b ((mul_nonneg ht.le (sq_nn _)).trans a),fun h => ?_⟩
  rcases mul_eq_zero.mp h with h|h
  · simp [h]
  · have e := nonpos_of_mul_nonpos_right (a.trans_eq h) ht
    have g := sq_eq_zero' (v:=p) (by unfold nE;exact (Real.sqrt_eq_zero_of_nonpos e).le)
    rw [g,smul_zero]

#print axioms cut_zero
#print axioms Balance.forces
end FHE.Interior
