/-
FH.E9_Limit8. Local dominated convergence for the double test.
-/
import FH.E9_Bound8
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

theorem Balance.limit (h : ∀ n, Balance U (φ n)) (b : IntegrableOn g U)
    (e : ∀ᶠ n in atTop, ∀ᵐ y ∂volume.restrict U, ‖φ n y‖ ≤ g y)
    (a : ∀ᵐ y ∂volume.restrict U, Tendsto (fun n => φ n y) atTop (𝓝 (f y))) :
    Balance U f := by
  have m := fun n => (h n).int.aestronglyMeasurable
  have d := tendsto_integral_filter_of_dominated_convergence g (Eventually.of_forall m) e b a
  refine ⟨b.mono' (aestronglyMeasurable_of_tendsto_ae atTop m a) ?_,
    tendsto_nhds_unique d (tendsto_const_nhds.congr fun n => (h n).zero.symm)⟩
  obtain ⟨N,p⟩ := eventually_atTop.1 e
  have k : ∀ᵐ y ∂volume.restrict U, ∀ n, N ≤ n → ‖φ n y‖ ≤ g y :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => p n hn
  filter_upwards [a,k] with y hy ky
  exact le_of_tendsto hy.norm (eventually_atTop.mpr ⟨N,ky⟩)

theorem Law.apply₄ (h : Law C F A t L) (p : L4v U P) : L4v U (fun y => A (P y)) := by
  have m := h.continuous.measurable.comp p.meas
  refine ⟨m,(p.int.const_mul (((4*C)^2)^2)).mono' (fourth_meas m).aestronglyMeasurable ?_⟩
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (fourth_pos _ _)]
  exact (pow_le_pow_left₀ (sq_nn _) (h.size (P y)) 2).trans_eq (mul_pow _ _ _)

theorem price8_int (i : IntegrableOn g U) (h : L4v U J) (a : Jac U J Y)
    (K δ M C : ℝ) :
    IntegrableOn (fun y => price8 K δ M C (g y) (mu (Y y)) (J y)) U := by
  have z := a.field.isq
  have z₂ := h.int
  have u := i.add z₂
  have v := (i.const_mul (C^2)).const_mul 2
  exact ((((a.int_mu.abs.const_mul (M^2)).add
    ((z.const_mul (9*(K/δ^2))).const_mul (M^2))).add
    (((z.const_mul (3*(K/δ)^2)).add ((u.const_mul 8).add v)).const_mul (2*M))).add
    (((u.const_mul 3).add v).const_mul 2)).add
    (((i.add (z₂.const_mul 2)).add (u.const_mul (2*(4*C)^2))).const_mul (2*M))

theorem smooth8_cont (h : Law C F A t L) (f : V → ℝ) (x : V) (d : ℝ) (z : V) :
    Continuous (fun q : ℝ × V × Tensor => smooth8 F A f x d q.1 q.2.1 z q.2.2) := by
  have a := h.data.cont
  have b := h.continuous
  unfold smooth8 E8 mv dot
  fun_prop

#print axioms price8_int
#print axioms smooth8_cont
end FHE.Interior
