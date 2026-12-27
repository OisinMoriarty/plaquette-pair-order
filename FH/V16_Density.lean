/- Density of continuous real vector probes for the quadratic energy. -/
import FH.V16_Current
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

theorem scalar (h : L2s Q u) (e : 0 < ε) :
    ∃ f : V → ℝ, Continuous f ∧ ∫ x in Q, (u x-f x)^2 ≤ ε := by
  obtain ⟨f,m,_,z⟩ := N2_dense (indM h) (ind_N2 h)
    (show er ε ≠ 0 from (ENNReal.ofReal_pos.mpr e).ne')
  refine ⟨f,m,int_N2 (show L2s Q (fun x => u x - f x) by simpa [sub_eq_add_neg] using h.add ((L2s_cont m).smul (-1))) e.le ?_⟩
  unfold N2 at z ⊢
  have b : (∫⁻ x in Q, er ((u x-f x)^2)) =
      ∫⁻ x in Q, er ((Q.indicator u x-f x)^2) := by
    exact lintegral_congr_ae ((ae_restrict_mem meas_Q).mono fun x hx => by
      simp only [Set.indicator_of_mem hx])
  rw [b]
  exact (lintegral_mono_set (Set.subset_univ _)).trans z

theorem dense (h : L2v Q p) (e : 0 < ε) :
    ∃ f : V → V, Continuous f ∧ Real.sqrt (en Q fun x => p x - f x) ≤ ε := by
  choose g m z using fun i => scalar (h.comp i) (show 0 < ε^2/3 by positivity)
  let f : V → V := fun x i => g i x
  have c : Continuous f := continuous_pi m
  refine ⟨f,c,Real.sqrt_le_iff.mpr ⟨e.le,?_⟩⟩
  unfold en sq
  rw [integral_finset_sum _ (fun i _ => ((h.sub (L2v_cont c)).comp i).isq),Fin.sum_univ_three]
  simp only [Pi.sub_apply,f]
  linarith [z 0,z 1,z 2]

#print axioms dense
end FHE.V16
