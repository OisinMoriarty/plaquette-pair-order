import FH.CT_Pull
import FH.CT_Tile
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

namespace Mix
open FH.CN
variable {α β I : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace I]
    [Fintype I] [Nonempty I] (n : ℕ) (μ : I → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

def law : Measure (I × (Fin n → α)) :=
  (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ c : I, (Measure.pi fun _ : Fin n => μ c).map fun Q => (c,Q)

lemma prob : IsProbabilityMeasure (law n μ) := by
  have me : ∀ i : I, Measurable fun Q : Fin n → α => (i,Q) := fun _ =>
    measurable_const.prodMk measurable_id
  constructor
  rw [law,Measure.smul_apply,Measure.finset_sum_apply]
  simp only [Measure.map_apply (me _) MeasurableSet.univ, Set.preimage_univ, measure_univ,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

lemma each {P : α → Prop} (hP : MeasurableSet {x | P x}) (h : ∀ i, ∀ᵐ x ∂μ i, P x) :
    ∀ᵐ q ∂law n μ, ∀ k, P (q.2 k) := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_iff,Measure.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← ae_iff]
  have me : Measurable fun Q : Fin n → α => (i,Q) := measurable_const.prodMk measurable_id
  have set : MeasurableSet {q : I × (Fin n → α) | ∀ k, P (q.2 k)} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun k => ((measurable_pi_apply k).comp measurable_snd) hP
  apply (ae_map_iff me.aemeasurable set).mpr
  exact ae_all_iff.2 fun k =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ i) k).ae (h i)

end Mix
#print axioms Mix.prob
#print axioms Mix.each
end FH.CT
