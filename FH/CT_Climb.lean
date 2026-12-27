import FH.CT_Mix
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


def climb (r : I ≃ᵐ I) (f : α → β) : I × (Fin n → α) → I × (Fin n → β) :=
  Prod.map r fun x k => f (x k)

lemma climb_me (r : I ≃ᵐ I) {f : α → β} (h : ME f) : ME (climb n r f) :=
  (ME.equiv r).prodMap (ME.pi (I:=Fin n) (i:=fun _ => f) fun _ => h)

lemma climb_map (r : I ≃ᵐ I) {f : α → β} (h : ME f)
    (ν : I → Measure β) (eq : ∀ i, (μ i).map f = ν (r i)) :
    (law n μ).map (climb n r f) = law n ν := by
  have hi := (climb_me n r h).1
  ext s hs
  rw [Measure.map_apply hi hs,law,law,Measure.smul_apply,Measure.smul_apply,
    Measure.finset_sum_apply,Measure.finset_sum_apply]
  congr 1
  conv_rhs => rw [← r.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  haveI := Measure.isProbabilityMeasure_map (μ:=μ i) h.1.aemeasurable
  have e := Measure.pi_map_pi (μ:=fun _ : Fin n => μ i)
    (f:=fun _ : Fin n => f) fun _ => h.1.aemeasurable
  simp only [eq] at e
  change _ = (Measure.map (fun q => (r i,q)) (Measure.pi fun _ : Fin n => ν (r i))) s
  have m₁ : Measurable fun Q : Fin n → α => (i,Q) := measurable_const.prodMk measurable_id
  have m₂ : Measurable fun Q : Fin n → β => (r i,Q) := measurable_const.prodMk measurable_id
  have m₃ : Measurable fun x : Fin n → α => fun k => f (x k) :=
    measurable_pi_lambda _ fun k => h.1.comp (measurable_pi_apply k)
  rw [← e,Measure.map_apply m₁ (hi hs),Measure.map_apply m₂ hs,
      Measure.map_apply m₃ (m₂ hs)]
  rfl

end Mix
#print axioms Mix.climb_map
end FH.CT
