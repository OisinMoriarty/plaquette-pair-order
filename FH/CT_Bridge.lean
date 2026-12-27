import FH.CN_Iso
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

open FH.CN
section
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {s : Set α} {μ : Measure α} {ν : Measure β}
    {f : α → β} {g : β → α} {r : α → β → Prop}

lemma subME (hs : MeasurableSet s) (hs₀ : s.Nonempty) : CN.ME (Subtype.val : s → α) := by
  classical
  obtain ⟨x,hx⟩ := hs₀
  let i := (Subtype.val : s → α)
  let p := Function.extend i id (fun _ => (⟨x,hx⟩ : s))
  refine ⟨measurable_subtype_coe,by rw [Subtype.range_coe]; exact hs,p,
    (MeasurableEmbedding.subtype_coe hs).measurable_extend measurable_id measurable_const,?_⟩
  exact fun y => Subtype.val_injective.extend_apply _ _ _

/-- A partial pointwise isomorphism suffices, even for arbitrary integrands. -/
theorem bridge [IsProbabilityMeasure μ]
    (hs : MeasurableSet s) (hsμ : ∀ᵐ x ∂μ, x ∈ s)
    (hf : Measurable f) (hg : Measurable g)
    (hat : MeasurableSet (f '' s)) (hgf : ∀ x ∈ s, g (f x) = x)
    (hν : μ.map f = ν) (hr : ∀ᵐ x ∂μ, r x (f x)) :
    CN.TrC μ ν r := by
  have hp : μ.restrict s = μ := Measure.restrict_eq_self_of_ae_mem hsμ
  have hμ : (μ.comap (Subtype.val : s → α)).map Subtype.val = μ :=
    (map_comap_subtype_coe hs μ).trans hp
  haveI : IsProbabilityMeasure (μ.comap (Subtype.val : s → α)) := by
    constructor
    have e := congrArg (fun m => m Set.univ) hμ
    simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using e
  have h := subME hs (Filter.Eventually.exists hsμ)
  refine ⟨s,inferInstance,_,‹_›,Subtype.val,f ∘ Subtype.val,h,?_,hμ,?_,?_⟩
  · have e : Set.range (f ∘ (Subtype.val : s → α)) = f '' s := by
      rw [Set.range_comp,Subtype.range_coe]
    obtain ⟨_,_,p,mp,pp⟩ := h
    refine ⟨hf.comp measurable_subtype_coe,e ▸ hat,p ∘ g,mp.comp hg,fun y => ?_⟩
    rw [Function.comp_apply,Function.comp_apply,hgf _ y.2,pp y]
  · rw [← Measure.map_map hf measurable_subtype_coe,hμ,hν]
  · have h₁ : ∀ᵐ x ∂((μ.comap (Subtype.val : s → α)).map Subtype.val), r x (f x) := hμ.symm ▸ hr
    exact (MeasurableEmbedding.subtype_coe hs).ae_map_iff.mp h₁
end

#print axioms bridge
end FH.CT
