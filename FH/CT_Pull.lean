import FH.CT_Bridge
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

open FH.CN
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem pull {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    {i : α → γ} {j : β → γ} (h : ME i) (g : ME j) (hm : μ.map i = ν.map j)
    {P : α → β → Prop} (hp : ∀ᵐ x ∂μ, ∀ y, i x = j y → P x y) :
    TrC μ ν P := by
  obtain ⟨hi,ri,u,hu,ui⟩ := h
  obtain ⟨hj,rj,v,hv,vj⟩ := g
  have hs : ∀ᵐ x ∂μ, i x ∈ Set.range j := by
    apply (ae_map_iff hi.aemeasurable rj).mp
    rw [hm]
    exact (ae_map_iff hj.aemeasurable rj).mpr (Filter.Eventually.of_forall fun y => ⟨y,rfl⟩)
  have key : ∀ x, i x ∈ Set.range j → i x = j (v (i x)) := by
    rintro x ⟨y,e⟩
    rw [← e,vj]
  refine bridge (hi rj) hs (hv.comp hi) (hu.comp hj) ?_ ?_ ?_ ?_
  · have e : (v ∘ i) '' (i ⁻¹' Set.range j) = j ⁻¹' Set.range i := by
      ext y
      constructor
      · rintro ⟨x,p,rfl⟩
        exact ⟨x,key x p⟩
      · rintro ⟨x,hx⟩
        exact ⟨x,⟨y,hx.symm⟩,by rw [Function.comp_apply,hx,vj]⟩
    rw [e]; exact hj ri
  · intro x hx
    rw [Function.comp_apply,Function.comp_apply,← key x hx,ui]
  · rw [← Measure.map_map hv hi,hm,Measure.map_map hv hj,show v ∘ j = id from funext vj,
      Measure.map_id]
  · filter_upwards [hs,hp] with x hx q using q _ (key x hx)

#print axioms pull
end FH.CT
