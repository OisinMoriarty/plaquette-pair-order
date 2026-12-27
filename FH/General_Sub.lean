/-
Restrict a history model to a measurable full-mass set by pulling back
its existing measures. Basic integral identities on the history subtype.
-/
import FH.General_Kernel
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Part
open FH.R5 FH.R6
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

section Sub
variable {α : Type} [MeasurableSpace α] {E : Set α} {μ : Measure α} (m : MeasurableSet E)
include m

theorem map_val (h : ∀ᵐ x ∂μ, x ∈ E) :
    Measure.map (Subtype.val : E → α) (μ.comap Subtype.val) = μ := by
  rw [(MeasurableEmbedding.subtype_coe m).map_comap, Subtype.range_val,
    Measure.restrict_eq_self_of_ae_mem h]

theorem int_val (h : ∀ᵐ x ∂μ, x ∈ E) (f : α → ℂ) :
    ∫ x : E, f x ∂μ.comap Subtype.val = ∫ x, f x ∂μ := by
  rw [← (MeasurableEmbedding.subtype_coe m).integral_map f,map_val m h]

theorem lint_val (h : ∀ᵐ x ∂μ, x ∈ E) (f : α → ℝ≥0∞) :
    ∫⁻ x : E, f x ∂μ.comap Subtype.val = ∫⁻ x, f x ∂μ := by
  rw [← (MeasurableEmbedding.subtype_coe m).lintegral_map f,map_val m h]

theorem lint_le (μ : Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x : E, f x ∂μ.comap Subtype.val ≤ ∫⁻ x, f x ∂μ := by
  rw [← (MeasurableEmbedding.subtype_coe m).lintegral_map f,
    (MeasurableEmbedding.subtype_coe m).map_comap]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem ae_val {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x : E ∂μ.comap Subtype.val, p x := by
  rw [← (MeasurableEmbedding.subtype_coe m).ae_map_iff (p:=p),
    (MeasurableEmbedding.subtype_coe m).map_comap]
  exact ae_restrict_of_ae h

theorem comap_zero (h : ∀ᵐ x ∂μ, x ∉ E) : μ.comap (Subtype.val : E → α) = 0 := by
  ext s
  rw [(MeasurableEmbedding.subtype_coe m).comap_apply]
  change _ = (0 : ℝ≥0∞)
  exact measure_mono_null (fun _ ⟨x,_,hx⟩ => hx ▸ x.property) (show μ E = 0 from
    by simpa only [ae_iff, not_not, Set.setOf_mem_eq] using h)

theorem finite (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap (Subtype.val : E → α)) := by
  constructor
  rw [(MeasurableEmbedding.subtype_coe m).comap_apply]
  exact measure_lt_top _ _

theorem comap_m : Measurable fun μ : Measure α => μ.comap (Subtype.val : E → α) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have emb := MeasurableEmbedding.subtype_coe m
  simp_rw [emb.comap_apply]
  exact Measure.measurable_coe (emb.measurableSet_image' hs)
end Sub

end FH.RiskH.Part
#print axioms FH.RiskH.Part.comap_m
#print axioms FH.RiskH.Part.int_val
#print axioms FH.RiskH.Part.lint_val
