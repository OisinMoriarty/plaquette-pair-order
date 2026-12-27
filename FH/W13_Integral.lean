/-
FH.W13_Integral. From the positive integral majorant to actual componentwise integrability.
-/
import FH.W13_Tilt
import FH.C86Z_Cov
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (IntJ intJ mass_intJ)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal
namespace Jet
variable {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} {F : Ω → Jet α} {r : ℝ≥0∞}

/-- Keep coordinate measurability explicit. -/
def Coord (F : Ω → Jet α) : Prop := ∀ u : Slot α, Measurable fun ω => F ω u

theorem Coord.mass (h : Coord F) : Measurable fun ω => Jet.mass (F ω) :=
  Finset.measurable_sum _ fun i _ => (h i).norm

theorem integrable_of_mass (h : Coord F)
    (hf : (∫⁻ ω, er (mass (F ω)) ∂μ) ≠ ⊤) :
    Integrable (fun ω => mass (F ω)) μ ∧ IntJ μ F := by
  have hi : Integrable (fun ω => mass (F ω)) μ :=
    ⟨h.mass.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => mass_nn _)).2
      (lt_top_iff_ne_top.2 hf)⟩
  exact ⟨hi,fun i => hi.mono' (h i).aestronglyMeasurable (ae_of_all _ fun _ => le_mass _ _)⟩

theorem int_mass (h : Coord F) (hr : r ≠ ⊤)
    (hF : (∫⁻ ω, er (mass (F ω)) ∂μ) ≤ r) :
    IntJ μ F ∧ mass (intJ μ F) ≤ r.toReal := by
  obtain ⟨hi,hJ⟩ := integrable_of_mass h (ne_top_of_le_ne_top hr hF)
  refine ⟨hJ,(mass_intJ hJ).trans ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => mass_nn _) hi.aestronglyMeasurable]
  exact ENNReal.toReal_mono hr hF

theorem int_mass_er (h : Coord F) :
    er (mass (intJ μ F)) ≤ ∫⁻ ω, er (mass (F ω)) ∂μ := by
  by_cases t : (∫⁻ ω, er (mass (F ω)) ∂μ) = ⊤
  · rw [t]; exact le_top
  · exact (ENNReal.ofReal_le_ofReal (int_mass h t le_rfl).2).trans_eq
      (ENNReal.ofReal_toReal t)


theorem bound_two {ι : Type*} [MeasurableSpace ι] {ν : ι → Measure Ω}
    {G : ι → Ω → Jet α} {π : Measure ι}
    (h : ∀ i, Coord (G i)) (ho : Coord fun i => intJ (ν i) (G i)) (hr : r ≠ ⊤)
    (hG : (∫⁻ i, ∫⁻ ω, er (mass (G i ω)) ∂ν i ∂π) ≤ r) :
    IntJ π (fun i => intJ (ν i) (G i)) ∧
      mass (intJ π (fun i => intJ (ν i) (G i))) ≤ r.toReal :=
  int_mass ho hr ((lintegral_mono fun i => int_mass_er (h i)).trans hG)

end Jet
#print axioms Jet.bound_two
end FH.W13
