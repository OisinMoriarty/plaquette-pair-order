/-
FH.W13L_Integral. The integral lemmas of FH.W13_Integral for an arbitrary jet norm Jet.nm of the class Wt.
-/
import FH.W13_LocNorm
import FH.W13_Integral
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
open FH.C86Z (IntJ intJ)
local notation "er" => ENNReal.ofReal
namespace Jet
variable {α : Type} [Fintype α] [Wt α] {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} {F : Ω → Jet α} {r : ℝ≥0∞}

theorem Coord.nm (h : Coord F) : Measurable fun ω => Jet.nm (F ω) := nm_meas h

theorem integrable_of_nm (h : Coord F) (hf : (∫⁻ ω, er (nm (F ω)) ∂μ) ≠ ⊤) :
    Integrable (fun ω => nm (F ω)) μ ∧ IntJ μ F := by
  have hi : Integrable (fun ω => nm (F ω)) μ :=
    ⟨h.nm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => nm_nn _)).2
      (lt_top_iff_ne_top.2 hf)⟩
  exact ⟨hi,int_of_nm (fun u => (h u).aestronglyMeasurable) hi (ae_of_all _ fun _ => le_rfl)⟩

theorem int_nm (h : Coord F) (hr : r ≠ ⊤) (hF : (∫⁻ ω, er (nm (F ω)) ∂μ) ≤ r) :
    IntJ μ F ∧ nm (intJ μ F) ≤ r.toReal := by
  obtain ⟨hi,hJ⟩ := integrable_of_nm h (ne_top_of_le_ne_top hr hF)
  refine ⟨hJ,(nm_intJ hJ).trans ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => nm_nn _) hi.aestronglyMeasurable]
  exact ENNReal.toReal_mono hr hF

theorem int_nm_er (h : Coord F) : er (nm (intJ μ F)) ≤ ∫⁻ ω, er (nm (F ω)) ∂μ := by
  by_cases t : (∫⁻ ω, er (nm (F ω)) ∂μ) = ⊤
  · rw [t]; exact le_top
  · exact (ENNReal.ofReal_le_ofReal (int_nm h t le_rfl).2).trans_eq (ENNReal.ofReal_toReal t)

theorem nbound_two {ι : Type*} [MeasurableSpace ι] {ν : ι → Measure Ω} {G : ι → Ω → Jet α} {π : Measure ι}
    (h : ∀ i, Coord (G i)) (ho : Coord fun i => intJ (ν i) (G i)) (hr : r ≠ ⊤)
    (hG : (∫⁻ i, ∫⁻ ω, er (nm (G i ω)) ∂ν i ∂π) ≤ r) :
    IntJ π (fun i => intJ (ν i) (G i)) ∧ nm (intJ π (fun i => intJ (ν i) (G i))) ≤ r.toReal :=
  int_nm ho hr ((lintegral_mono fun i => int_nm_er (h i)).trans hG)
end Jet
#print axioms Jet.nbound_two
end FH.W13
