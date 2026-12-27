/-
TT: copy of FH.CY_HIntegrate with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Clock rotation by its ordered chambers, with arbitrary countable event labels and seam states.
-/
import FH.TT_HSlice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.AR
variable {J n : ℕ} {c : Fin (J+1)} {j : Fin (n+1)}
    {s t : ℝ} {u v : Fin n → ℝ} {i k : Fin n}

theorem simplex_union (c : Fin (J+1)) (n : ℕ) :
    Simp n J =ᵐ[volume] ⋃ j : Fin (n+1), chamber c j := by
  have h : ∀ᵐ u : Fin n → ℝ, ∀ i, Between (u i) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun z => ?_
    rw [ae_iff]
    simpa using Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i (z:ℝ)
  filter_upwards [h] with u hu
  apply propext
  change u ∈ Simp n J ↔ u ∈ ⋃ j : Fin (n+1), chamber c j
  rw [Set.mem_iUnion]
  exact ⟨fun hw => ⟨_,Periodic.slice ⟨hw,hu⟩ c⟩,fun ⟨_,hw⟩ => hw.good.1⟩

theorem chambers (c : Fin (J+1)) (F : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ u in Simp n J, F u) =
      ∑' j : Fin (n+1), ∫⁻ u in chamber c j, F u := by
  rw [Measure.restrict_congr_set (simplex_union c n),lintegral_iUnion (chamber_meas c)]
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.eq.symm.trans hj.eq)

theorem chamber_integral (c : Fin (J+1)) (j : Fin (n+1)) (F G : (Fin n → ℝ) → ℝ≥0∞)
    (hg : Measurable G) (he : ∀ u, Slice c j u → F u = G (spin c j u)) :
    (∫⁻ u in chamber c j, F u) = ∫⁻ u in chamber (other c) (other j), G u := by
  rw [← (chamber_preserving c j).map_eq,
    lintegral_map hg (spin_preserving c j).measurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (chamber_meas c j)] with u hu
  exact he u hu

def reverseCount (n : ℕ) : Fin (n+1) ≃ Fin (n+1) := ⟨other,other,other_other,other_other⟩

theorem simplex_integral (c : Fin (J+1)) (F G : (Fin n → ℝ) → ℝ≥0∞)
    (hg : Measurable G) (he : ∀ j u, Slice c j u → F u = G (spin c j u)) :
    (∫⁻ u in Simp n J, F u) = ∫⁻ u in Simp n J, G u := by
  rw [chambers c F,chambers (other c) G,← (reverseCount n).tsum_eq
    (fun j => ∫⁻ u in chamber (other c) j, G u)]
  exact tsum_congr fun j => chamber_integral c j F G hg (he j)

theorem simplex_labels (c : Fin (J+1)) {A B : Type} [Countable A] [Countable B]
    (F : A → (Fin n → ℝ) → ℝ≥0∞) (G : B → (Fin n → ℝ) → ℝ≥0∞)
    (hf : ∀ a, Measurable (F a)) (hg : ∀ b, Measurable (G b))
    (he : ∀ j u, Slice c j u → (∑' a, F a u) = ∑' b, G b (spin c j u)) :
    (∑' a, ∫⁻ u in Simp n J, F a u) = ∑' b, ∫⁻ u in Simp n J, G b u := by
  rw [← lintegral_tsum fun a => (hf a).aemeasurable,
    ← lintegral_tsum fun b => (hg b).aemeasurable]
  exact simplex_integral c _ _ (Measurable.ennreal_tsum hg) he

#print axioms simplex_labels
end FH.CY.GT
