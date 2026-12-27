/-
Integrals of ARBITRARY functions (no measurability) against two sums of images
of the same measures under embeddings. Needed because LocI.ker quantifies over all functions.
-/
import FH.CN_Iso
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.CT
namespace Arb
variable {C α β : Type} [Countable C] [MeasurableSpace α] [MeasurableSpace β]
    {X : C → Type} [∀ c, MeasurableSpace (X c)] {ν : ∀ c, Measure (X c)}
    {f : ∀ c, X c → α} {g : ∀ c, X c → β}

lemma aes {F : α → ℂ} (hf : ∀ c, MeasurableEmbedding (f c)) :
    AEStronglyMeasurable F (Measure.sum fun c => (ν c).map (f c)) ↔
      ∀ c, AEStronglyMeasurable (F ∘ f c) (ν c) := by
  rw [aestronglyMeasurable_sum_measure_iff]
  exact forall_congr' fun c => (hf c).aestronglyMeasurable_map_iff

lemma igr {F : α → ℂ} (hf : ∀ c, MeasurableEmbedding (f c)) :
    Integrable F (Measure.sum fun c => (ν c).map (f c)) ↔
      (∀ c, AEStronglyMeasurable (F ∘ f c) (ν c)) ∧ ∑' c, ∫⁻ x, ‖F (f c x)‖ₑ ∂ν c < ∞ := by
  unfold Integrable HasFiniteIntegral
  rw [aes hf,lintegral_sum_measure]
  simp only [(hf _).lintegral_map]

theorem eq {F : α → ℂ} {G : β → ℂ} (hf : ∀ c, MeasurableEmbedding (f c))
    (hg : ∀ c, MeasurableEmbedding (g c)) (h : ∀ c, ∀ᵐ x ∂ν c, F (f c x) = G (g c x)) :
    ∫ a, F a ∂(Measure.sum fun c => (ν c).map (f c)) =
      ∫ b, G b ∂(Measure.sum fun c => (ν c).map (g c)) := by
  have e : Integrable F (Measure.sum fun c => (ν c).map (f c)) ↔
      Integrable G (Measure.sum fun c => (ν c).map (g c)) := by
    rw [igr hf,igr hg]
    refine and_congr (forall_congr' fun c => aestronglyMeasurable_congr (h c)) ?_
    rw [tsum_congr fun c => lintegral_congr_ae ((h c).mono fun x hx => by
      show ‖F (f c x)‖ₑ = ‖G (g c x)‖ₑ; rw [hx])]
  by_cases i : Integrable F (Measure.sum fun c => (ν c).map (f c))
  · rw [integral_sum_measure i,integral_sum_measure (e.1 i)]
    exact tsum_congr fun c => by
      rw [(hf c).integral_map,(hg c).integral_map]
      exact integral_congr_ae (h c)
  · rw [integral_undef i,integral_undef fun j => i (e.2 j)]

end Arb
#print axioms Arb.eq
end FH.CT
