/-
H.13, passage from finite book subfamilies to countable ones.
Summing the integrals of the norms first gives simultaneous almost sure
absolute convergence and justifies exchanging expectation and summation.
-/
import FH.J86M_Finite

open MeasureTheory Filter Topology FH.HI FH.HR FH.Q84M
open scoped ENNReal
noncomputable section
namespace FH.J86M

structure SeriesBudget {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ι → Ω → ℂ) (b : ℝ) : Prop where
  abs : Summable (fun i => ∫ ω, ‖Z i ω‖ ∂P)
  total : (∑' i, ∫ ω, ‖Z i ω‖ ∂P) ≤ b
  ae : ∀ᵐ ω ∂P, Summable (fun i => ‖Z i ω‖)
  budget : L1Budget P (fun ω => ∑' i, Z i ω) b
  commute : HasSum (fun i => ∫ ω, Z i ω ∂P) (∫ ω, ∑' i, Z i ω ∂P)

theorem SeriesBudget.of_finite {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Countable ι] (Z : ι → Ω → ℂ) (a : ι → ℝ) {b : ℝ}
    (h : ∀ i, L1Budget P (Z i) (a i)) (hs : ∀ s : Finset ι, (∑ i ∈ s, a i) ≤ b) :
    SeriesBudget P Z b := by
  let f : ι → ℝ := fun i => ∫ ω, ‖Z i ω‖ ∂P
  have hi (i : ι) : Integrable (Z i) P := (h i).int
  have f0 (i : ι) : 0 ≤ f i := integral_nonneg fun _ => norm_nonneg _
  have ub (s : Finset ι) : (∑ i ∈ s, f i) ≤ b :=
    (Finset.sum_le_sum fun i _ => (h i).le).trans (hs s)
  have hf : Summable f := summable_of_sum_le f0 ub
  have hf' := hf.tsum_le_of_sum_le ub
  have hm (i : ι) : AEMeasurable (fun ω => ‖Z i ω‖ₑ) P := (hi i).1.enorm
  have he : (∫⁻ ω, ∑' i, ‖Z i ω‖ₑ ∂P) = ENNReal.ofReal (∑' i, f i) := by
    rw [lintegral_tsum hm, ENNReal.ofReal_tsum_of_nonneg f0 hf]
    exact tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (hi i)).symm
  have ht : (∫⁻ ω, ∑' i, ‖Z i ω‖ₑ ∂P) ≠ ⊤ := he ▸ ENNReal.ofReal_ne_top
  have hs' : ∀ᵐ ω ∂P, Summable (fun i => ‖Z i ω‖) := by
    filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) ht] with ω hω
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun i => ‖Z i ω‖₊)).mp hω.ne
  have mz : AEStronglyMeasurable (fun ω => ∑' i, Z i ω) P := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun s ω => ∑ i ∈ s, Z i ω)
      (fun s => (integrable_finset_sum s (fun i _ => hi i)).1) ?_
    exact hs'.mono fun ω hω => hω.of_norm.hasSum
  have zle : (∫⁻ ω, ‖∑' i, Z i ω‖ₑ ∂P) ≤ ENNReal.ofReal (∑' i, f i) :=
    (lintegral_mono (fun ω => enorm_tsum_le_tsum_enorm (f := fun i => Z i ω))).trans he.le
  have zi : Integrable (fun ω => ∑' i, Z i ω) P :=
    ⟨mz, hasFiniteIntegral_iff_enorm.mpr (lt_of_le_of_lt zle ENNReal.ofReal_lt_top)⟩
  refine ⟨hf, hf', hs', ⟨zi, ?_⟩, hasSum_integral_of_summable_integral_norm hi hf⟩
  refine le_trans ?_ hf'
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg f0), ofReal_integral_norm_eq_lintegral_enorm zi]
  exact zle

section Items
variable {L : ℕ} [NeZero L] {α : Type*} [Countable α]
  {Q : HR.Path L} {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
  {B : J86.Book L Q.J α} {K C F δ : ℝ} {S : Link L × Fin Q.J → ℝ}

theorem vv_series (h8 : B.H8 8 δ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    {Z : α → VV L Q.J → Q.Ω → ℂ} (hz : ∀ a, VVEntry Q f B K a (Z a)) :
    SeriesBudget Q.ℙ (fun a => vvValue Q B a (Z a)) (64 * K * C^2 * δ * (Nn L * Q.J)) :=
  SeriesBudget.of_finite _ _ (fun a => vv_entry hK hC ha (hz a)) (fun s => vv_cost h8 s hK C)

theorem av_series (h8 : B.H8 8 δ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    (hr : ∀ z, Q.SupL2 (field Q f d z) (S z))
    {Z : α → AV L Q.J → Q.Ω → ℂ} (hz : ∀ a, AVEntry Q f d B K a (Z a)) :
    SeriesBudget Q.ℙ (fun a => avValue Q B a (Z a))
      (128 * K * C^2 * δ * (Nn L * Q.J) + 8 * K * δ * ∑ z, S z ^ 2) :=
  SeriesBudget.of_finite _ _ (fun a => av_entry hK hC ha hr (hz a)) (fun s => av_cost h8 s hK C S)

theorem avv_series (h8 : B.H8 10 δ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    (hp : IsProbabilityMeasure Q.ℙ) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    {Z : α → AVV L Q.J → Q.Ω → ℂ} (hz : ∀ a, AVVEntry Q f B K a (Z a)) :
    SeriesBudget Q.ℙ (fun a => avvValue Q f B a (Z a))
      (1024 * K * F * C * δ * (Nn L * Q.J)) :=
  SeriesBudget.of_finite _ _ (fun a => avv_entry hK hC ha hp hf (hz a))
    (fun s => avv_cost h8 s hK hF hC)

end Items
end FH.J86M
#print axioms FH.J86M.SeriesBudget.of_finite
#print axioms FH.J86M.vv_series
#print axioms FH.J86M.av_series
#print axioms FH.J86M.avv_series
