/-
Use one independent convention choice per flag, with each choice fixed throughout
its list of trials. Passing the finite mean through the kernel costs nothing.
-/
import FH.Trials_Fixed
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}

variable {n : ℕ}

theorem mean_le {ι : Type} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ≥0∞} {C : ℝ≥0∞} (h : ∀ i, f i ≤ C) : mean f ≤ C := by
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => h i)
    (zero_le (Fintype.card ι : ℝ≥0∞)⁻¹)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),one_mul]

theorem mean_prod {ι : Type} [Fintype ι] (f : Fin n → ι → ℝ≥0∞) :
    (∏ i, mean (f i)) = mean (fun v : Fin n → ι => ∏ i, f i (v i)) := by
  unfold mean
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_univ_sum,Fintype.piFinset_univ,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,ENNReal.inv_pow]

theorem int_mean {α ι : Type} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    {Y : α → ℝ≥0∞} (hY : Measurable Y) {F : ι → α → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    (∫⁻ ω, Y ω * mean (fun i => F i ω) ∂μ) = mean (fun i => ∫⁻ ω, Y ω * F i ω ∂μ) := by
  unfold mean
  simp only [mul_left_comm (Y _) ((Fintype.card ι : ℝ≥0∞)⁻¹),Finset.mul_sum _ _ (Y _)]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ => hY.mul (hF i))),
    lintegral_finset_sum _ (fun i _ => hY.mul (hF i))]

def missAll (M : PM) (g : ℝ) (x : Fin n → M.Pt) (r : Fin n → ℝ)
    (G : ML M) (v : Fin n → M.Conv) (ω : M.Hist) :=
  ∏ i, miss M g (x i) (r i) (M.nT g (r i)) G (v i) ω

variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀)
include hM

theorem missAll_meas (x : Fin n → M.Pt) (r : Fin n → ℝ) (G : ML M)
    (hl : ∀ i v, IsProbabilityMeasure (M.law v (x i) (r i))) (v : Fin n → M.Conv) :
    Measurable (missAll M g x r G v) := by
  unfold missAll
  exact Finset.measurable_prod _ fun i _ => miss_meas hM _ _ _ _ _

theorem avg_le (x : Fin n → M.Pt) (r : Fin n → ℝ) (G : ML M)
    (hl : ∀ i v, IsProbabilityMeasure (M.law v (x i) (r i)))
    {μ : Measure M.Hist} {Y : M.Hist → ℝ≥0∞} (hY : Measurable Y)
    {C : ℝ≥0∞} (hC : ∀ v, (∫⁻ ω, Y ω * missAll M g x r G v ω ∂μ) ≤ C) :
    (∫⁻ ω, Y ω * ∏ i, ∫⁻ t, er (M.fail g t ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i)) ∂μ) ≤ C := by
  have he (ω : M.Hist) : (∏ i, ∫⁻ t, er (M.fail g t ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i))) =
      mean (fun v => missAll M g x r G v ω) := by
    refine Eq.trans (Finset.prod_congr rfl fun i _ => fail_mean hM _ _ _ G ω (hl i)) ?_
    exact mean_prod (fun i v => miss M g (x i) (r i) _ G v ω)
  simp_rw [he]
  rw [int_mean μ hY (missAll_meas hM x r G hl)]
  exact mean_le hC

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.avg_le

