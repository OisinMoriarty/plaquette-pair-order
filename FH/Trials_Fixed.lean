/-
Disintegrate actual trial lists by convention. This is an average of powers
because the convention is fixed within each list.
-/
import FH.Cut_Stage
import FH.R6_N
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}

def accepted (M : PM) (g : ℝ) (G : ML M) (ω : M.Hist) : Set M.Cb :=
  {Q | M.adm g Q (M.ext Q ω G)}

def miss (M : PM) (g : ℝ) (a : M.Pt) (r : ℝ) (n : ℕ) (G : ML M)
    (v : M.Conv) (ω : M.Hist) : ℝ≥0∞ :=
  (M.law v a r (accepted M g G ω)ᶜ) ^ n

def mean {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, f i

variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀)
include hM

theorem accepted_joint (G : ML M) :
    MeasurableSet {p : M.Cb × M.Hist | p.1 ∈ accepted M g G p.2} :=
  (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) hM.mx.mI

theorem accepted_meas (G : ML M) (ω : M.Hist) : MeasurableSet (accepted M g G ω) :=
  (measurable_id.prodMk measurable_const) (accepted_joint hM G)

theorem miss_meas (a : M.Pt) (r : ℝ) (n : ℕ) (G : ML M) (v : M.Conv)
    [IsProbabilityMeasure (M.law v a r)] : Measurable (miss M g a r n G v) := by
  have h : Measurable fun p : M.Cb × M.Hist => (if p.1 ∈ accepted M g G p.2 then (0:ℝ≥0∞) else 1) :=
    Measurable.ite (accepted_joint hM G) measurable_const measurable_const
  have e (ω : M.Hist) : (∫⁻ Q, (if Q ∈ accepted M g G ω then (0:ℝ≥0∞) else 1) ∂M.law v a r) =
      M.law v a r (accepted M g G ω)ᶜ := by
    rw [← lintegral_indicator_one (accepted_meas hM G ω).compl]
    exact lintegral_congr fun Q => by by_cases h : Q ∈ accepted M g G ω <;> simp [h]
  unfold miss
  simp_rw [← e]
  exact h.lintegral_prod_left'.pow_const n

theorem fail_mean (a : M.Pt) (r : ℝ) (n : ℕ) (G : ML M) (ω : M.Hist)
    (hl : ∀ v, IsProbabilityMeasure (M.law v a r)) :
    (∫⁻ t, er (M.fail g t ω G) ∂M.trLaw a r n) =
      mean fun v => miss M g a r n G v ω := by
  let S := (accepted M g G ω)ᶜ
  have hs : MeasurableSet S := (accepted_meas hM G ω).compl
  let B : Set (Tr M n) := {t | ∀ i, t.2 i ∈ S}
  have hb : MeasurableSet B := mall fun i => ((measurable_pi_apply i).comp measurable_snd) hs
  have hi : (fun t : Tr M n => er (M.fail g t ω G)) = B.indicator 1 := by
    funext t
    by_cases h : t ∈ B
    · rw [show M.fail g t ω G = 1 from if_pos h,Set.indicator_of_mem h]
      exact ENNReal.ofReal_one
    · rw [show M.fail g t ω G = 0 from if_neg h,Set.indicator_of_notMem h]
      exact ENNReal.ofReal_zero
  rw [hi,lintegral_indicator_one hb,PM.trLaw,Measure.smul_apply,smul_eq_mul,
    Measure.finset_sum_apply,mean]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have he : (fun Q : Fin n → M.Cb => (v,Q)) ⁻¹' B = Set.univ.pi (fun _ => S) := by
    ext; simp [B,Set.mem_pi]
  have me : Measurable fun Q : Fin n → M.Cb => (v,Q) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply me hb,he,Measure.pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.fail_mean
#print axioms FH.RiskH.Tests.miss_meas

