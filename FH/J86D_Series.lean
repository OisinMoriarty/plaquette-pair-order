/-
Absolute convergence, integrability and exchange of expectation for item 6.
A simultaneous majorant allows arbitrary label types. For a countable
family we obtain the simultaneous event from the separate ones.
-/
import FH.J86D_Contract
open FH.HI FH.J86 Filter MeasureTheory
noncomputable section
namespace FH.J86D

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- All assertions concern genuine Bochner integrals. -/
structure Series (P : Measure Ω) (X : α → Ω → ℂ) (b : ℝ) : Prop where
  term : ∀ a, Integrable (X a) P
  l1 : Summable (fun a => ∫ ω, ‖X a ω‖ ∂P)
  absolute : ∀ᵐ ω ∂P, Summable (fun a => ‖X a ω‖) ∧ ∑' a, ‖X a ω‖ ≤ b
  total : Integrable (fun ω => ∑' a, X a ω) P
  exchange : HasSum (fun a => ∫ ω, X a ω ∂P) (∫ ω, ∑' a, X a ω ∂P)
  budget : ∫ ω, ‖∑' a, X a ω‖ ∂P ≤ b

variable {X : α → Ω → ℂ} {b : ℝ}

theorem Series.estimate (h : Series P X b) : ‖∫ ω, ∑' a, X a ω ∂P‖ ≤ b :=
  (norm_integral_le_integral_norm _).trans h.budget

theorem Series.real (h : Series P X b) :
    Integrable (fun ω => (∑' a, X a ω).re) P ∧ ∫ ω, (∑' a, X a ω).re ∂P ≤ b := by
  have hr : Integrable (fun ω => (∑' a, X a ω).re) P := h.total.re
  exact ⟨hr, (integral_mono hr h.total.norm fun _ =>
    (le_abs_self _).trans (Complex.abs_re_le_norm _)).trans h.budget⟩

variable [IsProbabilityMeasure P]

theorem series_of_bound (m : α → ℝ) (hm : Summable m) (hb : ∑' a, m a ≤ b)
    (hX : ∀ a, AEStronglyMeasurable (X a) P)
    (h : ∀ᵐ ω ∂P, ∀ a, ‖X a ω‖ ≤ m a) : Series P X b := by
  classical
  have hi (a : α) : Integrable (X a) P :=
    (integrable_const (m a)).mono' (hX a) (h.mono fun _ he => he a)
  have hq (a : α) : ∫ ω, ‖X a ω‖ ∂P ≤ m a := by
    have hk := integral_mono_ae (hi a).norm (integrable_const (m a)) (h.mono fun _ he => he a)
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hk
  have hsum : Summable (fun a => ∫ ω, ‖X a ω‖ ∂P) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hq hm
  have ha : ∀ᵐ ω ∂P, Summable (fun a => ‖X a ω‖) ∧ ∑' a, ‖X a ω‖ ≤ b := by
    filter_upwards [h] with ω hw
    have hw' := Summable.of_nonneg_of_le (fun a => norm_nonneg (X a ω)) hw hm
    exact ⟨hw', (hw'.tsum_le_tsum hw hm).trans hb⟩
  let S := Function.support m
  haveI : Countable S := Set.countable_coe_iff.mpr hm.countable_support
  have hz : ∀ᵐ ω ∂P, Function.support (fun a => X a ω) ⊆ S := by
    filter_upwards [h] with ω hw
    intro a hne he
    exact hne (norm_le_zero_iff.mp ((hw a).trans he.le))
  have he : ∀ᵐ ω ∂P, HasSum (fun a : S => X a.val ω) (∑' a, X a ω) := by
    filter_upwards [ha, hz] with ω hw hs
    exact (hasSum_subtype_iff_of_support_subset hs).mpr hw.1.of_norm.hasSum
  have he' : AEStronglyMeasurable (fun ω => ∑' a, X a ω) P := by
    refine aestronglyMeasurable_of_tendsto_ae (f := fun s : Finset S => fun ω =>
      ∑ a ∈ s, X a.val ω) atTop ?_ he
    exact fun s => s.aestronglyMeasurable_fun_sum fun a _ => hX a.val
  have hb' : ∀ᵐ ω ∂P, ‖∑' a, X a ω‖ ≤ b :=
    ha.mono fun _ hx => (norm_tsum_le_tsum_norm hx.1).trans hx.2
  have ht := (integrable_const b).mono' he' hb'
  refine ⟨hi, hsum, ha, ht, ?_, ?_⟩
  · have hsub : Function.support (fun a => ∫ ω, X a ω ∂P) ⊆ S := by
      intro a hne he0
      have hh : ‖∫ ω, X a ω ∂P‖ ≤ m a := (norm_integral_le_integral_norm _).trans (hq a)
      exact hne (norm_le_zero_iff.mp (hh.trans he0.le))
    apply (hasSum_subtype_iff_of_support_subset hsub).mp
    exact hasSum_integral_of_dominated_convergence (F := fun a : S => X a.val)
      (fun a _ => m a.val) (fun a => hX a.val) (fun a => h.mono fun _ hw => hw a.val)
      (Eventually.of_forall fun _ => hm.subtype S) (integrable_const _) he
  · simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
      integral_mono_ae ht.norm (integrable_const b) hb'

variable {L J : ℕ} [NeZero L] {B : Book L J α} {C D U β δ R : ℝ}
    {f : Link L → HI.Site L → ℝ} {G : α × α → Ω → Mixed L J}

omit [IsProbabilityMeasure P] in
theorem contract_meas (f : Link L → HI.Site L → ℝ) {Y : Ω → Mixed L J}
    (hm : ∀ i j y x, AEStronglyMeasurable (fun ω => Y ω i j y x) P) :
    AEStronglyMeasurable (fun ω => contract f (Y ω)) P := by
  unfold contract block
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun y _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun x _ => ?_
  exact (aestronglyMeasurable_const.mul (hm i j y x)).mul aestronglyMeasurable_const

/-- Data on the full mixed coefficient of each pair of labels. -/
structure Sampled (P : Measure Ω) (B : Book L J α) (D : ℝ)
    (G : α × α → Ω → Mixed L J) : Prop where
  meas : ∀ p i j y x, AEStronglyMeasurable (fun ω => G p ω i j y x) P
  valid : ∀ᵐ ω ∂P, ∀ p, Valid (entry B p.1) (entry B p.2) D (G p ω)

omit [IsProbabilityMeasure P] in
theorem Sampled.countable [Countable α]
    (hm : ∀ p i j y x, AEStronglyMeasurable (fun ω => G p ω i j y x) P)
    (hv : ∀ p, ∀ᵐ ω ∂P, Valid (entry B p.1) (entry B p.2) D (G p ω)) :
    Sampled P B D G :=
  ⟨hm, ae_all_iff.mpr hv⟩

def item6 (P : Measure Ω) (f : Link L → HI.Site L → ℝ)
    (G : α × α → Ω → Mixed L J) : ℝ :=
  ∫ ω, (∑' p, contract f (G p ω)).re ∂P

theorem Sampled.series (h : Sampled P B D G) (hb : B.H8 4 δ) (hδ : 0 ≤ δ)
    (hf : Columns f C) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    Series P (fun p ω => contract f (G p ω)) (D * (128 * C ^ 2 * δ ^ 2 * (Nn L * J))) := by
  obtain ⟨hs, he⟩ := budget_series hb hδ hf hC
  refine series_of_bound (fun p => D * pairBudget B f p) (hs.mul_left D) ?_
    (fun p => contract_meas f (h.meas p)) ?_
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left he hD
  · exact h.valid.mono fun _ hh p => (hh p).norm f

/-- One β, with the normalization of the kernel ceiling D and the
comparison U between clock cells and β displayed separately. -/
theorem Sampled.bound (h : Sampled P B D G) (hb : B.H8 4 δ) (hδ : 0 ≤ δ)
    (hf : Columns f C) (hC : 0 ≤ C) (hD : 0 ≤ D) (hJ : (J:ℝ) ≤ U * β) :
    item6 P f G ≤ (128 * D * C ^ 2 * U) * δ ^ 2 * (Nn L * β) := by
  have hn : 0 ≤ Nn L := by unfold Nn; positivity
  refine (h.series hb hδ hf hC hD).real.2.trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hJ hn) (by positivity : 0 ≤ 128 * C ^ 2 * δ ^ 2)) hD).trans ?_
  exact le_of_eq (by ring)

/-- Direct input to the k=5 (zero-based) clause of HY.CovItems. -/
theorem Sampled.cov (h : Sampled P B D G) (hb : B.H8 4 δ) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hf : Columns f C) (hC : 0 ≤ C) (hD : 0 ≤ D) (hJ : (J:ℝ) ≤ U * β)
    (hU : 0 ≤ U) (hβ : 0 ≤ β) (hR : 0 ≤ R) :
    item6 P f G ≤ (128 * D * C ^ 2 * U) * δ * (Nn L * β + R) := by
  have hn : 0 ≤ Nn L := by unfold Nn; positivity
  refine (h.bound hb hδ hf hC hD hJ).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : δ ^ 2 ≤ δ) (by positivity))
    (le_add_of_nonneg_right hR) (by positivity) (by positivity)

/-- The coefficient in front of δ² is chosen before the volume, the path
law, momentum, labels, time mesh or scale R₀. -/
theorem item6_H11 {ℓ : ℝ × ℝ → ℝ} (h : H_11 ℓ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ f : Link L → HI.Site L → ℝ,
      Q84M.PartOf ℓ p u f → ∀ (J : ℕ) (β δ : ℝ), (J:ℝ) ≤ U * β → 0 ≤ δ →
      ∀ {α : Type*} (B : Book L J α), B.H8 4 δ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (G : α × α → Ω → Mixed L J), Sampled P B D G →
          item6 P f G ≤ K * δ ^ 2 * (Nn L * β) := by
  obtain ⟨C, hC, hc⟩ := columns_of_H11 h
  refine ⟨128 * D * C ^ 2 * U, by positivity, ?_⟩
  intro L nz ev p u hu f hf J β δ hJ hδ α B hb Ω ms P prob G hG
  exact hG.bound hb hδ (hc L ev p u hu f hf) hC hD hJ

end FH.J86D

#print axioms FH.J86D.Series.estimate
#print axioms FH.J86D.Series.real
#print axioms FH.J86D.series_of_bound
#print axioms FH.J86D.contract_meas
#print axioms FH.J86D.Sampled.countable
#print axioms FH.J86D.Sampled.series
#print axioms FH.J86D.Sampled.bound
#print axioms FH.J86D.Sampled.cov
#print axioms FH.J86D.item6_H11
