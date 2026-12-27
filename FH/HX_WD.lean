/-
FH.HX_WD: mollification on `ℝ³` for Part E: smooth kernels, the weak gradient of a mollified function, `L²` bounds and convergence, dilations. No axioms, no `sorry`.
Uses copies of modules of Mathlib that are not built locally (`FH/HX_WM`, unchanged except for the import lines).
-/
import FH.HX_WC
import FH.HX_WM.Analysis.Calculus.BumpFunction.Convolution
import FH.HX_WM.Analysis.Calculus.BumpFunction.FiniteDimension
import FH.HX_WM.MeasureTheory.Function.ContinuousMapDense
open MeasureTheory Filter Topology
open scoped ENNReal Interval Convolution
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE

/-- a mollifying kernel of radius `r` (maximum norm) -/
structure Kr (ψ : V → ℝ) (r : ℝ) : Prop where
  sm : Smooth ψ
  cs : HasCompactSupport ψ
  nn : ∀ x, 0 ≤ ψ x
  one : ∫ x, ψ x = 1
  sp : ∀ x, ψ x ≠ 0 → ‖x‖ < r
lemma Kr.ex {r : ℝ} (hr : 0 < r) : ∃ ψ, Kr ψ r := by
  let f : ContDiffBump (0 : V) := ⟨r / 2, r, by linarith, by linarith⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, f.nonneg_normed, f.integral_normed, fun x hx => ?_⟩
  have : x ∈ Function.support (f.normed volume) := hx
  rw [f.support_normed_eq] at this; simpa using this
def mo (ψ u : V → ℝ) (x : V) : ℝ := ∫ t, u t * ψ (x - t)
lemma mo_eq (ψ u : V → ℝ) : mo ψ u = (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) := rfl
lemma mo_swap (ψ u : V → ℝ) (x : V) : mo ψ u x = ∫ t, u (x - t) * ψ t := by
  unfold mo; rw [← integral_sub_left_eq_self (fun t => u t * ψ (x - t)) volume x]; simp
section
variable {ψ : V → ℝ} {r : ℝ} (K : Kr ψ r)
include K
lemma mo_smooth {u : V → ℝ} (hu : LocallyIntegrable u) : Smooth (mo ψ u) := by
  rw [mo_eq]; exact K.cs.contDiff_convolution_right _ hu K.sm
lemma mo_grad {u : V → ℝ} (hu : LocallyIntegrable u) (x : V) (i : Fin 3) : grad (mo ψ u) x i = ∫ t, u t * grad ψ (x - t) i := by
  have h := K.cs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hu (K.sm.of_le (by simp)) x
  unfold grad; rw [mo_eq, h.fderiv, convolution_precompR_apply _ hu (K.cs.fderiv ℝ) (K.sm.continuous_fderiv (by simp))]; rfl
lemma Kr.refl_test (x : V) {U : Set V} (hU : Metric.closedBall x r ⊆ U) : Test U (fun t => ψ (x - t)) := by
  have ts : tsupport (fun t => ψ (x - t)) ⊆ Metric.closedBall x r := by
    refine closure_minimal (fun t ht => ?_) Metric.isClosed_closedBall
    have := K.sp _ ht
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact this.le
  exact ⟨K.sm.comp (contDiff_const.sub contDiff_id), HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) ((subset_tsupport _).trans ts), ts.trans hU⟩
lemma Kr.refl_grad (x t : V) (i : Fin 3) : grad (fun t => ψ (x - t)) t i = -grad ψ (x - t) i := by
  have h1 : HasFDerivAt (fun t : V => x - t) (-ContinuousLinearMap.id ℝ V) t := by
    have := (hasFDerivAt_id (𝕜 := ℝ) t).const_sub x
    exact this
  have h2 := ((K.sm.differentiable (by simp)) (x - t)).hasFDerivAt.comp t h1
  unfold grad; rw [show (fun t => ψ (x - t)) = ψ ∘ fun t => x - t from rfl, h2.fderiv]; simp
/-- the gradient of a mollified function where the kernel stays inside the domain -/
lemma mo_weak {U : Set V} (mU : MeasurableSet U) {u : V → ℝ} {p : V → V} (hu : LocallyIntegrable (U.indicator u)) (hw : ∀ η, Test U η → ∀ i, ∫ x in U, u x * grad η x i = - ∫ x in U, p x i * η x)
    {x : V} (hx : Metric.closedBall x r ⊆ U) (i : Fin 3) : grad (mo ψ (U.indicator u)) x i = mo ψ (U.indicator fun y => p y i) x := by
  have h := hw _ (K.refl_test x hx) i
  simp only [K.refl_grad, mul_neg, integral_neg, neg_inj] at h
  rw [mo_grad K hu]; unfold mo
  rw [← integral_indicator mU, ← integral_indicator mU] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) (h.trans (integral_congr_ae (Eventually.of_forall fun t => ?_))) <;>
  · by_cases ht : t ∈ U <;> simp [ht]
lemma Kr.prob : IsProbabilityMeasure (volume.withDensity fun x => er (ψ x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold er
  rw [← ofReal_integral_eq_lintegral_ofReal (K.sm.continuous.integrable_of_hasCompactSupport K.cs) (Eventually.of_forall K.nn), K.one, ENNReal.ofReal_one]
lemma Kr.er_meas : Measurable fun x => er (ψ x) := ENNReal.measurable_ofReal.comp K.sm.continuous.measurable
lemma mo_dens (u : V → ℝ) (x : V) : mo ψ u x = ∫ t, u (x - t) ∂(volume.withDensity fun x => er (ψ x)) := by
  rw [mo_swap]
  have h := integral_withDensity_eq_integral_smul (μ := (volume : Measure V)) (f := fun x => Real.toNNReal (ψ x)) K.sm.continuous.measurable.real_toNNReal (fun t => u (x - t))
  have e : (volume.withDensity fun x => er (ψ x)) = volume.withDensity fun x => ((Real.toNNReal (ψ x) : NNReal) : ℝ≥0∞) := rfl
  rw [e, h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (K.nn t)]; ring
/-- mollification is a contraction in `L²(ℝ³)` -/
lemma mo_L2 {w : V → ℝ} (hw : Measurable w) : ∫⁻ x, er (mo ψ w x ^ 2) ≤ ∫⁻ x, er (w x ^ 2) := by
  haveI := K.prob
  set μ := (volume : Measure V).withDensity fun x => er (ψ x)
  have m1 : Measurable fun z : V × V => er (w (z.1 - z.2) ^ 2) := ENNReal.measurable_ofReal.comp ((hw.comp (measurable_fst.sub measurable_snd)).pow_const 2)
  calc _ ≤ ∫⁻ x, ∫⁻ t, er (w (x - t) ^ 2) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [mo_dens K]
        have := cauchy_er μ (f := fun t => w (x - t)) (hw.comp (measurable_const.sub measurable_id)).aemeasurable
        rwa [measure_univ, one_mul] at this
    _ = ∫⁻ t, (∫⁻ x, er (w (x - t) ^ 2)) ∂μ := lintegral_lintegral_swap m1.aemeasurable
    _ = ∫⁻ _t, (∫⁻ x, er (w x ^ 2)) ∂μ := by
        refine lintegral_congr fun t => ?_
        exact lintegral_sub_right_eq_self (μ := (volume : Measure V)) (fun x => er (w x ^ 2)) t
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]
lemma mo_const_sub (c : ℝ) {w : V → ℝ} (hw : LocallyIntegrable w) (x : V) : mo ψ w x - c = ∫ t, (w (x - t) - c) * ψ t := by
  have i1 : Integrable fun t => w (x - t) * ψ t := by
    have := (K.cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hw K.sm.continuous x).integrable_swap
    simpa using this
  have i2 := (K.sm.continuous.integrable_of_hasCompactSupport (μ := volume) K.cs).const_mul c
  rw [mo_swap]; simp only [sub_mul]
  rw [integral_sub i1 i2, integral_const_mul, K.one, mul_one]
lemma mo_close {w : V → ℝ} (hw : LocallyIntegrable w) {x : V} {δ c : ℝ} (h : ∀ y, ‖x - y‖ < r → |w y - c| ≤ δ) : |mo ψ w x - c| ≤ δ := by
  rw [mo_const_sub K c hw]
  have i2 := (K.sm.continuous.integrable_of_hasCompactSupport (μ := volume) K.cs).const_mul δ
  calc _ = ‖∫ t, (w (x - t) - c) * ψ t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, δ * ψ t := norm_integral_le_of_norm_le i2 (Eventually.of_forall fun t => by
        rw [norm_mul, Real.norm_of_nonneg (K.nn t), Real.norm_eq_abs]
        by_cases ht : ψ t = 0
        · rw [ht, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (h _ (by simpa using K.sp t ht)) (K.nn t))
    _ = δ := by rw [integral_const_mul, K.one, mul_one]
end

/-! ## `L²` convergence -/
/-- square integral over `B` -/
def N2 (B : Set V) (w : V → ℝ) : ℝ≥0∞ := ∫⁻ x in B, er (w x ^ 2)
lemma N2_mono {B B' : Set V} (h : B ⊆ B') (w) : N2 B w ≤ N2 B' w := lintegral_mono_set h
lemma N2_three {B : Set V} {a b c d : V → ℝ} (ha : Measurable a) (hb : Measurable b) (h : ∀ x, d x = a x + b x + c x) : N2 B d ≤ 3 * (N2 B a + N2 B b + N2 B c) := by
  unfold N2
  have m : ∀ {f : V → ℝ}, Measurable f → Measurable fun x => er (f x ^ 2) := fun hf => ENNReal.measurable_ofReal.comp (hf.pow_const 2)
  rw [← lintegral_add_left (m ha), ← lintegral_add_left ((m ha).add (m hb)), ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun x => ?_
  unfold er
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (sq_nonneg _), show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h]; nlinarith [sq_nonneg (a x - b x), sq_nonneg (a x - c x), sq_nonneg (b x - c x)]
lemma N2_const {B : Set V} {w : V → ℝ} {δ : ℝ} (mB : MeasurableSet B) (h : ∀ x ∈ B, |w x| ≤ δ) : N2 B w ≤ er (δ ^ 2) * volume B := by
  unfold N2
  refine (setLIntegral_mono' mB (g := fun _ => er (δ ^ 2)) fun x hx => ENNReal.ofReal_le_ofReal ?_).trans (by rw [setLIntegral_const])
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
/-- approximation by continuous functions with compact support -/
lemma N2_dense {w : V → ℝ} (hw : Measurable w) (h2 : N2 Set.univ w < ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ h : V → ℝ, Continuous h ∧ HasCompactSupport h ∧ N2 Set.univ (fun x => w x - h x) ≤ ε := by
  have eq : ∀ f : V → ℝ, N2 Set.univ f = eLpNorm f 2 volume ^ 2 := fun f => by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    unfold N2; rw [Measure.restrict_univ]; norm_num
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]; rfl
  have m : MemLp w 2 volume := ⟨hw.aestronglyMeasurable, by
    rw [eq] at h2; by_contra hc; rw [not_lt, top_le_iff] at hc; rw [hc] at h2; simp at h2⟩
  obtain ⟨δ, hδ, hδ2⟩ : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ^ 2 ≤ ε := by
    refine ⟨min ε 1, by simp [hε], ?_⟩
    calc _ = min ε 1 * min ε 1 := pow_two _
      _ ≤ ε * 1 := mul_le_mul' (min_le_left _ _) (min_le_right _ _)
      _ = ε := mul_one _
  obtain ⟨h, h1, h3, h4, _⟩ := m.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδ
  refine ⟨h, h4, h1, ?_⟩
  rw [eq]; exact (pow_le_pow_left' h3 2).trans hδ2
lemma locI {w : V → ℝ} (hw : Measurable w) (h2 : N2 Set.univ w < ⊤) : LocallyIntegrable w := by
  refine (locallyIntegrable_iff).2 fun k hk => ?_
  have hf : volume k ≠ ⊤ := hk.measure_lt_top.ne
  have i2 : IntegrableOn (fun x => w x ^ 2) k := by
    refine ⟨(hw.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact (N2_mono (Set.subset_univ k) w).trans_lt h2
  refine Integrable.mono' ((integrableOn_const (C := (1:ℝ)) hf).add i2) hw.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]; simp only [Pi.add_apply]; nlinarith [sq_abs (w x), sq_nonneg (|w x| - 1), abs_nonneg (w x)]
lemma small_split {ε : ℝ≥0∞} (hε : ε ≠ 0) {m : ℝ≥0∞} (hm : m ≠ ⊤) : ∃ δ > (0:ℝ), er (δ ^ 2) * m ≤ ε := by
  by_cases he : ε = ⊤
  · exact ⟨1, one_pos, by rw [he]; exact le_top⟩
  set a := m.toReal; have ha : 0 ≤ a := ENNReal.toReal_nonneg
  set e := ε.toReal; have hee : 0 < e := ENNReal.toReal_pos hε he
  refine ⟨Real.sqrt (e / (a + 1)), Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [Real.sq_sqrt (by positivity), ← ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_toReal he]
  unfold er; rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  show e * a ≤ e * (a + 1); nlinarith
/-- **`L²` convergence of mollifications** on a set of finite measure -/
theorem mo_conv {w : V → ℝ} (hw : Measurable w) (h2 : N2 Set.univ w < ⊤) {B : Set V} (mB : MeasurableSet B) (hB : volume B ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ r₀ > 0, ∀ r ≤ r₀, ∀ ψ, Kr ψ r → N2 B (fun x => mo ψ w x - w x) ≤ ε := by
  have h9 : ε / 9 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  obtain ⟨h, hc, hs, hh⟩ := N2_dense hw h2 h9
  obtain ⟨δ, hδ, hδ2⟩ := small_split h9 hB
  obtain ⟨r₀, hr₀, H⟩ := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hc) δ hδ
  refine ⟨r₀, hr₀, fun r hr ψ K => ?_⟩
  have lw := locI hw h2; have lh : LocallyIntegrable h := hc.locallyIntegrable
  have mwh : Measurable fun x => w x - h x := hw.sub hc.measurable
  have lwh : N2 Set.univ (fun x => w x - h x) < ⊤ ∨ True := Or.inr trivial
  have e : ∀ x, mo ψ w x - w x = mo ψ (fun y => w y - h y) x + (mo ψ h x - h x) + (h x - w x) := fun x => by
    have i1 : Integrable fun t => w t * ψ (x - t) := by simpa using (K.cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) lw K.sm.continuous x).integrable
    have i2 : Integrable fun t => h t * ψ (x - t) := by simpa using (K.cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) lh K.sm.continuous x).integrable
    have : mo ψ (fun y => w y - h y) x = mo ψ w x - mo ψ h x := by unfold mo; simp only [sub_mul]; exact integral_sub i1 i2
    rw [this]; ring
  have lsub : LocallyIntegrable fun x => w x - h x := lw.sub lh
  refine (N2_three (mo_smooth K lsub).continuous.measurable ((mo_smooth K lh).continuous.measurable.sub hc.measurable) e).trans ?_
  have b1 : N2 B (mo ψ fun y => w y - h y) ≤ ε / 9 := by
    refine (N2_mono (Set.subset_univ _) _).trans (le_trans ?_ hh)
    unfold N2; rw [Measure.restrict_univ]; exact mo_L2 K mwh
  have b2 : N2 B (fun x => mo ψ h x - h x) ≤ ε / 9 := (N2_const mB fun x _ => mo_close K lh fun y hy => by
    have := H (a := y) (b := x) (by rw [dist_eq_norm, norm_sub_rev]; exact hy.trans_le hr)
    rw [Real.dist_eq] at this; exact this.le).trans hδ2
  have b3 : N2 B (fun x => h x - w x) ≤ ε / 9 := by
    refine (N2_mono (Set.subset_univ _) _).trans (le_trans (le_of_eq ?_) hh)
    unfold N2; refine lintegral_congr fun x => ?_
    congr 1; ring
  calc _ ≤ 3 * (ε / 9 + ε / 9 + ε / 9) := by gcongr
    _ = ε := by
      rw [show ε / 9 + ε / 9 + ε / 9 = 3 * (ε / 9) by ring, ← mul_assoc, ← mul_div_assoc]
      norm_num
      rw [mul_comm]; exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
/-- contraction about the centre `c` of `Q` -/
def dl (t : ℝ) (x : V) : V := fun i => 1 / 2 + t * (x i - 1 / 2)
lemma dl_eq (t : ℝ) (x : V) : dl t x = t • x + (fun _ => (1 - t) / 2) := by funext i; simp [dl]; ring
lemma dl_meas (t) : Measurable (dl t) := by
  refine measurable_pi_lambda _ fun i => ?_
  exact measurable_const.add ((((measurable_pi_apply i).sub_const _)).const_mul _)
lemma dl_lint {t : ℝ} (ht : 0 < t) {F : V → ℝ≥0∞} (hF : Measurable F) : ∫⁻ x, F (dl t x) = er ((t ^ 3)⁻¹) * ∫⁻ x, F x := by
  have e1 : ∫⁻ x : V, F (dl t x) = ∫⁻ x : V, F (t • x) := by
    simp only [dl_eq]
    have := lintegral_add_right_eq_self (μ := (volume : Measure V)) (fun y => F (t • y)) (t⁻¹ • fun _ => (1 - t) / 2)
    rw [← this]; refine lintegral_congr fun x => ?_
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have e2 := Measure.map_addHaar_smul (volume : Measure V) ht.ne'
  rw [e1, ← lintegral_map (f := F) (g := fun x : V => t • x) hF (measurable_const_smul t), e2, lintegral_smul_measure]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  rw [abs_of_nonneg (by positivity)]; rfl
/-- `L²` convergence of dilations -/
theorem dl_conv {w : V → ℝ} (hw : Measurable w) (h2 : N2 Set.univ w < ⊤) {B : Set V} (mB : MeasurableSet B) (hB : B ⊆ Metric.closedBall 0 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t₀ < 1, 0 < t₀ ∧ ∀ t, t₀ ≤ t → t ≤ 1 → N2 B (fun x => w (dl t x) - w x) ≤ ε := by
  have h9 : ε / 30 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  have hBf : volume B ≠ ⊤ := ((measure_mono hB).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  obtain ⟨h, hc, hs, hh⟩ := N2_dense hw h2 h9
  obtain ⟨δ, hδ, hδ2⟩ := small_split h9 hBf
  obtain ⟨r₀, hr₀, H⟩ := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hc) δ hδ
  refine ⟨max (1/2) (1 - r₀ / 4), max_lt (by norm_num) (by linarith), lt_max_of_lt_left (by norm_num), fun t ht ht1 => ?_⟩
  have t2 : 1 / 2 ≤ t := (le_max_left _ _).trans ht
  have t3 : 1 - r₀ / 4 ≤ t := (le_max_right _ _).trans ht
  have t0 : 0 < t := by linarith
  have mwh : Measurable fun x => w x - h x := hw.sub hc.measurable
  have e : ∀ x, w (dl t x) - w x = (w (dl t x) - h (dl t x)) + (h (dl t x) - h x) + (h x - w x) := fun x => by ring
  refine (N2_three (mwh.comp (dl_meas t)) ((hc.measurable.comp (dl_meas t)).sub hc.measurable) e).trans ?_
  have b1 : N2 B (fun x => w (dl t x) - h (dl t x)) ≤ 8 * (ε / 30) := by
    refine (N2_mono (Set.subset_univ _) _).trans ?_
    unfold N2; rw [Measure.restrict_univ, dl_lint t0 (F := fun y => er ((w y - h y) ^ 2)) (ENNReal.measurable_ofReal.comp (mwh.pow_const 2))]
    have : er ((t ^ 3)⁻¹) ≤ 8 := by
      rw [show (8:ℝ≥0∞) = ENNReal.ofReal 8 by simp]; refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      calc (8:ℝ)⁻¹ = (1/2) ^ 3 := by norm_num
        _ ≤ _ := by gcongr
    unfold N2 at hh; rw [Measure.restrict_univ] at hh
    calc _ ≤ 8 * (ε / 30) := mul_le_mul' this hh
      _ = _ := by ring
  have b2 : N2 B (fun x => h (dl t x) - h x) ≤ ε / 30 := (N2_const mB fun x hx => by
    have hx1 : ‖x‖ ≤ 1 := by simpa using hB hx
    have := H (a := dl t x) (b := x) (by
      rw [dist_eq_norm]
      refine (?_ : _ ≤ (1 - t) * (3/2)).trans_lt (by linarith)
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (by norm_num))).2 fun i => ?_
      have e : (dl t x - x) i = (1 - t) * (1 / 2 - x i) := by simp [dl]; ring
      rw [e, norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have := (norm_le_pi_norm x i).trans hx1
      rw [Real.norm_eq_abs] at this ⊢; have := abs_le.1 this; rw [abs_le]; constructor <;> linarith)
    rw [Real.dist_eq] at this; exact this.le).trans hδ2
  have b3 : N2 B (fun x => h x - w x) ≤ ε / 30 := by
    refine (N2_mono (Set.subset_univ _) _).trans (le_trans (le_of_eq ?_) hh)
    unfold N2; refine lintegral_congr fun x => ?_
    congr 1; ring
  calc _ ≤ 3 * (8 * (ε / 30) + ε / 30 + ε / 30) := mul_le_mul_left' (add_le_add (add_le_add b1 b2) b3) 3
    _ = 30 * (ε / 30) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
end FHE
#print axioms FHE.mo_conv
#print axioms FHE.dl_conv
