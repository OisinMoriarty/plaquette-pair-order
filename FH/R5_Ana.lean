/-
FH.R5_Ana: analysis for the proof of Proposition C.10: integrals of holomorphic functions of `y ∈ ℂ⁴` with a dominating function are holomorphic (`hol_int`), sums too (`hol_tsum`),
the Schwarz lemma along a ray (`schwarz_ray`), measurable families of finite measures are s-finite kernels (`sfin_kernel`), first successes. No axioms, no `sorry`.
-/
import FH.PB_Cls
import FH.ML.Analysis_Calculus_ParametricIntegral
import FH.ML.Analysis_Complex_Schwarz
import FH.ML.Probability_Kernel_MeasurableIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R5
open FH FH.C

/-- Schwarz lemma along the ray through `y` -/
theorem schwarz_ray {f : Fld → ℂ} {δ B : ℝ} (hd : 0 < δ) (hf : DifferentiableOn ℂ f (Metric.ball 0 δ)) (hB : ∀ y, ‖y‖ < δ → ‖f y‖ ≤ B) {y : Fld} (hy : ‖y‖ < δ) :
    ‖f y - f 0‖ ≤ 2 * B / δ * ‖y‖ := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simpa using hd))
  by_cases y0 : y = 0
  · subst y0; simp
  have ny : 0 < ‖y‖ := norm_pos_iff.2 y0
  have nyc : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ny.ne'
  let e : Fld := ((‖y‖ : ℝ) : ℂ)⁻¹ • y
  have ne : ‖e‖ = 1 := by simp only [e]; rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]; exact inv_mul_cancel₀ ny.ne'
  let φ : ℂ → ℂ := fun z => f (z • e)
  have mp : ∀ z ∈ Metric.ball (0:ℂ) δ, z • e ∈ Metric.ball (0:Fld) δ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_smul, ne, mul_one]
  have hφ : DifferentiableOn ℂ φ (Metric.ball 0 δ) := hf.comp ((differentiable_id.smul_const e).differentiableOn) mp
  have key : ∀ ε > 0, ‖f y - f 0‖ ≤ (2 * B + ε) / δ * ‖y‖ := fun ε hε => by
    have m : Set.MapsTo φ (Metric.ball 0 δ) (Metric.ball (φ 0) (2 * B + ε)) := fun z hz => by
      rw [mem_ball_iff_norm]
      have h1 := hB _ (mem_ball_zero_iff.1 (mp z hz))
      have h2 := hB _ (mem_ball_zero_iff.1 (mp 0 (by simpa using hd)))
      calc ‖φ z - φ 0‖ ≤ ‖φ z‖ + ‖φ 0‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add h1 h2
        _ < _ := by linarith
    have hz : ((‖y‖ : ℝ) : ℂ) ∈ Metric.ball (0:ℂ) δ := by rw [mem_ball_zero_iff, Complex.norm_real, norm_norm]; exact hy
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφ m hz
    rw [dist_eq_norm, dist_zero_right, Complex.norm_real, norm_norm] at this
    have e1 : φ ((‖y‖ : ℝ) : ℂ) = f y := by simp only [φ, e]; rw [smul_smul, mul_inv_cancel₀ nyc, one_smul]
    have e2 : φ 0 = f 0 := by simp [φ]
    rwa [e1, e2] at this
  refine le_of_forall_pos_le_add fun η hη => ?_
  refine (key (η * δ / ‖y‖) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- derivative bound of a bounded holomorphic function -/
theorem fderiv_bd {f : Fld → ℂ} {y₀ : Fld} {ρ B : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (Metric.ball y₀ ρ)) (hB : ∀ y ∈ Metric.ball y₀ ρ, ‖f y‖ ≤ B) :
    ‖fderiv ℂ f y₀‖ ≤ 2 * B / ρ := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀ (Metric.mem_ball_self hρ))
  let h : Fld → ℂ := fun u => f (y₀ + u)
  have mp : ∀ u ∈ Metric.ball (0:Fld) ρ, y₀ + u ∈ Metric.ball y₀ ρ := fun u hu => by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hu
  have hh : DifferentiableOn ℂ h (Metric.ball 0 ρ) := hf.comp ((differentiable_id.const_add y₀).differentiableOn) mp
  have lip : ∀ u, ‖u‖ < ρ → ‖h u - h 0‖ ≤ 2 * B / ρ * ‖u‖ := fun u hu => schwarz_ray hρ hh (fun v hv => hB _ (mp v (mem_ball_zero_iff.2 hv))) hu
  have d := (hf.differentiableAt (Metric.ball_mem_nhds y₀ hρ)).hasFDerivAt
  refine d.le_of_lip' (by positivity) ?_
  filter_upwards [Metric.ball_mem_nhds y₀ hρ] with y hy
  have := lip (y - y₀) (mem_ball_iff_norm.1 hy)
  simpa [h] using this

/-- **an integral of holomorphic functions with a dominating function is holomorphic** -/
theorem hol_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Fld → α → ℂ} {b : α → ℝ} {δ : ℝ}
    (hm : ∀ y ∈ Metric.ball (0:Fld) δ, AEStronglyMeasurable (F y) μ) (hd : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun y => F y a) (Metric.ball 0 δ))
    (hb : ∀ᵐ a ∂μ, ∀ y ∈ Metric.ball (0:Fld) δ, ‖F y a‖ ≤ b a) (hi : Integrable b μ) :
    DifferentiableOn ℂ (fun y => ∫ a, F y a ∂μ) (Metric.ball 0 δ) := by
  intro y₀ h0
  obtain ⟨ρ, hρ, hs⟩ := Metric.isOpen_ball.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds h0) |> fun h => Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds h0)
  have hs2 : ∀ y ∈ Metric.ball y₀ (ρ / 2), Metric.ball y (ρ / 2) ⊆ Metric.ball (0:Fld) δ := fun y hy z hz => hs (by
    rw [Metric.mem_ball] at *; linarith [dist_triangle z y y₀])
  refine DifferentiableAt.differentiableWithinAt ?_
  -- measurability of the derivative
  have m' : AEStronglyMeasurable (fun a => fderiv ℂ (fun y => F y a) y₀) μ := by
    have dir : ∀ k : Fin 4, AEStronglyMeasurable (fun a => fderiv ℂ (fun y => F y a) y₀ (Pi.single k 1)) μ := fun k => by
      let t : ℕ → ℂ := fun n => ((ρ / 2 : ℝ) : ℂ) * ((n:ℂ) + 1)⁻¹
      have t0 : ∀ n, t n ≠ 0 := fun n => mul_ne_zero (by exact_mod_cast (by positivity : ρ / 2 ≠ 0)) (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))
      have tl : Tendsto t atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n:ℂ) + 1)⁻¹) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
          have h2 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          refine h2.congr fun n => ?_
          rw [norm_inv, show (n:ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; rw [one_div]
        have := h1.const_mul (((ρ / 2 : ℝ) : ℂ))
        simpa [t] using this
      have tn : ∀ n, ‖t n‖ < ρ := fun n => by
        simp only [t]; rw [norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have : (1:ℝ) ≤ ‖(n:ℂ) + 1‖ := by
          rw [show (n:ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; exact_mod_cast Nat.le_add_left 1 n
        have := inv_le_one_of_one_le₀ this
        nlinarith
      refine aestronglyMeasurable_of_tendsto_ae (f := fun n a => (t n)⁻¹ • (F (y₀ + t n • (Pi.single k 1 : Fld)) a - F y₀ a)) atTop (fun n => ?_) ?_
      · have hin : y₀ + t n • (Pi.single k 1 : Fld) ∈ Metric.ball y₀ ρ := ?_
        · have := ((hm _ (hs hin)).sub (hm _ h0)).const_smul (t n)⁻¹
          exact this
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
        have : ‖(Pi.single k 1 : Fld)‖ = 1 := by rw [Pi.norm_single]; exact norm_one
        rw [this, mul_one]; exact tn n
      · filter_upwards [hd] with a ha
        have h := (ha.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).hasFDerivAt
        have hc : Tendsto (fun n => ‖(t n)⁻¹‖) atTop atTop := by
          have h1 : Tendsto (fun n => ‖t n‖) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by have := tl.norm; rwa [norm_zero] at this, Eventually.of_forall fun n => norm_pos_iff.2 (t0 n)⟩
          exact h1.inv_tendsto_nhdsGT_zero.congr fun n => (norm_inv (t n)).symm
        refine (h.lim (Pi.single k 1) hc).congr fun n => ?_
        rw [inv_inv]
    have e : (fun a => fderiv ℂ (fun y => F y a) y₀) = fun a => ∑ k : Fin 4, (fderiv ℂ (fun y => F y a) y₀ (Pi.single k 1)) • (ContinuousLinearMap.proj k : Fld →L[ℂ] ℂ) := by
      funext a
      set l := fderiv ℂ (fun y => F y a) y₀
      refine ContinuousLinearMap.ext fun v => ?_
      have hv : v = ∑ k : Fin 4, v k • (Pi.single k 1 : Fld) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum, ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (dir k).smul_const _
  have r2 : 0 < ρ / 2 := by positivity
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (F := F) (F' := fun y a => fderiv ℂ (fun y => F y a) y) (bound := fun a => 2 * b a / (ρ / 2)) (x₀ := y₀) r2
    (by filter_upwards [Metric.isOpen_ball.mem_nhds h0] with y hy using hm y hy)
    (hi.mono' (hm _ h0) (by filter_upwards [hb] with a ha using ha _ h0)) m'
    (by filter_upwards [hd, hb] with a h1 h2 y hy
        exact fderiv_bd r2 (h1.mono (hs2 y hy)) fun z hz => h2 z (hs2 y hy hz))
    ((hi.const_mul 2).div_const _)
    (by filter_upwards [hd] with a h1 y hy
        exact (h1.differentiableAt (Metric.isOpen_ball.mem_nhds (hs2 y hy (Metric.mem_ball_self r2)))).hasFDerivAt)).differentiableAt

/-- a dominated sum of holomorphic functions is holomorphic -/
theorem hol_tsum {ι : Type*} [Countable ι] {F : Fld → ι → ℂ} {b : ι → ℝ} {δ : ℝ} (hd : ∀ a, DifferentiableOn ℂ (fun y => F y a) (Metric.ball 0 δ))
    (hb : ∀ a, ∀ y ∈ Metric.ball (0:Fld) δ, ‖F y a‖ ≤ b a) (hi : Summable b) : DifferentiableOn ℂ (fun y => ∑' a, F y a) (Metric.ball 0 δ) := by
  letI : MeasurableSpace ι := ⊤
  haveI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have b0 : ∀ y ∈ Metric.ball (0:Fld) δ, ∀ a, 0 ≤ b a := fun y hy a => (norm_nonneg _).trans (hb a y hy)
  by_cases hδ : 0 < δ
  swap
  · intro y hy; rw [Metric.ball_eq_empty.2 (not_lt.1 hδ)] at hy; exact hy.elim
  have h0 := b0 0 (Metric.mem_ball_self hδ)
  have ib : Integrable b Measure.count := (integrable_count_iff).2 (hi.congr fun a => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 a)])
  have h := hol_int (μ := (Measure.count : Measure ι)) (F := F) (b := b) (δ := δ) (fun y _ => (measurable_of_countable _).aestronglyMeasurable) (ae_of_all _ hd) (ae_of_all _ hb) ib
  refine h.congr fun y hy => ?_
  have iF : Integrable (F y) Measure.count := (integrable_count_iff).2 (Summable.of_norm_bounded hi fun a => by rw [norm_norm]; exact hb a y hy)
  rw [integral_countable' iF]
  refine tsum_congr fun a => ?_
  simp

/-- **a measurable family of finite measures is an s-finite kernel** -/
theorem sfin_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {κ : α → Measure β} (hκ : Measurable κ) (hf : ∀ a, IsFiniteMeasure (κ a)) :
    ProbabilityTheory.IsSFiniteKernel (⟨κ, hκ⟩ : ProbabilityTheory.Kernel α β) := by
  classical
  let m : α → ℝ≥0∞ := fun a => κ a Set.univ
  have mm : Measurable m := (Measure.measurable_coe MeasurableSet.univ).comp hκ
  let S : ℕ → Set α := fun n => {a | (n : ℝ≥0∞) ≤ m a ∧ m a < n + 1}
  have hS : ∀ n, MeasurableSet (S n) := fun n => (measurableSet_le measurable_const mm).inter (measurableSet_lt mm measurable_const)
  let k : ℕ → ProbabilityTheory.Kernel α β := fun n => ProbabilityTheory.Kernel.piecewise (hS n) ⟨κ, hκ⟩ 0
  haveI : ∀ n, ProbabilityTheory.IsFiniteKernel (k n) := fun n => ⟨⟨n + 1, by exact_mod_cast ENNReal.natCast_lt_top (n + 1), fun a => by
    show (k n a) Set.univ ≤ _
    simp only [k, ProbabilityTheory.Kernel.piecewise_apply]
    split_ifs with h
    · exact h.2.le
    · simp⟩⟩
  have e : (⟨κ, hκ⟩ : ProbabilityTheory.Kernel α β) = ProbabilityTheory.Kernel.sum k := by
    ext a s hs
    rw [ProbabilityTheory.Kernel.sum_apply' _ _ hs]
    show κ a s = _
    have fin : m a ≠ ⊤ := (hf a).measure_univ_lt_top.ne
    let n₀ := ⌊(m a).toReal⌋₊
    have hn : a ∈ S n₀ := by
      have h1 := Nat.floor_le (ENNReal.toReal_nonneg (a := m a))
      have h2 := Nat.lt_floor_add_one (m a).toReal
      refine ⟨?_, ?_⟩
      · rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h1
      · rw [← ENNReal.ofReal_toReal fin, show ((n₀ : ℝ≥0∞) + 1) = ENNReal.ofReal ((n₀ : ℝ) + 1) by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) one_pos.le]; simp]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h2
    rw [tsum_eq_single n₀]
    · simp only [k, ProbabilityTheory.Kernel.piecewise_apply]; rw [if_pos hn]; rfl
    · intro n hne
      simp only [k, ProbabilityTheory.Kernel.piecewise_apply]; rw [if_neg]; · simp
      intro h
      apply hne
      have a1 : (n : ℝ≥0∞) < n₀ + 1 := h.1.trans_lt hn.2
      have a2 : (n₀ : ℝ≥0∞) < n + 1 := hn.1.trans_lt h.2
      have a1' : n < n₀ + 1 := by exact_mod_cast a1
      have a2' : n₀ < n + 1 := by exact_mod_cast a2
      omega
  rw [e]; infer_instance

/-- joint measurability of a parameter integral against a measurable family of finite measures -/
theorem meas_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {κ : α → Measure β} (hκ : Measurable κ) (hf : ∀ a, IsFiniteMeasure (κ a))
    {f : α → β → ℂ} (h : Measurable fun p : α × β => f p.1 p.2) : Measurable fun a => ∫ b, f a b ∂κ a := by
  haveI := sfin_kernel hκ hf
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := (⟨κ, hκ⟩ : ProbabilityTheory.Kernel α β)) (f := f) h.stronglyMeasurable).measurable

theorem meas_lint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {κ : α → Measure β} (hκ : Measurable κ) (hf : ∀ a, IsFiniteMeasure (κ a))
    {f : α → β → ℝ≥0∞} (h : Measurable fun p : α × β => f p.1 p.2) : Measurable fun a => ∫⁻ b, f a b ∂κ a := by
  haveI := sfin_kernel hκ hf
  exact Measurable.lintegral_kernel_prod_right (κ := (⟨κ, hκ⟩ : ProbabilityTheory.Kernel α β)) (f := f) h
/-- the integral of a function with real values is real -/
theorem im_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (h : ∀ᵐ a ∂μ, (f a).im = 0) : (∫ a, f a ∂μ).im = 0 := by
  have e : ∫ a, f a ∂μ = ∫ a, (((f a).re : ℝ) : ℂ) ∂μ := integral_congr_ae (by
    filter_upwards [h] with a ha; exact Complex.ext rfl (by rw [ha]; rfl))
  rw [e, integral_complex_ofReal]; exact Complex.ofReal_im _
theorem im_mul {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a * b).im = 0 := by rw [Complex.mul_im, ha, hb]; ring
theorem im_div {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a / b).im = 0 := by rw [Complex.div_im, ha, hb]; simp
theorem im_exp {a : ℂ} (ha : a.im = 0) : (Complex.exp a).im = 0 := by rw [Complex.exp_im, ha, Real.sin_zero, mul_zero]
theorem im_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, (f i).im = 0) : (∏ i ∈ s, f i).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact im_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem im_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, (f i).im = 0) : (∑ i ∈ s, f i).im = 0 := by
  rw [Complex.im_sum]; exact Finset.sum_eq_zero h
theorem im_tsum {ι : Type*} (f : ι → ℂ) (h : ∀ i, (f i).im = 0) : (∑' i, f i).im = 0 := by
  have : f = fun i => (((f i).re : ℝ) : ℂ) := funext fun i => Complex.ext rfl (by rw [h]; rfl)
  rw [this, ← Complex.ofReal_tsum]; exact Complex.ofReal_im _

/-- first successes: `∑_i I_i ∏_{l<i}(1-I_l) ≤ 1` for `I_i ∈ {0,1}` -/
theorem first_le {n : ℕ} (I : Fin n → ℝ) (h : ∀ i, I i = 0 ∨ I i = 1) : ∑ i, I i * ∏ l ∈ Finset.univ.filter (· < i), (1 - I l) ≤ 1 := by
  let J : ℕ → ℝ := fun k => if hk : k < n then I ⟨k, hk⟩ else 0
  have hJ : ∀ k, J k = 0 ∨ J k = 1 := fun k => by simp only [J]; split_ifs with hk <;> [exact h _; exact .inl rfl]
  have p := partition_one J n
  have e : ∑ i, I i * ∏ l ∈ Finset.univ.filter (· < i), (1 - I l) = ∑ i ∈ Finset.range n, J i * ∏ l ∈ Finset.range i, (1 - J l) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : J i = I i := by simp only [J]; rw [dif_pos i.2]
    rw [e1]; congr 1
    refine Finset.prod_bij (fun l _ => (l : ℕ)) (fun l hl => Finset.mem_range.2 (Finset.mem_filter.1 hl).2) (fun a _ b _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, (Finset.mem_range.1 hk).trans i.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hk⟩, rfl⟩) fun l _ => ?_
    simp only [J]; rw [dif_pos l.2]
  have q : 0 ≤ ∏ l ∈ Finset.range n, (1 - J l) := Finset.prod_nonneg fun k _ => by rcases hJ k with h | h <;> rw [h] <;> norm_num
  rw [e]; linarith
end FH.R5
#print axioms FH.R5.hol_tsum
#print axioms FH.R5.sfin_kernel
#print axioms FH.R5.first_le
