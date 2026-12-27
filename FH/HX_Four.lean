/-
FH.HX_Four: a smooth function on `[0,1]` is a trigonometric series with rapidly decreasing coefficients: `four_rep`.
(No Fourier file of Mathlib has an .olean here; pointwise convergence is proved by the telescoping argument with the quotient `(u(t)-u(x))/(e^{i(t-x)}-1)`.)
-/
import FH.HX_Bump
import FH.I_Seed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Calculus.MeanValue

open Filter Topology MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI

/-- smooth and zero outside `[-1,2]` -/
structure Adm (v : ℝ → ℂ) : Prop where
  sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v
  z : ∀ t, t < -1 ∨ 2 < t → v t = 0
def ee (n : ℤ) (t : ℝ) : ℂ := Complex.exp (Complex.I * ((-(n:ℝ) * t : ℝ) : ℂ))
lemma ee_norm (n : ℤ) (t : ℝ) : ‖ee n t‖ = 1 := by unfold ee; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
lemma ee_der (n : ℤ) (t : ℝ) : HasDerivAt (ee n) (-(Complex.I * n) * ee n t) t := by
  have h : HasDerivAt (fun t : ℝ => Complex.I * ((-(n:ℝ) * t : ℝ) : ℂ)) (Complex.I * ((-(n:ℝ) : ℝ) : ℂ)) t := by
    have : HasDerivAt (fun t : ℝ => ((-(n:ℝ) * t : ℝ) : ℂ)) ((-(n:ℝ) : ℝ) : ℂ) t := by
      apply HasDerivAt.ofReal_comp; exact ((hasDerivAt_id t).const_mul (-(n:ℝ))).congr_deriv (mul_one _)
    exact this.const_mul _
  refine h.cexp.congr_deriv ?_; unfold ee; push_cast; ring
lemma ee_cont (n : ℤ) : Continuous (ee n) := continuous_iff_continuousAt.mpr fun t => (ee_der n t).continuousAt
def cf (v : ℝ → ℂ) (n : ℤ) : ℂ := ∫ t in (-Real.pi)..Real.pi, v t * ee n t
lemma pi_gtF : 2 < Real.pi := by
  rcases Real.one_le_pi_div_two.lt_or_eq with h | h
  · linarith
  · have := Real.cos_one_pos; rw [h, Real.cos_pi_div_two] at this; exact absurd this (lt_irrefl _)
lemma cf_eq {v : ℝ → ℂ} (h : Adm v) (n : ℤ) {a b : ℝ} (ha : a < -1) (hb : 2 ≤ b) : ∫ t in a..b, v t * ee n t = cf v n := by
  have k : ∀ {a b : ℝ}, a < -1 → 2 ≤ b → ∫ t in a..b, v t * ee n t = ∫ t, v t * ee n t := fun {a b} ha hb => by
    refine intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_
    have : v t ≠ 0 := fun h0 => ht (by simp [h0])
    by_contra hc; rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hc
    exact this (h.z t (hc.imp (fun h => by linarith) fun h => by linarith))
  unfold cf; rw [k ha hb, k (by linarith [pi_gtF]) pi_gtF.le]
lemma Adm.der {v : ℝ → ℂ} (h : Adm v) : Adm (deriv v) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.sm).2, fun t ht => ?_⟩
  have : v =ᶠ[𝓝 t] fun _ => 0 := by
    rcases ht with ht | ht
    · filter_upwards [gt_mem_nhds ht] with s hs using h.z s (Or.inl hs)
    · filter_upwards [lt_mem_nhds ht] with s hs using h.z s (Or.inr hs)
  rw [this.deriv_eq, deriv_const]
lemma Adm.hd {v : ℝ → ℂ} (h : Adm v) (t : ℝ) : HasDerivAt v (deriv v t) t := ((contDiff_infty_iff_deriv.mp h.sm).1 t).hasDerivAt
lemma cf_der {v : ℝ → ℂ} (h : Adm v) (n : ℤ) : cf (deriv v) n = Complex.I * n * cf v n := by
  have c1 : Continuous fun t => deriv v t * ee n t := h.der.sm.continuous.mul (ee_cont n)
  have c2 : Continuous fun t => v t * (-(Complex.I * n) * ee n t) := h.sm.continuous.mul (continuous_const.mul (ee_cont n))
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi) (f := fun t => v t * ee n t) (fun t _ => (h.hd t).mul (ee_der n t)) ((c1.add c2).intervalIntegrable _ _)
  simp only [] at f
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), h.z (-Real.pi) (Or.inl (by linarith [pi_gtF])), h.z Real.pi (Or.inr pi_gtF), zero_mul, zero_mul, sub_zero] at f
  have e : ∫ t in (-Real.pi)..Real.pi, v t * (-(Complex.I * n) * ee n t) = -(Complex.I * n) * cf v n := by
    unfold cf; rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [e] at f; unfold cf at f ⊢; linear_combination f
lemma Adm.bd {v : ℝ → ℂ} (h : Adm v) : ∃ B, 0 ≤ B ∧ ∀ t, ‖v t‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1:ℝ) 2) h.sm.continuous.continuousOn
  refine ⟨|B|, abs_nonneg _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (-1:ℝ) 2
  · exact (hB t ht).trans (le_abs_self _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht; rw [h.z t ht, norm_zero]; exact abs_nonneg _
lemma decay (K : ℕ) : ∀ {v : ℝ → ℂ}, Adm v → ∃ B, 0 ≤ B ∧ ∀ n : ℤ, |(n:ℝ)|^K * ‖cf v n‖ ≤ B := by
  induction K with
  | zero =>
    intro v h; obtain ⟨B, B0, hB⟩ := h.bd
    refine ⟨B * |Real.pi - -Real.pi|, by positivity, fun n => ?_⟩
    rw [pow_zero, one_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by rw [norm_mul, ee_norm, mul_one]; exact hB t
  | succ K ih =>
    intro v h; obtain ⟨B, B0, hB⟩ := ih h.der
    refine ⟨B, B0, fun n => ?_⟩
    have := hB n; rw [cf_der h, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at this
    rw [pow_succ, mul_assoc]; exact this
lemma sum_nat2 : Summable fun n : ℕ => (((n:ℝ)+1)^2)⁻¹ := by
  refine summable_of_sum_range_le (c := 2) (fun n => by positivity) fun n => ?_
  have : ∀ n : ℕ, ∑ i ∈ Finset.range n, (((i:ℝ)+1)^2)⁻¹ ≤ 2 - 2 / ((n:ℝ)+1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have : (((n:ℝ)+1)^2)⁻¹ ≤ 2 / ((n:ℝ)+1) - 2 / ((n:ℝ)+1+1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [mul_nonneg this this, mul_nonneg (mul_nonneg this this) this]
      push_cast; linarith
  exact (this n).trans (by have : 0 ≤ 2 / ((n:ℝ)+1) := by positivity
                           linarith)
lemma sum_int2 {f : ℤ → ℝ} {B : ℝ} (h0 : ∀ n, 0 ≤ f n) (h : ∀ n : ℤ, n ≠ 0 → f n ≤ B / (n:ℝ)^2) : Summable f := by
  have B0 : 0 ≤ B := by have := (h0 1).trans (h 1 one_ne_zero); simpa using this
  have s := sum_nat2.mul_left B
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · rw [← summable_nat_add_iff 1]
    refine s.of_nonneg_of_le (fun n => h0 _) fun n => (h _ (by omega)).trans (le_of_eq ?_)
    push_cast; rw [div_eq_mul_inv]
  · refine s.of_nonneg_of_le (fun n => h0 _) fun n => (h _ (by omega)).trans (le_of_eq ?_)
    push_cast; rw [div_eq_mul_inv]; congr 2; ring
/-- geometric mean over a window -/
lemma win {z : ℂ} (h1 : ‖z‖ = 1) (h2 : z ≠ 1) {M : ℕ} (hM : 0 < M) : ‖(M:ℂ)⁻¹ * ∑ m ∈ Finset.range M, z^(M+m)‖ ≤ 2 / ‖z - 1‖ * (M:ℝ)⁻¹ := by
  have p : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h2)
  have g := geom_sum_mul z M
  have e : ∑ m ∈ Finset.range M, z^(M+m) = z^M * ∑ m ∈ Finset.range M, z^m := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => pow_add _ _ _
  have b : ‖∑ m ∈ Finset.range M, z^m‖ ≤ 2 / ‖z - 1‖ := by
    rw [le_div_iff₀ p, ← norm_mul, g]; refine (norm_sub_le _ _).trans ?_; rw [norm_pow, h1]; norm_num
  rw [e, norm_mul, norm_mul, norm_pow, h1, one_pow, one_mul, norm_inv, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right b (by positivity)
/-- Riemann–Lebesgue in the form needed: a limit of `∫ k z^m` is 0 -/
lemma RL {k z : ℝ → ℂ} {a b B : ℝ} (hk : Measurable k) (hz : Measurable z) (kB : ∀ t ∈ Set.uIoc a b, ‖k t‖ ≤ B) (z1 : ∀ t, ‖z t‖ = 1) {x : ℝ} (z2 : ∀ t ∈ Set.uIoc a b, t ≠ x → z t ≠ 1)
    {l : ℂ} (hl : Tendsto (fun m : ℕ => ∫ t in a..b, k t * z t^m) atTop (𝓝 l)) : l = 0 := by
  set E := fun m : ℕ => ∫ t in a..b, k t * z t^m with hE
  have W : ∀ M : ℕ, (M:ℂ)⁻¹ * ∑ m ∈ Finset.range M, E (M+m) = ∫ t in a..b, k t * ((M:ℂ)⁻¹ * ∑ m ∈ Finset.range M, z t^(M+m)) := fun M => by
    have ii : ∀ m : ℕ, IntervalIntegrable (fun t => k t * z t^m) volume a b := fun m => by
      rw [intervalIntegrable_iff]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Set.uIoc]) (hk.mul (hz.pow_const m)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht => ?_)
      rw [norm_mul, norm_pow, z1, one_pow, mul_one]; exact kB t ht
    rw [hE]; simp only []
    rw [← intervalIntegral.integral_finset_sum fun m _ => ii _, ← intervalIntegral.integral_const_mul]
    congr 1; funext t; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  have T0 : Tendsto (fun M : ℕ => (M:ℂ)⁻¹ * ∑ m ∈ Finset.range M, E (M+m)) atTop (𝓝 0) := by
    simp only [W]
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := a) (b := b) (l := atTop) (F := fun (M:ℕ) t => k t * ((M:ℂ)⁻¹ * ∑ m ∈ Finset.range M, z t^(M+m))) (f := fun _ => (0:ℂ)) (fun _ => |B|)
      (Eventually.of_forall fun M => (hk.mul (measurable_const.mul (Finset.measurable_sum _ fun m _ => hz.pow_const _))).aestronglyMeasurable)
      (Eventually.of_forall fun M => Eventually.of_forall fun t ht => by
        rw [norm_mul, norm_mul]
        have b1 : ‖∑ m ∈ Finset.range M, z t^(M+m)‖ ≤ M := (norm_sum_le _ _).trans (by simp [norm_pow, z1])
        have b2 : ‖(M:ℂ)⁻¹‖ * ‖∑ m ∈ Finset.range M, z t^(M+m)‖ ≤ 1 := by
          rw [norm_inv, Complex.norm_natCast]
          rcases Nat.eq_zero_or_pos M with h | h
          · rw [h]; simp
          · rw [inv_mul_le_iff₀ (by exact_mod_cast h), mul_one]; exact b1
        exact (mul_le_of_le_one_right (norm_nonneg _) b2).trans ((kB t ht).trans (le_abs_self B)))
      intervalIntegrable_const
      (by
        have : ∀ᵐ t : ℝ ∂volume, t ≠ x := by rw [ae_iff]; simp
        filter_upwards [this] with t ht hI
        have i0 : Tendsto (fun M : ℕ => 2 / ‖z t - 1‖ * (M:ℝ)⁻¹) atTop (𝓝 0) := by
          have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 / ‖z t - 1‖); rwa [mul_zero] at this
        have := (squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun M hM => win (z1 t) (z2 t hI ht) hM) i0).const_mul (k t)
        rwa [mul_zero] at this)
    rwa [intervalIntegral.integral_zero] at this
  have Tl : Tendsto (fun M : ℕ => (M:ℂ)⁻¹ * ∑ m ∈ Finset.range M, E (M+m)) atTop (𝓝 l) := by
    rw [Metric.tendsto_atTop] at hl ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hl (ε/2) (by positivity)
    refine ⟨N+1, fun M hM => ?_⟩
    have M0 : (0:ℝ) < M := by have : 0 < M := by omega
                              exact_mod_cast this
    have e : (M:ℂ)⁻¹ * ∑ m ∈ Finset.range M, E (M+m) - l = (M:ℂ)⁻¹ * ∑ m ∈ Finset.range M, (E (M+m) - l) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ (by exact_mod_cast M0.ne')]
    rw [dist_eq_norm, e, norm_mul, norm_inv, Complex.norm_natCast]
    have : ‖∑ m ∈ Finset.range M, (E (M+m) - l)‖ ≤ M * (ε/2) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
      have := hN (M+m) (by omega); rw [dist_eq_norm] at this; exact this.le
    calc _ ≤ (M:ℝ)⁻¹ * (M * (ε/2)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε/2 := by field_simp
      _ < ε := by linarith
  exact tendsto_nhds_unique Tl T0
/-- distance of `e^{iθ}` from 1 -/
lemma ei_ge {θ : ℝ} (h : |θ| ≤ Real.pi) : |θ| ≤ 2 * ‖Complex.exp (Complex.I * (θ:ℂ)) - 1‖ := by
  have e : ‖Complex.exp (Complex.I * (θ:ℂ)) - 1‖^2 = 2 * (1 - Real.cos θ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have a1 := Complex.ofReal_re (Real.cos θ); have a2 := Complex.ofReal_re (Real.sin θ)
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have := jordan h
  refine abs_le_of_sq_le_sq (by rw [mul_pow, e]; linarith) (by positivity)

lemma ee_int (n : ℤ) (x : ℝ) : ∫ t in (x-Real.pi)..(x+Real.pi), ee n (t - x) = if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ t, ee 0 t = 1 := fun t => by unfold ee; simp
    simp only [this]; rw [intervalIntegral.integral_const]; rw [show x + Real.pi - (x - Real.pi) = 2 * Real.pi by ring]; simp
  · have hn : (Complex.I * n) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    have d : ∀ t : ℝ, HasDerivAt (fun t => -(Complex.I * n)⁻¹ * ee n (t - x)) (ee n (t - x)) t := fun t => by
      have := ((ee_der n (t - x)).scomp t ((hasDerivAt_id t).sub_const x)).const_mul (-(Complex.I * n)⁻¹)
      refine this.congr_deriv ?_; rw [one_smul, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hn, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (((ee_cont n).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
    have : ee n (x + Real.pi - x) = ee n (x - Real.pi - x) := by
      unfold ee; rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨-n, by push_cast; ring⟩
    rw [this, sub_self]
lemma ee_add (n : ℤ) (s t : ℝ) : ee n (s + t) = ee n s * ee n t := by unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma ee_succ (n : ℤ) (t : ℝ) : ee (n - 1) t = ee n t * Complex.exp (Complex.I * (t:ℂ)) := by unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- pointwise inversion -/
theorem invert {u : ℝ → ℂ} (h : Adm u) (hs : Summable fun n => ‖cf u n‖) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun n => cf u n * ee n (-x)) (((2 * Real.pi : ℝ) : ℂ) * u x) := by
  have pg := pi_gtF
  set a := x - Real.pi with ha
  set b := x + Real.pi with hb
  have ab : a ≤ b := by rw [ha, hb]; linarith
  let w : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((t - x : ℝ) : ℂ))
  let k : ℝ → ℂ := fun t => (u t - u x) / (w t - 1)
  have wm : Measurable w := (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))).measurable
  have km : Measurable k := (h.sm.continuous.measurable.sub_const _).div (wm.sub_const _)
  obtain ⟨B, B0, hB⟩ := h.der.bd
  have lip : ∀ t, ‖u t - u x‖ ≤ B * |t - x| := fun t => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := u) (C := B) (fun t _ => (h.hd t).differentiableAt) (fun t _ => hB t) convex_univ (Set.mem_univ x) (Set.mem_univ t)
    rwa [Real.norm_eq_abs] at this
  have hI : ∀ t ∈ Set.uIoc a b, |t - x| ≤ Real.pi := fun t ht => by
    rw [Set.uIoc_of_le ab, Set.mem_Ioc] at ht; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have w2 : ∀ t ∈ Set.uIoc a b, t ≠ x → 0 < ‖w t - 1‖ := fun t ht hne => by
    have := ei_ge (hI t ht); have p : 0 < |t - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have : |t - x| ≤ 2 * ‖w t - 1‖ := this
    linarith
  have kB : ∀ t ∈ Set.uIoc a b, ‖k t‖ ≤ 2 * B := fun t ht => by
    by_cases hne : t = x
    · show ‖(u t - u x) / _‖ ≤ _; rw [hne, sub_self, zero_div, norm_zero]; positivity
    · show ‖(u t - u x) / _‖ ≤ _
      rw [norm_div, div_le_iff₀ (w2 t ht hne)]
      have := ei_ge (hI t ht); have : |t - x| ≤ 2 * ‖w t - 1‖ := this
      nlinarith [lip t, mul_le_mul_of_nonneg_left this B0]
  have kw : ∀ t ∈ Set.uIoc a b, k t * (w t - 1) = u t - u x := fun t ht => by
    by_cases hne : t = x
    · show (u t - u x) / _ * _ = _; rw [hne]; simp
    · exact div_mul_cancel₀ _ (norm_pos_iff.mp (w2 t ht hne))
  have eem : ∀ n : ℤ, Measurable fun t => ee n (t - x) := fun n => ((ee_cont n).comp (continuous_id.sub continuous_const)).measurable
  let E : ℤ → ℂ := fun n => ∫ t in a..b, k t * ee n (t - x)
  have ki : ∀ n : ℤ, IntervalIntegrable (fun t => k t * ee n (t - x)) volume a b := fun n => by
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := 2 * B) (by simp [Set.uIoc]) (km.mul (eem n)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, ee_norm, mul_one]; exact kB t ht
  -- telescoping
  let g : ℤ → ℂ := fun n => cf u n * ee n (-x) - if n = 0 then ((2 * Real.pi : ℝ) : ℂ) * u x else 0
  have tel : ∀ n : ℤ, g n = E (n-1) - E n := fun n => by
    have e1 : cf u n * ee n (-x) = ∫ t in a..b, u t * ee n (t - x) := by
      rw [← cf_eq h n (a := a) (b := b) (by linarith) (by linarith), ← intervalIntegral.integral_mul_const]
      congr 1; funext t; rw [sub_eq_add_neg, ee_add, mul_assoc]
    have e2 : (if n = 0 then ((2 * Real.pi : ℝ) : ℂ) * u x else 0) = ∫ t in a..b, u x * ee n (t - x) := by
      rw [intervalIntegral.integral_const_mul, ee_int]; split_ifs
      · ring
      · rw [mul_zero]
    have c1 : Continuous fun t => u t * ee n (t - x) := h.sm.continuous.mul ((ee_cont n).comp (continuous_id.sub continuous_const))
    have c2 : Continuous fun t => u x * ee n (t - x) := continuous_const.mul ((ee_cont n).comp (continuous_id.sub continuous_const))
    show _ - _ = _
    rw [e1, e2, ← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), ← intervalIntegral.integral_sub (ki _) (ki _)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [← sub_mul, ← kw t ht, ee_succ]; show _ = k t * (ee n (t-x) * w t) - _; ring
  have sf : Summable fun n => cf u n * ee n (-x) := Summable.of_norm (by simpa [norm_mul, ee_norm] using hs)
  have w1 : ∀ t, ‖w t‖ = 1 := fun t => by show ‖Complex.exp _‖ = 1; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have nz : ∀ t ∈ Set.uIoc a b, t ≠ x → w t ≠ 1 := fun t ht hne => sub_ne_zero.mp (norm_pos_iff.mp (w2 t ht hne))
  have sg : Summable g := sf.sub (summable_of_ne_finset_zero (s := {0}) fun n hn => if_neg (by simpa using hn))
  have sp : Summable fun n : ℕ => g n := sg.comp_injective Nat.cast_injective
  have sm : Summable fun n : ℕ => g (-(n+1 : ℤ)) := sg.comp_injective (i := fun n : ℕ => (-(n+1 : ℤ))) fun a b h => by simpa using h
  -- positive side
  have P : HasSum (fun n : ℕ => g n) (E (-1)) := by
    have t := sp.hasSum.tendsto_sum_nat
    have e : ∀ m : ℕ, ∑ n ∈ Finset.range m, g n = E (-1) - E ((m:ℤ) - 1) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, tel]; push_cast; rw [add_sub_cancel_right]; ring
    simp only [e] at t
    have t2 : Tendsto (fun m : ℕ => E (m:ℤ)) atTop (𝓝 (E (-1) - ∑' n : ℕ, g n)) := by
      have := (tendsto_const_nhds (x := E (-1))).sub (t.comp (tendsto_add_atTop_nat 1))
      refine this.congr fun m => ?_
      show E (-1) - (E (-1) - E (((m+1 : ℕ):ℤ) - 1)) = _; push_cast; rw [add_sub_cancel_right]; ring
    have z := RL (z := fun t => (w t)⁻¹) km wm.inv kB (fun t => by rw [norm_inv, w1, inv_one]) (x := x) (fun t ht hne h1 => nz t ht hne (inv_eq_one.mp h1)) (l := E (-1) - ∑' n : ℕ, g n) (by
      refine t2.congr fun m => ?_
      show ∫ t in a..b, _ = _; congr 1; funext t; congr 1
      show Complex.exp _ = (Complex.exp _)⁻¹^m; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring)
    rw [sub_eq_zero.mp z]; exact sp.hasSum
  have M : HasSum (fun n : ℕ => g (-(n+1 : ℤ))) (-E (-1)) := by
    have t := sm.hasSum.tendsto_sum_nat
    have e : ∀ m : ℕ, ∑ n ∈ Finset.range m, g (-(n+1 : ℤ)) = E (-(m+1 : ℤ)) - E (-1) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, tel]; push_cast; rw [show -((m:ℤ)+1) - 1 = -((m:ℤ)+1+1) by ring]; ring
    simp only [e] at t
    have t2 : Tendsto (fun m : ℕ => E (-(m+1 : ℤ))) atTop (𝓝 (∑' n : ℕ, g (-(n+1 : ℤ)) + E (-1))) := by
      refine (t.add_const (E (-1))).congr fun m => by ring
    have z := RL (k := fun t => k t * w t) (z := w) (B := 2 * B) (km.mul wm) wm (fun t ht => by rw [norm_mul, w1, mul_one]; exact kB t ht) w1 (x := x) nz (l := ∑' n : ℕ, g (-(n+1 : ℤ)) + E (-1)) (by
      refine t2.congr fun m => ?_
      show ∫ t in a..b, _ = _; congr 1; funext t; rw [mul_assoc]; congr 1
      show Complex.exp _ = Complex.exp _ * Complex.exp _^m; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring)
    rw [← eq_neg_iff_add_eq_zero] at z; rw [← z]; exact sm.hasSum
  have G := P.of_nat_of_neg_add_one M
  rw [add_neg_cancel] at G
  have G2 := G.add (hasSum_ite_eq (0:ℤ) (((2 * Real.pi : ℝ) : ℂ) * u x))
  rw [zero_add] at G2
  exact G2.congr_fun fun n => by show _ = (_ - _) + _; ring

/-- **trigonometric series of a smooth function on `[0,1]`** -/
theorem four_rep {h : ℝ → ℝ} (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (K : ℕ) : ∃ c : ℤ → ℂ, (Summable fun n : ℤ => ‖c n‖ * (1 + |(n:ℝ)|)^K) ∧
    ∀ x, 0 ≤ x → x ≤ 1 → HasSum (fun n : ℤ => c n * Complex.exp (Complex.I * ((n * x : ℝ) : ℂ))) (h x : ℂ) := by
  let u : ℝ → ℂ := fun t => ((h t * (stp (t+1) * stp (2-t)) : ℝ) : ℂ)
  have hu : Adm u := by
    refine ⟨Complex.ofRealCLM.contDiff.comp (hh.mul ((stp_smooth.comp (contDiff_id.add contDiff_const)).mul (stp_smooth.comp (contDiff_const.sub contDiff_id)))), fun t ht => ?_⟩
    show ((h t * (stp (t+1) * stp (2-t)) : ℝ) : ℂ) = 0
    rcases ht with ht | ht
    · rw [stp_zero (show t+1 ≤ 0 by linarith)]; simp
    · rw [stp_zero (show 2-t ≤ 0 by linarith)]; simp
  have ux : ∀ x, 0 ≤ x → x ≤ 1 → u x = h x := fun x h0 h1 => by
    show ((h x * (stp (x+1) * stp (2-x)) : ℝ) : ℂ) = _; rw [stp_one (show 1 ≤ x+1 by linarith), stp_one (show 1 ≤ 2-x by linarith)]; simp
  obtain ⟨B, B0, hB⟩ := decay (K+2) hu
  have pp : (0:ℝ) < 2 * Real.pi := by linarith [pi_gtF]
  have key : ∀ j ≤ K, Summable fun n : ℤ => ‖cf u n‖ * (1 + |(n:ℝ)|)^j := fun j hj => by
    refine sum_int2 (B := 2^K * B) (fun n => by positivity) fun n hn => ?_
    have n1 : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ ‖cf u n‖ * (2 * |(n:ℝ)|)^K * (n:ℝ)^2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (sq_nonneg _)
          exact (pow_le_pow_right₀ (by linarith) hj).trans (pow_le_pow_left₀ (by positivity) (by linarith) K)
      _ = 2^K * (|(n:ℝ)|^(K+2) * ‖cf u n‖) := by rw [mul_pow, pow_add, _root_.sq_abs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB n) (by positivity)
  refine ⟨fun n => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * cf u n, ?_, fun x h0 h1 => ?_⟩
  · have := (key K le_rfl).mul_left ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖
    refine this.congr fun n => by rw [norm_mul, mul_assoc]
  · have := (invert hu (by simpa using key 0 (Nat.zero_le _)) h0 h1).mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
    rw [inv_mul_cancel_left₀ (by exact_mod_cast pp.ne'), ux x h0 h1] at this
    refine this.congr_fun fun n => ?_
    rw [mul_assoc]; congr 2; unfold ee; congr 2; push_cast; ring
#print axioms four_rep
end FH.HX
