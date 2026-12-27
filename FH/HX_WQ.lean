/-
FH.HX_WQ: the estimate (B28) with the distances to half-integers: integrals over ordered times of `∏ (q/g_i)^{1/2}_{≥1}` and `∏ (q/dist(t_i, ½ℤ))^{1/2}_{≥1}`. No axioms, no `sorry`.
-/
import FH.HX_WN
import FH.GR_15
import FH.BR_C9
import FH.BR_Dom
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import FH.HX_WM.Analysis.SpecialFunctions.Sqrt
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX.Ex
open FH FHG FHGR FH.HX.Sh
/-- the integral of a nonnegative derivative -/
theorem ftc {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x) (h0 : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Set.Ioo a b, er (f x) = er (F b - F a) := by
  have hi : IntegrableOn f (Set.Ioc a b) := intervalIntegral.integrableOn_deriv_right_of_nonneg hc (fun x hx => (hd x hx).hasDerivWithinAt) h0
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hi)
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at h1
  rw [← h1, er, ofReal_integral_eq_lintegral_ofReal (hi.mono_set Set.Ioo_subset_Ioc_self)]
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h0)
/-- `(q/g)^{1/2}_{≥1}` -/
def ph (q g : ℝ) : ℝ := Real.exp (logp (q / g) / 2)
theorem ph_one (q g) : 1 ≤ ph q g := Real.one_le_exp (by have := logp_nn (q / g); positivity)
theorem ph_pos (q g) : 0 < ph q g := Real.exp_pos _
theorem ph_meas (q : ℝ) : Measurable (ph q) := by
  unfold ph logp
  exact Real.measurable_exp.comp ((measurable_const.max (Real.measurable_log.comp (measurable_const.div measurable_id))).div_const 2)
theorem ph_le {q g : ℝ} (hq : 0 < q) (hg : 0 < g) : ph q g ≤ 1 + Real.sqrt q * (Real.sqrt g)⁻¹ := by
  have h0 : 0 ≤ Real.sqrt q * (Real.sqrt g)⁻¹ := by positivity
  unfold ph logp
  rcases le_total (Real.log (q / g)) 0 with h | h
  · rw [max_eq_left h]; simp [h0]
  · rw [max_eq_right h, Real.exp_half, Real.exp_log (by positivity), Real.sqrt_div hq.le, div_eq_mul_inv]; linarith
theorem ph_far {q g : ℝ} (hq : 0 < q) (hg : q ≤ g) : ph q g = 1 := by
  unfold ph logp
  rw [max_eq_left (Real.log_nonpos (by have := hq.trans_le hg; positivity) (by rw [div_le_one (hq.trans_le hg)]; exact hg))]; simp
/-- `∫_a^{a+w} (t-a)^{-1/2} dt = 2 w^{1/2}` and its mirror image -/
theorem sq_int (a : ℝ) {w : ℝ} (hw : 0 ≤ w) : ∫⁻ x in Set.Ioo a (a + w), er ((Real.sqrt (x - a))⁻¹) = er (2 * Real.sqrt w) := by
  have := ftc (F := fun x => 2 * Real.sqrt (x - a)) (f := fun x => (Real.sqrt (x - a))⁻¹) (a := a) (b := a + w) (by linarith) (by fun_prop) (fun x hx => by
    have h1 : 0 < x - a := sub_pos.2 hx.1
    have h2 := HasDerivAt.sqrt ((hasDerivAt_id x).sub_const a) h1.ne'
    have h3 := h2.const_mul 2
    convert h3 using 1; simp only [id]; field_simp) fun x _ => by positivity
  rw [this]; simp
theorem sq_int' (a : ℝ) {w : ℝ} (hw : 0 ≤ w) : ∫⁻ x in Set.Ioo (a - w) a, er ((Real.sqrt (a - x))⁻¹) = er (2 * Real.sqrt w) := by
  have := ftc (F := fun x => -(2 * Real.sqrt (a - x))) (f := fun x => (Real.sqrt (a - x))⁻¹) (a := a - w) (b := a) (by linarith) (by fun_prop) (fun x hx => by
    have h1 : 0 < a - x := sub_pos.2 hx.2
    have h2 := HasDerivAt.sqrt ((hasDerivAt_id x).const_sub a) h1.ne'
    have h3 := (h2.const_mul 2).neg
    convert h3 using 1; simp only [id]; field_simp) fun x _ => by positivity
  rw [this]; simp
/-- **the one-gap integral of (B28)** -/
theorem kap {q l a b : ℝ} (hq : 0 < q) (hl : 0 < l) (hab : a < b) : ∫⁻ x in Set.Ioo a b, er (Real.exp (-(l * (x - a)))) * er (ph q (x - a)) ≤ er (1 / l + 2 * q) := by
  have h1 : ∀ x ∈ Set.Ioo a b, er (Real.exp (-(l * (x - a)))) * er (ph q (x - a)) ≤ er (Real.exp (-(l * (x - a)))) + (Set.Ioo a (a + q)).indicator (fun x => er (Real.sqrt q) * er ((Real.sqrt (x - a))⁻¹)) x := fun x hx => by
    have g0 : 0 < x - a := sub_pos.2 hx.1
    have e1 : Real.exp (-(l * (x - a))) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_pos hl g0; linarith)
    by_cases h : x < a + q
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioo a (a + q) from ⟨hx.1, h⟩), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := mul_le_mul_of_nonneg_left (ph_le hq g0) (Real.exp_pos (-(l * (x - a)))).le
      have h3 : Real.exp (-(l * (x - a))) * (Real.sqrt q * (Real.sqrt (x - a))⁻¹) ≤ 1 * (Real.sqrt q * (Real.sqrt (x - a))⁻¹) := mul_le_mul_of_nonneg_right e1 (by positivity)
      linarith
    · rw [ph_far hq (by linarith)]; simp
  refine (setLIntegral_mono' measurableSet_Ioo h1).trans ?_
  have m1 : Measurable fun x : ℝ => er (Real.exp (-(l * (x - a)))) := by fun_prop
  rw [lintegral_add_left m1]
  have i1 : ∫⁻ x in Set.Ioo a b, er (Real.exp (-(l * (x - a)))) ≤ er (1 / l) := by
    have := ftc (F := fun x => -(1 / l) * Real.exp (-(l * (x - a)))) (f := fun x => Real.exp (-(l * (x - a)))) hab.le (by fun_prop) (fun x _ => by
      have h2 := (((hasDerivAt_id x).sub_const a).const_mul l).neg.exp.const_mul (-(1 / l))
      convert h2 using 1; simp only [id, Pi.neg_apply]; field_simp) fun x _ => (Real.exp_pos _).le
    rw [this]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
    have : 0 ≤ 1 / l * Real.exp (-(l * (b - a))) := by positivity
    linarith
  have i2 : ∫⁻ x in Set.Ioo a b, (Set.Ioo a (a + q)).indicator (fun x => er (Real.sqrt q) * er ((Real.sqrt (x - a))⁻¹)) x ≤ er (2 * q) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sq_int a hq.le, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have := Real.mul_self_sqrt hq.le; nlinarith
  have e : er (1 / l + 2 * q) = er (1 / l) + er (2 * q) := ENNReal.ofReal_add (by positivity) (by positivity)
  rw [e]; exact add_le_add i1 i2
/-! ## ordered times -/
/-- the integrand of `G₁`, first gap counted from `a` -/
def Gg (q a : ℝ) {n : ℕ} (ts : Fin n → ℝ) : ℝ≥0∞ := er (Real.exp (gs (fun g => logp (q / g)) (a :: List.ofFn ts) / 2))
theorem Gg_succ (q a : ℝ) {n : ℕ} (ts : Fin (n + 1) → ℝ) : Gg q a ts = er (ph q (ts 0 - a)) * Gg q (ts 0) (Fin.tail ts) := by
  unfold Gg ph
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, List.ofFn_succ, gs_cons (a := a)]
  congr 2; simp only [nx]; rw [add_div]; rfl
theorem Gg_def (q a : ℝ) {n : ℕ} (ts : Fin n → ℝ) : Gg q a ts = er (Real.exp (gs (fun g => logp (q / g)) (a :: List.ofFn ts) / 2)) := rfl
theorem Gg_zero (q a : ℝ) (ts : Fin 0 → ℝ) : Gg q a ts = 1 := by simp [Gg, gs]
attribute [irreducible] Gg
theorem Gg_meas (q : ℝ) (n : ℕ) : Measurable fun p : ℝ × (Fin n → ℝ) => Gg q p.1 p.2 := by
  induction n with
  | zero => simp only [Gg_zero]; exact measurable_const
  | succ n ih =>
    simp only [Gg_succ]
    have t0 : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => p.2 0 := (measurable_pi_apply 0).comp measurable_snd
    have h1 : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => er (ph q (p.2 0 - p.1)) := ENNReal.measurable_ofReal.comp ((ph_meas q).comp (t0.sub measurable_fst))
    have h2 : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => (p.2 0, Fin.tail p.2) := t0.prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    have h3 : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => Gg q (p.2 0) (Fin.tail p.2) := ih.comp h2
    exact h1.mul h3
theorem cons_int {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) : ∫⁻ ts, f ts = ∫⁻ x, ∫⁻ r : Fin n → ℝ, f (Fin.cons x r) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  rw [← mp.lintegral_comp hf, Measure.volume_eq_prod]
  refine (lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin n → ℝ))) (fun z => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z)) (hf.comp mp.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun x => lintegral_congr fun r => congrArg f ?_
  exact Fin.insertNth_zero (α := fun _ : Fin (n + 1) => ℝ) x r
/-- **(B28)** for ordered times in `(a,b)` -/
theorem Gint {q l : ℝ} (hq : 0 < q) (hl : 0 < l) (b : ℝ) (n : ℕ) : ∀ a : ℝ, a < b → ∫⁻ ts in Sx a b n, Gg q a ts ≤ er (Real.exp (l * (b - a))) * er (1 / l + 2 * q) ^ n := by
  induction n with
  | zero =>
    intro a hab
    refine (setLIntegral_le_lintegral _ _).trans ?_
    simp only [Gg_zero, lintegral_const, pow_zero, mul_one, one_mul]
    rw [volume_pi, Measure.pi_of_empty]; simp only [measure_univ]
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by have := sub_pos.2 hab; positivity))
  | succ n ih =>
    intro a hab
    have mG : Measurable fun ts : Fin (n + 1) → ℝ => Gg q a ts := by
      have h0 : Measurable fun ts : Fin (n + 1) → ℝ => (a, ts) := measurable_const.prodMk measurable_id
      exact (Gg_meas q (n + 1)).comp h0
    rw [← lintegral_indicator (Sx_meas _ _ _), cons_int _ (mG.indicator (Sx_meas _ _ _))]
    have h1 : ∀ x (r : Fin n → ℝ), (Sx a b (n + 1)).indicator (fun ts => Gg q a ts) (Fin.cons x r) ≤ (Set.Ioo a b).indicator (fun x => er (ph q (x - a)) * (Sx x b n).indicator (fun r => Gg q x r) r) x := fun x r => by
      by_cases h : (Fin.cons x r : Fin (n + 1) → ℝ) ∈ Sx a b (n + 1)
      · have hx : x ∈ Set.Ioo a b := by have := h.2 0; simpa using this
        have hr : r ∈ Sx x b n := ⟨fun i j hij => by have := h.1 (Fin.succ_lt_succ_iff.2 hij); simpa using this, fun i => ⟨by have := h.1 (Fin.succ_pos i); simpa using this, by have := (h.2 i.succ).2; simpa using this⟩⟩
        rw [Set.indicator_of_mem h, Set.indicator_of_mem hx, Set.indicator_of_mem hr, Gg_succ]
        simp
      · rw [Set.indicator_of_notMem h]; exact zero_le _
    refine (lintegral_mono fun x => lintegral_mono fun r => h1 x r).trans ?_
    have h2 : ∀ x, ∫⁻ r : Fin n → ℝ, (Set.Ioo a b).indicator (fun x => er (ph q (x - a)) * (Sx x b n).indicator (fun r => Gg q x r) r) x ≤ (Set.Ioo a b).indicator (fun x => er (Real.exp (l * (b - a))) * er (1 / l + 2 * q) ^ n * (er (Real.exp (-(l * (x - a)))) * er (ph q (x - a)))) x := fun x => by
      by_cases hx : x ∈ Set.Ioo a b
      · simp only [Set.indicator_of_mem hx]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (Sx_meas _ _ _)]
        refine (mul_le_mul_left' (ih x hx.2) _).trans (le_of_eq ?_)
        rw [show l * (b - x) = l * (b - a) + -(l * (x - a)) by ring, Real.exp_add, show er (Real.exp (l * (b - a)) * Real.exp (-(l * (x - a)))) = er (Real.exp (l * (b - a))) * er (Real.exp (-(l * (x - a)))) from ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
      · simp only [Set.indicator_of_notMem hx, lintegral_zero, le_refl]
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)), pow_succ, ← mul_assoc]
    exact mul_le_mul_left' (kap hq hl hab) _
/-- the integrand of `G₂` -/
def ps (q t : ℝ) : ℝ≥0∞ := er (ph q (FHGR.dh t))
theorem dh_meas : Measurable FHGR.dh := by
  have : Measurable fun v : ℝ => ((round (2 * v) : ℤ) : ℝ) := by
    simp only [round_eq]
    have fl : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun z => by rw [Int.preimage_floor_singleton]; exact measurableSet_Ico
    exact (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp (fl.comp (by fun_prop))
  unfold FHGR.dh; exact continuous_abs.measurable.comp (measurable_id.sub (this.div_const 2))
theorem ps_meas (q : ℝ) : Measurable (ps q) := ENNReal.measurable_ofReal.comp ((ph_meas q).comp dh_meas)
theorem Cint (q a b : ℝ) : ∀ n : ℕ, ∫⁻ ts in Cb a b (Fin n), ∏ i, ps q (ts i) = (∫⁻ t in Set.Ioo a b, ps q t) ^ n
  | 0 => by
    have : Cb a b (Fin 0) = Set.univ := by ext; simp [Cb]
    rw [this, Measure.restrict_univ]; simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, pow_zero, one_mul]
    rw [volume_pi, Measure.pi_of_empty]; simp
  | n + 1 => by
    have m : ∀ n, Measurable fun ts : Fin n → ℝ => ∏ i, ps q (ts i) := fun n => Finset.measurable_prod _ fun i _ => (ps_meas q).comp (measurable_pi_apply i)
    rw [← lintegral_indicator (Cb_meas _ _ _), cons_int _ ((m _).indicator (Cb_meas _ _ _))]
    have h1 : ∀ x (r : Fin n → ℝ), (Cb a b (Fin (n + 1))).indicator (fun ts => ∏ i, ps q (ts i)) (Fin.cons x r) = (Set.Ioo a b).indicator (ps q) x * (Cb a b (Fin n)).indicator (fun r => ∏ i, ps q (r i)) r := fun x r => by
      have c : (Fin.cons x r : Fin (n + 1) → ℝ) ∈ Cb a b (Fin (n + 1)) ↔ x ∈ Set.Ioo a b ∧ r ∈ Cb a b (Fin n) := by simp [Cb, Fin.forall_fin_succ]
      by_cases hx : x ∈ Set.Ioo a b <;> by_cases hr : r ∈ Cb a b (Fin n)
      · rw [Set.indicator_of_mem (c.2 ⟨hx, hr⟩), Set.indicator_of_mem hx, Set.indicator_of_mem hr, Fin.prod_univ_succ]; simp
      all_goals rw [Set.indicator_of_notMem fun h => by have := c.1 h; tauto]; simp [hx, hr]
    simp only [h1]
    simp only [lintegral_const_mul _ ((m n).indicator (Cb_meas _ _ _))]
    rw [lintegral_mul_const _ ((ps_meas q).indicator measurableSet_Ioo), lintegral_indicator measurableSet_Ioo, lintegral_indicator (Cb_meas _ _ _), Cint q a b n, pow_succ, mul_comm]
theorem Sint (q a b : ℝ) (n : ℕ) : ∫⁻ ts in Sx a b n, ∏ i, ps q (ts i) = (∫⁻ t in Set.Ioo a b, ps q t) ^ n / n.factorial := by
  have h := ord (E := Unit) (fun M => (M.map fun x => ps q x.1).prod) (fun n ev => by
    have : (fun ts : Fin n → ℝ => ((ms ts ev).map fun x => ps q x.1).prod) = fun ts => ∏ i, ps q (ts i) := by
      funext ts; unfold ms; rw [Multiset.map_map]; rfl
    rw [this]; exact Finset.measurable_prod _ fun i _ => (ps_meas q).comp (measurable_pi_apply i)) a b n
  have e : ∀ (ts : Fin n → ℝ) (ev : Fin n → Unit), ((ms ts ev).map fun x => ps q x.1).prod = ∏ i, ps q (ts i) := fun ts ev => by unfold ms; rw [Multiset.map_map]; rfl
  simp only [e] at h
  rw [tsum_eq_single (fun _ => ()) fun ev h => absurd (Subsingleton.elim _ _) h, tsum_eq_single (fun _ => ()) fun ev h => absurd (Subsingleton.elim _ _) h, Cint] at h
  rw [h, mul_comm, ENNReal.mul_div_cancel_right (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)]
/-- one half-integer -/
theorem ps_one {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (c : ℝ) : ∫⁻ t in Set.Icc (c - 1 / 4) (c + 1 / 4), er (ph q |t - c|) ≤ er 4 := by
  have hs : Real.sqrt q ≤ 1 := by rw [Real.sqrt_le_left zero_le_one]; simpa using hq1
  have hw : Real.sqrt (1 / 4) = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : ∀ t, t ≠ c → (Set.Icc (c - 1 / 4) (c + 1 / 4)).indicator (fun t => er (ph q |t - c|)) t ≤ (Set.Icc (c - 1 / 4) (c + 1 / 4)).indicator (fun _ => 1) t +
      ((Set.Ioo c (c + 1 / 4 + 1 / 4)).indicator (fun t => er ((Real.sqrt (t - c))⁻¹)) t + (Set.Ioo (c - (1 / 4 + 1 / 4)) c).indicator (fun t => er ((Real.sqrt (c - t))⁻¹)) t) := fun t ht => by
    by_cases h : t ∈ Set.Icc (c - 1 / 4) (c + 1 / 4)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      have hp : 0 < |t - c| := abs_pos.2 (sub_ne_zero.2 ht)
      have h2 : er (ph q |t - c|) ≤ 1 + er ((Real.sqrt |t - c|)⁻¹) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((ph_le hq hp).trans ?_)
        have : Real.sqrt q * (Real.sqrt |t - c|)⁻¹ ≤ 1 * (Real.sqrt |t - c|)⁻¹ := mul_le_mul_of_nonneg_right hs (by positivity)
        linarith
      refine h2.trans (add_le_add_left ?_ _)
      rcases lt_or_gt_of_ne ht with h3 | h3
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioo (c - (1 / 4 + 1 / 4)) c from ⟨by linarith [h.1], h3⟩), abs_sub_comm, abs_of_pos (sub_pos.2 h3)]; exact le_add_self
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioo c (c + 1 / 4 + 1 / 4) from ⟨h3, by linarith [h.2]⟩), abs_of_pos (sub_pos.2 h3)]; exact le_self_add
    · rw [Set.indicator_of_notMem h]; exact zero_le _
  rw [← lintegral_indicator measurableSet_Icc]
  have ae : ∀ᵐ t : ℝ, t ≠ c := by rw [ae_iff]; simp
  refine (lintegral_mono_ae (ae.mono h1)).trans ?_
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc), lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioo), lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
    add_assoc c, sq_int c (by norm_num), sq_int' c (by norm_num)]
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : Real.sqrt (1 / 4 + 1 / 4) ≤ 3 / 4 - 1 / 100 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith
/-- the integral of `G₂` over a window -/
theorem ps_int {q a b : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hab : 1 ≤ b - a) : ∫⁻ t in Set.Ioo a b, ps q t ≤ er (24 * (b - a)) := by
  let J : Finset ℤ := Finset.Icc (⌊2 * a⌋) (⌈2 * b⌉)
  have h1 : ∀ t ∈ Set.Ioo a b, ps q t ≤ ∑ j ∈ J, (Set.Icc ((j : ℝ) / 2 - 1 / 4) ((j : ℝ) / 2 + 1 / 4)).indicator (fun t => er (ph q |t - (j : ℝ) / 2|)) t := fun t ht => by
    have r := abs_le.1 (abs_sub_round (2 * t))
    have hj : round (2 * t) ∈ J := by
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩
      · have : (⌊2 * a⌋ : ℝ) - 1 < round (2 * t) := by linarith [Int.floor_le (2 * a), ht.1]
        have : ⌊2 * a⌋ - 1 < round (2 * t) := by exact_mod_cast this
        omega
      · have : (round (2 * t) : ℝ) < ⌈2 * b⌉ + 1 := by linarith [Int.le_ceil (2 * b), ht.2]
        have : round (2 * t) < ⌈2 * b⌉ + 1 := by exact_mod_cast this
        omega
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j : ℤ => (Set.Icc ((j : ℝ) / 2 - 1 / 4) ((j : ℝ) / 2 + 1 / 4)).indicator (fun t => er (ph q |t - (j : ℝ) / 2|)) t) (fun _ _ => zero_le _) hj)
    beta_reduce
    have ht' : t ∈ Set.Icc ((round (2 * t) : ℝ) / 2 - 1 / 4) ((round (2 * t) : ℝ) / 2 + 1 / 4) := ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_mem ht']; rfl
  refine (setLIntegral_mono' measurableSet_Ioo h1).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  have mj : ∀ j : ℤ, Measurable ((Set.Icc ((j : ℝ) / 2 - 1 / 4) ((j : ℝ) / 2 + 1 / 4)).indicator fun t => er (ph q |t - (j : ℝ) / 2|)) := fun j =>
    Measurable.indicator (ENNReal.measurable_ofReal.comp ((ph_meas q).comp (continuous_abs.measurable.comp (measurable_id.sub_const _)))) measurableSet_Icc
  rw [lintegral_finset_sum _ fun j _ => mj j]
  refine (Finset.sum_le_sum (g := fun _ => er 4) fun j _ => by rw [lintegral_indicator measurableSet_Icc]; exact ps_one hq hq1 _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (J.card : ℝ) ≤ 6 * (b - a) := by
    rw [Int.card_Icc]
    have h0 : 0 ≤ ⌈2 * b⌉ + 1 - ⌊2 * a⌋ := by
      have : (⌊2 * a⌋ : ℝ) ≤ ⌈2 * b⌉ + 1 := by linarith [Int.floor_le (2 * a), Int.le_ceil (2 * b)]
      have : ⌊2 * a⌋ ≤ ⌈2 * b⌉ + 1 := by exact_mod_cast this
      omega
    have : (((⌈2 * b⌉ + 1 - ⌊2 * a⌋).toNat : ℤ) : ℝ) = ((⌈2 * b⌉ + 1 - ⌊2 * a⌋ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h0]
    rw [← Int.cast_natCast, this]; push_cast
    linarith [Int.ceil_lt_add_one (2 * b), Int.lt_floor_add_one (2 * a)]
  linarith
/-- the functional of Lemma G.15 on ordered times: pins only add terms -/
theorem Xo_le {q : ℝ} (hq : 0 < q) {n : ℕ} {ts : Fin n → ℝ} (ev : Fin n → FreeEvent) (h : StrictMono ts) :
    Xo q ⟨n, ts, ev⟩ ≤ n + gs (fun g => logp (q / g)) (List.ofFn ts) + ∑ i, logp (q / FHGR.dh (ts i)) := by
  have srt : ((List.finRange n).map ts).Pairwise (· < ·) := List.pairwise_map.2 ((List.pairwise_lt_finRange n).imp fun h' => h h')
  have srt' : (((List.finRange n).filter fun i => ismove (ev i)).map ts).Pairwise (· < ·) := List.pairwise_map.2 (((List.pairwise_lt_finRange n).filter _).imp fun h' => h h')
  have a1 := sub_le (g := fun x => logp (q / FHGR.dh x)) (t := ts) (fun i => ismove (ev i)) (f := fun g => logp (q / g)) (fun _ => logp_nn _) (fun x y hx hy => logp_anti hq.le hx hy) _ srt
  have a2 := Ws_sum (f := fun g => logp (q / g)) (g := fun x => logp (q / FHGR.dh x)) (t := ts) (fun _ => logp_nn _) (fun _ => logp_nn _) ({()} : Finset Unit) (fun _ i => ismove (ev i)) (N := 1) (List.finRange n) fun a _ => by
    have := Finset.card_filter_le ({()} : Finset Unit) fun _ => ismove (ev a) = true
    simp only [Finset.card_singleton] at this; exact_mod_cast this
  rw [Finset.sum_singleton, one_mul, Ws_true] at a2
  have a3 : (((List.finRange n).map ts).map fun x => logp (q / FHGR.dh x)).sum = ∑ i, logp (q / FHGR.dh (ts i)) := by
    rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; rfl
  have a4 : (List.finRange n).map ts = List.ofFn ts := (List.ofFn_eq_map).symm
  rw [a3, a4, List.length_ofFn] at a2
  unfold Xo Gs; dsimp only
  rw [gaps_sorted srt' fun g => logp (q / g)]
  exact a1.trans a2
theorem Xo_int {q l a b : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hl : 0 < l) (hab : 1 ≤ b - a) {n : ℕ} (ev : Fin n → FreeEvent) :
    ∫⁻ ts in Sx a b n, er (Real.exp (1 / 4 * Xo q ⟨n, ts, ev⟩)) ≤ er 2 ^ n * (er (Real.exp (l * (b - a))) * er (1 / l + 2 * q) ^ n + er (24 * (b - a)) ^ n / n.factorial) := by
  have h1 : ∀ ts ∈ Sx a b n, er (Real.exp (1 / 4 * Xo q ⟨n, ts, ev⟩)) ≤ er 2 ^ n * (Gg q a ts + ∏ i, ps q (ts i)) := fun ts hts => by
    have x := Xo_le hq ev hts.1
    set A := gs (fun g => logp (q / g)) (List.ofFn ts)
    set B := ∑ i, logp (q / FHGR.dh (ts i))
    have e1 : ∏ i, ps q (ts i) = er (Real.exp (B / 2)) := by
      unfold ps ph; rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, ← Finset.sum_div]
    have e2 : er (Real.exp (A / 2)) ≤ Gg q a ts := by
      rw [Gg_def, gs_cons]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have : 0 ≤ nx (fun g => logp (q / g)) a (List.ofFn ts) := by
        cases List.ofFn ts <;> simp only [nx] <;> first | exact le_rfl | exact logp_nn _
      linarith
    have e3 : Real.exp ((n : ℝ) / 4) ≤ 2 ^ n := by
      rw [show (n : ℝ) / 4 = 1 / 4 * n by ring, Real.exp_mul, Real.rpow_natCast]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ n
      have : Real.exp (1 / 4) ^ 4 ≤ 4 := by rw [← Real.exp_nat_mul]; norm_num; exact BR.exp_one_le
      by_contra h; push_neg at h
      have := pow_lt_pow_left₀ h (by norm_num) (show 4 ≠ 0 by norm_num); norm_num at this; linarith
    rw [e1]
    refine le_trans ?_ (mul_le_mul_left' (add_le_add_right e2 _) _)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, er, er, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (1 / 4 * Xo q ⟨n, ts, ev⟩) ≤ Real.exp ((n : ℝ) / 4 + (A + B) / 4) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp ((n : ℝ) / 4) * Real.exp ((A + B) / 4) := Real.exp_add _ _
      _ ≤ 2 ^ n * (Real.exp (A / 2) + Real.exp (B / 2)) := by
        refine mul_le_mul e3 ?_ (Real.exp_pos _).le (by positivity)
        have pA := Real.exp_pos (A / 2); have pB := Real.exp_pos (B / 2)
        rcases le_total A B with h | h
        · have := Real.exp_le_exp.2 (show (A + B) / 4 ≤ B / 2 by linarith); linarith
        · have := Real.exp_le_exp.2 (show (A + B) / 4 ≤ A / 2 by linarith); linarith
  refine (setLIntegral_mono' (Sx_meas _ _ _) h1).trans ?_
  have mp : Measurable fun ts : Fin n → ℝ => ∏ i, ps q (ts i) := Finset.measurable_prod _ fun i _ => (ps_meas q).comp (measurable_pi_apply i)
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), lintegral_add_right _ mp, Sint]
  exact mul_le_mul_left' (add_le_add (Gint hq hl b n a (by linarith)) (ENNReal.div_le_div_right (pow_le_pow_left₀ (zero_le _) (ps_int hq hq1 hab) n) _)) _
end FH.HX.Ex
#print axioms FH.HX.Ex.Xo_int
#print axioms FH.HX.Ex.Gint
#print axioms FH.HX.Ex.Sint
#print axioms FH.HX.Ex.ps_int
