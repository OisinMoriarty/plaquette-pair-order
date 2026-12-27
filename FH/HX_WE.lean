/-
FH.HX_WE: clauses of `FHE.Sob` proved outright: `smW` (smooth functions are in `H¹`), `uniq` (weak gradients are unique), `dens` (density of smooth functions),
`trace` (tile densities are in `H^{-1/2}`). No axioms, no `sorry`.
-/
import FH.HX_WD
import FH.HX_WM.Analysis.Calculus.LineDeriv.IntegrationByParts
open MeasureTheory Filter Topology
open scoped ENNReal Interval
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE

lemma test_out {U : Set V} {η : V → ℝ} (h : Test U η) {x : V} (hx : x ∉ U) : η x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (h.2.2 h')
lemma test_grad_out {U : Set V} {η : V → ℝ} (h : Test U η) {x : V} (hx : x ∉ U) (i : Fin 3) : grad η x i = 0 := by
  have : fderiv ℝ η x = 0 := by
    have h1 : x ∉ tsupport (fderiv ℝ η) := fun h' => hx (h.2.2 (tsupport_fderiv_subset ℝ h'))
    exact image_eq_zero_of_notMem_tsupport h1
  unfold grad; rw [this]; rfl
lemma test_grad_cs {U : Set V} {η : V → ℝ} (h : Test U η) (i : Fin 3) : HasCompactSupport fun x => grad η x i :=
  (h.2.1.fderiv ℝ).comp_left (g := fun L : V →L[ℝ] ℝ => L (Pi.single i 1)) rfl
/-- integration by parts against a test function; `U` arbitrary -/
lemma ibp {U : Set V} {f η : V → ℝ} (hf : Smooth f) (h : Test U η) (i : Fin 3) : ∫ x in U, f x * grad η x i = - ∫ x in U, grad f x i * η x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [test_grad_out h hx, mul_zero], setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [test_out h hx, mul_zero] ]
  have c1 := hf.continuous; have c2 := h.1.continuous; have c3 := grad_cont hf i; have c4 := grad_cont h.1 i
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ((c3.mul c2).integrable_of_hasCompactSupport h.2.1.mul_left) ((c1.mul c4).integrable_of_hasCompactSupport (test_grad_cs h i).mul_left)
    ((c1.mul c2).integrable_of_hasCompactSupport h.2.1.mul_left) (hf.differentiable (by simp)) (h.1.differentiable (by simp))
/-- clause `smW` -/
theorem sob_smW (f : V → ℝ) (hf : Smooth f) : W12 Q f (grad f) := ⟨L2s_cont hf.continuous, L2v_cont (grad_cont' hf), fun η hη i => ibp hf hη i⟩

/-- the cube shrunk by `d` -/
def Qd (d : ℝ) : Set V := {x | ∀ i, d < x i ∧ x i < 1 - d}
lemma Qd_ball {d r : ℝ} (hr : r ≤ d) {x : V} (hx : x ∈ Qd d) : Metric.closedBall x r ⊆ Q := fun y hy i => by
  have := (norm_le_pi_norm (y - x) i).trans (by simpa [dist_eq_norm] using hy)
  rw [Real.norm_eq_abs, abs_le] at this
  have h := hx i; simp only [Pi.sub_apply] at this
  constructor <;> linarith [this.1, this.2]
lemma Qd_meas (d) : MeasurableSet (Qd d) := by
  unfold Qd; simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)
lemma Qd_sub {d : ℝ} (hd : 0 ≤ d) : Qd d ⊆ Q := fun x hx i => ⟨hd.trans_lt (hx i).1, by linarith [(hx i).2]⟩
lemma Qd_cover : Q ⊆ ⋃ n : ℕ, Qd (1 / (n + 1)) := fun x hx => by
  have h1 : ∀ i, ∃ N : ℕ, ∀ n ≥ N, (1:ℝ) / (n + 1) < x i ∧ x i < 1 - 1 / (n + 1) := fun i => by
    have t : Tendsto (fun n : ℕ => (1:ℝ) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have a := t.eventually (gt_mem_nhds (hx i).1)
    have b := t.eventually (gt_mem_nhds (by linarith [(hx i).2] : (0:ℝ) < 1 - x i))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (a.and b)
    exact ⟨N, fun n hn => ⟨(hN n hn).1, by linarith [(hN n hn).2]⟩⟩
  choose N hN using h1
  exact Set.mem_iUnion.2 ⟨Finset.univ.sup N, fun i => hN i _ (Finset.le_sup (Finset.mem_univ i))⟩
lemma Q_ball : Q ⊆ Metric.closedBall 0 1 := fun x hx => by
  rw [mem_closedBall_zero_iff]; refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hx i).1, (hx i).2]
lemma indM {u : V → ℝ} (h : L2s Q u) : Measurable (Q.indicator u) := h.1.indicator meas_Q
lemma ind_N2 {u : V → ℝ} (h : L2s Q u) : N2 Set.univ (Q.indicator u) < ⊤ := by
  refine lt_of_eq_of_lt ?_ h.2
  unfold N2; rw [Measure.restrict_univ, ← lintegral_indicator meas_Q]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Q <;> simp [hx, er]
/-- fundamental lemma on `Q` -/
lemma fund {g : V → ℝ} (hg : L2s Q g) (h : ∀ η, Test Q η → ∫ x in Q, g x * η x = 0) : ∀ᵐ x ∂volume.restrict Q, g x = 0 := by
  set w := Q.indicator g with hw
  have key : ∀ d > 0, N2 (Qd d) w = 0 := fun d hd => by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (zero_le _)
    have fin : volume (Qd d) ≠ ⊤ := ((measure_mono (Qd_sub hd.le)).trans_lt volQ_lt).ne
    obtain ⟨r₀, hr₀, H⟩ := mo_conv (indM hg) (ind_N2 hg) (Qd_meas d) fin hε.ne'
    obtain ⟨ψ, K⟩ := Kr.ex (lt_min hr₀ hd)
    refine le_trans (le_of_eq ?_) ((H _ (min_le_left _ _) ψ K).trans (by rw [zero_add]))
    refine setLIntegral_congr_fun (Qd_meas d) fun x hx => ?_
    have z : mo ψ w x = 0 := by
      have := h _ (K.refl_test x (Qd_ball (min_le_right r₀ d) hx))
      rw [← integral_indicator meas_Q] at this
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) this
      by_cases ht : t ∈ Q <;> simp [hw, ht]
    show er (w x ^ 2) = er ((mo ψ w x - w x) ^ 2)
    rw [z]; ring_nf
  have k2 : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Qd (1 / (n + 1))), g x = 0 := fun n => by
    have h1 := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp ((indM hg).pow_const 2))).1 (key (1 / (n + 1)) (by positivity))
    filter_upwards [h1, ae_restrict_mem (Qd_meas _)] with x hx hm
    have hq := Qd_sub (by positivity) hm
    have h2 : er (w x ^ 2) = 0 := hx
    rw [hw, Set.indicator_of_mem hq] at h2
    have := ENNReal.ofReal_eq_zero.1 h2
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  exact ae_restrict_of_ae_restrict_of_subset Qd_cover ((ae_restrict_iUnion_iff _ _).2 k2)
/-- clause `uniq` -/
theorem sob_uniq (u : V → ℝ) (p p' : V → V) (h : W12 Q u p) (h' : W12 Q u p') : ∀ᵐ x ∂volume.restrict Q, p x = p' x := by
  have key : ∀ i, ∀ᵐ x ∂volume.restrict Q, p x i - p' x i = 0 := fun i => by
    refine fund ((h.gr.sub h'.gr).comp i) fun η hη => ?_
    have g2 := L2s_cont hη.1.continuous
    have a := h.weak η hη i; rw [h'.weak η hη i] at a
    simp only [sub_mul]
    rw [integral_sub ((h.gr.comp i).mul g2) ((h'.gr.comp i).mul g2)]; linarith
  filter_upwards [ae_all_iff.2 key] with x hx
  funext i; linarith [hx i]

/-! ## density -/
lemma dl_Q {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) {x : V} (hx : x ∈ Q) : dl t x ∈ Qd ((1 - t) / 2) := fun i => by
  unfold dl; have := hx i; constructor <;> nlinarith
lemma approx {w : V → ℝ} (hw : Measurable w) (h2 : N2 Set.univ w < ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ t₀ < 1, 0 < t₀ ∧ ∀ t, t₀ ≤ t → t < 1 → ∃ r₀ > 0, ∀ r ≤ r₀, ∀ ψ, Kr ψ r → ∀ s, t ≤ s → s ≤ 1 →
    N2 Q (fun x => s * mo ψ w (dl t x) - w x) ≤ ε := by
  have h9 : ε / 30 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  obtain ⟨t₁, a1, a2, a3⟩ := dl_conv hw h2 meas_Q Q_ball h9
  obtain ⟨δ, hδ, hδ2⟩ := small_split h9 h2.ne
  refine ⟨max (max t₁ (1/2)) (1 - δ), max_lt (max_lt a1 (by norm_num)) (by linarith), lt_max_of_lt_left (lt_max_of_lt_left a2), fun t ht ht1 => ?_⟩
  have b1 : t₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have b2 : 1/2 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have b3 : 1 - δ ≤ t := (le_max_right _ _).trans ht
  have t0 : 0 < t := by linarith
  obtain ⟨r₀, hr₀, H⟩ := mo_conv hw h2 meas_Q volQ_lt.ne h9
  refine ⟨r₀, hr₀, fun r hr ψ K s hs hs1 => ?_⟩
  have s0 : 0 ≤ s := by linarith
  have mm : Measurable (mo ψ w) := (mo_smooth K (locI hw h2)).continuous.measurable
  have m1 : Measurable fun x => s * (mo ψ w (dl t x) - w (dl t x)) := ((mm.comp (dl_meas t)).sub (hw.comp (dl_meas t))).const_mul s
  have m2 : Measurable fun x => s * (w (dl t x) - w x) := ((hw.comp (dl_meas t)).sub hw).const_mul s
  have scale : ∀ F : V → ℝ, N2 Q (fun x => s * F x) ≤ N2 Q F := fun F => lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ s0 hs1))
  refine (N2_three m1 m2 (c := fun x => (s - 1) * w x) (fun x => by ring)).trans ?_
  have c1 : N2 Q (fun x => s * (mo ψ w (dl t x) - w (dl t x))) ≤ 8 * (ε / 30) := by
    refine (scale fun x => mo ψ w (dl t x) - w (dl t x)).trans ?_
    calc _ ≤ ∫⁻ x, (Q.indicator fun y => er ((mo ψ w y - w y) ^ 2)) (dl t x) := by
          unfold N2; rw [← lintegral_indicator meas_Q]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Q
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Qd_sub (by linarith) (dl_Q t0 ht1.le hx))]
          · rw [Set.indicator_of_notMem hx]; exact zero_le _
      _ = er ((t ^ 3)⁻¹) * N2 Q (fun y => mo ψ w y - w y) := by
          rw [dl_lint t0 (F := Q.indicator fun y => er ((mo ψ w y - w y) ^ 2)) ((ENNReal.measurable_ofReal.comp ((mm.sub hw).pow_const 2)).indicator meas_Q), lintegral_indicator meas_Q]; rfl
      _ ≤ _ := by
          refine mul_le_mul' ?_ (H r hr ψ K)
          rw [show (8:ℝ≥0∞) = ENNReal.ofReal 8 by simp]; refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          calc (8:ℝ)⁻¹ = (1/2) ^ 3 := by norm_num
            _ ≤ _ := by gcongr
  have c2 : N2 Q (fun x => s * (w (dl t x) - w x)) ≤ ε / 30 := (scale fun x => w (dl t x) - w x).trans (a3 t b1 ht1.le)
  have c3 : N2 Q (fun x => (s - 1) * w x) ≤ ε / 30 := by
    refine (N2_mono (Set.subset_univ _) _).trans (le_trans ?_ hδ2)
    unfold N2; rw [← lintegral_const_mul' (er (δ ^ 2)) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    unfold er; rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith
  calc _ ≤ 3 * (8 * (ε / 30) + ε / 30 + ε / 30) := mul_le_mul_left' (add_le_add (add_le_add c1 c2) c3) 3
    _ = 30 * (ε / 30) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
lemma dl_grad {F : V → ℝ} (hF : Smooth F) (t : ℝ) (x : V) (i : Fin 3) : grad (fun x => F (dl t x)) x i = t * grad F (dl t x) i := by
  have h1 : HasFDerivAt (dl t) (t • ContinuousLinearMap.id ℝ V) x := by
    have := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t).add_const (fun _ => (1 - t) / 2 : V)
    have e : dl t = fun x => t • x + (fun _ => (1 - t) / 2 : V) := funext fun x => dl_eq t x
    rw [e]; exact this
  have h2 := ((hF.differentiable (by simp)) (dl t x)).hasFDerivAt.comp x h1
  unfold grad; rw [show (fun x => F (dl t x)) = F ∘ dl t from rfl, h2.fderiv]; simp
lemma dl_smooth {F : V → ℝ} (hF : Smooth F) (t : ℝ) : Smooth fun x => F (dl t x) := by
  have e : dl t = fun x => t • x + (fun _ => (1 - t) / 2 : V) := funext fun x => dl_eq t x
  rw [e]; exact hF.comp ((contDiff_id.const_smul t).add contDiff_const)
lemma int_N2 {u : V → ℝ} (h : L2s Q u) {a : ℝ} (ha : 0 ≤ a) (hb : N2 Q u ≤ er a) : ∫ x in Q, u x ^ 2 ≤ a := by
  have := ofReal_integral_eq_lintegral_ofReal h.isq (Eventually.of_forall fun _ => sq_nonneg _)
  unfold N2 er at hb; rw [← this] at hb; exact (ENNReal.ofReal_le_ofReal_iff ha).1 hb
lemma h1_small {u : V → ℝ} {p : V → V} (hu : L2s Q u) (hp : L2v Q p) {ε : ℝ} (hε : 0 < ε) (a : N2 Q u ≤ er (ε ^ 2 / 8)) (b : ∀ i, N2 Q (fun x => p x i) ≤ er (ε ^ 2 / 8)) : h1 u p < ε := by
  unfold h1; rw [Real.sqrt_lt' hε]
  have e : en Q p = ∑ i, ∫ x in Q, p x i ^ 2 := by unfold en sq; exact integral_finset_sum _ fun i _ => (hp.comp i).isq
  rw [e, Fin.sum_univ_three]
  have := int_N2 hu (by positivity) a
  have := fun i => int_N2 (hp.comp i) (by positivity) (b i)
  have h0 := this 0; have h1 := this 1; have h2 := this 2
  nlinarith [sq_pos_of_pos hε]
lemma indL {u : V → ℝ} (h : L2s Q u) : LocallyIntegrable (Q.indicator u) := locI (indM h) (ind_N2 h)
lemma mo_ge {ψ u : V → ℝ} {r m : ℝ} (K : Kr ψ r) (hu : L2s Q u) (hm : ∀ᵐ x ∂volume.restrict Q, m ≤ u x) {y : V} (hy : Metric.closedBall y r ⊆ Q) : m ≤ mo ψ (Q.indicator u) y := by
  have T := K.refl_test y hy
  have i1 : Integrable fun t => Q.indicator u t * ψ (y - t) := by simpa using (K.cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) (indL hu) K.sm.continuous y).integrable
  have i2 : Integrable fun t => m * ψ (y - t) := (T.1.continuous.integrable_of_hasCompactSupport T.2.1).const_mul m
  have e : ∫ t, m * ψ (y - t) = m := by rw [integral_const_mul, integral_sub_left_eq_self (fun t => ψ t) volume y, K.one, mul_one]
  rw [← e]
  refine integral_mono_ae i2 i1 ?_
  filter_upwards [(ae_restrict_iff' meas_Q).1 hm] with t ht
  by_cases h : t ∈ Q
  · simp only [Set.indicator_of_mem h]; exact mul_le_mul_of_nonneg_right (ht h) (K.nn _)
  · rw [test_out T h, mul_zero, mul_zero]
/-- density with preservation of bounds -/
theorem sob_dens2 (u : V → ℝ) (p : V → V) (h : W12 Q u p) (ε : ℝ) (hε : 0 < ε) : ∃ f, Smooth f ∧ h1 (fun x => f x - u x) (fun x => grad f x - p x) < ε ∧
    (∀ m, (∀ᵐ x ∂volume.restrict Q, m ≤ u x) → ∀ x ∈ Q, m ≤ f x) ∧ ∀ m, (∀ᵐ x ∂volume.restrict Q, u x ≤ m) → ∀ x ∈ Q, f x ≤ m := by
  have hε' : er (ε ^ 2 / 8) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨t₁, a1, a2, a3⟩ := approx (indM h.fn) (ind_N2 h.fn) hε'
  have := fun i => approx (indM (h.gr.comp i)) (ind_N2 (h.gr.comp i)) hε'
  choose T b1 b2 b3 using this
  set t := max t₁ (Finset.univ.sup' Finset.univ_nonempty T) with ht
  have t1 : t < 1 := max_lt a1 ((Finset.sup'_lt_iff _).2 fun i _ => b1 i)
  have t0 : 0 < t := lt_max_of_lt_left a2
  obtain ⟨r₁, c1, c2⟩ := a3 t (le_max_left _ _) t1
  have := fun i => b3 i t ((Finset.le_sup' T (Finset.mem_univ i)).trans (le_max_right _ _)) t1
  choose R d1 d2 using this
  set r := min (min r₁ ((1 - t) / 2)) (Finset.univ.inf' Finset.univ_nonempty R) with hr
  have r0 : 0 < r := lt_min (lt_min c1 (by linarith)) ((Finset.lt_inf'_iff _).2 fun i _ => d1 i)
  obtain ⟨ψ, K⟩ := Kr.ex r0
  have sF := mo_smooth K (indL h.fn)
  have sf := dl_smooth sF t
  refine ⟨_, sf, h1_small ((L2s_cont sf.continuous).add (h.fn.smul (-1)) |> fun h => by simpa [sub_eq_add_neg] using h) ((L2v_cont (grad_cont' sf)).sub h.gr) hε ?_ fun i => ?_, fun m hm x hx => ?_, fun m hm x hx => ?_⟩
  · refine le_trans (le_of_eq (setLIntegral_congr_fun meas_Q fun x hx => ?_)) (c2 r ((min_le_left _ _).trans (min_le_left _ _)) ψ K 1 t1.le le_rfl)
    simp only [Set.indicator_of_mem hx, one_mul]
  · refine le_trans (le_of_eq (setLIntegral_congr_fun meas_Q fun x hx => ?_)) (d2 i r ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))) ψ K t le_rfl t1.le)
    simp only [Set.indicator_of_mem hx, Pi.sub_apply]
    rw [dl_grad sF, mo_weak K meas_Q (indL h.fn) h.weak (Qd_ball ((min_le_left _ _).trans (min_le_right _ _)) (dl_Q t0 t1.le hx))]
  · exact mo_ge K h.fn hm (Qd_ball ((min_le_left _ _).trans (min_le_right _ _)) (dl_Q t0 t1.le hx))
  · have := mo_ge (u := fun x => -1 * u x) (m := -m) K (h.fn.smul (-1)) (hm.mono fun x hx => by linarith) (Qd_ball ((min_le_left _ _).trans (min_le_right _ _)) (dl_Q t0 t1.le hx))
    have e : mo ψ (Q.indicator fun x => -1 * u x) (dl t x) = -mo ψ (Q.indicator u) (dl t x) := by
      unfold mo; rw [← integral_neg]; congr 1; funext y; by_cases hy : y ∈ Q <;> simp [hy]
    rw [e] at this; show mo ψ (Q.indicator u) (dl t x) ≤ m; linarith
/-- clause `dens` -/
theorem sob_dens (u : V → ℝ) (p : V → V) (h : W12 Q u p) (ε : ℝ) (hε : 0 < ε) : ∃ f, Smooth f ∧ h1 (fun x => f x - u x) (fun x => grad f x - p x) < ε := by
  obtain ⟨f, a, b, _⟩ := sob_dens2 u p h ε hε; exact ⟨f, a, b⟩

/-! ## trace -/
/-- `∫ U·∇f` for a field `RT` with divergence -/
lemma RT_ip' {n φ} {f : V → ℝ} (hf : Smooth f) : ip Q (RT n φ) (grad f) + ∑ k : Cx n, (2 ^ n * ∑ i, (φ i (up (fun j => k j) i) - φ i (fun j => k j))) * ∫ x in cell n k, f x =
    ∑ i, ∑ k : Cx n, (φ i (up (fun j => k j) i) * fi f n i ((((k i : ℕ) + 1 : ℕ) : ℝ) / 2 ^ n) (fun j => k (i.succAbove j)) - φ i (fun j => k j) * fi f n i (((k i : ℕ) : ℝ) / 2 ^ n) (fun j => k (i.succAbove j))) := by
  have hL := (RT_bdd n φ).L2
  unfold ip
  rw [int_Q (hL.dot (L2v_cont (grad_cont' hf))) n, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have pn : (0:ℝ) < 2 ^ n := by positivity
  have io : ∀ {F : V → ℝ}, Continuous F → IntegrableOn F (oc n fun j => k j) := fun hF => (int_hc hF n _).mono_set fun x hx i => ⟨(hx i).1.le, (hx i).2⟩
  have e1 : ∫ x in cell n k, dot (RT n φ x) (grad f x) = ∫ x in oc n (fun j => k j), ∑ i, ((φ i (fun j => k j) - (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * (k i : ℕ)) + 2 ^ n * (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * x i) * grad f x i :=
    setIntegral_congr_fun (meas_oc n _) fun x hx => Finset.sum_congr rfl fun i _ => by unfold RT; rw [PW_in hx]
  rw [e1, integral_finset_sum _ fun i _ => io (by have := grad_cont hf i; fun_prop)]
  simp only [cell_ibp hf]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, cell_oc, sub_add_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a1 : φ i (fun j => k j) - (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * (k i : ℕ) + 2 ^ n * (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * ((((k i : ℕ) : ℝ) + 1) / 2 ^ n) = φ i (up (fun j => k j) i) := by field_simp; ring
  have a2 : φ i (fun j => k j) - (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * (k i : ℕ) + 2 ^ n * (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * (((k i : ℕ) : ℝ) / 2 ^ n) = φ i (fun j => k j) := by field_simp; ring
  rw [a1, a2]; push_cast; rfl
lemma css {u v : V → ℝ} (hu : L2s Q u) (hv : L2s Q v) : |∫ x in Q, u x * v x| ≤ Real.sqrt (∫ x in Q, u x ^ 2) * Real.sqrt (∫ x in Q, v x ^ 2) := by
  have sL : ∀ {w : V → ℝ}, L2s Q w → L2v Q fun x => w x • (Pi.single 0 1 : V) := fun {w} hw => by
    refine ⟨hw.1.smul_const _, lt_of_eq_of_lt (lintegral_congr fun x => ?_) hw.2⟩
    congr 1; simp [sq, Fin.sum_univ_three]
  have := cs (sL hu) (sL hv)
  have e1 : ∀ w : V → ℝ, en Q (fun x => w x • (Pi.single 0 1 : V)) = ∫ x in Q, w x ^ 2 := fun w => by unfold en; congr 1; funext x; simp [sq, Fin.sum_univ_three]
  have e2 : ip Q (fun x => u x • (Pi.single 0 1 : V)) (fun x => v x • (Pi.single 0 1 : V)) = ∫ x in Q, u x * v x := by unfold ip; congr 1; funext x; simp [dot, Fin.sum_univ_three]
  rwa [e1, e1, e2] at this
lemma ip_gr' {U : V → V} {u : V → ℝ} {p : V → V} (hu : W12 Q u p) : ip Q U (gr u) = ip Q U p := ip_congr (sob_uniq u _ _ (gr_ok hu) hu)
/-- functionals `u ↦ ∫ U·∇u + ∫ D u` that vanish on test functions -/
lemma HmUD {U : V → V} {D : V → ℝ} (hU : L2v Q U) (hD : L2s Q D) (hd : ∀ η, Test Q η → ip Q U (grad η) + ∫ x in Q, D x * η x = 0) :
    Hm (fun u => ip Q U (gr u) + ∫ x in Q, D x * u x) (Real.sqrt (en Q U) + Real.sqrt (∫ x in Q, D x ^ 2)) := by
  refine ⟨by positivity, fun u p v r hu hv => ?_, fun c u p hu => ?_, fun u p hu => ?_, fun η hη => ?_⟩
  · simp only [ip_gr' hu, ip_gr' hv, ip_gr' (hu.add hv), mul_add]
    rw [ip_add hU hu.gr hv.gr, integral_add (hD.mul hu.fn) (hD.mul hv.fn)]; ring
  · simp only [ip_gr' hu, ip_gr' (hu.smul c)]
    rw [ip_smul, mul_add, ← integral_const_mul]; congr 2; funext x; ring
  · simp only [ip_gr' hu]
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((cs hU hu.gr).trans (mul_le_mul_of_nonneg_left (en_le_h1 u p) (Real.sqrt_nonneg _))) ((css hD hu.fn).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)))
    linarith [en_nn Q p]
  · simp only [ip_gr' (sob_smW η hη.1)]; exact hd η hη
lemma tint_test {η : V → ℝ} (hη : Test Q η) {j : ℕ} (P : Dy j) : tint η P = 0 := by
  unfold tint
  refine integral_eq_zero_of_ae (Eventually.of_forall fun p => test_out hη fun h => ?_)
  have := h P.1.1
  simp only [fpt, Fin.insertNth_apply_same, lev] at this
  split_ifs at this <;> linarith [this.1, this.2]
def rx {j : ℕ} (r : Dy j → ℝ) (F : Face) (q : Fin 2 → ℕ) : ℝ := if h : ∀ i, q i < 2 ^ j then r (F, fun i => ⟨q i, h i⟩) else 0
/-- clause `trace` -/
theorem sob_trace (j : ℕ) (r : Dy j → ℝ) : ∃ τ N, Hm τ N ∧ ∀ f, Smooth f → τ f = tcInt r f := by
  let φ : Fin 3 → (Fin 3 → ℕ) → ℝ := fun i k => if k i = 0 then -rx r (i, false) (fun t => k (i.succAbove t)) else rx r (i, true) fun t => k (i.succAbove t)
  let d : Cx j → ℝ := fun k => 2 ^ j * ∑ i, (φ i (up (fun t => k t) i) - φ i (fun t => k t))
  let D : V → ℝ := fun x => ∑ k : Cx j, (cell j k).indicator (fun _ => d k) x
  have hU := (RT_bdd j φ).L2
  have hD : L2s Q D := by
    have mD : Measurable D := Finset.measurable_fun_sum _ fun k _ => measurable_const.indicator (meas_oc j _)
    have bD : ∀ x, |D x| ≤ ∑ k, |d k| := fun x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
      by_cases hx : x ∈ cell j k <;> simp [hx])
    exact ⟨mD, (N2_const meas_Q fun x _ => bD x).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top volQ_lt)⟩
  have hDf : ∀ f, Continuous f → ∫ x in Q, D x * f x = ∑ k : Cx j, d k * ∫ x in cell j k, f x := fun f hf => by
    rw [int_Q (hD.mul (L2s_cont hf)) j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (meas_oc j _) fun x hx => ?_
    simp only [D]
    rw [Finset.sum_eq_single k (fun k' _ hk => Set.indicator_of_notMem (fun h' => hk (cell_disj h' hx)) _) (fun h => absurd (Finset.mem_univ _) h), Set.indicator_of_mem hx]
  have key : ∀ f, Smooth f → ip Q (RT j φ) (grad f) + ∫ x in Q, D x * f x = tcInt r f := fun f hf => by
    rw [hDf f hf.continuous, RT_ip' hf]
    refine RT_tel f fun P => ?_
    obtain ⟨⟨i, b⟩, q⟩ := P
    have h2 : (2:ℕ) ^ j ≠ 0 := by positivity
    have rq : ∀ F, rx r F (fun t => (q t : ℕ)) = r (F, q) := fun F => by unfold rx; rw [dif_pos fun i => (q i).2]
    cases b <;> simp [φ, sg, rq]
  refine ⟨_, _, HmUD hU hD fun η hη => ?_, fun f hf => ?_⟩
  · rw [key η hη.1]; exact Finset.sum_eq_zero fun P _ => by rw [tint_test hη, mul_zero]
  · show ip Q (RT j φ) (gr f) + _ = _
    rw [ip_gr' (sob_smW f hf), key f hf]
end FHE
#print axioms FHE.sob_smW
#print axioms FHE.sob_uniq
#print axioms FHE.sob_dens
#print axioms FHE.sob_trace
