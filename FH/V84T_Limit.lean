/-
V84T. Two density insertions, averaged independently and symmetrically
about the time of one ordinary insertion. The limit has the weights
1/4, 1/2, 1/4 of (H19). The version on the circle includes the seam.
-/
import FH.V84T_Order
import FH.V84_Third

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
noncomputable section
namespace FH.V84T

/-! ## Box averages -/

def avg (h : ℝ) (g : ℝ → ℂ) : ℂ := ((2*h)⁻¹ : ℝ) * ∫ s in (-h)..h, g s

theorem half_close {a b h ε : ℝ} (hab : b - a = h) (hh : 0 < h) {g : ℝ → ℂ} {z : ℂ}
    (hg : IntervalIntegrable g volume a b) (hz : ∀ᵐ s, s ∈ Set.Ioo a b → ‖g s - z‖ ≤ ε) :
    ‖(∫ s in a..b, g s) - h * z‖ ≤ ε * h := by
  have e : (∫ s in a..b, g s) - h * z = ∫ s in a..b, (g s - z) := by
    rw [intervalIntegral.integral_sub hg intervalIntegrable_const, intervalIntegral.integral_const,
      hab, Complex.real_smul]
  rw [e]
  have hb : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
  have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b) (C := ε)
    (f := fun s => g s - z) (by
      filter_upwards [hz, hb] with s hs hn hm
      rw [Set.uIoc_of_le (by linarith)] at hm
      exact hs ⟨hm.1, lt_of_le_of_ne hm.2 hn⟩)
  rwa [hab, abs_of_pos hh] at this

/-- a.e. closeness on both sides gives closeness of the average to the mean -/
theorem avg_close {h ε : ℝ} (hh : 0 < h) {g : ℝ → ℂ} {a b : ℂ}
    (hg : IntervalIntegrable g volume (-h) h)
    (ha : ∀ᵐ s, s ∈ Set.Ioo (-h) 0 → ‖g s - a‖ ≤ ε) (hb : ∀ᵐ s, s ∈ Set.Ioo 0 h → ‖g s - b‖ ≤ ε) :
    ‖avg h g - (a+b)/2‖ ≤ ε := by
  have h0 : (0:ℝ) ∈ Set.uIcc (-h) h := by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith
  have g1 : IntervalIntegrable g volume (-h) 0 := hg.mono_set (Set.uIcc_subset_uIcc_left h0)
  have g2 : IntervalIntegrable g volume 0 h := hg.mono_set (Set.uIcc_subset_uIcc_right h0)
  have b1 := half_close (by ring) hh g1 ha
  have b2 := half_close (by ring) hh g2 hb
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have e : avg h g - (a+b)/2 = ((2*h)⁻¹ : ℝ) * (((∫ s in (-h)..0, g s) - h * a) +
      ((∫ s in (0:ℝ)..h, g s) - h * b)) := by
    unfold avg
    rw [← intervalIntegral.integral_add_adjacent_intervals g1 g2]
    push_cast
    field_simp
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc _ ≤ (2*h)⁻¹ * (ε*h + ε*h) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b1 b2)) (by positivity)
    _ = ε := by field_simp; ring

theorem avg_bound {h C : ℝ} (hh : 0 < h) {g : ℝ → ℂ} (hg : ∀ s, |s| ≤ h → ‖g s‖ ≤ C) :
    ‖avg h g‖ ≤ C := by
  unfold avg
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -h) (b := h) (C := C) (f := g)
    (fun s hs => hg s (by
      rw [Set.uIoc_of_le (by linarith)] at hs
      exact abs_le.mpr ⟨hs.1.le, hs.2⟩))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [show h - -h = 2*h by ring, abs_of_pos (by positivity)] at this
  calc _ ≤ (2*h)⁻¹ * (C * (2*h)) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = C := by field_simp

/-- two independent averages -/
def avg2 (h : ℝ) (g : ℝ → ℝ → ℂ) : ℂ := avg h fun s => avg h (g s)

theorem avg_meas {X : Type*} [MeasurableSpace X] (h : ℝ) {g : X → ℝ → ℂ}
    (hg : Measurable (Function.uncurry g)) : Measurable fun x => avg h (g x) := by
  unfold avg intervalIntegral
  have k (S : Set ℝ) : Measurable fun x => ∫ s in S, g x s :=
    (hg.stronglyMeasurable.integral_prod_right (ν := volume.restrict S)).measurable
  exact measurable_const.mul ((k _).sub (k _))

theorem bdd_int {h C : ℝ} {g : ℝ → ℂ} (hm : Measurable g) (hg : ∀ s, |s| ≤ h → ‖g s‖ ≤ C) (hh : 0 < h) :
    IntervalIntegrable g volume (-h) h := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
  refine Integrable.of_bound (C := C) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hg s (abs_le.mpr ⟨hs.1.le, hs.2⟩)

/-- Four quadrant limits. Null sets of times (diagonals) are not seen. -/
theorem avg2_close {h ε C : ℝ} (hh : 0 < h) {g : ℝ → ℝ → ℂ} (hm : Measurable (Function.uncurry g))
    (hC : ∀ s r, |s| ≤ h → |r| ≤ h → ‖g s r‖ ≤ C) {q : Bool → Bool → ℂ}
    (hq : ∀ s, s ≠ 0 → |s| < h → ∀ᵐ r, r ≠ 0 → |r| < h →
      ‖g s r - q (decide (0 < s)) (decide (0 < r))‖ ≤ ε) :
    ‖avg2 h g - (q false false + q false true + q true false + q true true)/4‖ ≤ ε := by
  have inner (s : ℝ) (h0 : s ≠ 0) (hs : |s| < h) :
      ‖avg h (g s) - (q (decide (0 < s)) false + q (decide (0 < s)) true)/2‖ ≤ ε := by
    refine avg_close hh (bdd_int (hm.comp measurable_prodMk_left) (fun r hr => hC s r hs.le hr) hh) ?_ ?_
    · filter_upwards [hq s h0 hs] with r hr hi
      have := hr hi.2.ne (abs_lt.mpr ⟨hi.1, hi.2.trans hh⟩)
      rwa [decide_eq_false (not_lt.mpr hi.2.le)] at this
    · filter_upwards [hq s h0 hs] with r hr hi
      have := hr hi.1.ne' (abs_lt.mpr ⟨by linarith [hi.1], hi.2⟩)
      rwa [decide_eq_true hi.1] at this
  have := avg_close (g := fun s => avg h (g s)) hh (ε := ε)
    (a := (q false false + q false true)/2) (b := (q true false + q true true)/2)
    (bdd_int (avg_meas h hm) (fun s hs => avg_bound hh fun r hr => hC s r hs hr) hh)
    (ae_of_all _ fun s hi => by
      have := inner s hi.2.ne (abs_lt.mpr ⟨hi.1, hi.2.trans hh⟩)
      rwa [decide_eq_false (not_lt.mpr hi.2.le)] at this)
    (ae_of_all _ fun s hi => by
      have := inner s hi.1.ne' (abs_lt.mpr ⟨by linarith [hi.1], hi.2⟩)
      rwa [decide_eq_true hi.1] at this)
  unfold avg2
  convert this using 2
  ring

/-! ## Closeness of the words -/
variable {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} {m : ℕ}

theorem word_near (hY : Herm Y) (β : ℝ) (A : Fin m → Matrix n n ℂ) (b : Fin m → ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ (σ : Equiv.Perm (Fin m)) (t : Fin m → ℝ), (∀ i, |t i - b i| < δ) →
      ‖word β Y A σ t - word β Y A σ b‖ ≤ ε := by
  have h : ∀ᶠ t in 𝓝 b, ∀ σ : Equiv.Perm (Fin m), ‖word β Y A σ t - word β Y A σ b‖ < ε :=
    eventually_all.mpr fun σ => by
      have := Metric.tendsto_nhds.mp ((word_continuous hY β A σ).tendsto b) ε hε
      simpa only [dist_eq_norm] using this
  obtain ⟨δ, hd, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, hd, fun σ t ht => (hb ?_ σ).le⟩
  exact (dist_pi_lt_iff hd).mpr fun i => by rw [Real.dist_eq]; exact ht i

theorem anti3 {f : Fin 3 → ℝ} (h1 : f 1 < f 0) (h2 : f 2 < f 1) : StrictAnti f := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
  fin_cases i
  · exact h1
  · exact h2

/-- the four quadrants of two densities around one event -/
def quad3 (β : ℝ) (Y W O : Matrix n n ℂ) : Bool → Bool → ℂ
  | true, true => (gexp β Y * (W * W * O)).trace
  | true, false => (gexp β Y * (W * O * W)).trace
  | false, true => (gexp β Y * (W * O * W)).trace
  | false, false => (gexp β Y * (O * W * W)).trace

theorem quad3_sum (β : ℝ) (Y W O : Matrix n n ℂ) :
    (quad3 β Y W O false false + quad3 β Y W O false true + quad3 β Y W O true false +
      quad3 β Y W O true true)/4 = (gexp β Y * V84.tri W O).trace := by
  unfold quad3 V84.tri
  rw [mul_smul_comm, trace_smul, mul_add, mul_add, mul_smul_comm, trace_add, trace_add, trace_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **The three-insertion limit at a fixed time.** -/
theorem three_limit (hY : Herm Y) (β : ℝ) (W O : Matrix n n ℂ) :
    Tendsto (fun h => avg2 h fun s r => tord β Y ![W, W, O] ![s, r, 0]) (𝓝[>] 0)
      (𝓝 (gexp β Y * V84.tri W O).trace) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hd, hn⟩ := word_near hY β ![W, W, O] 0 (half_pos hε)
  obtain ⟨C, hC0, hC⟩ := tord_bound hY β δ ![W, W, O]
  filter_upwards [Ioo_mem_nhdsGT hd] with h hh
  have hm : Measurable (Function.uncurry fun s r : ℝ => tord β Y ![W, W, O] ![s, r, 0]) := by
    refine (tord_measurable hY β _).comp (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
    · exact measurable_const
  have w0 (σ : Equiv.Perm (Fin 3)) : word β Y ![W, W, O] σ 0 =
      (gexp β Y * (![W, W, O] (σ 0) * ![W, W, O] (σ 1) * ![W, W, O] (σ 2))).trace := by
    unfold word tr prodz
    simp [List.ofFn_succ, hz_zero hY, mul_assoc]
  rw [dist_eq_norm, ← quad3_sum]
  refine (avg2_close (ε := ε/2) (C := C) hh.1 hm ?_ ?_).trans_lt (half_lt_self hε)
  · intro s r hs hr
    refine hC _ fun i => ?_
    fin_cases i
    · exact hs.trans hh.2.le
    · exact hr.trans hh.2.le
    · simpa using hd.le
  · intro s s0 hs
    have hne : ∀ᵐ r : ℝ, r ≠ s := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with r hrs r0 hr
    have near : ∀ i, |(![s, r, 0] : Fin 3 → ℝ) i - (0 : Fin 3 → ℝ) i| < δ := by
      intro i
      fin_cases i
      · simpa using hs.trans hh.2
      · simpa using hr.trans hh.2
      · simpa using hd
    have fin (σ : Equiv.Perm (Fin 3)) (ho : StrictAnti (![s, r, 0] ∘ σ)) :
        ‖tord β Y ![W, W, O] ![s, r, 0] - (gexp β Y *
          (![W, W, O] (σ 0) * ![W, W, O] (σ 1) * ![W, W, O] (σ 2))).trace‖ ≤ ε/2 := by
      rw [tord_eq β Y _ σ ho, ← w0]
      exact hn σ _ near
    rcases lt_or_gt_of_ne s0 with a | a <;> rcases lt_or_gt_of_ne r0 with b | b
    · rw [decide_eq_false (not_lt.mpr a.le), decide_eq_false (not_lt.mpr b.le)]
      rcases lt_or_gt_of_ne hrs with c | c
      · -- 0 > s > r
        exact fin ⟨![2,0,1], ![1,2,0], by decide, by decide⟩ (anti3 a c)
      · exact fin ⟨![2,1,0], ![2,1,0], by decide, by decide⟩ (anti3 b c)
    · rw [decide_eq_false (not_lt.mpr a.le), decide_eq_true b]
      exact fin ⟨![1,2,0], ![2,0,1], by decide, by decide⟩ (anti3 b a)
    · rw [decide_eq_true a, decide_eq_false (not_lt.mpr b.le)]
      exact fin ⟨![0,2,1], ![0,2,1], by decide, by decide⟩ (anti3 a b)
    · rw [decide_eq_true a, decide_eq_true b]
      rcases lt_or_gt_of_ne hrs with c | c
      · exact fin ⟨![0,1,2], ![0,1,2], by decide, by decide⟩ (anti3 c b)
      · exact fin ⟨![1,0,2], ![1,0,2], by decide, by decide⟩ (anti3 c a)

/-! ## The circle -/

/-- representative in [0,β) -/
def wrap (β t : ℝ) : ℝ := Int.fract (t/β) * β

theorem wrap_self {β t : ℝ} (h0 : 0 ≤ t) (h1 : t < β) : wrap β t = t := by
  have hb : 0 < β := h0.trans_lt h1
  unfold wrap
  rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hb).mpr h1⟩, div_mul_cancel₀ _ hb.ne']

theorem wrap_abs {β : ℝ} (hb : 0 < β) (t : ℝ) : |wrap β t| ≤ β := by
  unfold wrap
  rw [abs_of_nonneg (mul_nonneg (Int.fract_nonneg _) hb.le)]
  exact mul_le_of_le_one_left hb.le (Int.fract_lt_one _).le

theorem wrap_meas (β : ℝ) : Measurable (wrap β) := by
  have hf : Measurable fun x : ℝ => ((⌊x⌋ : ℤ) : ℝ) :=
    Monotone.measurable fun a b h => by exact_mod_cast Int.floor_mono h
  have hd : Measurable fun t : ℝ => t/β := measurable_id.div_const β
  exact (hd.sub (hf.comp hd)).mul_const β

/-- ordered trace on the circle of length β, cut at time 0 -/
def circ (β : ℝ) (Y : Matrix n n ℂ) (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) : ℂ :=
  tord β Y A fun i => wrap β (t i)

theorem circ_meas (hY : Herm Y) (β : ℝ) (A : Fin m → Matrix n n ℂ) : Measurable (circ β Y A) :=
  (tord_measurable hY β A).comp
    (measurable_pi_iff.mpr fun i => (wrap_meas β).comp (measurable_pi_apply i))

theorem circ_bound (hY : Herm Y) {β : ℝ} (hb : 0 < β) (A : Fin m → Matrix n n ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖circ β Y A t‖ ≤ C := by
  obtain ⟨C, h0, h⟩ := tord_bound hY β β A
  exact ⟨C, h0, fun t => h _ fun i => wrap_abs hb _⟩

theorem avg_congr {h : ℝ} (hh : 0 < h) {f g : ℝ → ℂ} (e : ∀ s, |s| ≤ h → f s = g s) :
    avg h f = avg h g := by
  unfold avg
  congr 1
  refine intervalIntegral.integral_congr fun s hs => e s ?_
  rw [Set.uIcc_of_le (by linarith)] at hs
  exact abs_le.mpr hs

/-- **(H19), exact side of the limit.** The rate at time t is integrated over
the whole circle; both densities are averaged with width h. -/
theorem three_circle (hY : Herm Y) {β : ℝ} (hb : 0 < β) (W O : Matrix n n ℂ) :
    Tendsto (fun h => ∫ t in (0:ℝ)..β, avg2 h fun s r => circ β Y ![W, W, O] ![t+s, t+r, t])
      (𝓝[>] 0) (𝓝 (β * (gexp β Y * V84.tri W O).trace)) := by
  obtain ⟨C, hC0, hC⟩ := circ_bound hY hb ![W, W, O]
  have e : (β : ℂ) * (gexp β Y * V84.tri W O).trace =
      ∫ _t in (0:ℝ)..β, (gexp β Y * V84.tri W O).trace := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  rw [e]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun h => Measurable.aestronglyMeasurable ?_
    refine avg_meas h ?_
    refine avg_meas (X := ℝ × ℝ) h (g := fun p r => circ β Y ![W, W, O] ![p.1+p.2, p.1+r, p.1]) ?_
    refine (circ_meas hY β _).comp (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    · exact (measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)
    · exact (measurable_fst.comp measurable_fst).add measurable_snd
    · exact measurable_fst.comp measurable_fst
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact ae_of_all _ fun t _ => avg_bound hh fun s _ => avg_bound hh fun r _ => hC _
  · have hne : ∀ᵐ t : ℝ, t ≠ β := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht hi
    rw [Set.uIoc_of_le hb.le] at hi
    have h1 : t < β := lt_of_le_of_ne hi.2 ht
    refine (three_limit hY β W O).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hi.1 (sub_pos.mpr h1))] with h hh
    have hl := hh.2.trans_le (min_le_left _ _)
    have hr := hh.2.trans_le (min_le_right _ _)
    refine avg_congr hh.1 fun s hs => avg_congr hh.1 fun r hr' => ?_
    have a := abs_le.mp hs
    have b := abs_le.mp hr'
    change tord β Y ![W, W, O] ![s, r, 0] = circ β Y ![W, W, O] ![t+s, t+r, t]
    rw [← tord_shift hY β t]
    unfold circ
    congr 1
    funext i
    fin_cases i
    · change s + t = wrap β (t+s)
      rw [wrap_self (by linarith) (by linarith), add_comm]
    · change r + t = wrap β (t+r)
      rw [wrap_self (by linarith) (by linarith), add_comm]
    · change 0 + t = wrap β t
      rw [wrap_self hi.1.le h1, zero_add]

/-- Normalized: the limit is the Gibbs value used in V84.third. -/
theorem three_gibbs (hY : Herm Y) {β : ℝ} (hb : 0 < β) (W O : Matrix n n ℂ) :
    Tendsto (fun h => (∫ t in (0:ℝ)..β, avg2 h fun s r => circ β Y ![W, W, O] ![t+s, t+r, t]) /
      (pf β Y : ℂ)) (𝓝[>] 0) (𝓝 (β * HI.gib β Y (V84.tri W O))) := by
  have := (three_circle hY hb W O).div_const (pf β Y : ℂ)
  rwa [mul_div_assoc] at this

end FH.V84T
#print axioms FH.V84T.avg2_close
#print axioms FH.V84T.three_limit
#print axioms FH.V84T.three_circle
#print axioms FH.V84T.three_gibbs
