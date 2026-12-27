/-
  Outward dilation of the argument after smoothing. The field vanishes
  on the entire exterior, including all six faces.
-/
import FH.SH_VDilate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


theorem sm_approx {w : V → ℝ} (hw : Measurable w) (h2 : N2 Set.univ w < ⊤)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t₀ > 1, ∃ r₀ > 0, ∀ t, 1 ≤ t → t ≤ t₀ → ∀ r ≤ r₀, ∀ ψ, Kr ψ r →
      N2 Q (fun x => mo ψ w (dl t x) - w x) ≤ ε := by
  have h9 : ε / 30 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  obtain ⟨t₀, ht₀, ht⟩ := dilate hw h2 meas_Q Q_ball h9
  let B := Metric.closedBall (0:V) 2
  have mB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have fB : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨r₀, hr₀, hr⟩ := mo_conv hw h2 mB fB h9
  refine ⟨min t₀ 2,lt_min ht₀ (by norm_num),r₀,hr₀,fun t t1 ht' r hr' ψ K => ?_⟩
  have t0 : 0 < t := by linarith
  have t2 := (min_le_right _ _ : min t₀ 2 ≤ _)
  have tb : ∀ x ∈ Q, dl t x ∈ B := by
    intro x hx
    rw [show B = Metric.closedBall (0:V) 2 from rfl, Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    unfold dl
    constructor <;> nlinarith [(hx i).1,(hx i).2]
  have mm : Measurable (mo ψ w) := (mo_smooth K (locI hw h2)).continuous.measurable
  have m1 := (mm.sub hw).comp (dl_meas t)
  have m2 := (hw.comp (dl_meas t)).sub hw
  refine (N2_three m1 m2 (c := fun _ => 0) (fun x => by
    change mo ψ w (dl t x) - w x = mo ψ w (dl t x) - w (dl t x) + (w (dl t x) - w x) + 0
    ring)).trans ?_
  have c1 : N2 Q (fun x => mo ψ w (dl t x) - w (dl t x)) ≤ 8 * (ε / 30) := by
    calc _ ≤ ∫⁻ x, (B.indicator fun y => er ((mo ψ w y - w y) ^ 2)) (dl t x) := by
          unfold N2
          rw [← lintegral_indicator meas_Q]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Q
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (tb x hx)]
          · rw [Set.indicator_of_notMem hx]
            exact zero_le _
      _ = er ((t ^ 3)⁻¹) * N2 B (fun y => mo ψ w y - w y) := by
          rw [dl_lint t0 (F := B.indicator fun y => er ((mo ψ w y - w y) ^ 2))
            ((ENNReal.measurable_ofReal.comp ((mm.sub hw).pow_const 2)).indicator mB), lintegral_indicator mB]
          rfl
      _ ≤ _ := by
          refine mul_le_mul' ?_ (hr r hr' ψ K)
          rw [show (8:ℝ≥0∞) = ENNReal.ofReal 8 by simp]
          exact ENNReal.ofReal_le_ofReal ((inv_le_one_of_one_le₀ (one_le_pow₀ t1)).trans (by norm_num))
  have c2 := ht t t1 (ht'.trans (min_le_left _ _))
  have c3 : N2 Q (fun _ => 0) ≤ ε / 30 := by simp [N2,er]
  calc _ ≤ 3 * (8 * (ε / 30) + ε / 30 + ε / 30) := mul_le_mul_left' (add_le_add (add_le_add c1 c2) c3) 3
    _ = 30 * (ε / 30) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

theorem sm_out {ψ w : V → ℝ} {r t : ℝ} (K : Kr ψ r) (ht : 1 < t) (hr : r ≤ (t-1)/2)
    {x : V} (hx : x ∉ Q) :
    mo ψ (Q.indicator w) (dl t x) = 0 := by
  unfold mo
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  change Q.indicator w y * ψ (dl t x - y) = 0
  by_cases hy : y ∈ Q
  · have hz : ψ (dl t x - y) = 0 := by
      by_contra hn
      refine hx (fun i => ?_)
      have he := (norm_le_pi_norm (dl t x - y) i).trans_lt (K.sp _ hn)
      rw [Real.norm_eq_abs,Pi.sub_apply,abs_lt] at he
      unfold dl at he
      constructor
      · by_contra! h
        nlinarith [he.1,(hy i).1]
      · by_contra! h
        nlinarith [he.2,(hy i).2]
    rw [hz,mul_zero]
  · rw [Set.indicator_of_notMem hy,zero_mul]

#print axioms sm_approx
#print axioms sm_out
end FH.QG.SH.VF
