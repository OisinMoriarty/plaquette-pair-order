/-
  The expanding analogue of FHE.dl_conv from HX_WD. A slightly
  expanded argument contracts support into the interior of Q.
-/
import FH.HX_WE
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE

theorem dilate {w : V → ℝ} (hw : Measurable w) (h2 : N2 Set.univ w < ⊤) {B : Set V} (mB : MeasurableSet B) (hB : B ⊆ Metric.closedBall 0 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t₀ > 1, ∀ t, 1 ≤ t → t ≤ t₀ → N2 B (fun x => w (dl t x) - w x) ≤ ε := by
  have h9 : ε / 30 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  have hBf : volume B ≠ ⊤ := ((measure_mono hB).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  obtain ⟨h, hc, hs, hh⟩ := N2_dense hw h2 h9
  obtain ⟨δ, hδ, hδ2⟩ := small_split h9 hBf
  obtain ⟨r₀, hr₀, H⟩ := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hc) δ hδ
  refine ⟨1 + r₀ / 4, by linarith, fun t ht ht1 => ?_⟩
  have t2 : 1 / 2 ≤ t := by linarith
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
      refine (?_ : _ ≤ (t - 1) * (3/2)).trans_lt (by linarith)
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (by norm_num))).2 fun i => ?_
      have e : (dl t x - x) i = (t - 1) * (x i - 1 / 2) := by simp [dl]; ring
      rw [e, norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ t - 1)]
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

#print axioms dilate
end FH.QG.SH.VF
