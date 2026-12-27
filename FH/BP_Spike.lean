/-
FH.BP_Spike. The excess of the one-point factor near any possible cap time has mass at most 4q.
-/
import FH.BP_Floor
import FH.HX_WQ
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.HX.Ex

def spike (q c x : ℝ) : ℝ≥0∞ := er (ph q |x-c| - 1)

theorem spike_ms (q c : ℝ) : Measurable (spike q c) := by
  have m : Measurable (fun x : ℝ => |x-c|) := by fun_prop
  exact (((ph_meas q).comp m).sub_const _).ennreal_ofReal

theorem spike_le {q : ℝ} (hq : 0 < q) (c x : ℝ) :
    spike q c x ≤ (Set.Ioo c (c+q)).indicator (fun t => er (Real.sqrt q) * er ((Real.sqrt (t-c))⁻¹)) x +
      (Set.Ioo (c-q) c).indicator (fun t => er (Real.sqrt q) * er ((Real.sqrt (c-t))⁻¹)) x := by
  unfold spike
  by_cases h : q ≤ |x-c|
  · rw [ph_far hq h,sub_self,ENNReal.ofReal_zero]; exact zero_le _
  obtain ⟨a,b⟩ := abs_lt.1 (not_le.mp h)
  rcases lt_trichotomy c x with hx|hx|hx
  · refine le_trans ?_ le_self_add
    rw [Set.indicator_of_mem (show x ∈ Set.Ioo c (c+q) from ⟨hx,by linarith⟩),
      abs_of_pos (sub_pos.mpr hx),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [ph_le hq (sub_pos.mpr hx)])
  · simp [hx,ph,logp]
  · refine le_trans ?_ le_add_self
    rw [Set.indicator_of_mem (show x ∈ Set.Ioo (c-q) c from ⟨by linarith,hx⟩),
      abs_sub_comm,abs_of_pos (sub_pos.mpr hx),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [ph_le hq (sub_pos.mpr hx)])

theorem spike_int {q : ℝ} (hq : 0 < q) (c : ℝ) :
    (∫⁻ x, spike q c x) ≤ er (4*q) := by
  refine (lintegral_mono (spike_le hq c)).trans ?_
  rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioo),
    lintegral_indicator measurableSet_Ioo,lintegral_indicator measurableSet_Ioo,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    sq_int c hq.le,sq_int' c hq.le]
  change er (Real.sqrt q) * er (2*Real.sqrt q) + er (Real.sqrt q) * er (2*Real.sqrt q) ≤ _
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [Real.mul_self_sqrt hq.le])

#print axioms spike_int
end FH.BP
