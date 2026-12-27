/-
FH.BP_Peak. Charge each event the maximum of its incoming gap penalty and all possible cap penalties. A single damped integral handles both kinds of short gaps.
-/
import FH.BP_Spike
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.HX.Ex
def peak (q a x : ℝ) : List ℝ → ℝ
  | [] => logp (q/(x-a))
  | c::L => max (logp (q/|x-c|)) (peak q a x L)

variable {q a b x l : ℝ} {L : List ℝ}

theorem incoming (q a x : ℝ) (L : List ℝ) : logp (q/(x-a)) ≤ peak q a x L := by
  induction L with
  | nil => exact le_rfl
  | cons c L ih => exact ih.trans (le_max_right _ _)

theorem peak_nn (q a x : ℝ) (L : List ℝ) : 0 ≤ peak q a x L :=
  (le_max_left 0 _).trans (incoming q a x L)

theorem from_cap {c : ℝ} (h : c ∈ L) (q a x : ℝ) : logp (q/|x-c|) ≤ peak q a x L := by
  induction L with
  | nil => simp at h
  | cons d L ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · exact le_max_left _ _
    exact (ih hm).trans (le_max_right _ _)

theorem peak_ms {α : Type} [MeasurableSpace α] {u v : α → ℝ} (hu : Measurable u)
    (hv : Measurable v) (q : ℝ) (L : List ℝ) : Measurable (fun y => peak q (u y) (v y) L) := by
  induction L with
  | nil =>
    simp only [peak,logp]
    exact measurable_const.max (Real.measurable_log.comp (measurable_const.div (hv.sub hu)))
  | cons c L ih =>
    have h : Measurable (fun y => |v y - c|) := by fun_prop
    simp only [peak]
    exact (measurable_const.max (Real.measurable_log.comp (measurable_const.div h))).max ih

def factor (q : ℝ) (L : List ℝ) (a x : ℝ) := E (peak q a x L / 2)

theorem factor_ge (q : ℝ) (L : List ℝ) (a x : ℝ) : 1 ≤ factor q L a x := by
  rw [← E_zero]
  exact E_le (div_nonneg (peak_nn ..) (by norm_num))

theorem factor_cap (q : ℝ) (L : List ℝ) (a x c : ℝ) :
    factor q (c::L) a x ≤ factor q L a x + spike q c x := by
  unfold factor
  rw [peak]
  rcases le_total (logp (q/|x-c|)) (peak q a x L) with e|e
  · rw [max_eq_right e];exact le_self_add
  rw [max_eq_left e]
  refine le_trans ?_ (add_le_add (factor_ge q L a x) le_rfl)
  change er (ph q |x-c|) ≤ 1 + er (ph q |x-c| - 1)
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr (ph_one ..))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

def scale (q l : ℝ) (L : List ℝ) := 1/l + 2*q + L.length * (4*q)

theorem damped (hq : 0 < q) (hl : 0 < l) (hab : a < b) (L : List ℝ) :
    (∫⁻ x in Set.Ioo a b, E (-(l*(x-a))) * factor q L a x) ≤ er (scale q l L) := by
  induction L with
  | nil =>
    have e : scale q l [] = 1/l+2*q := by simp [scale]
    rw [e]
    exact kap hq hl hab
  | cons c L ih =>
    have step : ∀ x ∈ Set.Ioo a b, E (-(l*(x-a))) * factor q (c::L) a x ≤
        E (-(l*(x-a))) * factor q L a x + spike q c x := by
      intro x hx
      have r : E (-(l*(x-a))) ≤ 1 := by
        rw [← E_zero]
        exact E_le (neg_nonpos.mpr (mul_nonneg hl.le (sub_nonneg.mpr hx.1.le)))
      refine (mul_le_mul_left' (factor_cap q L a x c) _).trans ?_
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_left' r)
    refine (setLIntegral_mono' measurableSet_Ioo step).trans ?_
    rw [lintegral_add_right _ (spike_ms q c)]
    refine (add_le_add ih ((setLIntegral_le_lintegral _ _).trans (spike_int hq c))).trans ?_
    have z : 0 ≤ scale q l L := by unfold scale; positivity
    rw [← ENNReal.ofReal_add z (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [scale,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

#print axioms damped
end FH.BP
