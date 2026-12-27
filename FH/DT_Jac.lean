/-
A coordinatewise change of variables, allowing jumps and temporary restriction of the image.
-/
import FH.DT_Activity
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Alter
structure OK (f j : ℝ → ℝ) : Prop where
  mono : StrictMono f
  pos : ∀ t, 0 < j t
  meas : Measurable j
  jac : ∀ g : ℝ → ℝ≥0∞, (∫⁻ t, er (j t) * g (f t)) ≤ ∫⁻ t, g t

variable {f f' j j' : ℝ → ℝ}

theorem OK.id : OK id (fun _ => 1) := by
  refine ⟨strictMono_id,fun _ => one_pos,measurable_const,fun g => ?_⟩
  simp

theorem OK.lin (a : ℝ) {b : ℝ} (hb : 0 < b) : OK (fun t => a + b*t) (fun _ => b) := by
  let f := fun t : ℝ => a + b*t
  have sf : StrictMono f := fun t u h => add_lt_add_left (mul_lt_mul_of_pos_left h hb) _
  refine ⟨sf,fun _ => hb,measurable_const,fun g => ?_⟩
  have h : ∀ x ∈ Set.univ, HasDerivWithinAt f b Set.univ x := by
    intro x _
    simpa [f] using ((((hasDerivAt_id' x).const_mul b).const_add a).hasDerivWithinAt (s := Set.univ))
  have r := lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => b) MeasurableSet.univ h sf.injective.injOn g
  rw [Measure.restrict_univ,abs_of_pos hb] at r
  exact r.symm.le.trans (le_trans (lintegral_mono_set (Set.subset_univ _)) (by rw [Measure.restrict_univ]))

def join (a : ℝ) (f g : ℝ → ℝ) (t : ℝ) := if t < a then f t else g t

theorem halves (a : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x, g x) = (∫⁻ x in Set.Iio a, g x) + ∫⁻ x in Set.Ici a, g x := by
  have d : Disjoint (Set.Iio a) (Set.Ici a) := Set.disjoint_left.2 fun _ h k =>
    (Set.mem_Iio.1 h).not_ge (Set.mem_Ici.1 k)
  rw [← lintegral_union measurableSet_Ici d,Set.Iio_union_Ici,Measure.restrict_univ]

theorem OK.join (a y : ℝ) (h : OK f j) (k : OK f' j')
    (hl : ∀ t < a, f t < y) (hr : ∀ t ≥ a, y ≤ f' t) :
    OK (join a f f') (join a j j') := by
  refine ⟨?_,?_,Measurable.ite measurableSet_Iio h.meas k.meas,fun g => ?_⟩
  · intro t u ht
    unfold Alter.join
    split_ifs with h1 h2
    · exact h.mono ht
    · exact (hl t h1).trans_le (hr u (not_lt.1 h2))
    · linarith
    · exact k.mono ht
  · intro t; unfold Alter.join; split; exacts [h.pos _,k.pos _]
  · refine le_trans (b := (∫⁻ t, er (j t) * (Set.Iio y).indicator g (f t)) +
        ∫⁻ t, er (j' t) * (Set.Ici y).indicator g (f' t)) ?_ ?_
    · rw [halves a]
      refine add_le_add ?_ ?_
      · rw [← lintegral_indicator measurableSet_Iio]
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ Set.Iio a
        · rw [Set.indicator_of_mem ht,Set.indicator_of_mem (show f t ∈ Set.Iio y from hl t ht)]
          unfold Alter.join; rw [if_pos (Set.mem_Iio.1 ht),if_pos (Set.mem_Iio.1 ht)]
        · rw [Set.indicator_of_notMem ht]; exact zero_le _
      · rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ Set.Ici a
        · rw [Set.indicator_of_mem ht,Set.indicator_of_mem (show f' t ∈ Set.Ici y from hr t ht)]
          unfold Alter.join; rw [if_neg (Set.mem_Ici.1 ht).not_gt,if_neg (Set.mem_Ici.1 ht).not_gt]
        · rw [Set.indicator_of_notMem ht]; exact zero_le _
    · refine (add_le_add (h.jac _) (k.jac _)).trans ?_
      rw [lintegral_indicator measurableSet_Iio,lintegral_indicator measurableSet_Ici,
        ← halves]

theorem OK.up (h : OK f j) (a : ℝ) : OK (fun t => a + f (t - a)) (fun t => j (t - a)) := by
  refine ⟨fun t u e => add_lt_add_left (h.mono (sub_lt_sub_right e a)) _,
    fun t => h.pos _,h.meas.comp (measurable_id.sub_const a),fun g => ?_⟩
  rw [lintegral_sub_right_eq_self (fun t => er (j t) * g (a + f t)) a]
  exact (h.jac (fun t => g (a + t))).trans_eq (lintegral_add_left_eq_self g a)

theorem OK.down (h : OK f j) (a : ℝ) : OK (fun t => a - f (a - t)) (fun t => j (a - t)) := by
  refine ⟨fun t u e => sub_lt_sub_left (h.mono (sub_lt_sub_left e a)) a,
    fun t => h.pos _,h.meas.comp (measurable_const.sub measurable_id),fun g => ?_⟩
  rw [lintegral_sub_left_eq_self (fun t => er (j t) * g (a - f t)) a]
  exact (h.jac (fun t => g (a - t))).trans_eq (lintegral_sub_left_eq_self g a)

end Alter
end FH.DT
#print axioms FH.DT.Alter.OK.join
