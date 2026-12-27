/-
  Zero normal trace in the weak formulation permits smoothing the zero
  extension as a globally divergence-free field.
-/
import FH.SH_VMoll
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


def WeakZero (U : V → V) : Prop :=
  ∀ f, Smooth f → ip Q U (grad f) = 0

structure SmoothZero (U : V → V) : Prop where
  sm : ∀ i, Smooth fun x => U x i
  zero : ∀ x ∉ Q, U x = 0
  div : ∀ x, ∑ i, grad (fun y => U y i) x i = 0

theorem SmoothZero.cont {U : V → V} (h : SmoothZero U) :
    Continuous U := continuous_pi fun i => (h.sm i).continuous

theorem sm_div {U : V → V} (hU : L2v Q U) (hw : WeakZero U)
    {ψ : V → ℝ} {r : ℝ} (K : Kr ψ r) (x : V) :
    ∑ i, grad (mo ψ (Q.indicator fun x => U x i)) x i = 0 := by
  have s : Smooth (fun t => ψ (x - t)) := K.sm.comp (contDiff_const.sub contDiff_id)
  have h := hw _ s
  unfold ip dot at h
  rw [integral_finset_sum _ (fun i _ => (hU.comp i).mul (L2s_cont (grad_cont s i)))] at h
  simp only [K.refl_grad, mul_neg, integral_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [mo_grad K (indL (hU.comp i)), ← integral_indicator meas_Q]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Q <;> simp [hy]

theorem sm_zero {U : V → V} (hU : L2v Q U) (hw : WeakZero U) {ε : ℝ} (hε : 0 < ε) :
    ∃ W, SmoothZero W ∧ en Q (fun x => W x - U x) ≤ ε := by
  have hε' : er (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  choose T hT R hR H using fun i => sm_approx (indM (hU.comp i)) (ind_N2 (hU.comp i)) hε'
  let t := Finset.univ.inf' Finset.univ_nonempty T
  have t1 : 1 < t := (Finset.lt_inf'_iff _).2 fun i _ => hT i
  let r := min ((t-1)/2) (Finset.univ.inf' Finset.univ_nonempty R)
  have r0 : 0 < r := lt_min (by linarith) ((Finset.lt_inf'_iff _).2 fun i _ => hR i)
  obtain ⟨ψ,K⟩ := Kr.ex r0
  let W : V → V := fun x i => mo ψ (Q.indicator fun y => U y i) (dl t x)
  have hsm : ∀ i, Smooth fun x => W x i := fun i =>
    dl_smooth (mo_smooth K (indL (hU.comp i))) t
  have hW : SmoothZero W := by
    refine ⟨hsm,fun x hx => funext fun i => sm_out K t1 (min_le_left _ _) hx,fun x => ?_⟩
    unfold W
    simp_rw [fun i => dl_grad (mo_smooth K (indL (hU.comp i))) t, ← Finset.mul_sum,
      sm_div hU hw K, mul_zero]
  refine ⟨W,hW,?_⟩
  let L := (L2v_cont hW.cont).sub hU
  unfold en FHE.sq
  rw [integral_finset_sum _ (fun i _ => (L.comp i).isq)]
  calc
    _ ≤ ∑ _i : Fin 3, ε / 3 := Finset.sum_le_sum fun i _ =>
      int_N2 (L.comp i) (by positivity) (le_trans
        (le_of_eq (setLIntegral_congr_fun meas_Q fun x hx => by
          simp only [W, Pi.sub_apply, Set.indicator_of_mem hx]))
        (H i t t1.le (Finset.inf'_le _ (Finset.mem_univ i)) r
          ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))) ψ K))
    _ = ε := by simp; ring

#print axioms sm_div
#print axioms sm_zero
end FH.QG.SH.VF
