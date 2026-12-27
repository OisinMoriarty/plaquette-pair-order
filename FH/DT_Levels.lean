/-
Level costs, their joint measurability, and a comparison with the two D.9 bad-face costs.
-/
import FH.DT_Moment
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

open Classical
variable {P : Params} {m : ℕ} {hm : 0 < m} {j : ℕ} {r : ℝ} {Q : Box} {lam : Record}
def bdL (P : Params) (r : ℝ) (j : ℕ) (Q : Box) (lam : Record) : ℝ :=
  ∑ T ∈ tilesAt j, if Bad P P.h₀ Q lam T then r^3 else 0

theorem trL_nn (hr : 0 ≤ r) : 0 ≤ trL P r j Q lam :=
  Finset.sum_nonneg fun T _ => mul_nonneg (by positivity) (le_min (sq_nonneg _) (abs_nonneg _))
theorem bdL_nn (hr : 0 ≤ r) : 0 ≤ bdL P r j Q lam :=
  Finset.sum_nonneg fun T _ => by split <;> positivity

theorem jm_tr : JM (cutX m hm (trL P r j)) := by
  intro p w n ev
  unfold cutX trL
  exact Measurable.ennreal_ofReal (Finset.measurable_sum _ fun T _ => measurable_const.mul
    (hf_meas (((flux_dm (TT'_meas m) (cut_QM m hm p) (cut_RM m p w ev) P T).measb).div_const _)))

theorem jm_bd : JM (cutX m hm (bdL P r j)) := by
  intro p w n ev
  unfold cutX bdL
  exact Measurable.ennreal_ofReal (Finset.measurable_sum _ fun T _ =>
    .ite (bad_ms (TT'_meas m) (cut_QM m hm p) (cut_RM m p w ev) P _ T) measurable_const measurable_const)

theorem jm_bs : JM (cutX m hm (bsL P r j)) := by
  intro p w n ev
  unfold cutX bsL
  exact Measurable.ennreal_ofReal (Finset.measurable_sum _ fun T _ =>
    .ite (bad_ms (TT'_meas m) (cut_QM m hm p) (cut_RM m p w ev) P _ T) measurable_const measurable_const)

theorem act_space {y : Site × ℝ} {h : THist} {a : Action} (ha : a ∈ (cutRec m y h).acts) :
    a.f.temporal = false := by
  obtain ⟨l,h1,h2⟩ := List.mem_flatten.1 ha
  obtain ⟨⟨t,e⟩,_,h3⟩ := List.mem_map.1 h1
  subst l
  cases e with
  | pin => simp [cutActs] at h2
  | move x hor a b a' b' =>
    unfold cutActs at h2
    dsimp only at h2
    split_ifs at h2 <;> simp at h2
    all_goals rcases h2 with rfl|rfl <;> rfl

theorem no_time_act {y : Site × ℝ} {h : THist} {T : Tile} (ht : T.f.temporal = true) :
    onTile Q (cutRec m y h) T = [] := by
  refine List.filter_eq_nil_iff.2 fun a ha he => ?_
  have H := (of_decide_eq_true he).1
  have hc := act_space ha
  simp [H,ht] at hc

theorem time_bad {y : Site × ℝ} {h : THist} {T : Tile} (ht : T.f.temporal = true)
    (bad : Bad P P.h₀ Q (cutRec m y h) T) :
    ¬ Mobile (T.sites Q) (cutRec m y h).whi ∨ P.h₀ * T.width Q^2 ≤
      |(NP Q (cutRec m y h).whi T : ℝ) - P.ν * (T.sites Q).card| := by
  have hf : |flux P Q (cutRec m y h) T| = |(NP Q (cutRec m y h).whi T : ℝ) - P.ν * (T.sites Q).card| := by
    unfold flux
    rw [no_time_act ht]
    cases e : T.f <;> simp [e,Face.temporal] at ht
    all_goals simp [cutRec_words,sumDn]
    exact abs_sub_comm _ _
  unfold Bad at bad
  simp only [ht,if_true,cutRec_words,ite_self,hf] at bad
  rcases bad with h|h|h
  · exact Or.inr h.le
  · exact Or.inr h.le
  · exact Or.inl h

theorem bd_le (hr : 0 ≤ r) (hw : ∀ T ∈ tilesAt j, T.width Q = r) (y : Site × ℝ) (h : THist) :
    bdL P r j Q (cutRec m y h) ≤ bsL P r j Q (cutRec m y h) + btL P r j Q (cutRec m y h) := by
  unfold bdL bsL btL
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T hT => ?_
  cases ht : T.f.temporal with
  | false => simp
  | true =>
    simp only [Bool.true_eq_false,if_false,zero_add,if_true]
    by_cases b : Bad P P.h₀ Q (cutRec m y h) T
    · have v := time_bad ht b
      rw [hw T hT] at v
      rw [if_pos b,if_pos v]
    · rw [if_neg b]
      split <;> positivity

theorem level_width {T : Tile} (h : T ∈ tilesAt j) : T.width Q = rj Q.s j := by
  unfold Tile.width rj
  rw [(mem_tilesAt_D.1 h).1]

end FH.DT
#print axioms FH.DT.bd_le
#print axioms FH.DT.jm_bd

