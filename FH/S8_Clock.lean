/-
FH.S8_Clock. An inherited sublist of the wall carries no more
than the whole gap bill, even on a thin strip.
-/
import FH.S8_Gap
open scoped ENNReal
noncomputable section
namespace FH.S8
open FH FH.R7
variable {P : Params} {s : ℝ} {L M : List Action}

def rawTimes (L : List Action) := L.map (·.t)

theorem gap_charge (hs : 0 < s) (nd : (rawTimes L).Nodup)
    (gap : ((gaps (rawTimes L)).map (bill (qAp P s))).sum ≤ s^(2+P.σ)) (sub : M.Sublist L) :
    gsm (fun g => s^P.σ + lam1 g) ((srt M).map (·.t)) ≤
      s^(2+P.σ) + M.length * (s^P.σ+s^(4*P.σ)) := by
  let q := qAp P s
  have q0 : 0 < q := Real.exp_pos _
  have x : Real.log (1/q) = s^(4*P.σ) := by rw [one_div,Real.log_inv]; unfold q qAp;rw [Real.log_exp,neg_neg]
  have a := sub.map Action.t
  have ord : ((srt L).map (·.t)).Pairwise (· < ·) := List.pairwise_map.mpr (srt_lt nd)
  have sub' : ((srt M).map (·.t)).Sublist ((srt L).map (·.t)) := by
    rw [srt_t,srt_t];exact sorted_sub a nd
  have k := gsm_le (f := fun g => s^P.σ + lam1 g) (f' := bill q)
    (c := s^P.σ+s^(4*P.σ)) (by positivity) (fun z hz => by
      have g : Real.log (1/z) = Real.log (q/z)+s^(4*P.σ) := by
        rw [← x,← Real.log_mul (by positivity) (by positivity)]
        congr 1;field_simp
      have d : lam1 z ≤ bill q z + s^(4*P.σ) := by
        unfold lam1 bill logp
        rw [g]
        exact max_le (add_nonneg (le_max_left _ _) (by positivity)) (add_le_add (le_max_right _ _) le_rfl)
      linarith) (ord.sublist sub')
  rw [List.length_map, (srt_perm M).length_eq] at k
  refine k.trans (add_le_add ((sub_gap q0 sub' ord).1.trans ?_) le_rfl)
  rw [srt_t,← gsm_gaps]
  exact gap

#print axioms gap_charge
end FH.S8
