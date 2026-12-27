/-
Restricting a clock to any subset of its distinct times can only lower its successive log-gap sum.
-/
import FH.C8_Good
import FH.GR_15
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FHGR
variable {l l' : List ℝ} {q : ℝ} {φ : ℝ → ℝ}

theorem first_gap (f0 : ∀ x, 0 ≤ φ x) (fa : ∀ x y, 0 < x → x ≤ y → φ y ≤ φ x)
    (s : l'.Sublist l) (a : ℝ) (h : (a :: l).Pairwise (· < ·)) :
    nx φ a l' ≤ nx φ a l := by
  cases l with
  | nil => have := List.sublist_nil.mp s;subst l';exact le_rfl
  | cons b l =>
    cases l' with
    | nil => exact f0 _
    | cons c l' =>
      have hm := s.subset (List.mem_cons_self (a:=c) (l:=l'))
      have b0 := (List.pairwise_cons.1 h).1 b (by simp)
      have bc : b ≤ c := by
        rcases List.mem_cons.1 hm with h'|h'
        · exact h'.symm.le
        · exact ((List.pairwise_cons.1 (List.pairwise_cons.1 h).2).1 c h').le
      exact fa _ _ (sub_pos.mpr b0) (sub_le_sub_right bc _)

theorem gap_sub (f0 : ∀ x, 0 ≤ φ x) (fa : ∀ x y, 0 < x → x ≤ y → φ y ≤ φ x)
    (s : l'.Sublist l) (hl : l.Pairwise (· < ·)) : gs φ l' ≤ gs φ l := by
  induction s with
  | slnil => exact le_rfl
  | @cons l' l a s ih =>
    rw [gs_cons]
    apply (ih (List.pairwise_cons.mp hl).2).trans
    exact le_add_of_nonneg_left (by cases l <;> simp [FHGR.nx,f0])
  | @cons₂ a l' l s ih =>
    rw [gs_cons,gs_cons]
    exact add_le_add (first_gap f0 fa s _ hl) (ih (List.pairwise_cons.mp hl).2)

theorem log_gaps (q0 : 0 ≤ q) (hl : l.Nodup) (hl' : l'.Nodup) (s : l' ⊆ l) :
    ((gaps l').map fun t => logp (q/t)).sum ≤ ((gaps l).map fun t => logp (q/t)).sum := by
  let v := l.mergeSort fun a b => decide (a ≤ b)
  let w := v.filter (fun t => decide (t ∈ l'))
  have pv : v.Perm l := List.mergeSort_perm _ _
  have pw : w.Sublist v := List.filter_sublist
  have hn := pv.symm.nodup hl
  have ps : w.Perm l' := by
    refine (List.perm_ext_iff_of_nodup (hn.sublist pw) hl').mpr fun a => ?_
    simp only [w,List.mem_filter,decide_eq_true_eq,pv.mem_iff]
    exact and_iff_right_of_imp fun ha => s ha
  have ht : v.Pairwise (· < ·) := (List.sorted_mergeSort' (· ≤ ·) l).lt_of_le hn
  rw [← QG.SH.B.gaps_order pv,← QG.SH.B.gaps_order ps,gaps_sorted ht,gaps_sorted (ht.sublist pw)]
  exact gap_sub (fun _ => logp_nn _) (fun _ _ hx h => logp_anti q0 hx h) pw ht

end FH.C8
#print axioms FH.C8.log_gaps
