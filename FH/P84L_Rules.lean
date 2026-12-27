/-
The field `rules` from the matching of the slab tests alone.
-/
import FH.P84L_Final
import FH.P84R_RulesOfMark
noncomputable section
namespace FH.P84L
open FH.R5 (Tl item3)
open FH.R6 (prefB CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.T.U FH.HX FH.P FH.PA FH.R8 FH.P84R

theorem mark_actual [FHGR.U.Item3] (h : Matching) (D : Local) (b : SBas D) (cst : CstF) :
    MarkStep (modelP D (prefB D b cst)) :=
  mark_step (fun F q μ L => pref_loose F q μ L) h

theorem rules_of_matching (h : Matching) : ∃ C₀ : ℝ → ℝ, ∀ [FHGR.U.Item3] {Cf : ℝ → ℝ},
    (∀ x, C₀ x ≤ Cf x) →
    ∀ {D : Local}, D.Good → ∀ {b : SBas D} {cst : CstF} {t : Fix3 → Thr},
    CstB6 Cf D cst t → FH.CN.CstLC D cst t →
    (∃ t, FH.CN.C12Bridge D b cst (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) t) →
    FH.O87.StateRules (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) := by
  obtain ⟨C,r⟩ := rules_of_mark
  exact ⟨C,fun {_ _} le {D} hD {b cst _} h₁ h₂ l => r le hD h₁ h₂ l (mark_actual h D b cst)⟩

#print axioms mark_actual
#print axioms rules_of_matching
end FH.P84L
