/-
`FH.RZ.NeedRules` without further hypothesis: `Matching` (P84R_Match) gives `MarkStep`
(P84L_Final) for every model of the chosen form, and `needRules_of_mark` the field `rules`.
-/
import FH.P84R_Match
import FH.P84R_NeedRules
import FH.P84R_RulesOfTest
import FH.P84L_Rules
noncomputable section
namespace FH.P84R
open FH.R5 (Tl item3)
open FH.R6 (prefB CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.T.U FH.HX FH.P FH.PA FH.R8

/-- the lateral opening for the actual prefix -/
theorem mark_modelP [FHGR.U.Item3] (D : Local) (b : SBas D) (cst : CstF) :
    MarkStep (modelP D (prefB D b cst)) := P84L.mark_actual matching D b cst

theorem needMark : NeedMark := ⟨fun _ => 0,fun T D hD cst _ _ => by
  letI := item3 T
  exact mark_modelP D (FH.RZ.bs hD) cst⟩

/-- **Steps 2 and 3 of G.10**: the premise `NeedRules` of `FH.RZ.Theorem_0_1_of_needs`. -/
theorem needRules : FH.RZ.NeedRules := needRules_of_mark needMark

/-- The field `rules` for any basis, from the constants and the test bridge. -/
theorem rules_field : ∃ C₀ : ℝ → ℝ, ∀ [FHGR.U.Item3] {Cf : ℝ → ℝ}, (∀ x, C₀ x ≤ Cf x) →
    ∀ {D : Local}, D.Good → ∀ {b : SBas D} {cst : CstF} {t : Fix3 → Thr},
    CstB6 Cf D cst t → FH.CN.CstLC D cst t →
    (∃ t, FH.RiskH.NP.SimplePath.TestBridge D b cst
      (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) t) →
    FH.O87.StateRules (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) := by
  obtain ⟨C,r⟩ := rules_of_test
  exact ⟨C,fun {_ _} le {D} hD {b cst _} h₁ h₂ l => r le hD h₁ h₂ l (mark_modelP D b cst)⟩

/-- Theorem 0.1 from the two other needs. -/
theorem Theorem_0_1_of_two (l : FH.RZ.NeedLcb) (h : FH.RZ.NeedH13) : FH.A.Theorem_0_1 :=
  FH.RZ.Theorem_0_1_of_needs l needRules h

#print axioms mark_modelP
#print axioms needRules
#print axioms rules_field
#print axioms Theorem_0_1_of_two
end FH.P84R
