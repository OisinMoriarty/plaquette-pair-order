/-
The field `rules` from `MarkStep` and the corrected bridge `SimplePath.TestBridge`
(exteriors which are Fine g only) in place of `C12Bridge`; compare `RQ.top_of_test`.
-/
import FH.P84R_RulesOfMark
import FH.Clip_NP_Track_C10
noncomputable section
namespace FH.P84R
open FH.R5 (Tl item3)
open FH.R6 (prefB prefS_of CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.T.U FH.HX FH.P FH.PA FH.R8

/-- The field `rules` from `mark` and the test bridge. -/
theorem rules_of_test : ∃ C₀ : ℝ → ℝ, ∀ [FHGR.U.Item3] {Cf : ℝ → ℝ}, (∀ x, C₀ x ≤ Cf x) →
    ∀ {D : Local}, D.Good → ∀ {b : SBas D} {cst : CstF} {t : Fix3 → Thr},
    CstB6 Cf D cst t → FH.CN.CstLC D cst t →
    (∃ t, FH.RiskH.NP.SimplePath.TestBridge D b cst
      (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) t) →
    MarkStep (modelP D (prefB D b cst)) →
    FH.O87.StateRules (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) := by
  obtain ⟨C,hC⟩ := FH.RiskH.NP.Track.c10_CN
  refine ⟨fun x => max (C x) (FH.R6.CN.C40 x),fun {_ Cf} le {D} hD {b cst t} h₁ h₂ l mark => ?_⟩
  have a : CstB6 C D cst t := FH.HY.CstB6.mono h₁ fun x => (le_max_left _ _).trans (le x)
  have c : CstB6 FH.R6.CN.C40 D cst t :=
    FH.HY.CstB6.mono h₁ fun x => (le_max_right _ _).trans (le x)
  obtain ⟨t₃,h₃⟩ := FH.CT.cht hD b cst
  obtain ⟨_,l⟩ := l
  obtain ⟨t₄,h₄⟩ := FH.RiskH.NP.SimplePath.of_test hD c h₃ l
  have cz := hC hD a h₂ h₃ h₄
  have sy := prefS_of (FH.SY.symT_of hD h₁ (FH.P84S.sym hD (b:=b) h₁))
  have pb := (modelP_cond hD (prefB D b cst) (FH.HX.Pm.G_1_modelP hD (prefB D b cst))
    FH.HX.Pm.G_4_proof).1
  exact rules_of_markStep hD pb cz sy mark

#print axioms rules_of_test
end FH.P84R
