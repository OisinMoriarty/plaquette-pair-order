/-
The field `rules` of `Assertions12` from the lateral opening of one marked slab (`MarkStep`),
the field `lcb` of the same record and the constants: the other inputs (`Pbd`, `PrefS`, C.10)
are derived as in R8_All to R12_All.
-/
import FH.P84R_LocalOfMark
import FH.R12_All
noncomputable section
namespace FH.P84R
open FH.R5 (Tl item3)
open FH.R6 (prefB prefS_of CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.T.U FH.HX FH.P FH.PA FH.R8

/-- The field `rules`, from `mark` alone and what the record of R12_All gives. -/
theorem rules_of_mark : ∃ C₀ : ℝ → ℝ, ∀ [FHGR.U.Item3] {Cf : ℝ → ℝ}, (∀ x, C₀ x ≤ Cf x) →
    ∀ {D : Local}, D.Good → ∀ {b : SBas D} {cst : CstF} {t : Fix3 → Thr},
    CstB6 Cf D cst t → FH.CN.CstLC D cst t →
    (∃ t, FH.CN.C12Bridge D b cst (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) t) →
    MarkStep (modelP D (prefB D b cst)) →
    FH.O87.StateRules (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) := by
  obtain ⟨C,hC⟩ := FH.CN.c10_CN
  refine ⟨fun x => max (C x) (FH.R6.CN.C40 x),fun {_ Cf} le {D} hD {b cst t} h₁ h₂ l mark => ?_⟩
  have a : CstB6 C D cst t := FH.HY.CstB6.mono h₁ fun x => (le_max_left _ _).trans (le x)
  have c : CstB6 FH.R6.CN.C40 D cst t :=
    FH.HY.CstB6.mono h₁ fun x => (le_max_right _ _).trans (le x)
  obtain ⟨t₃,h₃⟩ := FH.CT.cht hD b cst
  obtain ⟨t₄,h₄⟩ := (FH.CN.lcb_iff_c12 hD c h₃).mpr l
  have cz := hC hD a h₂ h₃ h₄
  have sy := prefS_of (FH.SY.symT_of hD h₁ (FH.P84S.sym hD (b:=b) h₁))
  have pb := (modelP_cond hD (prefB D b cst) (FH.HX.Pm.G_1_modelP hD (prefB D b cst))
    FH.HX.Pm.G_4_proof).1
  exact rules_of_markStep hD pb cz sy mark

/-- the type is literally that of the field -/
example [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF}
    (o : FH.R12.Assertions12 D (FH.K.rkK FH.b₀) b cst) :
    FH.O87.StateRules (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) := o.rules

/-- The record with `rules` replaced by `mark`. -/
structure AssertionsMark [FHGR.U.Item3] (D : Local) (b : SBas D) (cst : CstF) : Prop where
  lcb : ∃ t, FH.CN.C12Bridge D b cst (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) t
  trace : FHGR.U.TraceB (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst))
  mark : MarkStep (modelP D (prefB D b cst))
  shift : ∃ t, FH.CY.GT.NeedShift D b cst t
  h13 : FH.HX.Pe.H13x (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) D (modelP D (prefB D b cst)) FH.HY.prof

/-- `rules_of_mark` fits the record: the five fields of R12_All from the ones above. -/
theorem assertions12_of_mark : ∃ C₀ : ℝ → ℝ, ∀ [FHGR.U.Item3] {Cf : ℝ → ℝ}, (∀ x, C₀ x ≤ Cf x) →
    ∀ {D : Local}, D.Good → ∀ {b : SBas D} {cst : CstF} {t : Fix3 → Thr},
    CstB6 Cf D cst t → FH.CN.CstLC D cst t → AssertionsMark D b cst →
    FH.R12.Assertions12 D (FH.K.rkK FH.b₀) b cst := by
  obtain ⟨C₀,h⟩ := rules_of_mark
  exact ⟨C₀,fun {_ _} le {_} hD {_ _ _} h₁ h₂ o =>
    ⟨o.lcb,o.trace,h le hD h₁ h₂ o.lcb o.mark,o.shift,o.h13⟩⟩

#print axioms rules_of_mark
#print axioms assertions12_of_mark
end FH.P84R
