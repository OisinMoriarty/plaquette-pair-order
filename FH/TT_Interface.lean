/-
TT, exported results: translation of the stages of the torus, across both seams.
shift_field has exactly the type of the field `shift` (FH/R11_All, FH/R12_All); its hypotheses D.Good and
CstB6 are given next to that field. Hence Theorem 0.1 from the FOUR other fields (Assumed_TT), which are
not proved here.
-/
import FH.TT_Final
import FH.TT_Data
import FH.R12_All
noncomputable section
namespace FH.TT
open FH.R5 (Tl item3)
open FH.R6 (prefB CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA FH.R8
open FH.T (pull XF)
open FH.PB (sbas_exists)

theorem shift_field [FHGR.U.Item3] {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) (b : SBas D) {cst : CstF}
    (h : ∃ t, CstB6 Cf D cst t) : ∃ t, FH.CY.GT.NeedShift D b cst t :=
  h.elim fun _ h => need_shift hD b h

structure Assertions_TT [FHGR.U.Item3] (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  lcb : ∃ t, FH.CN.C12Bridge D b cst (pull (FH.W.rkF rk₀)) t
  trace : FHGR.U.TraceB (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  rules : FH.O87.StateRules (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  h13 : FH.HX.Pe.H13x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst)) FH.HY.prof

structure Assumed_TT : Prop where
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ cst : CstF,
    @Assertions_TT (item3 (bounded T)) D (FH.K.rkK FH.b₀) (sbas_exists hD).some cst ∧
    ∃ t, @CstB6 (item3 (bounded T)) Cf D cst t ∧ @FH.CN.CstLC (item3 (bounded T)) D cst t

/-- conditional on the four fields lcb, trace, rules, h13 -/
theorem Theorem_0_1_of_four (a : Assumed_TT) : FH.A.Theorem_0_1 := by
  refine FH.R12.Theorem_0_1_of_assumed12 ⟨fun Cf D hD => ?_⟩
  obtain ⟨T,hT,cst,h,t,h1,h2⟩ := a.onD Cf D hD
  letI := item3 (bounded T)
  exact ⟨T,hT,cst,⟨h.lcb,h.trace,h.rules,shift_field hD _ ⟨t,h1⟩,h.h13⟩,t,h1,h2⟩
end FH.TT
#print axioms FH.TT.shift_field
#print axioms FH.TT.Theorem_0_1_of_four
#print axioms FH.TT.need_data
#print axioms FH.TT.inv_of
#print axioms FH.TT.core
/-- the type of shift_field is the field itself -/
example [FHGR.U.Item3] {Cf : ℝ → ℝ} {D : FH.HI.Local} (hD : D.Good) (rk : FH.B.RankRule) (b : FH.PA.SBas D)
    {cst : FH.PA.CstF} (h : ∃ t, FH.R6.CstB6 Cf D cst t) (a : FH.TT.Assertions_TT D rk b cst) :
    FH.R12.Assertions12 D rk b cst := ⟨a.lcb,a.trace,a.rules,FH.TT.shift_field hD b h,a.h13⟩
