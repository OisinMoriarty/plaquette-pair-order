/-
FH.R10_All. Theorem 0.1 from SIX residual assertions: `cht` (FH.CT.cht) and `sym` (FH.P84S.sym) are proved.
Conditional: the six fields below are not proved here.
-/
import FH.R9_All
import FH.P84S_Sym
noncomputable section
namespace FH.R10
open FH.R5 (Tl item3)
open FH.R6 (prefB CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA FH.R8 FH.R9
open FH.T (pull XF)
open FH.PB (sbas_exists)

structure Assertions10 [FHGR.U.Item3] (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  lcb : ∃ t, FH.CN.C12Bridge D b cst (pull (FH.W.rkF rk₀)) t
  top : TopStepS (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  trace : FHGR.U.TraceB (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  rules : FH.O87.StateRules (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  topBr : ∃ t, FH.HY.TopBr D b cst (pull (FH.W.rkF rk₀)) t
  h13 : FH.HX.Pe.H13x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst)) FH.HY.prof

structure Assumed10 : Prop where
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ cst : CstF,
    @Assertions10 (item3 (bounded T)) D (FH.K.rkK FH.b₀) (sbas_exists hD).some cst ∧
    ∃ t, @CstB6 (item3 (bounded T)) Cf D cst t ∧ @FH.CN.CstLC (item3 (bounded T)) D cst t

theorem Theorem_0_1_of_assumed10 (a : Assumed10) : FH.A.Theorem_0_1 := by
  refine Theorem_0_1_of_assumed9 ⟨fun Cf D hD => ?_⟩
  obtain ⟨T, hT, cst, h, t, h1, h2⟩ := a.onD Cf D hD
  letI := item3 (bounded T)
  exact ⟨T, hT, cst, ⟨h.lcb, FH.P84S.sym hD h1, h.top, h.trace, h.rules, h.topBr, h.h13⟩, t, h1, h2⟩
#print axioms FH.P84S.sym
#print axioms Theorem_0_1_of_assumed10
end FH.R10
