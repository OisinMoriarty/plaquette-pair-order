/-
FH.R11_All. Theorem 0.1 from SIX residual assertions. Compared with R10: `topBr` (which lacked the local
conditions LC_j as a premise) is replaced by the smaller statement `shift` (translation of the torus stages), via FH/CY_HShiftAll.
Conditional: the six fields below are not proved here.
-/
import FH.R10_All
import FH.CY_HShiftAll
noncomputable section
namespace FH.R11
open FH.R5 (Tl item3)
open FH.R6 (prefB CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA FH.R8
open FH.T (pull XF)
open FH.PB (sbas_exists)

structure Assertions11 [FHGR.U.Item3] (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  lcb : ∃ t, FH.CN.C12Bridge D b cst (pull (FH.W.rkF rk₀)) t
  top : TopStepS (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  trace : FHGR.U.TraceB (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  rules : FH.O87.StateRules (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  shift : ∃ t, FH.CY.GT.NeedShift D b cst t
  h13 : FH.HX.Pe.H13x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst)) FH.HY.prof

structure Assumed11 : Prop where
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ cst : CstF,
    @Assertions11 (item3 (bounded T)) D (FH.K.rkK FH.b₀) (sbas_exists hD).some cst ∧
    ∃ t, @CstB6 (item3 (bounded T)) Cf D cst t ∧ @FH.CN.CstLC (item3 (bounded T)) D cst t

theorem Theorem_0_1_of_assumed11 (a : Assumed11) : FH.A.Theorem_0_1 := by
  refine FH.CY.GT.Theorem_0_1_of_shift ⟨fun Cf D hD => ?_⟩
  obtain ⟨T, hT, cst, h, t, h1, h2⟩ := a.onD Cf D hD
  letI := item3 (bounded T)
  exact ⟨T, hT, cst, ⟨h.lcb, FH.P84S.sym hD h1, h.top, h.trace, h.rules, h.shift, h.h13⟩, t, h1, h2⟩
#print axioms Theorem_0_1_of_assumed11
end FH.R11
