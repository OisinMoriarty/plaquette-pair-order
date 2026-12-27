/-
FH.R13_All. Theorem 0.1 from THREE residual assertions: lcb, rules, h13.
`trace` is supplied by FH.TR9, `shift` by FH.TT.shift_field, `top` by FH.P84B.top_of_lcb.
Conditional: the three fields below are not proved here.
-/
import FH.TR9_Final
import FH.TT_Interface
noncomputable section
namespace FH.R13
open FH.R5 (Tl item3)
open FH.R6 (prefB CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA FH.R8
open FH.T (pull XF)
open FH.PB (sbas_exists)

structure Assertions13 [FHGR.U.Item3] (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  lcb : ∃ t, FH.CN.C12Bridge D b cst (pull (FH.W.rkF rk₀)) t
  rules : FH.O87.StateRules (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  h13 : FH.HX.Pe.H13x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst)) FH.HY.prof

structure Assumed13 : Prop where
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ cst : CstF,
    @Assertions13 (item3 (bounded T)) D (FH.K.rkK FH.b₀) (sbas_exists hD).some cst ∧
    ∃ t, @CstB6 (item3 (bounded T)) Cf D cst t ∧ @FH.CN.CstLC (item3 (bounded T)) D cst t

theorem Theorem_0_1_of_assumed13 (a : Assumed13) : FH.A.Theorem_0_1 := by
  refine FH.TR9.Theorem_0_1_of_assumedT ⟨fun Cf D hD => ?_⟩
  obtain ⟨T, hT, cst, h, t, h1, h2⟩ := a.onD Cf D hD
  letI := item3 (bounded T)
  exact ⟨T, hT, cst, ⟨h.lcb, h.rules, FH.TT.shift_field hD _ ⟨t, h1⟩, h.h13⟩, t, h1, h2⟩
#print axioms Theorem_0_1_of_assumed13
end FH.R13
