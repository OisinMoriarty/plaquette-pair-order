/-
FH.R9_All. Theorem 0.1 from the residual assertions WITHOUT the field `cht`, now proved (`FH.CT.cht`).
Conditional: the seven fields below are not proved here.
-/
import FH.R8_All
import FH.CT_Chart
noncomputable section
namespace FH.R9
open FH.R5 (Tl item3)
open FH.R6 (prefB CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA FH.R8
open FH.T (pull XF)
open FH.PB (sbas_exists)

structure Assertions9 [FHGR.U.Item3] (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  lcb : ∃ t, FH.CN.C12Bridge D b cst (pull (FH.W.rkF rk₀)) t
  sym : FH.SY.SymR D b cst
  top : TopStepS (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  trace : FHGR.U.TraceB (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  rules : FH.O87.StateRules (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  topBr : ∃ t, FH.HY.TopBr D b cst (pull (FH.W.rkF rk₀)) t
  h13 : FH.HX.Pe.H13x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst)) FH.HY.prof

theorem Assertions9.to8 [FHGR.U.Item3] {T : Tl} {D : Local} (hD : D.Good) {rk₀ : FH.B.RankRule} {b : SBas D} {cst : CstF}
    (a : Assertions9 D rk₀ b cst) : Assertions8 T D rk₀ b cst :=
  ⟨FH.CT.cht hD b cst, a.lcb, a.sym, a.top, a.trace, a.rules, a.topBr, a.h13⟩

structure Assumed9 : Prop where
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ cst : CstF,
    @Assertions9 (item3 (bounded T)) D (FH.K.rkK FH.b₀) (sbas_exists hD).some cst ∧
    ∃ t, @CstB6 (item3 (bounded T)) Cf D cst t ∧ @FH.CN.CstLC (item3 (bounded T)) D cst t

theorem Theorem_0_1_of_assumed9 (a : Assumed9) : FH.A.Theorem_0_1 := by
  refine Theorem_0_1_of_assumed8 ⟨fun Cf D hD => ?_⟩
  obtain ⟨T, hT, cst, h, hc⟩ := a.onD Cf D hD
  letI := item3 (bounded T)
  exact ⟨T, hT, cst, { h.to8 (T := bounded T) hD with cstB := hc }⟩
#print axioms FH.CT.cht
#print axioms Theorem_0_1_of_assumed9
end FH.R9
