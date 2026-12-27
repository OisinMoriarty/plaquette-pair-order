/-
FH.R12_All. Theorem 0.1 from FIVE residual assertions: `top` follows from `lcb` (P84B.top_of_lcb).
Conditional: the five fields below are not proved here.
-/
import FH.R11_All
import FH.P84B_Terminal
noncomputable section
namespace FH.R12
open FH.R5 (Tl item3)
open FH.R6 (prefB CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA FH.R8
open FH.T (pull XF)
open FH.PB (sbas_exists)

structure Assertions12 [FHGR.U.Item3] (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  lcb : ∃ t, FH.CN.C12Bridge D b cst (pull (FH.W.rkF rk₀)) t
  trace : FHGR.U.TraceB (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  rules : FH.O87.StateRules (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  shift : ∃ t, FH.CY.GT.NeedShift D b cst t
  h13 : FH.HX.Pe.H13x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst)) FH.HY.prof

structure Assumed12 : Prop where
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ cst : CstF,
    @Assertions12 (item3 (bounded T)) D (FH.K.rkK FH.b₀) (sbas_exists hD).some cst ∧
    ∃ t, @CstB6 (item3 (bounded T)) Cf D cst t ∧ @FH.CN.CstLC (item3 (bounded T)) D cst t

theorem Theorem_0_1_of_assumed12 (a : Assumed12) : FH.A.Theorem_0_1 := by
  obtain ⟨C₀, h0⟩ := P84B.top_of_lcb
  refine FH.R11.Theorem_0_1_of_assumed11 ⟨fun Cf D hD => ?_⟩
  obtain ⟨T, hT, cst, h, t, h1, h2⟩ := a.onD (fun x => max (Cf x) (C₀ x)) D hD
  letI := item3 (bounded T)
  have k0 : CstB6 C₀ D cst t := FH.HY.CstB6.mono h1 (fun _ => le_max_right _ _)
  have k1 : CstB6 Cf D cst t := FH.HY.CstB6.mono h1 (fun _ => le_max_left _ _)
  exact ⟨T, hT, cst, ⟨h.lcb, h0 (bounded_ok hT) (fun _ => le_rfl) hD k0 h2 h.lcb, h.trace, h.rules, h.shift, h.h13⟩, t, k1, h2⟩
#print axioms Theorem_0_1_of_assumed12
end FH.R12
