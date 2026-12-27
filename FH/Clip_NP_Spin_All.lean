/-
Specialize the original HY_All argument using the retained paired input.
-/
import FH.Clip_NP_Spin_H1
import FH.Clip_NP_Spin_S14
open FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open FH.HR FH.HX FH.HX.Pe FH.T.U FH.T.U.X

noncomputable section
namespace FH.RiskH.NP.Route
open FH.HY

theorem partH_prefB : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (_hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 t5 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → SimplePath.Paired D b cst rk t4 → TopBr D b cst rk t5 → A11 D b → ∀ Clow > 0, LCin rk (FH.P.modelP D (prefB D b cst)) Clow → H13x rk D (FH.P.modelP D (prefB D b cst)) prof →
      H1hypU rk D (FH.P.modelP D (prefB D b cst)) ∧ H14x rk D (FH.P.modelP D (prefB D b cst)) ∧ H15x rk D (FH.P.modelP D (prefB D b cst)) ∧ H16x rk D (FH.P.modelP D (prefB D b cst)) := by
  obtain ⟨C1, H1⟩ := Route.H1p_of
  obtain ⟨C2, H2⟩ := Route.S14x_of
  refine ⟨fun x => max (C1 x) (C2 x), fun {_ D} hD {b cst rk t1 t4 t5} h1 hLC h4 h5 hA Clow hCl hlc h13 => ?_⟩
  exact partH_modelP hD rk _ prof_ok (H1 hD (CstB6.mono h1 fun x => le_max_left _ _) hLC h4 h5 Clow hCl hlc) (H2 hD (CstB6.mono h1 fun x => le_max_right _ _) hLC h4 h5 hA Clow hCl hlc) h13

end FH.RiskH.NP.Route
#print axioms FH.RiskH.NP.Route.partH_prefB
