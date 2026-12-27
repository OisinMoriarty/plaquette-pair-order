/-
FH.W19_Swap9. SAVV 9 at the call sites follows from SAVV 8 (`savv_98`): `I6.avv_98` is the exact exchange T4 m 9 = T4 m 8 with the same V;
here only the lift through `NeedAt.mono`. No constant, threshold or cost changes.
-/
import FH.I6_Swap
import FH.V84K_WireItems
set_option linter.unusedVariables false
namespace FH.W19
open FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q FH.C FH.V84KW
variable [FHGR.U.Item3] {D : FH.HI.Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}
theorem savv_98 (h : NeedAt rk b cst hor (SAVV 8)) : NeedAt rk b cst hor (SAVV 9) := by
  refine h.mono ?_
  intro b ε P hor L J _ _ c R₀ N h₂ B g d cs k
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  exact FH.I6.avv_98 k
end FH.W19
#print axioms FH.W19.savv_98
