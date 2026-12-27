/-
FH.W19_Lift. SAVV 8 and SAVV 9 at the call sites from the regional form of SAVV 8 (`V84KW.RegionalH`, any lower bound k of the costs).
CONDITIONAL on that form (FH/I6_Item8.lean, in progress).
-/
import FH.V84K_LiftH
import FH.W19_Swap9
namespace FH.W19
open FH.PA FH.PB FH.R6 FH.HI FH.C FH.V84KW
variable [FHGR.U.Item3] {D : FH.HI.Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}
theorem s8_of (hD : D.Good) {k : ℝ → Cst → ℝ} (H : RegionalH (D := D) (SAVV 8) k) : NeedAt rk b cst hor (SAVV (D := D) 8) := needAt_ofH hD H
theorem s9_of (hD : D.Good) {k : ℝ → Cst → ℝ} (H : RegionalH (D := D) (SAVV 8) k) : NeedAt rk b cst hor (SAVV (D := D) 9) := savv_98 (s8_of hD H)
end FH.W19
#print axioms FH.W19.s8_of
#print axioms FH.W19.s9_of
