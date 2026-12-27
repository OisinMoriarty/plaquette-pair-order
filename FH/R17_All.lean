/-
FH.R17_All. Theorem 0.1 from TWO open parts of H.13: `RQ.NeedWinU` (H.7 for the windows)
and `C86Q.Final.NeedFieldU` (correction terms). (H12): FH.B86.needH9U. Ratio: FH.RQ.ratioU.
Conditional: the two are not proved here.
-/
import FH.R16_All
import FH.B86_Interface
import FH.RQ_Exact
namespace FH.R17
open FH
theorem Theorem_0_1_of_win_field (hor : Bool) (w : RQ.NeedWinU hor) (fi : FH.C86Q.Final.NeedFieldU hor) : FH.A.Theorem_0_1 :=
  FH.R16.Theorem_0_1_of_three hor (FH.B86.needH9U hor) (RQ.needExactU_of hor w) fi
#print axioms Theorem_0_1_of_win_field
#print axioms FH.B86.needH9U
end FH.R17
