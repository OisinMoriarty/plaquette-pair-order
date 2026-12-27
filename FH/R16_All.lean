/-
FH.R16_All. Theorem 0.1 from the THREE open parts of H.13 (FH/C86Q_Final.lean).
Conditional: NeedH9U, NeedExactU, NeedFieldU are not proved here.
-/
import FH.R15_All
import FH.C86Q_TAll
namespace FH.R16
theorem Theorem_0_1_of_three (hor : Bool) (h9 : FH.C86Q.Final.NeedH9U hor) (ex : FH.C86Q.Final.NeedExactU hor)
    (fi : FH.C86Q.Final.NeedFieldU hor) : FH.A.Theorem_0_1 :=
  FH.R15.Theorem_0_1_of_h13 (FH.C86Q.Final.needH13_of hor h9 ex fi)
#print axioms Theorem_0_1_of_three
end FH.R16
