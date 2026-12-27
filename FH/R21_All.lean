/-
FH.R21_All. The exact identity of H.7 (StageU, IndepU) is proved. Still open: C3 and five items of C4
(correction terms). Conditional: the hypotheses of `full` are not proved here.
-/
import FH.R20_All
import FH.W18_Asm
namespace FH.R21
open FH.V84KW FH.R20
theorem indepU : RQ.IndepU := FH.R20.indepU FH.W18.asmP
/-- H.7: the windows and the tied family -/
theorem winU (hor : Bool) : RQ.NeedWinU hor := RQ.needWinU_of_stage hor stageU indepU
theorem full (hor : Bool) (c3 : At hor C3) (s1 : At hor S1) (s2 : At hor (SAV 2)) (s3 : At hor (SAV 3)) (s8 : At hor (SAVV 8))
    (s9 : At hor (SAVV 9)) : FH.S0.Full := FH.R20.full hor FH.W18.asmP c3 s1 s2 s3 s8 s9
#print axioms indepU
#print axioms winU
#print axioms full
end FH.R21
