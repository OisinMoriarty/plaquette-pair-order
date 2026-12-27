/-
FH.W19_Four. The final form from FOUR open statements at the call sites: C3, S1, SAV 2, SAVV 8. CONDITIONAL on exactly these.
SAV 3 comes from SAV 2 (`RQ.sav3_of`), SAVV 9 from SAVV 8 (`W19.savv_98`).
-/
import FH.R21_All
import FH.RQ_Swap
import FH.W19_Swap9
namespace FH.W19
open FH.V84KW FH.R20
theorem full4 (hor : Bool) (c3 : At hor C3) (s1 : At hor S1) (s2 : At hor (SAV 2)) (s8 : At hor (SAVV 8)) : FH.S0.Full :=
  FH.R21.full hor c3 s1 s2 (fun I D hD cst => letI := I; FH.RQ.sav3_of (s2 I D hD cst)) s8
    (fun I D hD cst => letI := I; savv_98 (s8 I D hD cst))
end FH.W19
#print axioms FH.W19.full4
