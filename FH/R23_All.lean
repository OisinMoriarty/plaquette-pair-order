/-
FH.R23_All. TWO open statements: S1, SAVV 8. Conditional: they are not proved here.
-/
import FH.R22_C3
import FH.I1_SAV2
namespace FH.R23
open FH.V84KW FH.R20
theorem full (hor : Bool) (s1 : At hor S1) (s8 : At hor (SAVV 8)) : FH.S0.Full :=
  FH.R22.full hor s1 (fun _ _ hD _ => FH.I1.sav2 hD) s8
#print axioms full
end FH.R23
