/-
FH.R22_C3. THREE open statements: S1, SAV 2, SAVV 8. C3 is proved (`FH.K9.c3`), SAV 3 and SAVV 9 follow.
Conditional: the hypotheses of `full` are not proved here.
-/
import FH.W19_Four
import FH.K9_C3
namespace FH.R22
open FH.V84KW FH.R20
theorem c3 (hor : Bool) : At hor C3 := fun _ _ hD _ => FH.K9.c3 hD
theorem full (hor : Bool) (s1 : At hor S1) (s2 : At hor (SAV 2)) (s8 : At hor (SAVV 8)) : FH.S0.Full :=
  FH.W19.full4 hor (c3 hor) s1 s2 s8
#print axioms c3
#print axioms full
end FH.R22
