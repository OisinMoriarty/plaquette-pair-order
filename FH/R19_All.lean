/-
FH.R19_All. FINAL FORM: r_* exists, is unique, and Theorem 0.1, from FOUR open statements:
StageU, IndepU (exact identity of H.7), C3U, C4U (correction terms of H.12). Conditional: these four are not proved here.
-/
import FH.RQ_Close
import FH.S0_Root
namespace FH.R19
theorem full (hor : Bool) (s : RQ.StageU) (i : RQ.IndepU) (c3 : RQ.C3U hor) (c4 : RQ.C4U hor) : FH.S0.Full :=
  FH.S0.full_of (RQ.Theorem_0_1_of_four hor s i c3 c4)
#print axioms full
end FH.R19
