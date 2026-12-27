/-
FH.HX_All: Theorem 0.1 from a shorter list: I.6 - I.10 are now theorems.
-/
import FH.HR_All
import FH.HX_I8
import FH.HX_I9
import FH.HX_I10
noncomputable section
namespace FH.HX
open FH.HI FH.HR
theorem Theorem_0_1_from_v1 (hA1 : ∀ r, FH.A.IsRoot r → ∃ D : Local, D.Good ∧ D.r = r) (h : ∀ D : Local, D.Good → Left D) (h15 : I_15) : FH.A.Theorem_0_1 :=
  Theorem_0_1_from hA1 h I_6_proof I_7_proof I_8_proof I_9_proof I_10_proof h15
#print axioms Theorem_0_1_from_v1
end FH.HX
