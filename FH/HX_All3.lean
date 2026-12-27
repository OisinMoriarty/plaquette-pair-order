/-
FH.HX_All3: Theorem 0.1 from two inputs: Lemma A.1 (good local data at a root) and the two inputs of Part H at one slope (`LeftH`).
Part I is proved: I.1 (`I_1'`), I.3, I.6 - I.10, I.13 - I.15.
-/
import FH.HX_All2
import FH.HX_I15
noncomputable section
namespace FH.HX
open FH.HI FH.HR
theorem Theorem_0_1_from_v3 (hA1 : ∀ r, FH.A.IsRoot r → ∃ D : Local, D.Good ∧ D.r = r) (h : ∀ D : Local, D.Good → LeftH D) : FH.A.Theorem_0_1 :=
  Theorem_0_1_from_v2 hA1 h I_15_proof
#print axioms Theorem_0_1_from_v3
end FH.HX
