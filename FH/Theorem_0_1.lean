/-
FH.Theorem_0_1. THE THEOREM, without hypotheses:
r_* exists and is unique, and Theorem 0.1 (statement: FH/A_Model.lean, `FH.A.Theorem_0_1`).
-/
import FH.R23_All
import FH.RQ_S1
import FH.I6_Item8
namespace FH.Main
open FH.V84KW FH.R20
theorem full : FH.S0.Full :=
  FH.R23.full true (fun I D hD cst => @FH.RQ.VV.s1 I D (FH.RZ.bs hD) cst FH.RZ.RK true hD) (fun _ _ hD _ => FH.I6.s8 hD)
/-- **Theorem 0.1** -/
theorem theorem_0_1 : FH.A.Theorem_0_1 := full.2
end FH.Main
#check @FH.Main.theorem_0_1
#print FH.S0.Full
#print FH.A.Theorem_0_1
#print axioms FH.Main.full
#print axioms FH.Main.theorem_0_1
