/-
FH.R15_All. Theorem 0.1 from ONE open proposition, `RZ.NeedH13` (Lemma H.13).
lcb: FH.RiskH.NP.Toll.needCompareU. rules: FH.P84R.needRules. Conditional: NeedH13 is not proved here.
-/
import FH.Toll_Done
import FH.P84R_MatchRules
namespace FH.R15
theorem Theorem_0_1_of_h13 (h : FH.RZ.NeedH13) : FH.A.Theorem_0_1 :=
  FH.RiskH.NP.Toll.Theorem_0_1_of_compare FH.RiskH.NP.Toll.needCompareU FH.P84R.needRules h
#print axioms Theorem_0_1_of_h13
#print axioms FH.RiskH.NP.Toll.needCompareU
end FH.R15
