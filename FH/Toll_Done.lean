/-
Toll: NeedCompare from Clip.merged_view, and the closing theorem without this field.
Valid only when the axiom print below shows no sorryAx (it then rests on a complete Clip_Merge).
-/
import FH.Toll_Compare
import FH.Clip_Merge
import FH.Toll_Close
open FH.C FH.PA FH.PB
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.R6 FH.R6.CN

theorem mergedView : MergedView :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd h he R hG hU ht hf hc hk σ hm hl s1 s2 s3 hB =>
    Clip.merged_view hd h he R hG hU ht hf hc hk σ hm hl s1 s2 s3 hB

theorem needCompare [FHGR.U.Item3] (D : FH.HI.Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) :
    NeedCompare D b cst rk := need_of_view mergedView D b cst rk

theorem needCompareU : NeedCompareU :=
  ⟨fun _ => 0,fun T D hD cst _ => @needCompare (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK⟩

/-- Theorem 0.1 from the rules and h13. -/
theorem Theorem_0_1_of_rules (r : FH.RZ.NeedRules) (h : FH.RZ.NeedH13) : FH.A.Theorem_0_1 :=
  Theorem_0_1_of_compare needCompareU r h
end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.needCompareU
#print axioms FH.RiskH.NP.Toll.Theorem_0_1_of_rules
