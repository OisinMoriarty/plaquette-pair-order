/-
FH.Sv17_Item. Application at the rank rule and pressure hypotheses of Assertions8. Test 6 is the only outstanding test in F.17(a).
-/
import FH.Sv17_Reduce
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal


open FH.T
theorem item [FHGR.U.Item3] {D : FH.HI.Local} {X : FHG.Fix3} {Cs ps : ℝ}
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps)
    (left : Remaining (W.rkF (K.rkK b₀)) (XF X Cs ps)) :
    U.F_17av (W.rkF (K.rkK b₀)) (XF X Cs ps) :=
  reduce (XF_ok hf.ok hc hp) (K.rkK_ok b₀) (K.rkK_M b₀)
    (GX8.item (K.rkK_loc b₀) (K.measOk_of (K.rkK_M b₀)) hD pref hf ht hc hp st)
    (Ins.item (K.rkK_loc b₀) (K.measOk_of (K.rkK_M b₀)) hD pref hf ht hc hp st)
    (F7.item (K.rkK_loc b₀) (K.measOk_of (K.rkK_M b₀)) hD pref hf ht hc hp st) left

#print axioms item
end FH.Sv17
