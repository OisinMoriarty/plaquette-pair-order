/-
FH.Ts17_Item. Use the same F.12 field as the rest of the proof.
-/
import FH.Ts17_Reduce
import FH.Sv17_Item
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
open FH.T
theorem item [FHGR.U.Item3] {D : FH.HI.Local} {X : FHG.Fix3} {Cs ps : ℝ}
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps)
    (h12 : U.F_12v (W.rkF (K.rkK b₀)) (XF X Cs ps))
    (left : Remaining (W.rkF (K.rkK b₀)) (XF X Cs ps)) :
    U.F_17av (W.rkF (K.rkK b₀)) (XF X Cs ps) :=
  Sv17.item hD pref hf ht hc hp st
    (reduce (XF_ok hf.ok hc hp) (W.rankOk_of (K.rkK_ok b₀)) (K.rkK_M b₀)
      (Ins.item (K.rkK_loc b₀) (K.measOk_of (K.rkK_M b₀)) hD pref hf ht hc hp st)
      (F7.item (K.rkK_loc b₀) (K.measOk_of (K.rkK_M b₀)) hD pref hf ht hc hp st) h12 left)

#print axioms item
end FH.Ts17
