/-
FH.BP_Item. B.13, without any additional assumption, for the constants and the ranking in R8.
-/
import FH.BP_Often
import FH.S8_Item
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.R5
variable {T : Tl} {F : FHG.Fix3} {Cs ps : ℝ} {rk₀ : FH.B.RankRule}

/-- Full screened-trial failure estimate at the interface of the closing theorem. -/
theorem item (hr : FH.B.RankOk b₀ rk₀) (ht : T.Ok) (hf : Itm T F)
    (hc : 0 < Cs) (hp : 0 < ps) :
    FH.U.X.B13F (W.rkF rk₀) (FH.T.XF F Cs ps) := by
  refine b13 (FH.T.XF_ok hf.ok hc hp) ?_ hr (FH.S8.item ht hf hc hp)
  have q := ht.cP
  norm_num [b₀] at q
  change 8192 ≤ (F.X.P₀.B:ℝ)
  linarith [hf.BcP]
#print axioms item
end FH.BP
