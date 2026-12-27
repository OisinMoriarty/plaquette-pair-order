/-
FH.S8_Item. The actual class of constants meets the geometric
threshold in the screened extension.
-/
import FH.S8_Final
import FH.T_F19
import FH.R5_Item3
noncomputable section
namespace FH.S8
open FH FH.R5
variable {T : Tl} {F : FHG.Fix3} {Cs ps : ℝ}

theorem item (ht : T.Ok) (hf : Itm T F) (hc : 0 < Cs) (hp : 0 < ps) :
    FH.U.X.Need_B_12 (FH.T.XF F Cs ps) := by
  apply b12 (FH.T.XF_ok hf.ok hc hp)
  have q := ht.cP
  norm_num [b₀] at q
  change 8192 ≤ (F.X.P₀.B:ℝ)
  linarith [hf.BcP]

#print axioms item
end FH.S8
