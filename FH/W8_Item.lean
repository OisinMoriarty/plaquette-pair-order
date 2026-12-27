/-
FH.W8_Item. The chosen class of constants already supplies all
geometry and discrepancy bounds used by the frame.
-/
import FH.W8_Final
import FH.T_F19
noncomputable section
namespace FH.W8
open FH FH.R5
variable {T : Tl} {F : FHG.Fix3} {Cs ps : ℝ}

theorem f1 (rk : RankRule) (ht : T.Ok) (hf : Itm T F)
    (hc : 0 < Cs) (hp : 0 < ps) :
    FH.U.Y.Core_F1_frame (4 * (F.X.P₀.B:ℝ) + 4*b₀) rk (FH.T.XF F Cs ps) := by
  have b : 8192 ≤ (F.X.P₀.B:ℝ) := by
    have q := ht.cP
    norm_num [b₀] at q
    linarith [hf.BcP]
  refine frame rk (FH.T.XF_ok hf.ok hc hp) b ?_
  have g := hf.cB
  rw [← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < (F.X.P₀.B:ℝ)))] at g
  change 4 ≤ F.X.P₀.h₀ * (F.X.P₀.B:ℝ)^2
  linarith [ht.Cgen]

#print axioms f1
end FH.W8
