/-
FH.Qt17_Mean. The moment input from (F12) expressed at the scale used to truncate exceptional histories in test 4.
-/
import FH.Qt17_Placement
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {rk : RankRule} {X : Fixd} {Df0 Cb CA q c₀ κ₀ : ℝ}
    {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem mean (ha : GX8.Gaps rk X) (hd : 256 ≤ Df0) (hq : 0 < q)
    (hw : U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg) :
    ∃ B > 0, ∀ᶠ n in atTop, (ws n).E rk (cs n) (fun fl => er (cost (cs n) (ws n) fl)) ≤
      er (B*scale (cs n).P (cs n).H (cs n).D) := by
  obtain ⟨L,hL,a⟩ := ha
  refine ⟨L*(|CA|+1),by positivity,?_⟩
  filter_upwards [a hd hq hw,hw.sq.old.top.eventually_gt_atTop 0] with n b d
  refine b.trans (ENNReal.ofReal_le_ofReal ?_)
  have t : 0 < (cs n).T := tt_pos _ _ d
  have v := (hw.small n).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self CA).trans (le_add_of_nonneg_right zero_le_one)) t.le)
  have r := mul_le_mul_of_nonneg_left v
    (show 0 ≤ L*(cs n).D^(2*(cs n).P.δ) by positivity)
  unfold scale
  refine r.trans_eq ?_
  unfold Case.T
  ring

#print axioms mean
end FH.Qt17
