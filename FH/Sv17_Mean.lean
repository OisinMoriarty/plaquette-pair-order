/-
FH.Sv17_Mean. Estimates for caps from the F.7 graph price, and crowded moves from the sublist moment.
-/
import FH.Sv17_Placement
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal


variable {rk : RankRule} {X : Fixd} {Df0 Cb CA q c₀ κ₀ : ℝ}
    {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem mean (ha : Crowd rk X) (hd : 256 ≤ Df0) (hq : 0 < q)
    (hw : U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg) :
    ∃ B > 0, ∀ᶠ n in atTop, (ws n).E rk (cs n) (fun fl => er (cost (cs n) fl)) ≤
      er (B*Qt17.scale (cs n).P (cs n).H (cs n).D) := by
  obtain ⟨L,hL,a⟩ := ha
  refine ⟨L*(|CA|+1),by positivity,?_⟩
  filter_upwards [a hd hq hw,hw.sq.old.top.eventually_gt_atTop 0] with n b d
  refine b.trans (ENNReal.ofReal_le_ofReal ?_)
  have t : 0 < (cs n).T := Qt17.tt_pos _ _ d
  have v := (hw.small n).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self CA).trans (le_add_of_nonneg_right zero_le_one)) t.le)
  have r := mul_le_mul_of_nonneg_left v
    (show 0 ≤ L*(cs n).D^(2*(cs n).P.δ) by positivity)
  unfold Qt17.scale
  refine r.trans_eq ?_
  unfold Case.T
  ring

theorem edges (hx : FixOk X) (ha : F7.Charges rk X) (hd : 256 ≤ Df0) (hq : 0 < q)
    (hw : U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg) :
    ∃ B > 0, ∀ᶠ n in atTop, (nFull (ws n).Q (ws n).G:ℝ) ≤
      B*Qt17.scale (cs n).P (cs n).H (cs n).D := by
  obtain ⟨L,hL,a⟩ := ha
  refine ⟨L*(|CA|+1),by positivity,?_⟩
  filter_upwards [a hd hq hw,hw.sq.old.top.eventually_gt_atTop 1] with n b d
  have pr := hw.sq.old.pri n
  have hδ : 0 < (cs n).P.δ := by unfold Params.δ;rw [pr.same.2.2.1];linarith [hx.g11.1]
  have he := F7.load_nn (hw.ok n).flags ((Real.exp_pos _).le.trans pr.par.2.2.1)
  refine le_trans ((le_add_of_nonneg_right he).trans b) ?_
  have hd := zero_lt_one.trans d
  have t : 0 < (cs n).T := Qt17.tt_pos _ _ hd
  have v := (hw.small n).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self CA).trans (le_add_of_nonneg_right zero_le_one)) t.le)
  have p := mul_le_mul_of_nonneg_left v
    (show 0 ≤ L*(cs n).D^(cs n).P.δ by positivity)
  have e : (cs n).D^(cs n).P.δ ≤ (cs n).D^(2*(cs n).P.δ) :=
    Real.rpow_le_rpow_of_exponent_le d.le (by linarith)
  refine p.trans ?_
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hL.le)
    (show 0 ≤ (|CA|+1)*(cs n).T by positivity)
  unfold Qt17.scale
  refine g.trans_eq ?_
  unfold Case.T
  ring

#print axioms edges
#print axioms mean
end FH.Sv17
