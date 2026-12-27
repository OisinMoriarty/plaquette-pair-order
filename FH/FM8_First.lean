/-
FH.FM8_First. The cubic first moment from F.8, including full edges with the factor used in the current estimates.
-/
import FH.FM8_Mean
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.FM8
open FH FH.U FH.BP
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {X : Fixd} {w : Wit} {c : Case} {Cb M C : ℝ}

variable {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
  {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem mean_score (hX : FixOk X) (hm : U.MeasOk rk) (hd : 26 ≤ Df0) (hq : 0 < q)
    (hw : U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg) :
    ∀ᶠ n in atTop, (ws n).E rk (cs n) (fun fl => er (score (ws n) fl)) ≤
      er ((cubic X CA + 1) * (cs n).D^3) := by
  filter_upwards [control_ev hX hd hq hw,hw.sq.old.top.eventually_ge_atTop 1] with n a d
  exact a.mean hm (hw.sq.old.pri n).c11 (hw.evm n) (cubic_pos hX CA).le d

theorem first (hX : FixOk X) (hm : U.MeasOk rk) (hd : 26 ≤ Df0) (hq : 0 < q)
    (hw : U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg) :
    ∀ᶠ n in atTop, (ws n).E rk (cs n)
      (fun fl => er ((fl.1:ℝ) + 24 * (nFull (ws n).Q (ws n).G:ℝ))) ≤
      er ((24*(cubic X CA + 1)) * (cs n).D^3) := by
  filter_upwards [mean_score hX hm hd hq hw] with n e
  have a : ∀ fl : FreeList, er ((fl.1:ℝ) + 24 * (nFull (ws n).Q (ws n).G:ℝ)) ≤
      er 24 * er (score (ws n) fl) := by
    intro fl
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [score_ge (ws n) fl,Nat.cast_nonneg (α:=ℝ) fl.1]
  have z := E_mono (rk:=rk) (cs n) (ws n) a
  rw [factorE _ _ ENNReal.ofReal_ne_top] at z
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 24)]
  exact z.trans (mul_le_mul_left' e _)
#print axioms mean_score
#print axioms first
end FH.FM8
