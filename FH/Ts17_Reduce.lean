/-
FH.Ts17_Reduce. After paying for traces using F.12, only the portion of the failure event with large frozen volume needs to be estimated.
-/
import FH.Ts17_Join
import FH.U_B8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {X : Fixd} {Df0 Cb CA q c₀ κ₀ : ℝ}
    {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
def Remaining (rk : RankRule) (X : Fixd) : Prop :=
  ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Df0, ∀ q, 0 < q →
  ∀ ℓ md cs ws gg, U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg → ∀ e > 0, ∀ᶠ n in atTop,
  ∀ r : Cnd, r.Ok (cs n).P (cs n).D c₀ κ₀ (ws n).Q →
    (ws n).EC rk (cs n) r (last rk (cs n)) ≤ er e


theorem contract (h : Sv17.Remaining rk X) : Remaining rk X := by
  intro Cb CA c₀ κ₀ hc hk
  obtain ⟨d,t⟩ := h Cb CA c₀ κ₀ hc hk
  refine ⟨d,?_⟩
  intro q hq ℓ md cs ws gg w e he
  filter_upwards [t q hq ℓ md cs ws gg w e he] with n a r hr
  refine le_trans (EC_mono (cs n) (ws n) r ?_) (a r hr)
  intro fl R
  unfold last
  split
  · rename_i s; exact s.1.ge
  exact zero_le _

theorem reduce (hx : FixOk X) (hr : RankOk rk) (hm : K.RkM rk)
    (sel : Ins.Selection rk X) (ch : F7.Charges rk X) (h12 : U.F_12v rk X)
    (left : Remaining rk X) : Sv17.Remaining rk X := by
  have m := K.measOk_of hm
  have hb := U.F_17b_cite hx m (U.B_8_proof rk X hx) h12
  intro Cb CA c₀ κ₀ hc hk
  obtain ⟨d,y⟩ := both hx hb hc hk Cb CA
  obtain ⟨d',y'⟩ := left Cb CA c₀ κ₀ hc hk
  refine ⟨max 256 (max d d'),?_⟩
  intro q hq ℓ md cs ws gg h e he
  have h1 := Qt17.descend (le_trans (le_max_left d d') (le_max_right 256 _)) h
  have h2 := Qt17.descend (le_trans (le_max_right d d') (le_max_right 256 _)) h
  have v : 0 < e/4 := by positivity
  filter_upwards [y q hq ℓ md cs ws gg h1 _ v,y' q hq ℓ md cs ws gg h2 _ v,
    conditional hx hr m (Sv17.crowd_of hx m sel) ch (le_max_left 256 _) hq h hc hk v,
    h.sq.old.top.eventually_gt_atTop 0] with n ab ice good pos r p
  exact join hm (Real.rpow_pos_of_pos pos _) (h.sq.old.pri n).c11 (h.evm n) he
    (ab r p) (ice r p) (good r p)

#print axioms reduce
#print axioms contract
end FH.Ts17
