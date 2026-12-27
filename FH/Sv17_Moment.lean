/-
FH.Sv17_Moment. Expected price of crowded cells at the lower cutoff. The exponent of the loss is unchanged.
-/
import FH.Sv17_Threshold
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
open FH.Hot8
variable {rk : RankRule} {Y : Fixd}
def Crowd (rk : RankRule) (Y : Fixd) : Prop :=
  ∃ L > 0, ∀ {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}, 256 ≤ Df0 → 0 < q →
    U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, (ws n).E rk (cs n) (fun fl => er (total (cutoff (cs n)) fl)) ≤
      er (L * (cs n).D ^ (2 * (cs n).P.δ) * (ws n).A (cs n) (gg n))

theorem crowd_of (hy : FixOk Y) (hm : U.MeasOk rk) (pr : Ins.Selection rk Y) : Crowd rk Y := by
  obtain ⟨L,l,p⟩ := pr
  refine ⟨4*(L+2),by positivity,?_⟩
  intro Df0 Cb CA q ℓ md cs ws gg hd hq hw
  have z := hw.sq.old.top
  filter_upwards [p hd hq hw,FM8.control_ev hy (by linarith) hq hw,z.eventually_ge_atTop 256,
    Sv17.scales hy.g11.1 hw.sq.old] with i a y d v
  have x := hw.sq.old.pri i
  have u := hw.ok i
  have b := Sv17.exponential a u.cube.1 u.cube.2 d v
  have hs : 0 ≤ (cs i).P.σ := by rw [x.same.2.2.1];exact hy.g11.1.le
  have f := GX8.mean_linear (f:=total (cutoff (cs i))) y hm x.c11 (hw.evm i)
    (by norm_num : (0:ℝ)<4) d hs (U.gg_nn hw hq (by linarith)) l.le
    (u.cube.1.2.2.2.trans u.cube.2) b
  rw [GX8.funds,← mul_assoc] at f
  exact f


#print axioms crowd_of
end FH.Sv17
