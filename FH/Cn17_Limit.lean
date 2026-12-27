/-
FH.Cn17_Limit. F.17 for tests 1, 2 and 3 in the full current quantifier order. No condition on regular or screened sides.
-/
import FH.Cn17_Admissible
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {X : Fixd} {Df0 Cb CA q c₀ κ₀ : ℝ}
    {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
variable {rk₀ : B.RankRule}

theorem three (hX : FixOk X) (hr : B.RankOk b₀ rk₀)
    (hm : U.MeasOk (W.rkF rk₀)) (hd : 26 ≤ Df0) (hq : 0 < q)
    (hw : U.WSqv (W.rkF rk₀) X Df0 Cb CA q ℓ md cs ws gg)
    (hc : 0 < c₀) (hk : 0 < κ₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : Cnd, r.Ok (cs n).P (cs n).D c₀ κ₀ (ws n).Q →
      (ws n).EC (W.rkF rk₀) (cs n) r (fails (W.rkF rk₀) (cs n)) ≤ er ε := by
  let B := FM8.cubic X CA + 1
  let e := ε/2
  let C := B/e
  have hb : 0 < B := add_pos (FM8.cubic_pos hX CA) one_pos
  have he : 0 < e := half_pos hε
  have hC : 0 < C := div_pos hb he
  have pay : B ≤ e*C := le_of_eq (mul_div_cancel₀ B he.ne').symm
  filter_upwards [FM8.control_ev hX hd hq hw,FM8.mean_score hX hm hd hq hw,
    hw.sq.old.top.eventually (eventually_ready hX hc C (e*(8*κ₀)^3/2))]
    with n ctrl price scale r a
  have pr := hw.sq.old.pri n
  have rd := scale _ pr.same
  have hD : 1 < (cs n).D := by linarith [rd.big]
  have hδ : 0 < (cs n).P.δ := div_pos rd.pos (by norm_num)
  have h0 := side_pos hD rd.k a
  have hp := hk.trans_le a.2.2.2.1
  unfold Wit.EC
  have b := truncate hD hδ (hw.sq.old.rate n) ctrl hm pr.c11 (hw.evm n)
    (by positivity : 0 < (cs n).D^3) hC he pay (FM8.score (ws n)) price
    (fun fl => r.avg (fails (W.rkF rk₀) (cs n) ((ws n).h fl)))
    (fun fl => prob_upper h0 hp a.2.2.1 (fun _ => by unfold fails;split <;> simp))
    (fun _ ok cp => placed_all hr (hw.ok n) hk he hC rd a ok cp)
  rwa [show e+e=ε by unfold e;ring] at b

#print axioms three
end FH.E17
