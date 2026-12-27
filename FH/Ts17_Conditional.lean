/-
FH.Ts17_Conditional. Control all residual failures with small traces and frozen volume, uniformly in the mixed candidate laws.
-/
import FH.Ts17_Placement
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
open FH.Sv17 (cost cutoff eventually_enough mean edges Crowd)




variable {rk : RankRule} {X : Fixd} {Df0 Cb CA q c₀ κ₀ : ℝ}
    {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem conditional (hX : FixOk X) (hr : RankOk rk)
    (hm : U.MeasOk rk) (ha : Crowd rk X) (ch : F7.Charges rk X) (hd : 256 ≤ Df0) (hq : 0 < q)
    (hw : U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg)
    (hc : 0 < c₀) (hk : 0 < κ₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : Cnd, r.Ok (cs n).P (cs n).D c₀ κ₀ (ws n).Q →
      (ws n).EC rk (cs n) r (calm rk (cs n)) ≤ er ε := by
  obtain ⟨B,hb,a⟩ := mean ha hd hq hw
  obtain ⟨Z,_,j⟩ := edges hX ch hd hq hw
  let e := ε/2
  let C := B/e
  have he : 0 < e := half_pos hε
  have hC : 0 < C := div_pos hb he
  have pay : B ≤ e*C := le_of_eq (mul_div_cancel₀ B he.ne').symm
  filter_upwards [FM8.control_ev hX (by linarith) hq hw,a,j,hw.sq.old.top.eventually (eventually_enough hX),
    hw.sq.old.top.eventually (rates hX),hw.sq.old.top.eventually (eventually_ready hX hc 1 1),
    hw.sq.old.top.eventually (Qt17.sized hX (Z+C) (by positivity : 0 < e*(8*κ₀)^3))]
    with n ctrl price edge funds rt rd0 sd r ok
  have pr := hw.sq.old.pri n
  have rd := rd0 _ pr.same
  have hD : 1 < (cs n).D := by linarith [rd.big]
  have hδ : 0 < (cs n).P.δ := div_pos rd.pos (by norm_num)
  have h0 := side_pos hD rd.k ok
  have hp := hk.trans_le ok.2.2.2.1
  unfold Wit.EC
  have b := truncate hD hδ (hw.sq.old.rate n) ctrl hm pr.c11 (hw.evm n)
    (Qt17.scale_pos _ (cs n).H (zero_lt_one.trans hD)) hC he pay (cost (cs n)) price
    (fun fl => r.avg (calm rk (cs n) ((ws n).h fl)))
    (fun fl => prob_upper h0 hp ok.2.2.1 (fun _ => by unfold calm;split <;> simp))
    (fun _ x y => placed hX pr.same hr (hw.ok n) hk he rd (funds _ pr.same) (rt _ pr.same) (sd _ pr.same) ok x
      ((add_le_add edge y).trans_eq (add_mul Z C _).symm))
  rwa [show e+e=ε by unfold e;ring] at b

#print axioms conditional
end FH.Ts17
