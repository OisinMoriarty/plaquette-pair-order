/- The number of scales is uniformly paid by D to the negative depth exponent. -/
import FH.P12_Scaling
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH FH.QG.SH.MF FH.QG.SH.MF.Tr
local notation "er" => ENNReal.ofReal
variable {Y : Fixd} {rk : RankRule} {c : Case} {w : Wit}
variable {A B C D J K L M N V U W α β γ δ ε κ r s t σ : ℝ}
variable {R : Patch} {S : Finset Pos} {o : Fin 3} {n m : ℕ}

theorem stage_charge (hs : 0 < σ) (hl : σ ≤ 1) (hr : R.r ≤ 2*D)
    (hk : σ ≤ κ) (hd : 1 ≤ D) :
    D^(-κ)*((R.m:ℝ)+1) ≤ 2*seriesC σ := by
  have hp := zero_lt_one.trans_le hd
  have hx := zero_lt_one.trans_le (series_le hs)
  have h₁ := Thin.stages_sigma R hs
  simp only [Patch.stages,Finset.card_range,Nat.cast_add,Nat.cast_one] at h₁
  have h₂ : R.r^σ ≤ 2*D^κ := by
    refine (Real.rpow_le_rpow R.pos.le hr hs.le).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le]
    exact mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) hl)
      (Real.rpow_le_rpow_of_exponent_le hd hk) (by positivity) (by norm_num)
  rw [Real.rpow_neg hp.le,←div_eq_inv_mul,div_le_iff₀ (by positivity)]
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ hx.le).trans_eq (by ring))

theorem pin_bill (hs : 0 < σ) (hl : σ ≤ 1) (hr : R.r ≤ 2*D)
    (hk : σ ≤ κ) (hd : 1 ≤ D) (hb : 0 < β) (ha : 0 ≤ A) :
    budget β κ D * (β⁻¹*A) * ((R.m:ℝ)+1) ≤ 2*seriesC σ*A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (stage_charge hs hl hr hk hd) ha)
  exact le_of_eq (by unfold budget;field_simp)

namespace Season
variable (h : Season Y rk c w β γ α B C M)
include h

theorem beta_one (hy : FixOk Y) : 1 ≤ β :=
  (Real.one_le_rpow (show 1 ≤ c.D by linarith [h.large])
    (show 0 ≤ 4*Y.κd by linarith [hy.g8.1])).trans (h.room.trans
      (mul_le_of_le_one_right h.rate h.high))

theorem pins_paid (hb : 0 < β) :
    Paid h.sample.mean (fun fl => (((watch c w).hist fl).M:ℝ))
      (β⁻¹*(pinPrice α B*w.A c γ)) := by
  refine (h.pins.mul (inv_nonneg.mpr hb.le)).shrink fun fl _ => ?_
  rw [inv_mul_cancel_left₀ hb.ne']
  exact le_rfl

end Season
#print axioms Season.pins_paid
#print axioms pin_bill
end FH.QG.SH.Gauge
