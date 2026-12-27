/-
  Exponential accounting with arbitrary nonnegative insertions, including the constant insertion.
-/
import FH.SH_IOffer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem mono (rk : RankRule) (c : Case) (w : Wit) {f g : FreeList → ℝ≥0∞}
    (h : ∀ fl, f fl ≤ g fl) : w.mass rk c f ≤ w.mass rk c g := by
  unfold Wit.mass Zw ZG kernelF
  apply mul_le_mul_left'
  apply mul_le_mul_left'
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => ?_
  exact mul_le_mul_left' (mul_le_mul_left' (mul_le_mul_left' (h _) _) _) _

theorem expo (x y : ℝ) : er (Real.exp x) * er (Real.exp y) = er (Real.exp (x+y)) := by
  rw [← ENNReal.ofReal_mul (by positivity),Real.exp_add]

theorem Offer.insert (a : Offer rk X c w β γ) (f : FreeList → ℝ≥0∞) :
    w.mass rk c f ≤ er (Real.exp (γ-a.net)) *
        Zw rk c.P (gOf a.pay) w.b c.Φ w.ext w.Q (strip w.wall) w.G a.test w.Fl f := by
  refine (mono _ _ _ fun fl => ?_).trans (a.shift f)
  exact le_mul_of_one_le_left (zero_le _) (ENNReal.one_le_ofReal.mpr
    (Real.one_le_exp (mul_nonneg a.rate (Nat.cast_nonneg _))))

theorem Offer.floor (a : Offer rk X c w β γ) :
    er (Real.exp (c.P.p*w.Q.vol - w.B - γ)) ≤
      Zw rk c.P (gOf a.pay) w.b c.Φ w.ext w.Q (strip w.wall) w.G a.test w.Fl (fun _ => 1) := by
  have h := mul_le_mul_left' (a.low.trans (a.insert (fun _ => 1))) (er (Real.exp (a.net-γ)))
  rw [expo,← mul_assoc,expo,show a.net-γ+(γ-a.net) = 0 by ring,
    Real.exp_zero,ENNReal.ofReal_one,one_mul] at h
  exact le_trans (le_of_eq (by congr 2;ring)) h

theorem Offer.expect (a : Offer rk X c w β γ) {f : FreeList → ℝ≥0∞}
    (h : Zw rk c.P (gOf a.pay) w.b c.Φ w.ext w.Q (strip w.wall) w.G a.test w.Fl f ≤
      er (Real.exp B)) :
    w.E rk c (fun fl => er (Real.exp (β * (w.h fl).M)) * f fl) ≤
      er (Real.exp (B - c.P.p*w.Q.vol + w.B + γ)) := by
  have e := (a.shift f).trans (mul_le_mul_left' h _)
  rw [expo] at e
  apply le_trans (ENNReal.div_le_div e a.low)
  rw [div_eq_mul_inv,← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ← Real.exp_neg,expo]
  exact le_of_eq (by congr 2;ring)

#print axioms Offer.floor
#print axioms Offer.expect
end FH.QG.SH.Gauge
