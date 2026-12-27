/-
  Absorb displaced-grid errors at widths above a fixed threshold.
  The small-slope threshold depends only on hstar, before the choices
  of k and Cm.
-/
import FH.SH_AInd
import FH.Q_OpA2
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P : Params} {c : DConst} {s a Cm R : ℝ} {Q : Box} {lam : Record}

def allowance (c : DConst) := min (1/1024) c.hstar / (2 * large)
def stop (B : ℕ) (c : DConst) (Cm : ℝ) :=
  max (max (B:ℝ) Cm) (max ((9 * Cm)^4) ((1 / allowance c)^2))

theorem allow_pos (h : 0 < c.hstar) : 0 < allowance c :=
  div_pos (lt_min (by norm_num) h) (mul_pos (by norm_num) (by linarith only [large_one]))
theorem stop_B (B : ℕ) (c : DConst) (Cm : ℝ) : (B:ℝ) ≤ stop B c Cm :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem rate_le (hd : D1 P c) (ha : a ≤ allowance c) (hs : stop P.B c Cm ≤ s) :
    large * rate a s ≤ 1 / 1024 ∧ large * rate a s ≤ c.hstar := by
  have h1 := allow_pos hd.hspos
  have h2 : (1 / allowance c)^2 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have h3 : 1 / allowance c ≤ √s := Real.le_sqrt_of_sq_le h2
  have h4 : 0 < √s := lt_of_lt_of_le (by positivity) h3
  have h5 : 1 / √s ≤ allowance c := by
    rw [div_le_iff₀ h4, mul_comm]
    exact (div_le_iff₀ h1).1 h3
  have hl : 0 < large := by linarith only [large_one]
  have h6 : large * rate a s ≤ min (1/1024) c.hstar := by
    have h7 : rate a s ≤ 2 * allowance c := by unfold rate; linarith only [ha,h5]
    refine (mul_le_mul_of_nonneg_left h7 hl.le).trans ?_
    rw [← mul_assoc, mul_comm large, allowance, mul_div_cancel₀ _ (by positivity)]
  exact le_min_iff.1 h6

theorem small_term (hCm : 0 ≤ Cm) (hs : 1 ≤ s) (hh : (9 * Cm)^4 ≤ s) :
    Cm * (1 + s * Real.log (2 + s)) ≤ 1 / √s * s^2 := by
  have hp : 0 < s := by linarith
  have h : 9 * Cm ≤ s ^ (1/4:ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul (by positivity)] at this
    norm_num at this
    exact this
  calc
    _ ≤ Cm * (9 * s ^ (5/4:ℝ)) := mul_le_mul_of_nonneg_left (rlog_le hs) hCm
    _ = 9 * Cm * s ^ (5/4:ℝ) := by ring
    _ ≤ s ^ (1/4:ℝ) * s ^ (5/4:ℝ) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div, one_mul, eq_div_iff (Real.sqrt_pos.2 hp).ne',
        Real.sqrt_eq_rpow, ← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num

theorem raw (hd : D1 P c) (hI : InhPorts P Cm a Q lam) (hCm : 0 ≤ Cm)
    (ha0 : 0 ≤ a) (ha : a ≤ allowance c) (T : Tile) (ht : T ∈ allTiles P.B Q)
    (hs : stop P.B c Cm ≤ T.width Q) : Raw P a Q lam T := by
  have h1 : 1 ≤ T.width Q := by linarith [B8 hd,stop_B P.B c Cm]
  have h2 : (9 * Cm)^4 ≤ T.width Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have h3 := small_term hCm h1 h2
  have h4 := (rate_le hd ha hs).1
  have h5 : rate a (T.width Q) ≤ 1 / 1024 :=
    (le_mul_of_one_le_left (rate_nn ha0 _) large_one).trans h4
  constructor
  · rw [rate, add_mul]
    exact (hI.fl T ht).trans (add_le_add_left h3 _)
  · intro hl
    have bound (b : ℝ) (hb : b ≤ 1/400) :
        (a + b) * T.width Q ^ 2 + Cm * (1 + T.width Q * Real.log (2 + T.width Q))
          ≤ T.width Q ^ 2 / 100 := by
      have hh := mul_le_mul_of_nonneg_right
        (show rate a (T.width Q) + b ≤ 1/100 by linarith only [hb,h5]) (sq_nonneg (T.width Q))
      unfold rate at hh
      linarith only [h3,hh]
    refine (hI.cnt T ht hl).trans (bound _ ?_)
    have hb' : 6 * ((P.B:ℝ)^2)⁻¹ ≤ 1/400 := by
      have hB : 0 < (P.B:ℝ) := by linarith [B8 hd]
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith [B8 hd]
    linarith only [hd.h0le,hb']
  · exact hI.mob T ht (((le_max_right _ _).trans (le_max_left _ _)).trans hs)

#print axioms raw
end FH.QG.SH.A
