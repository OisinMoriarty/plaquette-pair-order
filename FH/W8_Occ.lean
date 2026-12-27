/-
FH.W8_Occ. Compare occupation integrals on the same history,
retaining the slope factor when the time interval is extended.
-/
import FH.W8_Time
import FH.DT_Occ
open MeasureTheory
noncomputable section
namespace FH.W8
open FH
variable {R W : Box}

theorem end_seg (w : Word) (l : List Timed) (S : Finset Site)
    {a b : ℝ} (ha : a ≤ b) (hb : b ≤ a+2) :
    |∫ t in a..b, (count S (wordAt w l t) : ℝ)| ≤ 4 * S.card := by
  have u := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := 2 * S.card) (f := fun t => (count S (wordAt w l t) : ℝ)) fun t _ => FH.P.cnt_bd _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha)] at u
  exact u.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) S.card])

theorem occ (h : Thin R W) (w : Word) (l : List Timed) :
    |occupation W w l - occupation R w l| ≤ 8 * (R.sites.card:ℝ) := by
  have c := DT.cnt_ii w l R.sites
  unfold occupation
  rw [← h.sites, ← intervalIntegral.integral_add_adjacent_intervals (c W.t0 R.t0) (c R.t0 W.t1),
    ← intervalIntegral.integral_add_adjacent_intervals (c R.t0 R.t1) (c R.t1 W.t1)]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (end_seg w l R.sites h.lo h.left),
    abs_le.mp (end_seg w l R.sites h.hi h.right)]

#print axioms occ
end FH.W8
