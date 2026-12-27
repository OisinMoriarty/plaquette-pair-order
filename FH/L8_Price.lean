/-
A surface order interface cost for all crossings. The time allocation contributes only the fixed logarithm of the palette length.
-/
import FH.L8_Glue
import FH.Q_OpA2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ} {D : PD} {s : D.K → ℝ} {a : Face → ℝ}

def cost (P : Params) (Pal : Palette) : ℝ :=
  288 + 8 * ((P.B : ℝ) ^ 2 + 8) * (|Real.log (P.τ / 2)| + |Real.log Pal.len|)

theorem cost_nonneg (P : Params) (Pal : Palette) : 0 ≤ cost P Pal := by
  unfold cost; positivity

theorem cutoff {m : ℕ} {X : ℝ} {Z : ℝ≥0∞} {S : State} {P₀ : Params}
    (hS : MOk P₀ c S) (hN : Near c Q) (hs : 2 * (S.P.B : ℝ) ≤ Q.s) (h : Big Q)
    (hm : (m : ℝ) ≤ 8 * ((S.P.B : ℝ) ^ 2 + 8) * Q.s ^ 2)
    (H : er (Real.exp (-(2 * ((∑ v, (bdC (QG.ch Q v)).card : ℕ) * S.P.ε₀)))) *
      er ((S.P.τ / 2) ^ m) * er (Real.exp X) * er (Pal.len ^ m) ≤ Z) :
    lower (X - cost P₀ Pal * Q.s ^ 2) Z := by
  have τ0 := S.P.hτ
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at H
  refine low_of (le_trans (ENNReal.ofReal_le_ofReal ?_) H)
  have p1 : (S.P.τ / 2) ^ m = Real.exp ((m : ℝ) * Real.log (P₀.τ / 2)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by rw [← hS.same.τ]; positivity), hS.same.τ]
  have p2 : Pal.len ^ m = Real.exp ((m : ℝ) * Real.log Pal.len) := by
    rw [Real.exp_nat_mul, Real.exp_log Pal.hlen]
  rw [p1, p2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have bd := bd_sum hS.d1 hS.d1.k0 h hN hs
  have ε1 := hS.pot.small; have ε0 := hS.eps
  have bn : (0 : ℝ) ≤ ((∑ v, (bdC (QG.ch Q v)).card : ℕ) : ℝ) := Nat.cast_nonneg _
  have be : ((∑ v, (bdC (QG.ch Q v)).card : ℕ) : ℝ) * S.P.ε₀ ≤ 144 * Q.s ^ 2 := by
    calc _ ≤ 144 * Q.s ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  rw [hS.same.B] at hm
  have hl := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ |Real.log (P₀.τ / 2)| + |Real.log Pal.len| by positivity)
  have ha := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (P₀.τ / 2))) (Nat.cast_nonneg (α := ℝ) m)
  have hb := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log Pal.len)) (Nat.cast_nonneg (α := ℝ) m)
  unfold cost
  linarith

end FH.L8
