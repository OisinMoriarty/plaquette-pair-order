/-
FH.PF_Md: **`Md5` for the path model `pmC`** (`md5C`): the clauses that Theorem C.5 uses besides `Mod6` hold for `0 ≤ g ≤ 1`, `0 ≤ τ`, `y_* ≤ 1/8`. No axioms, no `sorry`.
-/
import FH.PF_C5
import FH.PF_Tot
import FH.PF_Off
open MeasureTheory FH.C FH.PA FH.PB FH.R6
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.PF
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
theorem md5C {P : Params} (hτ : 0 ≤ P.τ) (hor : Bool) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {ys : ℝ} (hy : ys ≤ 1 / 8) : Md5 (pmC d J P hor) (mGB d J) g agB ys where
  ev := ⟨mG_un, mmuC P g, fun G => finB hτ g0 g1 G⟩
  cut := cutC g0
  off Q ω ω' G G' h X hX := offC P hor Q ω ω' G G' h X hX
  wm y := (wT_m P hor y).comp measurable_subtype_coe
  tot y h := ⟨(tB P d J).toNNReal, fun G => (totB hτ g0 g1 hor (h.trans hy) G).trans (ENNReal.coe_toNNReal (tB_top P)).ge⟩
end FH.PF
#print axioms FH.PF.md5C
