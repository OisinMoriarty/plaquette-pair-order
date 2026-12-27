/-
FH.Ts17_Factor. Pull constants through the placement law and the witness expectation, allowing any measurable or nonmeasurable nonnegative test.
-/
import FH.Ts17_Events
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record} {n : ℕ}
variable {L u : ℝ} {X : Fixd} {H₀ : ℝ≥0∞}
variable {a : ℝ≥0∞}

theorem place_mul (ha : a ≠ ⊤) (r u : ℝ) (f : V3 → ℝ≥0∞) :
    placeE r u (fun v => a*f v) = a*placeE r u f := by
  unfold placeE
  rw [lintegral_const_mul' _ _ ha,mul_left_comm]

theorem avg_mul (ha : a ≠ ⊤) (r : Cnd) (f : Box → ℝ≥0∞) :
    r.avg (fun R => a * f R) = a * r.avg f := by
  unfold Cnd.avg
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun ph => ?_
  rw [mul_left_comm a]
  congr 1
  split
  · rw [mul_left_comm a,← lintegral_const_mul' _ _ ha]
    exact congrArg (_ * ·) (lintegral_congr fun u => place_mul ha _ _ _)
  exact place_mul ha _ _ _

theorem ec_mul (ha : a ≠ ⊤) (rk : RankRule) (c : Case) (w : Wit) (r : Cnd)
    (f : MHist → Box → ℝ≥0∞) :
    w.EC rk c r (fun h R => a * f h R) = a * w.EC rk c r f := by
  unfold Wit.EC
  rw [← FM8.factorE c w ha]
  exact congrArg (w.E rk c) (funext fun fl => avg_mul ha r (f (w.h fl)))

theorem upper (ht : 0 ≤ u) (a : ℝ) {r : Cnd}
    (h : w.EC rk c r (trR rk c a) ≤ er D) :
    w.EC rk c r (fun x R => er u * trR rk c a x R) ≤ er (u * D) := by
  rw [ec_mul ENNReal.ofReal_ne_top,ENNReal.ofReal_mul ht]
  exact mul_le_mul_left' h _

#print axioms upper
end FH.Ts17
