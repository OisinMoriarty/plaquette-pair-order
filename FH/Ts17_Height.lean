/-
FH.Ts17_Height. A single truncated volume controls both parts of test 6. Even one bad large tile costs strictly more than the allowance.
-/
import FH.Ts17_Bad
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record} {n : ℕ}
variable {H₀ : ℝ≥0∞} {X : Fixd}

def height (P : Params) (R : Box) (T : Tile) :=
  min (T.width R) (R.s ^ P.ζ)

def size (P : Params) (R : Box) (T : Tile) := height P R T * T.width R ^ 2

def badVol (P : Params) (R : Box) (lam : Record) :=
  ∑ T ∈ (allTiles P.B R).filter (Bad P P.h₀ R lam), size P R T

theorem height_nn (P : Params) (d : 0 < R.s) (T : Tile) : 0 ≤ height P R T :=
  le_min (by unfold Tile.width;positivity) (by positivity)

theorem size_nn (P : Params) (d : 0 < R.s) (T : Tile) : 0 ≤ size P R T :=
  mul_nonneg (height_nn _ d _) (sq_nonneg _)

theorem height_subT (P : Params) (d : 0 < R.s) (T : Tile) (i : Fin 4) :
    height P R T ≤ 2 * height P R (subT T i) := by
  unfold height
  rw [width,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine le_min ((min_le_left ..).trans_eq (by ring)) ?_
  exact (min_le_right ..).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem gap (hx : FixOk X) (same : SameP X.P₀ P) (hr : 1 < R.s) (H : ℝ≥0∞) :
    R.s ^ (-10*P.σ) * TT P H R.s < (R.s^P.ζ)^3 := by
  have r0 : 0 < R.s := by linarith
  have t : amp P H R.s ≤ R.s^(-P.θ₁) := by
    refine (amp_le ..).trans (max_le ?_ le_rfl)
    refine Real.rpow_le_rpow_of_exponent_le hr.le ?_
    rw [same.2.1,same.2.2.2.2.1]
    linarith [hx.g12.2.2]
  have a := amp_pos P H r0
  have b := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.le t 2)
      (show 0 ≤ R.s^3 by positivity)) (Real.rpow_pos_of_pos r0 (-10*P.σ)).le
  refine lt_of_le_of_lt b ?_
  rw [← Real.rpow_mul_natCast r0.le,← Real.rpow_mul_natCast r0.le,
    ← Real.rpow_natCast R.s 3]
  push_cast
  rw [← Real.rpow_add r0,← Real.rpow_add r0]
  apply Real.rpow_lt_rpow_of_exponent_lt hr
  rw [same.2.2.1,same.2.2.2.2.1,same.2.2.2.1,hx.g10]
  linarith [hx.g11.1,θ_pos hx]

#print axioms gap
end FH.Ts17
