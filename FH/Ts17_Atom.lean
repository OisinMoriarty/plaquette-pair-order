/-
FH.Ts17_Atom. The trace uses signed flux and square-or-linear cost. Off the excluded time faces it pays the whole-tile fee.
-/
import FH.Ts17_All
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

def atom (rk : RankRule) (c : Case) (h : MHist) (R : Box) (T : Tile) :=
  (R.s / T.width R)^c.P.σ * T.width R ^ 3 *
    hfun (Fc rk c.P h R T / T.width R ^ 2)

theorem atom_nn (d : 0 < R.s) (rk : RankRule) (c : Case) (h : MHist) (T : Tile) :
    0 ≤ atom rk c h R T := by
  have w : 0 < T.width R := by unfold Tile.width;positivity
  exact mul_nonneg (by positivity) (hfun_nonneg _)

theorem width_small (d : 0 < R.s) (T : Tile) : T.width R ≤ 1 * R.s := by
  rw [one_mul]
  exact div_le_self d.le (one_le_pow₀ (by norm_num))

theorem atom_le (d : 0 < R.s) (hs : 0 ≤ c.P.σ)
    (hn : NotExcluded R (candRec rk h R)) (T : Tile) :
    T.width R ^ 3 * hfun (|flux c.P R (candRec rk h R) T| / T.width R ^ 2) ≤ atom rk c h R T := by
  have w : 0 < T.width R := by unfold Tile.width;positivity
  have a := (one_le_div w).mpr (show T.width R ≤ R.s by simpa using width_small d T)
  unfold atom
  rw [Fc,if_pos hn,← hfun_abs (flux _ _ _ _ / _),abs_div,abs_of_nonneg (sq_nonneg (T.width R))]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow a hs)) (hfun_nonneg _)

theorem weight_le (d : 0 < R.s) (hs : 0 ≤ c.P.σ) (hp : 0 < c.P.h₀)
    (hn : NotExcluded R (candRec rk h R)) (T : Tile) {a : ℝ} (ha : 0 ≤ a)
    (g : height c.P R T ≤ a * T.width R) :
    height c.P R T * fee c.P R (candRec rk h R) T ≤
      1/tol c.P * (a * atom rk c h R T) := by
  have b := tol_pos hp
  refine (mul_le_mul_of_nonneg_right g (fee_nn hp R (candRec rk h R) T)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (atom_le d hs hn T) ha) (by positivity))
  unfold fee
  ring

#print axioms weight_le
end FH.Ts17
