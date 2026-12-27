/-
FH.Ts17_Price. The price of a whole child uses the signed flux. Only the bottom unfinished row needs an absolute count.
-/
import FH.Ts17_Rows
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}

def tol (P : Params) := min 1 (P.h₀/4)

def fee (P : Params) (R : Box) (lam : Record) (T : Tile) : ℝ :=
  T.width R ^ 2 / tol P * hfun (|flux P R lam T| / T.width R ^ 2)

theorem tol_pos (p : 0 < P.h₀) : 0 < tol P := lt_min one_pos (by positivity)

theorem fee_nn (p : 0 < P.h₀) (R : Box) (lam : Record) (T : Tile) :
    0 ≤ fee P R lam T := mul_nonneg (div_nonneg (sq_nonneg _) (tol_pos p).le) (hfun_nonneg _)

theorem unit_cost (hp : 0 < η) (hs : η ≤ 1) (hx : 0 ≤ D) :
    D ≤ η + hfun D/η := by
  by_cases e : D ≤ η
  · exact e.trans (le_add_of_nonneg_right (div_nonneg (hfun_nonneg _) hp.le))
  refine le_add_of_nonneg_of_le hp.le ((le_div_iff₀ hp).mpr ?_)
  unfold hfun
  rw [abs_of_nonneg hx]
  exact le_min (by nlinarith) (mul_le_of_le_one_right hx hs)

theorem flux_le (hp : 0 < P.h₀) (h : 0 < T.width R) (lam : Record) :
    |flux P R lam T| ≤ tol P * T.width R ^ 2 + fee P R lam T := by
  have a := unit_cost (tol_pos hp) (min_le_left _ _)
    (show 0 ≤ |flux P R lam T| / T.width R ^ 2 by positivity)
  refine ((div_le_iff₀ (sq_pos_of_pos h)).mp a).trans_eq ?_
  unfold fee
  ring

def bill (P : Params) (R : Box) (lam rec : Record) : ℕ → Tile → ℝ
  | 0, T => 2 * KP R rec T
  | n+1, T => ∑ i, (fee P R lam (subT T i) + bill P R lam rec n (subT T i))

theorem bill_nn (p : 0 < P.h₀) (R : Box) (lam rec : Record) (n : ℕ) (T : Tile) :
    0 ≤ bill P R lam rec n T := by
  induction n generalizing T with
  | zero => rw [bill];positivity
  | succ n ih =>
    rw [bill]
    exact Finset.sum_nonneg fun _ _ => add_nonneg (fee_nn p ..) (ih _)

#print axioms flux_le
#print axioms bill_nn
end FH.Ts17
