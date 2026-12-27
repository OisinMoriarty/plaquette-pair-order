/-
FH.Ts17_Books. Every level has the same upper bound for the weighted prices. A parent can cost at most twice the height of a child.
-/
import FH.Ts17_Cert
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

def total (P : Params) (R : Box) (lam : Record) :=
  ∑ T ∈ allTiles P.B R, height P R T * fee P R lam T

def budget (P : Params) (R : Box) (lam rec : Record) :=
  total P R lam + 2*R.s^P.ζ*rec.acts.length

theorem total_nn (p : 0 < P.h₀) (d : 0 < R.s) (lam : Record) : 0 ≤ total P R lam :=
  Finset.sum_nonneg fun T _ => mul_nonneg (height_nn _ d T) (fee_nn p ..)

theorem Data.budget_nn (s : Data P R lam rec D) : 0 ≤ budget P R lam rec := by
  have := s.side
  exact add_nonneg (total_nn s.p s.side _) (by positivity)

theorem Data.prices (s : Data P R lam rec D) (p : j ≤ lastLevel P.B R.s) :
    ∑ T ∈ tilesAt j, height P R T * fee P R lam T ≤ total P R lam := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => from_level p h)
    (fun T _ _ => mul_nonneg (height_nn _ s.side T) (fee_nn s.p ..))

theorem Data.actions (s : Data P R lam rec D) (j : ℕ) :
    ∑ T ∈ tilesAt j, height P R T * (2*KP R rec T) ≤ 2*R.s^P.ζ*rec.acts.length := by
  rw [← Sv17.each_level s.cube.1 s.other s.empty j,Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [← mul_assoc,mul_comm (height ..)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right ..)
    (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)

theorem Data.combined (s : Data P R lam rec D) (p : j ≤ lastLevel P.B R.s) :
    ∑ T ∈ tilesAt j, height P R T * (fee P R lam T + 2*KP R rec T) ≤ budget P R lam rec := by
  simp only [mul_add,Finset.sum_add_distrib]
  exact add_le_add (s.prices p) (s.actions _)

theorem spread (P : Params) (d : 0 < R.s) (j : ℕ) (f : Tile → ℝ) (a : ∀ T, 0 ≤ f T) :
    ∑ T ∈ tilesAt j, height P R T * (∑ i, f (subT T i)) ≤
      2 * ∑ T ∈ tilesAt (j+1), height P R T * f T := by
  rw [← sum_subT,Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (height_subT _ d _ _) (a _)

#print axioms Data.combined
#print axioms spread
end FH.Ts17
