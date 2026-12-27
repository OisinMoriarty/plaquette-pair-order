/-
FH.Ts17_Step. Halve the coefficient of the unresolved count at each generation. The midpoint can lie exactly at a mark.
-/
import FH.Ts17_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record}

def fullRow (R : Box) (T : Tile) (θ : ℝ) (i : Fin 4) :=
  i.val % 2 = if mid R T ≤ θ then 0 else 1

theorem whole (P : Params) (wf : WellFormed R lam) (nil : lam.added = [])
    (ht : T.f.temporal = false) (i : Fin 4) (g : fullRow R T θ i) :
    |seg R lam (subT T i) b θ| ≤ |flux P R lam (subT T i)| := by
  unfold fullRow at g
  split at g
  · exact row0 P wf nil ht i g (by assumption)
  exact row1 P wf nil ht i g (by linarith)

def base (P : Params) (R : Box) (T : Tile) (θ e : ℝ) (i : Fin 4) : ℝ :=
  (tol P + if fullRow R T θ i then 0 else e) * (subT T i).width R ^ 2

theorem halves (P : Params) (R : Box) (T : Tile) (θ e : ℝ) :
    (∑ i, base P R T θ e i) = (tol P + e/2)*T.width R^2 := by
  rw [Fin.sum_univ_four]
  simp only [base,width,fullRow]
  by_cases h : mid R T ≤ θ <;> norm_num [h] <;> ring

theorem split_bound (hp : 0 < P.h₀) (hl : R.OnLattice)
    (wf : WellFormed R lam) (nil : lam.added = []) (ht : T.f.temporal = false)
    (hw : 0 < T.width R)
    (bounds : ∀ i, |seg R lam (subT T i) b θ| ≤
        (tol P + D)*(subT T i).width R ^ 2 + bill P R lam rec m (subT T i)) :
    |seg R lam T b θ| ≤ (tol P + D/2)*T.width R^2 + bill P R lam rec (m+1) T := by
  rw [separate hl,← halves P R T θ,bill,← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold base
  split
  · rename_i g
    rw [add_zero,← add_assoc]
    exact (whole P wf nil ht i g).trans ((flux_le hp
      (show 0 < (subT T i).width R by rw [width];positivity) lam).trans
      (le_add_of_nonneg_right (bill_nn hp ..)))
  exact (bounds i).trans (add_le_add le_rfl (le_add_of_nonneg_left (fee_nn hp ..)))

#print axioms split_bound
end FH.Ts17
