/-
FH.Ts17_Level. Aggregated signed-segment price at a fixed dyadic level. Descendants are billed once at their own levels, including at the bottom.
-/
import FH.Ts17_Books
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

theorem Data.scale (s : Data P R lam rec D) (m : ℕ) :
    budget P R lam rec ≤ 4^m * budget P R lam rec :=
  le_mul_of_one_le_left s.budget_nn (one_le_pow₀ (by norm_num))

theorem Data.unroll (s : Data P R lam rec D) (lev : j+m ≤ lastLevel P.B R.s) :
    ∑ T ∈ tilesAt j, height P R T * bill P R lam rec m T ≤
      4^m * budget P R lam rec := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero,one_mul,bill]
    exact (s.actions j).trans (le_add_of_nonneg_left (total_nn s.p s.side _))
  | succ m ih =>
    simp only [bill]
    have k := spread P s.side j (fun T => fee P R lam T + bill P R lam rec m T)
      (fun _ => add_nonneg (fee_nn s.p ..) (bill_nn s.p ..))
    refine k.trans ?_
    rw [pow_succ]
    simp only [mul_add,Finset.sum_add_distrib]
    have f := (s.prices (j:=j+1) (by omega)).trans
      ((show total P R lam ≤ budget P R lam rec from
        le_add_of_nonneg_right (by have := s.side;positivity)).trans (s.scale m))
    linarith only [f,ih (j:=j+1) (by omega)]

theorem Data.level (s : Data P R lam rec D)
    (lev : j+m ≤ lastLevel P.B R.s) (cut : 48*D/2^m ≤ P.h₀/4) :
    ∑ T ∈ tilesAt j, defect P R lam T ≤
    (∑ T ∈ tilesAt j, ice P R lam T) +
      4/P.h₀ * 4^m * budget P R lam rec := by
  refine (Finset.sum_le_sum (s:=tilesAt j) (fun _ h => s.charge h lev cut)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have p := s.p
  have u : ∑ T ∈ tilesAt j, height P R T * due P R lam rec m T ≤
      4^m * budget P R lam rec + 4^m * budget P R lam rec := by
    simp only [due,mul_add,Finset.sum_add_distrib]
    have g := (s.combined (j:=j) (by omega)).trans (s.scale m)
    simp only [mul_add,Finset.sum_add_distrib] at g
    exact add_le_add g (s.unroll lev)
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left u
    (by positivity : 0 ≤ 2/P.h₀)).trans_eq (by ring))

#print axioms Data.level
end FH.Ts17
