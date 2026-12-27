/-
FH.Ts17_All. Small bottom levels use the total tile count. Summing the rest gives a single deterministic test with no quantifier over segment endpoints.
-/
import FH.Ts17_Level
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

theorem bottom (hb : 0 < P.B)
    (lev : lastLevel P.B R.s < j+m) :
    R.s / 2 ^ j ≤ (P.B:ℝ)*2^m := by
  have v := (lt_two_pow_lastLevel (Q:=R) (B:=P.B)).le
  rw [← pow_succ'] at v
  have u := v.trans (pow_le_pow_right₀ (by norm_num) lev)
  rw [pow_add,div_le_iff₀ (by positivity)] at u
  rw [div_le_iff₀ (by positivity)]
  linarith only [u]

theorem small (s : 0 < R.s) (hb : 0 < P.B) (lam : Record)
    (lev : lastLevel P.B R.s < j+m) :
    ∑ T ∈ tilesAt j, defect P R lam T ≤ 6 * R.s^2 * P.B * 2^m := by
  have k (T : Tile) (h : T ∈ tilesAt j) :
      defect P R lam T ≤ (R.s/2^j)^2 * (P.B:ℝ)*2^m := by
    unfold defect
    split
    · unfold size
      have u : T.width R = R.s/2^j := by rw [Tile.width,(mem_tilesAt.mp h).1]
      rw [u,mul_comm,mul_assoc _ (P.B:ℝ)]
      exact mul_le_mul_of_nonneg_left
        ((min_le_left ..).trans (u.le.trans (bottom hb lev))) (sq_nonneg _)
    positivity
  refine (Finset.sum_le_sum k).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_tilesAt j) (by positivity)).trans_eq ?_
  rw [show (4:ℝ)^j = ((2:ℝ)^j)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num]
  field_simp

def coldCost (P : Params) (R : Box) (lam : Record) :=
  ∑ T ∈ allTiles P.B R, ice P R lam T

def mult (P : Params) (R : Box) : ℝ := (lastLevel P.B R.s + 1 : ℕ)

theorem Data.all_levels (s : Data P R lam rec D) (cut : 48*D/2^m ≤ P.h₀/4) :
    badVol P R lam ≤ coldCost P R lam + mult P R *
      (6 * R.s^2 * P.B * 2^m + 4/P.h₀ * 4^m * budget P R lam rec) := by
  unfold badVol coldCost mult
  rw [Finset.sum_filter,sum_allTiles,sum_allTiles]
  set price := 6 * R.s^2 * P.B * 2^m + 4/P.h₀ * 4^m * budget P R lam rec
  have x := Finset.sum_const (s:=Finset.range (lastLevel P.B R.s+1)) price
  rw [nsmul_eq_mul,Finset.card_range] at x
  rw [← x,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases l : j+m ≤ lastLevel P.B R.s
  · exact (s.level l cut).trans (add_le_add le_rfl (le_add_of_nonneg_left (by positivity)))
  have hb : 0 < P.B := by exact_mod_cast (by linarith [s.gr] : (0:ℝ) < P.B)
  have hp := s.p
  have b := s.budget_nn
  exact (small s.side hb lam (lt_of_not_ge l)).trans (le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun _ _ => ice_nn P s.side ..) (le_add_of_nonneg_right (by positivity)))

#print axioms Data.all_levels
end FH.Ts17
