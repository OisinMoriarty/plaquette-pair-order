/-
FH.Ts17_Trace. Two trace sums suffice. A full trace controls the large widths because the height is capped. A short trace pays all remaining flux terms.
-/
import FH.Ts17_Atom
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
variable {t : ℝ}

theorem two_scale (d : 0 < R.s) (hs : 0 ≤ c.P.σ) (hp : 0 < c.P.h₀)
    (hn : NotExcluded R (candRec rk h R))
    (p : 0 ≤ t) (a : R.s^c.P.ζ ≤ t*(t*R.s)) :
    total c.P R (candRec rk h R) ≤
      1/tol c.P * ((trace rk c t h R + t*trace rk c 1 h R)*TT c.P c.H R.s) := by
  have ht := Qt17.tt_pos c.P c.H d
  have e (u : ℝ) : trace rk c u h R * TT c.P c.H R.s =
      ∑ T ∈ allTiles c.P.B R, if T.width R ≤ u * R.s then atom rk c h R T else 0 := by
    unfold trace atom
    rw [div_mul_cancel₀ _ ht.ne',Finset.sum_filter]
  rw [add_mul,mul_assoc t,e,e,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  rw [if_pos (width_small d T)]
  have b := tol_pos hp
  by_cases v : T.width R ≤ t*R.s
  · rw [if_pos v]
    have q := weight_le d hs hp hn T zero_le_one
      (show height c.P R T ≤ 1 * T.width R by rw [one_mul];exact min_le_left ..)
    rw [one_mul] at q
    exact q.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg p (atom_nn d ..))) (by positivity))
  rw [if_neg v,zero_add]
  exact weight_le d hs hp hn T p ((min_le_right ..).trans
    (a.trans (mul_le_mul_of_nonneg_left (le_of_not_ge v) p)))

theorem total_le (d : 0 < R.s) (hs : 0 ≤ c.P.σ) (hp : 0 < c.P.h₀)
    (hn : NotExcluded R (candRec rk h R))
    {L : ℝ} (p : 1 ≤ L) (a : R.s^c.P.ζ ≤ (L^20)⁻¹*((L^20)⁻¹*R.s))
    (one : trace rk c 1 h R ≤ L) (low : trace rk c ((L^20)⁻¹) h R ≤ (L^18)⁻¹) :
    total c.P R (candRec rk h R) ≤ 2/tol c.P * (TT c.P c.H R.s/L^18) := by
  have k : 0 < L := by linarith
  have b := tol_pos hp
  have g : (L^20)⁻¹ * trace rk c 1 h R ≤ (L^18)⁻¹ :=
    (mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ (L^20)⁻¹)).trans
      (by field_simp;exact p)
  refine (two_scale d hs hp hn (by positivity) a).trans ?_
  have htt := Qt17.tt_pos c.P c.H d
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add low g) htt.le)
    (by positivity : 0 ≤ 1/tol c.P)).trans_eq (by ring)

#print axioms total_le
end FH.Ts17
