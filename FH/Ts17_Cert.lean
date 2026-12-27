/-
FH.Ts17_Cert. A comparison of the true bad volume with the flux and mobility costs. The threshold is strict on the large tiles.
-/
import FH.Ts17_Height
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

def ice (P : Params) (R : Box) (lam : Record) (T : Tile) :=
  if frozen R lam T then size P R T else 0

def defect (P : Params) (R : Box) (lam : Record) (T : Tile) :=
  if Bad P P.h₀ R lam T then size P R T else 0

theorem ice_nn (P : Params) (d : 0 < R.s) (lam : Record) (T : Tile) :
    0 ≤ ice P R lam T := by
  unfold ice;split
  · exact size_nn _ d _
  exact le_rfl

theorem certify (hx : FixOk X) (same : SameP X.P₀ P) (hr : 1 < R.s)
    (a : badVol P R lam ≤ R.s^(-10*P.σ) * TT P H₀ R.s) :
    test6 P (tol₀ P) H₀ R lam := by
  have d : 0 < R.s := by linarith
  have small (T : Tile) (ht : T ∈ allTiles P.B R) (g : Bad P P.h₀ R lam T) :
      T.width R < R.s^P.ζ := by
    have b : size P R T ≤ badVol P R lam := Finset.single_le_sum
      (fun S _ => size_nn P d S) (Finset.mem_filter.mpr ⟨ht,g⟩)
    by_contra! k
    have e : (R.s^P.ζ)^3 ≤ size P R T := by
      unfold size height
      rw [min_eq_right k,pow_succ',sq,sq]
      exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) k) (by positivity)
    exact (gap hx same hr H₀).not_ge (e.trans (b.trans a))
  refine ⟨small,?_⟩
  change _ ≤ 1 * R.s^(-10*P.σ) * TT P H₀ R.s
  rw [one_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) a
  intro T ht
  obtain ⟨p,q⟩ := Finset.mem_filter.mp ht
  unfold size height
  rw [min_eq_left (small T p q).le,pow_succ']

theorem Data.charge (s : Data P R lam rec D) (hT : T ∈ tilesAt j)
    (lev : j+m ≤ lastLevel P.B R.s) (cut : 48*D/2^m ≤ P.h₀/4) :
    defect P R lam T ≤ ice P R lam T + 2/P.h₀ * (height P R T * due P R lam rec m T) := by
  have p := s.p
  have h := height_nn P s.side T
  have q := due_nn s.p R lam rec m T
  unfold defect
  split
  · rename_i k
    by_cases f : frozen R lam T
    · exact le_add_of_le_of_nonneg (by simp [ice,f]) (by positivity)
    have u := s.bad hT lev cut k f
    refine le_add_of_nonneg_of_le (ice_nn P s.side ..) ?_
    have g := mul_le_mul_of_nonneg_left u h
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 2/P.h₀))
    unfold size;field_simp
  exact add_nonneg (ice_nn P s.side ..) (by positivity)

#print axioms certify
#print axioms Data.charge
end FH.Ts17
