/-
FH.Ts17_Data. For every partial segment, summing the charges of whole children reduces the original count budget by a factor of two per level.
-/
import FH.Ts17_Step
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

structure Data (P : Params) (R : Box) (lam rec : Record) (D : ℝ) : Prop where
  p : 0 < P.h₀
  gr : 256 ≤ (P.B:ℝ)
  big : (P.B:ℝ) ≤ R.s
  cube : R.IsCube
  wf : WellFormed R lam
  nil : lam.added = []
  other : WellFormed R rec
  empty : rec.added = []
  dn : 0 ≤ D
  cut : ∀ T ∈ allTiles P.B R,
    (KP R lam T:ℝ) ≤ 24 * D * T.width R ^ 2 + (KP R rec T:ℝ)
  time : ∀ T, T.f.temporal = true → KP R lam T = KP R rec T

theorem Data.side (h : Data P R lam rec D) : 0 < R.s := by linarith [h.gr,h.big]

theorem Data.width (h : Data P R lam rec D) (T : Tile) : 0 < T.width R := by
  have := h.side
  unfold Tile.width;positivity

theorem from_level (p : j ≤ lastLevel P.B R.s) (m : T ∈ tilesAt j) :
    T ∈ allTiles P.B R :=
  Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le p),m⟩

theorem Data.prefix (h : Data P R lam rec D) (ht : T ∈ tilesAt j)
    (lev : j+m ≤ lastLevel P.B R.s) (lat : T.f.temporal = false) (b : Bool) (θ : ℝ) :
    |seg R lam T b θ| ≤
      (tol P + 48*D/2^m) * T.width R ^ 2 + bill P R lam rec m T := by
  induction m generalizing T j with
  | zero =>
    rw [bill,pow_zero,div_one]
    have k := h.cut T (from_level (by omega) ht)
    have x := mul_nonneg (tol_pos h.p).le (sq_nonneg (T.width R))
    linarith only [k,x,crude R lam T b θ]
  | succ m ih =>
    rw [pow_succ,← div_div]
    exact split_bound h.p h.cube.1 h.wf h.nil lat (h.width _) fun i =>
      ih (member ht i) (by omega) lat

#print axioms Data.prefix
end FH.Ts17
