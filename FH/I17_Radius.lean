/- The two-slab propagation cone costs a radius of at most six times the fifth power of the block size. -/
import FH.I17_Neighbors
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}

def reach (n : ℕ) : ℕ := 6*n^5

def ticks (n : ℕ) : ℕ := 2*n^4 + 2

theorem reach_bound (hn : 0 < n) : ticks n*n + n + 1 ≤ reach n := by
  have h : n ≤ n^5 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 5 by omega)
  unfold ticks reach
  linarith only [hn,h]

theorem clock_mono (n : ℕ) : Monotone (clock n) := fun _ _ h =>
  Int.floor_mono (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem clock_span (h : u ≤ t + 2 * (n:ℝ)^2) : clock n u < clock n t + ticks n := by
  have k := mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ))
  have a : ((clock n u):ℝ) < (clock n t:ℝ) + ticks n := by
    unfold clock ticks
    push_cast
    linarith only [k,Int.floor_le (u * (n:ℝ)^2),Int.lt_floor_add_one (t * (n:ℝ)^2)]
  exact_mod_cast a

#print axioms clock_span
#print axioms reach_bound
end FH.I17
