/- All candidate sides use a prefix of the same level list. -/
import FH.I17_PerLevel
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
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
variable {J κ₀ A M ε : ℝ} {j₀ : ℕ} {ρ : Cnd} {ph : Phase}
open FH.BP (ratio)
namespace Reserve
variable (b : Reserve rk Y c W γ α L C Z Cb ξ κ₀ M)
include b

def levels (c : Case) := Finset.range (lastLevel c.P.B c.D + 1)

theorem count : ((levels c).card:ℝ) ≤ M := by
  have x := b.rate.count (R:=W.Q) (by rw [b.ok.cube.2]; exact b.grain) b.ok.cube.2.le
  unfold Ts17.mult at x
  simpa [levels,b.ok.cube.2] using x

theorem sum_cost : ∑ _ ∈ levels c, 2*c.T/M^20 ≤ 2*c.T/M^19 := by
  have p := b.rate.lt
  have d := b.base
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right b.count (by positivity : 0 ≤ 2*c.T/M^20)).trans_eq ?_
  field_simp

omit b in
theorem calendar (rk : RankRule) (W : Wit) (fl : FreeList)
    (p : 0 < V.s) (d : V.s ≤ c.D) :
    Ts17.coldCost c.P V (candRec rk (W.h fl) V) ≤
      ∑ j ∈ levels c, Grid.level rk c.P W fl j V := by
  have hi : lastLevel c.P.B V.s ≤ lastLevel c.P.B c.D :=
    Nat.log_mono_right (Nat.floor_mono (div_le_div_of_nonneg_right d (by positivity)))
  rw [Ts17.coldCost,sum_allTiles]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hi 1))
    (fun j _ _ => Grid.level_nn rk c.P W fl j p)

#print axioms sum_cost
#print axioms calendar
end Reserve
end FH.I17
