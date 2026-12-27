/- Small normal thickness of the tested column suppresses all bulk terms, including the exceptional set. -/
import FH.I17_Mesh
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

theorem thin (j : ℕ) : Grid.tall c.P c.D j * M^41 ≤ c.D := by
  have d := b.rate.d
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (pow_nonneg b.rate.lt.le 41)).trans ?_
  rw [b.rate.eq,← Real.rpow_mul_natCast d.le,← Real.rpow_add d]
  push_cast
  exact (Real.rpow_le_rpow_of_exponent_le b.rate.big.le
    (by linarith [b.rate.small] : c.P.ζ + c.P.σ*41 ≤ 1)).trans_eq (Real.rpow_one c.D)

theorem raised : high c W γ ≤ M^17*c.T := by
  have d := b.rate.d
  have e : c.D^(16*c.P.σ) = M^16 := by
    rw [b.rate.eq,←Real.rpow_mul_natCast d.le]
    push_cast;congr 1;ring
  rw [high,e,pow_succ M 16,mul_assoc]
  exact mul_le_mul_of_nonneg_left b.spend (pow_nonneg b.rate.lt.le _)

def gain (Y : Fixd) (c : Case) (κ₀ α L Z : ℝ) :=
  6 * R12.spread (ratio c.P) κ₀ * Grid.factor Y α L Z

theorem gain_pos : 0 < gain Y c κ₀ α L Z :=
  mul_pos (mul_pos (by norm_num) (R12.spread_pos b.rate.k b.k))
    (Grid.positive b.laws.price b.laws.billA b.laws.billL b.laws.billZ)

theorem bulk (j : ℕ) :
    gain Y c κ₀ α L Z * (Grid.tall c.P c.D j / c.D) * high c W γ * M^20 ≤ c.T := by
  have d := b.rate.d
  have e := b.gain_pos
  have a := Grid.tall_nn c.P d j
  have r := b.rate.lt
  have t := b.base
  calc
    _ ≤ gain Y c κ₀ α L Z * (Grid.tall c.P c.D j / c.D) * (M^17*c.T) * M^20 := by
      gcongr; exact b.raised
    _ ≤ M * (Grid.tall c.P c.D j / c.D) * (M^17*c.T) * M^20 := by
      gcongr; exact b.limit
    _ = Grid.tall c.P c.D j * M^38 / c.D * c.T := by ring
    _ ≤ c.T := by
      refine mul_le_of_le_one_left t.le ((div_le_one d).mpr ?_)
      refine le_trans ?_ (b.thin j)
      gcongr;exact b.rate.one;decide

#print axioms bulk
end Reserve
end FH.I17
