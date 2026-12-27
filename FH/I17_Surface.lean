/- The aspect ratio repays area errors even for the smallest admitted slab. -/
import FH.I17_Bulk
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

theorem surface {g : Grid} (h : g.d = pitch c j₀) :
    gain Y c κ₀ α L Z * (Grid.tall c.P c.D j₀ / c.D) *
      (c.D^3*(g.d:ℝ)^(c.P.σ-1)) * M^20 ≤ c.T := by
  have d := b.rate.d
  have e := b.gain_pos
  have a := Grid.tall_nn c.P d j₀
  have r := b.rate.lt
  have t := b.base
  have h₁ : (g.d:ℝ)^c.P.σ ≤ M := by
    rw [b.rate.eq]
    exact Real.rpow_le_rpow (by positivity) ((b.clear h).trans (by linarith)) b.rate.hs.le
  have z : 32 ≤ M := by linarith [b.large]
  calc
    _ ≤ M * ((32*M*g.d)/c.D) * (c.D^3*(g.d:ℝ)^(c.P.σ-1)) * M^20 := by
      gcongr
      · exact b.limit
      · exact b.upper h
    _ = c.D^2 * (32 * M^22 * (g.d:ℝ)^c.P.σ) := by
      rw [←g.mul_rate c.P.σ]
      field_simp
    _ ≤ c.D^2 * (M * M^22 * M) := by gcongr
    _ ≤ c.D^2 * M^50 := by
      rw [←pow_succ',←pow_succ]
      gcongr;exact b.rate.one;decide
    _ ≤ _ := b.rate.den c.H

#print axioms surface
end Reserve
end FH.I17
