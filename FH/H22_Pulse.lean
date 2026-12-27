import FH.H22_Actions
import FH.H22_TileCount
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

open FH.Fin
variable {f : Vec → ℝ}

theorem Genuine.pulse_error (a : Genuine rk c w fl) (u : CapsNear w.Q w.wall)
    (g : Sloped f K) (h : Thick w.Q) (j : ℕ) :
    |(w.wall.acts.map (pulse (wallProbe w.Q f))).sum -
      (∑ T ∈ tilesAt j, (sumDn (onTile w.Q w.wall T):ℝ)*(w.Q.s*tmean_D f T))|
      ≤ w.wall.acts.length * (K*gap w.Q.s j) := by
  have y := feet a.wall
  rw [←onSum_level h.cube.1 _ y _ j,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    fun _ m => a.tile_cash u g h m).trans_eq ?_)
  rw [←Finset.sum_mul,←Nat.cast_sum,acts_count h.cube.1 y]

#print axioms Genuine.pulse_error
end FH.H22
