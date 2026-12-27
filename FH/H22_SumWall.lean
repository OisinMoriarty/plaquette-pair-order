import FH.H22_Pulse
import FH.H22_SiteCost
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

theorem site_error (g : Sloped f K) (h : Thick Q) (j : ℕ)
    (i : Face) (t : i.temporal = true) (P : Params) (a : Word) :
    |(∑ x ∈ Q.sites, signedMass P a x * wallProbe Q f x (endtime Q i)) -
      (∑ T ∈ tilesAt j, pieceSum Q i (signedMass P a) T * (Q.s*tmean_D f T))| ≤
    Q.sites.card*((2+|P.ν|)*(K*gap Q.s j)) := by
  rw [←site_level h.cube.1 _ i t j,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    fun _ m => tile_cash_site g h m t P a).trans_eq ?_)
  rw [←Finset.sum_mul,site_count h.cube.1 _ t]

theorem unpack (P : Params) (Q : Box) (lam : Record) (T : Tile) :
    flux P Q lam T =
      pieceSum Q .thi (signedMass P lam.whi) T -
      pieceSum Q .tlo (signedMass P lam.wlo) T - (sumDn (onTile Q lam T):ℝ) :=
  FH.Fin.flux_eq _ _ _ _

def wallFine (P : Params) (Q : Box) (lam : Record) (f : Vec → ℝ) (j : ℕ) :=
  ∑ T ∈ tilesAt j, flux P Q lam T * (Q.s*tmean_D f T)

theorem Genuine.wall_error (a : Genuine rk c w fl) (u : CapsNear w.Q w.wall)
    (g : Sloped f K) (h : Thick w.Q) (j : ℕ) :
    |actualWall c.P w.Q w.wall (wallProbe w.Q f) - wallFine c.P w.Q w.wall f j| ≤
    (2*w.Q.sites.card*(2+|c.P.ν|) + w.wall.acts.length)*(K*gap w.Q.s j) := by
  simp only [wallFine,unpack,sub_mul,Finset.sum_sub_distrib,actualWall,B.bdry]
  have t := site_error g h j .thi rfl c.P w.wall.whi
  have l := site_error g h j .tlo rfl c.P w.wall.wlo
  simp only [endtime,reduceCtorEq,if_false,if_true,signedMass,sub_mul,Finset.sum_sub_distrib] at t l ⊢
  rw [abs_le]
  constructor <;> linarith [abs_le.mp t,abs_le.mp l,abs_le.mp (a.pulse_error u g h j)]

#print axioms Genuine.wall_error
end FH.H22
