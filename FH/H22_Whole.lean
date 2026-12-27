import FH.H22_Aggregate
import FH.H22_Moves
import FH.H22_Beam
import FH.H22_Current
import FH.H22_Identity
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

variable {f : Vec → ℝ}

theorem Genuine.beam_error (a : Genuine rk c w fl) (h : panel w.Q j)
    (p : FHE.Smooth f) (g : Nice (FHE.grad f) K) :
    |(∑ x ∈ w.Q.sites, ∫ t in w.Q.t0..w.Q.t1,
      (((wordAt w.wall.wlo (path w fl) t x).n:ℝ)-c.P.ν) * wallGrad w.Q f x t)
      - 3*K*vertical c.P (display h g).val w.Q w.wall.wlo (logbook (w.h fl))|
      ≤ (2+|c.P.ν|)*(K*(3/2^j))*(4*c.D^3) := by
  have hp := g.pos
  have hd : 128 ≤ c.D := by
    rw [←a.cube.2]
    linarith [band h,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)]
  have ve := V22.box_volume a.cube.1 a.cube.2 hd
  have he : logbook (w.h fl) = path w fl := by
    simp only [logbook,Wit.h,MHist.pres,Bool.false_eq_true,if_false,path]
  rw [he]
  exact (beam h p g _ _ _).trans (mul_le_mul_of_nonneg_left ve (by positivity))

#print axioms Genuine.beam_error
end FH.H22
