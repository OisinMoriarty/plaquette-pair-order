import FH.H22_SumWall
import FH.H22_Bill
import FH.H22_Nu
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

theorem fine_scale (q : w.Q.s = c.D) :
    wallFine c.P w.Q w.wall f (depth c) / M22.stock c = ideal c w f := by
  simp only [wallFine,ideal,FH.pairJ,V22.wallTrace,M22.stock,Finset.sum_div,q]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases d : c.D = 0
  · simp [d]
  · rw [show c.D^3=c.D^2*c.D by ring,←mul_assoc]
    field_simp

theorem Thick.sites (h : Thick Q) :
    (Q.sites.card:ℝ) ≤ 4*Q.s^2 := by
  rw [FH.F4.card_sites,←h.cube.2.1]
  nlinarith [h.left.2.2,h.left.1]

theorem cap_count (lam : Record) : lam.caps.length ≤ lam.acts.length :=
  List.length_filter_le _ _

#print axioms fine_scale
#print axioms Thick.sites
end FH.H22
