import FH.H22_EdgeCost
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

theorem Genuine.edge_error (a : Genuine rk c w fl) (h : panel w.Q j)
    (p : FHE.Smooth f) (g : Nice (FHE.grad f) K) :
    |aggregate w.Q w.G (wire w.G (wallProbe w.Q f)) -
      3*K*aggregate w.Q w.G (flow (display h g).val w.G)|
     ≤ nFull w.Q w.G * (K*(22/2^j)) := by
  rw [aggregate,aggregate,←Finset.sum_filter,←Finset.sum_filter,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi =>
    wire_cost h p g a.graph.toGraphOk (Finset.mem_filter.mp hi).2).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,nFull]

#print axioms Genuine.edge_error
end FH.H22
