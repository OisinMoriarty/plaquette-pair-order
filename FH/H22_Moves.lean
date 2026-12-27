import FH.H22_Ordinary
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
open FH.HX.Cu

theorem Genuine.move_error (a : Genuine rk c w fl) (h : panel w.Q j)
    (p : FHE.Smooth f) (g : Nice (FHE.grad f) K) :
    |(∑ i, if (fl.2.2 i).isPin then 0 else B.evWork (wallProbe w.Q f) (fl.2.1 i) (fl.2.2 i)) -
      3*K*((lst fl.2.1 fl.2.2).map (horizontal (display h g).val)).sum|
     ≤ fl.1 * (K*(10/2^j)) := by
  simp only [lst,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    ordinary h p g (a.moves i) ⟨(a.timed.2 i).1.le,(a.timed.2 i).2⟩).trans_eq ?_)
  simp

#print axioms Genuine.move_error
end FH.H22
