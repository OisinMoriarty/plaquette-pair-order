import FH.H22_Unit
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

theorem total_field (h : panel w.Q j) (g : Nice (FHE.grad f) K)
    (c : Case) (fl : FreeList) :
    form (watch c w) fl (boardN j) (blocks w.Q j) (FHE.grad f ∘ corner j) =
      (3*K)*FH.QG.SH.MF.current c.P (w.h fl) (display h g).val := by
  rw [form,Finset.sum_comm,Tr.current_null _ rfl,Boxes.reads,Finset.mul_sum]
  have p := g.pos
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = 3*K*reading c.P (w.h fl) (blocks w.Q j i) (coefficient f j K i)
  rw [coefficient,reading_smul,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,V22.reading_dot]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [Observer.J,Observer.hist,watch,Wit.h,Function.comp_apply,reading,
    FH.QG.SH.MF.current,FH.QG.SH.MF.logbook,MHist.pres,Bool.false_eq_true,if_false,strip_pres]
  rfl

#print axioms total_field
end FH.H22
