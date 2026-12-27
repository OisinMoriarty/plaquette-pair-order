import FH.H22_Graph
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
    {B C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

theorem regroup (G : Graph) (f : Fin G.E → Fin G.N) (w : Fin G.N → ℝ) :
    (∑ v, ((∑ e, if f e = v then (G.edge e).ne else 0 : ℤ):ℝ) * w v) =
      ∑ e, ((G.edge e).ne:ℝ) * w (f e) := by
  simp only [Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => by simp [apply_ite Int.cast,ite_mul]

theorem balance (h : FH.GraphOk Q G) (φ : Energy) :
    dotNodes Q G φ Node.dn = dotNodes Q G φ Node.src +
      aggregate Q G (wire G φ) + openEdge Q G φ := by
  have g (v : Fin G.N) :
      ((((G.node v).dn - (G.node v).src : ℤ) : ℝ) * atQ Q φ (G.node v)) =
      ((∑ e, if (G.edge e).hd = v then (G.edge e).ne else 0 : ℤ):ℝ) *
          atQ Q φ (G.node v) -
      ((∑ e, if (G.edge e).tl = v then (G.edge e).ne else 0 : ℤ):ℝ) *
          atQ Q φ (G.node v) := by
    by_cases z : (G.node v).In Q
    · rw [←(h.rule v z).1,Int.cast_sub,sub_mul]
    · simp [atQ,z]
  have u := Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _ => g v)
  rw [Finset.sum_sub_distrib,regroup G (fun e => (G.edge e).hd) (fun v => atQ Q φ (G.node v)),
    regroup G (fun e => (G.edge e).tl) (fun v => atQ Q φ (G.node v))] at u
  simp only [Int.cast_sub,sub_mul,Finset.sum_sub_distrib] at u
  rw [add_assoc,←edges]
  simp only [dotNodes,loose,hi,lo,mul_sub,Finset.sum_sub_distrib]
  linarith only [u]

#print axioms balance
end FH.H22
