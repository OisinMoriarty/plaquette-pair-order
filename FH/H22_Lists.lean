import FH.H22_Live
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

theorem from_range {A : Type} [AddCommMonoid A]
    (P : Fin n → Prop) [DecidablePred P] (f : Fin n → A) :
    (((List.finRange n).filter fun i => decide (P i)).map f).sum =
      ∑ i, if P i then f i else 0 := by
  rw [←List.sum_toFinset f ((List.nodup_finRange _).filter _),←Finset.sum_filter]
  congr 1
  ext v; simp

theorem finite_card (P : Fin n → Prop) [DecidablePred P] :
    ((List.finRange n).filter fun i => decide (P i)).length =
      (Finset.univ.filter P).card := by
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext v; simp

theorem node_work (φ : Energy) (G : Graph) (l : List (Fin G.N)) :
    B.work φ (l.filterMap fun v => (G.node v).timed?) =
      (l.map fun v => ((G.node v).dn : ℝ) * φ (G.node v).site (G.node v).time).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases a : G.node v <;>
      simp [B.work,Unit1.dn,Node.dn,Node.timed?,Node.site,Node.time] at ih ⊢ <;> exact ih

#print axioms node_work
#print axioms from_range
end FH.H22
