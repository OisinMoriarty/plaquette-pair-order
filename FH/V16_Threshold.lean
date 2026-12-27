/- Infimal energy of an asymptotically maximizing gradient. -/
import FH.V16_Seek
open MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

theorem Near.enlarge (h : Near q J ε p) (e : ε ≤ η) :
    Near q J η p := ⟨h.1,h.2.trans (by linarith)⟩

def budgets (q : V → ℝ) (J : V → V) : Set ℝ :=
  {T | ∀ ε > 0, ∃ p, Near q J ε p ∧ en Q p ≤ T}

theorem Budget.bounded (h : Budget q ℓ σ lam J) (hd : Dat q cq Cq ℓ N σ)
    (hl : lam ≠ 0) : (budgets q J).Nonempty := by
  refine ⟨(en Q J + 2*cq)/cq^2,fun ε e => ?_⟩
  obtain ⟨p,v⟩ := h.seek hd hl (lt_min e one_pos)
  exact ⟨p,v.enlarge (min_le_left ..),v.control hd.1 h.energy (min_le_right ..)⟩

theorem budgets_bdd (q : V → ℝ) (J : V → V) : BddBelow (budgets q J) := by
  refine ⟨0,?_⟩
  intro T h
  obtain ⟨p,_,b⟩ := h 1 one_pos
  exact (en_nn Q p).trans b

theorem budgets_low (e : 0 < ε) :
    ∃ η > 0, ∀ p, Near q J η p → sInf (budgets q J) - ε ≤ en Q p := by
  by_contra! c
  have h : sInf (budgets q J) - ε ∈ budgets q J := by
    intro η a
    obtain ⟨p,hp,k⟩ := c η a
    exact ⟨p,hp,k.le⟩
  linarith [csInf_le (budgets_bdd _ _) h]

#print axioms Budget.bounded
#print axioms budgets_low
end FHE.V16
