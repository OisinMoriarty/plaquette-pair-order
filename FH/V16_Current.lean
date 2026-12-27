/- The E.16 consequences used by F.22, with real L² tests and a positive extended price. -/
import FH.V16_Div
import FH.V16_Cap
import FH.V16_Realize
import FH.V16_Shift
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

structure Current (q : V → ℝ) (cq Cq N : ℝ) (J : V → V) : Prop where
  density : E1 q cq Cq
  energy : L2v Q J
  div : DivFree Q J
  total : en Q J ≤ Cq / cq * CP^2 * N^2
  potential : ∃ u p, W12 Q u p ∧ ∀ᵐ x ∂volume.restrict Q, Sub q (p x) (J x)

theorem of_shifted (h : Shifted q ℓ σ lam J) (hJ : L2v Q J) (hd : Dat q cq Cq ℓ N σ)
    (hl : lam ≠ 0) : Current q cq Cq N J := by
  have t := h.budget hJ hd.1
  exact ⟨hd.1,hJ,t.source_free hd hl,t.bound hd hl,t.potential hd hl⟩

#print axioms of_shifted
end FHE.V16
