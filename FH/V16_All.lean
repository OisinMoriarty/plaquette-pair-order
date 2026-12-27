/- E.16 in the exact extended-price form needed after the F.22 tests.
   The boundary term is specified only on smooth functions. -/
import FH.V16_Wall
import FH.V16_Gain
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

def Honors (L : (V → V) → ℝ) (l : FH.Tile → ℝ) (σ : ℝ) (lam : ℝ≥0∞) (D : ℝ) :=
  ∀ ψ, Strict σ lam ψ →
    limUnder atTop (fun j => pairJ (toF l) j ψ) - L (grad ψ) ≤ D

theorem current {l : FH.Tile → ℝ} {L : (V → V) → ℝ}
    (hq : FH.QOk q cq Cq) (hN : 0 ≤ N) (hl : FH.FluxSys.Add l) (hd : FH.DualLe l N)
    (hs : SgnOk σ (FH.FluxSys.tot l)) (h0 : lam ≠ 0)
    (p : Functional q C L) (g : Honors L l σ lam D)
    (b : C+D ≤ (FH.Cost q lam l).toReal) :
    ∃ J, Current q cq Cq N J ∧ ∀ f, Continuous f → ip Q J f = L f := by
  obtain ⟨ℓ,hH,r,h⟩ := wall hN hl hd
  have s : SgnOk σ (ℓ one) := h.symm ▸ hs
  have d : Dat q cq Cq ℓ N σ := ⟨e1 hq,hH,s⟩
  refine p.current d h0 ?_ (b.trans (ENNReal.toReal_mono (Cl_ne d lam) (Cost_le r h s lam)))
  intro ψ v
  have a := g ψ v
  rwa [(r ψ v.1).limUnder_eq] at a

#print axioms current
#print axioms Current.decay
end FHE.V16
