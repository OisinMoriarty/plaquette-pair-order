/- From shifted exponential tests on L² to the real cost inequality. -/
import FH.V16_Budget
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

def Shifted (q : V → ℝ) (ℓ : (V → ℝ) → ℝ) (σ : ℝ) (lam : ℝ≥0∞) (J : V → V) :=
  ∀ ψ, Strict σ lam ψ → ∀ p, L2v Q p →
    ip Q J p ≤ (Cl q ℓ σ lam).toReal - ℓ ψ + ∫ x in Q, q (p x + grad ψ x)

theorem Shifted.budget (h : Shifted q ℓ σ lam J) (hJ : L2v Q J) (hq : E1 q cq Cq) :
    Budget q ℓ σ lam J := by
  refine ⟨hJ,?_⟩
  intro ψ v
  let B := (Cl q ℓ σ lam).toReal - ℓ ψ + ip Q J (grad ψ)
  have d (p : V → V) (hp : L2v Q p) : work q J p ≤ B := by
    have g := h ψ v _ (hp.sub v.Kl.1.gr)
    rw [ip_sub hJ hp v.Kl.1.gr] at g
    simp only [sub_add_cancel] at g
    unfold work B;linarith
  have u := cost_le hq hJ d
  rw [(conj_int hq hJ).2] at u
  have z : 0 ≤ B := by simpa [work,ip,dot,hq.F0] using d _ W12_one.gr
  have a : price q J ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff z).mp u
  unfold B at a
  linarith

#print axioms Shifted.budget
end FHE.V16
