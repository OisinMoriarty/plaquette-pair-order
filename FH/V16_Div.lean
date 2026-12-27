/- E.16(3). The two-sided variation is taken at every smooth strict competitor,
   before the supremum. No contact-set regularity or optimizer is required. -/
import FH.V16_Vary
import FH.V16_ClipCost
open MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

theorem Budget.variation (h : Budget q ℓ σ lam J) (hd : Dat q cq Cq ℓ N σ)
    (hs : Strict σ lam ψ) (hg : Test Q g) (c : ℝ) :
    Jo q ℓ ψ (grad ψ) ≤ (Cl q ℓ σ lam).toReal + c*ip Q J (grad g) + Cq*c^2*en Q (grad g) := by
  obtain ⟨φ,hφ,p,d⟩ := perturb hd hs hg c
  have v := (sob_smW _ hg.1).gr
  have e := clip_bound hd.1 hs.Kl.1.gr hφ.Kl.1.gr v d
  have b := h.strict φ hφ
  have z := le_price hd.1 h.energy (hφ.Kl.1.gr.sub (v.smul c))
  rw [p] at b
  unfold work at z
  rw [ip_sub h.energy hφ.Kl.1.gr (v.smul c),ip_smul] at z
  unfold Jo
  linarith

theorem Budget.source_free (h : Budget q ℓ σ lam J) (hd : Dat q cq Cq ℓ N σ)
    (hl : lam ≠ 0) : DivFree Q J := by
  intro g hg
  have := hd.1.Cpos
  refine lin_zero (mul_nonneg (by positivity : (0:ℝ) ≤ 4*Cq) (en_nn Q (grad g))) ?_
  intro c
  have b : (Cl q ℓ σ lam).toReal ≤ (Cl q ℓ σ lam).toReal + (2*c)*ip Q J (grad g) + Cq*(2*c)^2*en Q (grad g) :=
    (E_15_3_proof q cq Cq ℓ N σ hd lam hl).2.1.2 (by rintro _ ⟨ψ,p,rfl⟩; exact h.variation hd p hg (2*c))
  linarith

#print axioms Budget.source_free
end FHE.V16
