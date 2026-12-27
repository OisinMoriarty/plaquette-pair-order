/- The E.9 input may use any positive gain exponent depending only on the ratio. -/
import FH.V16_Riesz
import FH.E_Use
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

def Interior : Prop := ∀ Ω : ℝ, 1 ≤ Ω → ∃ C > 0, ∃ η > 0, Gain C η Ω

theorem Current.decay (h : Current q cq Cq N J) (hg : Gain C η (Cq/cq))
    (hc : 0 < C) (x : V) {ρ s : ℝ} (hi : Qs ρ x ⊆ Q) (hs : 0 < s) (hsρ : s ≤ ρ) :
    en (Qs s x) J ≤ C*(s/ρ)^(2+η)*(Cq/cq*CP^2*N^2) := by
  obtain ⟨u,p,w,d⟩ := h.potential
  have g := hg q cq Cq h.density rfl x ρ (hs.trans_le hsρ) u p J (w.mono meas_Q hi)
    (h.energy.mono hi) (h.div.mono meas_Q hi) (ae_mono (Measure.restrict_mono hi le_rfl) d)
    s hs hsρ
  have := hs.trans_le hsρ
  exact g.trans (mul_le_mul_of_nonneg_left ((en_mono h.energy hi).trans h.total) (by positivity))

#print axioms Current.decay
end FHE.V16
