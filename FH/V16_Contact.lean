/- Equality in the integrated Fenchel inequality forces contact almost everywhere. -/
import FH.V16_Budget
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

theorem contact (h : E1 q cq Cq) (hJ : L2v Q J) (hp : L2v Q p) (d : price q J ≤ work q J p) :
    ∀ᵐ x ∂volume.restrict Q, Sub q (p x) (J x) := by
  let z (x : V) := conj q (J x) - (dot (J x) (p x) - q (p x))
  have l : IntegrableOn z Q := (conj_int h hJ).1.sub ((hJ.dot hp).sub (q_int h hp))
  have e : (∫ x in Q, z x) = 0 := by
    unfold z
    have A : IntegrableOn (fun x => dot (J x) (p x) - q (p x)) Q := (hJ.dot hp).sub (q_int h hp)
    rw [integral_sub (conj_int h hJ).1 A,
      integral_sub (hJ.dot hp) (q_int h hp),sub_eq_zero]
    exact d.antisymm (le_price h hJ hp)
  have w := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (le_conj h _ _)) l).mp e
  filter_upwards [w] with x hx
  have eq : conj q (J x) - (dot (J x) (p x) - q (p x)) = 0 := hx
  intro v
  rw [dot_sub]
  linarith [le_conj h (J x) v]

#print axioms contact
end FHE.V16
