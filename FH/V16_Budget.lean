/- The strict smooth inequalities in real form. -/
import FH.HX_WI
open MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

def price (q : V → ℝ) (J : V → V) := ∫ x in Q, conj q (J x)

def work (q : V → ℝ) (J p : V → V) := ip Q J p - ∫ x in Q, q (p x)

theorem price_nn (h : E1 q cq Cq) (J : V → V) : 0 ≤ price q J :=
  integral_nonneg (fun _ => conj_nn h _)

theorem le_price (h : E1 q cq Cq) (hJ : L2v Q J) (hp : L2v Q p) :
    work q J p ≤ price q J := by
  unfold work ip price
  rw [←integral_sub (hJ.dot hp) (q_int h hp)]
  exact integral_mono ((hJ.dot hp).sub (q_int h hp)) (conj_int h hJ).1 fun _ => le_conj h _ _

theorem en_price (h : E1 q cq Cq) (hJ : L2v Q J) :
    en Q J ≤ 4*Cq*price q J := by
  unfold en price
  rw [← integral_const_mul]
  refine integral_mono hJ.isq ((conj_int h hJ).1.const_mul _) ?_
  intro x
  have := h.Cpos
  exact ((div_le_iff₀ (by positivity : (0:ℝ) < 4*Cq)).mp <| conj_lo h (J x)).trans_eq
    (mul_comm ..)

structure Budget (q : V → ℝ) (ℓ : (V → ℝ) → ℝ) (σ : ℝ) (lam : ℝ≥0∞) (J : V → V) : Prop where
  energy : L2v Q J
  strict : ∀ ψ, Strict σ lam ψ →
    price q J + ℓ ψ - ip Q J (grad ψ) ≤ (Cl q ℓ σ lam).toReal

#print axioms le_price
#print axioms en_price
end FHE.V16
