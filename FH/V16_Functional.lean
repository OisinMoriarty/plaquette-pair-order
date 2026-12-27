/- A continuous real test functional controlled by q has an L² representative. -/
import FH.V16_Continuous
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}
variable {L : (V → V) → ℝ} {E : ℝ}

theorem dual_norm (hE : 0 ≤ E) (h : ∀ t : ℝ, t*a ≤ C + D*t^2*E) :
    |a| ≤ (C+D)*Real.sqrt E := by
  rcases eq_or_ne E 0 with z|z
  · have ha : a = 0 := by
      by_contra w
      have u := h ((C+1)/a)
      rw [div_mul_cancel₀ _ w,z] at u;linarith
    simp [ha,z]
  have u := Real.sqrt_pos.mpr (hE.lt_of_ne z.symm)
  have e : (Real.sqrt E)⁻¹ ^ 2 * E = 1 := by
    rw [inv_pow,Real.sq_sqrt hE,inv_mul_cancel₀ z]
  have p := h ((Real.sqrt E)⁻¹)
  have n := h (-(Real.sqrt E)⁻¹)
  rw [mul_assoc D,e,mul_one,← div_eq_inv_mul,div_le_iff₀ u] at p
  rw [neg_sq,mul_assoc D,e,mul_one,neg_mul,←mul_neg,←div_eq_inv_mul,div_le_iff₀ u] at n
  exact abs_le.mpr ⟨by linarith,p⟩

structure Functional (q : V → ℝ) (C : ℝ) (L : (V → V) → ℝ) : Prop where
  linear : ∀ f, Continuous f → ∀ g, Continuous g → ∀ c : ℝ,
    L (fun x => c • f x + g x) = c*L f + L g
  probes : ∀ f, Continuous f → L f ≤ C + ∫ x in Q, q (f x)

theorem Functional.zero (h : Functional q C L) : L (fun _ => 0) = 0 := by
  simpa using h.linear _ (continuous_const (y:=(0:V))) _ (continuous_const (y:=0)) 1

theorem Functional.bound (h : Functional q C L) (hq : E1 q cq Cq) (hp : Continuous p) :
    |L p| ≤ (C+Cq)*Real.sqrt (en Q p) := by
  apply dual_norm (en_nn ..)
  intro t
  have eq : L (fun x => t • p x) = t * L p := by
    simpa only [add_zero,h.zero] using h.linear p hp _ (continuous_const (y:=0)) t
  rw [←eq]
  refine (h.probes _ (continuous_const.smul hp)).trans (add_le_add le_rfl ?_)
  unfold en
  rw [←integral_const_mul]
  have b := L2v_cont hp
  refine integral_mono (q_int hq (b.smul t)) (b.isq.const_mul _) ?_
  intro x
  simpa only [sq_smul,mul_assoc] using hq.hi (t • p x)

#print axioms Functional.bound
end FHE.V16
