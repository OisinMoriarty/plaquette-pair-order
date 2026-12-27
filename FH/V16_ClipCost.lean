/- Convexity pays for the clipped portion of a variation, without differentiating q. -/
import FH.V16_Budget
open MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

theorem part (h : E1 q cq Cq) {p v r : V} (ht : 0 ≤ t) (hu : t ≤ 1)
    (e : r = t • (c • v + p)) :
    q (r - c • v) ≤ q p + (Cq*c^2)*sq v := by
  have k : r - c • v = t • p + (1-t) • ((-c) • v) := by
    rw [e];ext i;simp;ring
  have a : 0 ≤ q p := (mul_nonneg h.pos.le (sq_nn _)).trans (h.lo _)
  have b : 0 ≤ q ((-c) • v) := (mul_nonneg h.pos.le (sq_nn _)).trans (h.lo _)
  have d := h.conv.2 (Set.mem_univ p) (Set.mem_univ ((-c) • v)) ht
    (by linarith : 0 ≤ 1-t) (by ring)
  rw [k]
  refine d.trans (add_le_add (mul_le_of_le_one_left a hu) ?_)
  refine (mul_le_of_le_one_left b (by linarith : 1-t ≤ 1)).trans ((h.hi _).trans_eq ?_)
  rw [sq_smul,neg_sq,mul_assoc]

theorem clip_bound (h : E1 q cq Cq) (hp : L2v Q p) (hr : L2v Q r) (hv : L2v Q U)
    (e : ∀ x, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r x = t • (c • U x + p x)) :
    (∫ x in Q, q (r x - c • U x)) ≤ (∫ x in Q, q (p x)) + (Cq*c^2)*en Q U := by
  unfold en
  rw [← integral_const_mul,←integral_add (q_int h hp) (hv.isq.const_mul _)]
  refine integral_mono (q_int h (hr.sub (hv.smul c))) ((q_int h hp).add (hv.isq.const_mul _)) ?_
  intro x
  obtain ⟨t,a,b,d⟩ := e x
  exact part h a b d

#print axioms clip_bound
end FHE.V16
