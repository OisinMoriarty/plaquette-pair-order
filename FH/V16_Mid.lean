/- The midpoint estimate and the parallelogram identity in the energy convention of Part E. -/
import FH.V16_Seek
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

def avg (p r : V → V) := fun x => (1/2 : ℝ) • (p x + r x)

theorem convex_mid (h : E1 q cq Cq) (hp : L2v Q p) (hr : L2v Q r) :
    (∫ x in Q, q (avg p r x)) ≤
      (1/2:ℝ)* ((∫ x in Q, q (p x)) + (∫ x in Q, q (r x))) := by
  rw [← integral_add (q_int h hp) (q_int h hr),← integral_const_mul]
  refine integral_mono (q_int h ((hp.add hr).smul _)) (((q_int h hp).add (q_int h hr)).const_mul _) ?_
  intro x
  have d := h.conv.2 (Set.mem_univ (p x)) (Set.mem_univ (r x))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,←smul_add] at d
  exact d.trans_eq (mul_add ..).symm

theorem Near.mid (hp : Near q J ε p) (hr : Near q J ε r) (h : E1 q cq Cq) (hJ : L2v Q J) :
    Near q J ε (avg p r) := by
  obtain ⟨⟨u,hp⟩,a⟩ := hp
  obtain ⟨⟨v,hr⟩,b⟩ := hr
  refine ⟨⟨_,(hp.add hr).smul (1/2)⟩,?_⟩
  unfold work at a b ⊢
  rw [show ip Q J (avg p r) = 1/2 * (ip Q J p + ip Q J r) by
    unfold avg;rw [ip_smul,ip_add hJ hp.gr hr.gr]]
  linarith [convex_mid h hp.gr hr.gr]

theorem parallelogram (hp : L2v Q p) (hr : L2v Q r) :
    en Q (fun x => p x - r x) = 2*(en Q p + en Q r) - 4*en Q (avg p r) := by
  have t := en_exp hp hr 1
  simp only [one_smul] at t
  have t' := en_exp hr hp (-1)
  have e : (fun x => (-1:ℝ) • r x + p x) = fun x => p x - r x := by
    funext x;rw [neg_one_smul]; exact neg_add_eq_sub _ _
  rw [e,ip_comm] at t'
  have z : en Q (avg p r) = (1/2)^2 * en Q (fun x => p x + r x) := by
    unfold avg en;rw [←integral_const_mul];simp only [sq_smul]
  rw [z,t,t'];ring

#print axioms Near.mid
#print axioms parallelogram
end FHE.V16
