/- Continuity of the integrated affine test on bounded energy sets. -/
import FH.V16_Budget
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

def modulus (Cq : ℝ) (J : V → V) (B : ℝ) := Real.sqrt (en Q J) + 4*Cq*(B/2+2)

theorem change_work (h : E1 q cq Cq) (hJ : L2v Q J) (hp : L2v Q p) (hr : L2v Q r)
    (hc : en Q p ≤ C) (e : 0 < ε) (e' : ε ≤ 1)
    (he : Real.sqrt (en Q fun x => p x - r x) ≤ ε) :
    work q J p ≤ work q J r + modulus Cq J C*ε := by
  have b := (le_abs_self _).trans ((cs hJ (hp.sub hr)).trans
    (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)))
  rw [ip_sub hJ hp hr] at b
  have d := qint_add h hp (hr.sub hp) e
  simp only [add_sub_cancel] at d
  have rev : en Q (fun x => r x - p x) = en Q (fun x => p x - r x) := by
    unfold en
    congr 1;ext x;simp only [sq,Pi.sub_apply,sub_sq_comm (r x _) (p x _)]
  rw [rev] at d
  have k := errT_le (a:=en Q p) (b:=en Q fun x => p x - r x) (K:=1) h.Cpos.le e e' (by
    rw [one_mul]; exact (Real.sqrt_le_iff.mp he).2)
  have y := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show en Q p / 2 + 2 * 1 ^ 2 ≤ C/2+2 by linarith)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.Cpos.le)) e.le
  unfold work modulus
  linarith

#print axioms change_work
end FHE.V16
