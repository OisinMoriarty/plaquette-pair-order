/-
FH.E9_Properties. Pointwise identities needed for regularized Dirichlet problems.
-/
import FH.E9_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

namespace Law
variable (h : Law C F A t L)
include h

theorem sub (p : V) : Sub F p (A p) :=
  fun r => (le_add_of_nonneg_right (mul_nonneg h.pos.le (sq_nn _))).trans (h.touch p r)

theorem coercive (p : V) : 1/2 * sq p ≤ dot (A p) p :=
  (h.data.lo p).trans (sub_bounds h.data (h.sub p)).1

theorem dual (p : V) : sq (A p)/(4*C) ≤ dot (A p) p - F p := by
  rw [fenchel h.data (h.sub p)]
  exact conj_lo h.data _

theorem size (p : V) : sq (A p) ≤ (4*C)^2 * sq p := by
  rw [← nE_sq, ← nE_sq,← mul_pow]
  exact pow_le_pow_left₀ (nE_nn _) (sub_bounds h.data (h.sub p)).2.2 2

theorem strict (p r : V) : 2*t*sq (p-r) ≤ dot (A p - A r) (p-r) := by
  have a := h.touch p r
  have b := h.touch r p
  rw [show sq (r-p) = sq (p-r) by rw [←neg_sub,sq_neg'],dot_sub] at a
  rw [dot_sub] at b
  rw [dot_sub_left,dot_sub,dot_sub]
  linarith only [a,b]

theorem upper (p r : V) : F r ≤ F p + dot (A p) (r-p) + (L+1)*sq (r-p) := by
  have a := h.sub r p
  have b := cross one_pos (A r - A p) (r-p)
  rw [dot_sub] at a
  rw [one_mul,inv_one,one_mul,dot_sub_left,dot_sub,dot_sub] at b
  rw [dot_sub]
  linarith only [a,b,h.lip r p]

theorem midpoint (p r : V) :
    F ((1/2:ℝ) • p + (1/2:ℝ) • r) + (t/4)*sq (p-r) ≤ (F p + F r)/2 := by
  let a := (1/2:ℝ) • p + (1/2:ℝ) • r
  have m := h.touch a p
  have n := h.touch a r
  have e : p-a = (1/2:ℝ) • (p-r) := by
    funext i;simp only [a,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul];ring
  have g : r-a = -(p-a) := by
    funext i;simp only [a,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul];ring
  rw [g,dot_neg,sq_neg',e,sq_smul] at n
  rw [e,sq_smul] at m
  change F a + _ ≤ _
  linarith only [n,m]

theorem continuous : Continuous A := by
  have hv : 0 < L := h.bound
  have k : ∀ x y, dist (A x) (A y) ≤ Real.sqrt (3*L) * dist x y := by
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (nsq _).trans ((h.lip x y).trans
      ((mul_le_mul_of_nonneg_left (sq_n _) hv.le).trans_eq (by ring)))
  exact (LipschitzWith.of_dist_le_mul (K:=⟨_,Real.sqrt_nonneg (3*L)⟩) k).continuous

end Law
#print axioms Law.midpoint
#print axioms Law.continuous
end FHE.Interior
