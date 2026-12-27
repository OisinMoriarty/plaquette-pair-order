/-
Scalar pin-removal estimate from the two partition inequalities.
-/
import FH.CY_PSandwich
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

theorem exp_small {a : ℝ} (h : 0 ≤ a) (k : a ≤ 1/2) :
    Real.exp a ≤ 1 + 2*a := by
  have b := Real.add_one_le_exp (-a)
  rw [Real.exp_neg,le_inv_comm₀ (by linarith) (Real.exp_pos _)] at b
  exact b.trans ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by nlinarith))

theorem log_transport {A B x : ℝ} (a : 0 < A) (b : 0 < B) :
    Real.log A - Real.log B ≤ x ↔ A ≤ Real.exp x * B := by
  rw [←Real.log_div a.ne' b.ne',Real.log_le_iff_le_exp (div_pos a b),div_le_iff₀ b]

theorem sandwich_scalar {A B C E v : ℝ} (a : 0 < A) (b : 0 < B) (c : 0 < C)
    (v₀ : 0 ≤ v) (h : v ≤ E) (e : E ≤ 1/128)
    (l : C ≤ Real.exp v * A)
    (r : 3 * A ≤ 2 * Real.exp (2*v) * B + Real.exp v * C)
    (t : |Real.log B - Real.log A| ≤ E) :
    |Real.log A - Real.log C| ≤ 25*E := by
  have x : B ≤ Real.exp E * A := (log_transport b a).mp (abs_le.mp t).2
  have y : 2 * Real.exp (2*v) * B ≤ 2 * (1+6*E)*A := by
    refine (mul_le_mul_of_nonneg_left x (by positivity)).trans ?_
    rw [←mul_assoc, mul_assoc 2,← Real.exp_add]
    have m := exp_small (show 0 ≤ 2*v+E by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) a.le
  have f : (1-12*E)*A ≤ Real.exp v * C := by linarith
  have m : 1 ≤ Real.exp (24*E) * (1-12*E) := by
    have s := Real.add_one_le_exp (24*E)
    nlinarith [mul_le_mul_of_nonneg_right s (show 0 ≤ 1-12*E by linarith)]
  refine abs_le.mpr ⟨?_,(log_transport a c).mpr ?_⟩
  · linarith [(log_transport c a).mpr l]
  calc A ≤ Real.exp (24*E) * (1-12*E) * A := le_mul_of_one_le_left a.le m
    _ ≤ Real.exp (24*E) * (Real.exp v * C) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left f (Real.exp_pos _).le
    _ ≤ Real.exp (25*E) * C := by
      rw [←mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) c.le

#print axioms sandwich_scalar
end FH.CY
