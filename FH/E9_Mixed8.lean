/-
FH.E9_Mixed8. Integrable majorants for the terms involving flux and curvature.
-/
import FH.E9_Smooth8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

theorem abs_product (a b : ℝ) : |a*b| ≤ a^2+b^2 := by
  rw [abs_mul,←sq_abs a,←sq_abs b]
  nlinarith only [sq_nonneg (|a|-|b|),sq_nonneg (|a|+|b|)]

theorem mixed_sq (p z : V) : dot p z ^2 ≤ sq p ^2 + sq z ^2 :=
  (dot_sq p z).trans ((le_abs_self _).trans (abs_product _ _))

theorem mv_sq (D : Tensor) (v : V) : sq (mv D v) ≤ hh D * sq v := by
  unfold hh
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => dot_sq (D i) v

theorem mixed_hess (p z : V) (D : Tensor) :
    |dot p (mv D z)| ≤ hh D + sq p * sq z := by
  have b := mul_le_mul_of_nonneg_left (mv_sq D z) (sq_nn p)
  apply le_of_sq_le_sq _ (add_nonneg (hh_nn _) (mul_nonneg (sq_nn _) (sq_nn _)))
  rw [sq_abs]
  nlinarith only [(dot_sq p _).trans b,sq_nonneg (hh D-sq p*sq z),
    mul_nonneg (hh_nn D) (mul_nonneg (sq_nn p) (sq_nn z))]

theorem Law.err8 (h : Law C F A t L) (p z : V) (D : Tensor) :
    |dot (z-A p) (mv D z)| ≤ hh D + 2*sq z^2 + 2*(4*C)^2*(sq p^2+sq z^2) := by
  have e := quad_bound z (-A p)
  rw [sq_neg',← sub_eq_add_neg] at e
  have a := mul_le_mul_of_nonneg_right (h.size p) (sq_nn z)
  have b := mul_le_mul_of_nonneg_left
    ((le_abs_self (sq p * sq z)).trans (abs_product _ _)) (sq_nonneg (4*C))
  linarith only [mixed_hess (z-A p) z D, mul_le_mul_of_nonneg_right e (sq_nn z),a,b]

theorem Law.sqF (h : Law C F A t L) (p : V) : F p ^2 ≤ C^2*sq p^2 := by
  rw [←mul_pow]
  exact pow_le_pow_left₀ (h.data.nn p) (h.data.hi p) 2

theorem abs4_sub (a b c d e : ℝ) :
    |a-b-c-d-e| ≤ |a|+|b|+|c|+|d|+|e| := by
  linarith only [abs_sub a b,abs_sub (a-b) c,abs_sub (a-b-c) d,abs_sub (a-b-c-d) e]

#print axioms Law.err8
end FHE.Interior
