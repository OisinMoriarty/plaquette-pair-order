/-
FH.E9_Bound8. A common majorant independent of the approximation index.
-/
import FH.E9_Mixed8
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

theorem raw8 (a w d c g y p r : ℝ) (ha : |a| ≤ 1) (hw : |w| ≤ M) :
    |a*w^2*d - w^2*c - 2*w*g*(2*y-p) - 2*a*(y*(y-p)) - 2*a*w*r| ≤
      M^2*|d| + M^2*|c| + 2*M*(g^2 + (8*y^2+2*p^2)) +
      2*(3*y^2 + 2*p^2) + 2*M*|r| := by
  have m := (abs_nonneg w).trans hw
  have h : |w^2| ≤ M^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hw _
  have j : |2*a| ≤ 2 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have l : |2*w| ≤ 2*M := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  refine (abs4_sub _ _ _ _ _).trans
    (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul ha h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  · rw [mul_assoc (2*w) g,abs_mul]
    exact mul_le_mul l ((abs_product _ _).trans
      (by nlinarith only [sq_nonneg (2*y+p)])) (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul j ((abs_product _ _).trans
      (by nlinarith only [sq_nonneg (y+p)])) (abs_nonneg _) (by norm_num)
  · rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul j hw (abs_nonneg _) (by norm_num))
      (abs_nonneg _)

def price8 (K δ M C b d : ℝ) (z : V) :=
  M^2*|d| + M^2*(9*(K/δ^2)*sq z) +
  2*M*(3*(K/δ)^2*sq z + (8*(b+sq z^2)+2*(C^2*b))) +
  2*(3*(b+sq z^2) + 2*(C^2*b)) +
  2*M*(b + 2*sq z^2 + 2*(4*C)^2*(b+sq z^2))

theorem bound8 (h : Law C F A t L) (a : Profile δ K f)
    (x z p : V) (D : Tensor) (d w b : ℝ) (hw : |w| ≤ M)
    (hb : sq p^2 + hh D ≤ b) :
    |smooth8 F A f x d w p z D| ≤ price8 K δ M C b d z := by
  have m := (abs_nonneg w).trans hw
  have b₁ := (le_add_of_nonneg_right (hh_nn D)).trans hb
  have b₂ := (le_add_of_nonneg_left (sq_nonneg (sq p))).trans hb
  have y : dot p z ^2 ≤ b+sq z^2 := by linarith only [mixed_sq p z,b₁]
  have p₂ := (h.sqF p).trans (mul_le_mul_of_nonneg_left b₁ (sq_nonneg _))
  have e := (dot_sq (grad f x) z).trans
    (mul_le_mul_of_nonneg_right (a.grad_sq x) (sq_nn z))
  refine (raw8 _ _ _ _ _ _ _ _ (a.val x) hw).trans ?_
  unfold price8
  refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (a.curve x z) (sq_nonneg M)))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) (mul_le_mul_of_nonneg_left ?_
    (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · linarith only [e,y,p₂]
  · linarith only [y,p₂]
  · refine (h.err8 p z D).trans ?_
    linarith only [b₂,mul_le_mul_of_nonneg_left b₁ (sq_nonneg (4*C))]

#print axioms bound8
end FHE.Interior
