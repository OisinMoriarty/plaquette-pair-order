/-
FH.E9_Point8. A pointwise estimate independent of the ellipticity and Lipschitz constants.
-/
import FH.E9_Absorb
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

def cost₈ (C K : ℝ) := 9*grow K*(4*C)^2 + 3072*C^2*K^2

theorem cost₈_pos (h : 0 < C) (k : 0 < K) : 0 < cost₈ C K := by
  have g := grow_pos k
  unfold cost₈
  positivity

theorem Law.point₈ (h : Law C F A t L) (a : Profile δ K f) (hd : 0 < δ) (hk : 0 < K)
    (x p : V) {d w : ℝ} (hn : 0 ≤ d) (hw : |w| ≤ M) :
    (32*C)⁻¹ * f x^2 * sq p^2 +
      E8 F (fun y => f y*f y) x d w p (A p) ≤
    M^2*d + cost₈ C K * M^2 / δ^2 * sq p := by
  let H := curvature (fun y => f y*f y) x (A p)
  have e : w^2 ≤ M^2 := by rw [←sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw _
  have b : f x * f x * w^2 * d ≤ M^2*d := by
    have k : f x*f x ≤ 1 := by
      rw [←pow_two,←sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (a.val x) 2
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (sq_nonneg _) k).trans e) hn
  have g := grow_pos hk
  have r : w^2 * (-H) ≤ M^2 * (9*(grow K/δ^2)*((4*C)^2*sq p)) := by
    have u : -H ≤ 9*(grow K/δ^2)*((4*C)^2*sq p) := (neg_le_abs H).trans
      (((Profile.prod hd hk a a).curve x (A p)).trans
        (mul_le_mul_of_nonneg_left (h.size p) (by positivity)))
    exact (mul_le_mul_of_nonneg_left u (sq_nonneg w)).trans
      (mul_le_mul_of_nonneg_right e (mul_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (sq_nn _))))
  have k : 1024*C^2*w^2*sq (grad f x)*sq p ≤ 1024*C^2*M^2*(3*(K/δ)^2)*sq p :=
    mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left e (by positivity)) (a.grad_sq x) (sq_nn _) (by positivity))
      (sq_nn _)
  have id : M^2 * (9*(grow K/δ^2)*((4*C)^2*sq p)) +
      1024*C^2*M^2*(3*(K/δ)^2)*sq p = cost₈ C K * M^2 / δ^2 * sq p := by
    unfold cost₈; ring
  rw [E8,grad_prod a.sm a.sm,dot_add_left,dot_smul_left]
  unfold H at r
  linarith only [b,r,k,id,h.absorb (f x) w p (grad f x)]

#print axioms Law.point₈
end FHE.Interior
