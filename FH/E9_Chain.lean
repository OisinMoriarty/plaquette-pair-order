/-
FH.E9_Chain. The regularized integrand composed with a smooth gradient is an admissible weak function.
-/
import FH.E9_Pick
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

theorem Law.slope (h : Law C F A t L) (p : V) : HasFDerivAt F (dotL (A p)) p := by
  refine GradAt.hasFDerivAt (FHE.touch h.data (N:=L+1) one_pos ?_)
  intro v _
  simpa only [add_sub_cancel_left] using h.upper p (p+v)

def tmul (D : Tensor) (v : V) : V := fun j => dot v (fun i => D i j)

theorem tmul_pair (D : Tensor) (p v : V) :
    dot v (tmul D p) = dot p (mv D v) := by
  simp only [tmul,dot,mv,Fin.sum_univ_three]; ring

theorem Law.chain (h : Law C F A t L) (hf : Smooth f) (x : V) :
    DifferentiableAt ℝ (fun y => F (grad f y)) x ∧
    grad (fun y => F (grad f y)) x = tmul (hess f x) (A (grad f x)) := by
  have d : HasFDerivAt (grad f) (ContinuousLinearMap.pi
      (fun i => fderiv ℝ (fun y => grad f y i) x)) x :=
    (hasFDerivAt_pi (φ:=fun i y => grad f y i)).mpr fun i =>
      ((grad_sm hf i).differentiable (by simp) x).hasFDerivAt
  have a := (h.slope _).comp x d
  refine ⟨a.differentiableAt,?_⟩
  funext j
  change fderiv ℝ (F ∘ grad f) x (Pi.single j 1) = _
  rw [a.fderiv,ContinuousLinearMap.comp_apply,dotL_apply]
  rfl

theorem diff_pair (h : Differentiable ℝ f) (hp : Continuous P) (e : ∀ x, grad f x = P x)
    (s : ℝ) (x : V) : W12 (Qs s x) f P := by
  refine ⟨cont_box h.continuous _ _,by_comp fun i =>
    cont_box ((continuous_apply i).comp hp) _ _,fun η g i => ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [test_grad_out g hy,mul_zero],setIntegral_eq_integral_of_forall_compl_eq_zero
      fun y hy => by rw [test_out g hy,mul_zero],← funext e]
  have c := (continuous_apply i).comp hp
  rw [← funext e] at c
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((c.mul g.1.continuous).integrable_of_hasCompactSupport g.2.1.mul_left)
    ((h.continuous.mul (grad_cont g.1 i)).integrable_of_hasCompactSupport
      (test_grad_cs g i).mul_left)
    ((h.continuous.mul g.1.continuous).integrable_of_hasCompactSupport g.2.1.mul_left)
    h (g.1.differentiable (by simp))

theorem Law.weak_chain (h : Law C F A t L) (hf : Smooth f) (s : ℝ) (x : V) :
    W12 (Qs s x) (fun y => F (grad f y)) (fun y => tmul (hess f y) (A (grad f y))) := by
  refine diff_pair (fun y => (h.chain hf y).1) ?_ (fun y => (h.chain hf y).2) s x
  exact continuous_pi fun j => dot_c (h.continuous.comp (grad_cont' hf))
    (continuous_pi fun i => (continuous_apply j).comp ((continuous_apply i).comp (hess_cont hf)))

#print axioms Law.weak_chain
end FHE.Interior
