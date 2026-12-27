/-
FH.E9_Test. Smooth operations for the zero-boundary perturbations.
-/
import FH.E9_Space
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

theorem zero_test (U : Set V) : Test U (fun _ => 0) := by
  have h : tsupport (fun _ : V => (0:ℝ)) = ∅ := by simp [tsupport,Function.support]
  exact ⟨contDiff_const, show IsCompact (tsupport _) by rw [h];exact isCompact_empty,
    by rw [h];exact Set.empty_subset _⟩

theorem zero_grad : grad (fun _ => 0) = fun _ => 0 := by
  funext x i;simp [grad]

theorem _root_.FHE.Test.times (h : Test U f) (t : ℝ) : Test U (fun x => t * f x) := by
  simpa only [add_zero] using h.lin (zero_test U) t

theorem _root_.FHE.Test.plus (h : Test U f) (g : Test U u) : Test U (fun x => f x + u x) := by
  simpa only [one_mul] using h.lin g 1

theorem _root_.FHE.Test.minus (h : Test U f) (g : Test U u) : Test U (fun x => f x - u x) := by
  simpa only [neg_one_mul,sub_eq_add_neg,add_comm] using g.lin h (-1)

theorem _root_.FHE.Test.prod (h : Test U f) (g : Smooth u) : Test U (fun x => f x * u x) := by
  have w : tsupport (fun x => f x * u x) ⊆ tsupport f :=
    closure_minimal (fun x hx => by
      by_contra he
      exact hx (by simp only [image_eq_zero_of_notMem_tsupport he,zero_mul])) (isClosed_tsupport f)
  exact ⟨h.1.mul g,h.2.1.mul_right,w.trans h.2.2⟩

theorem grad_times (h : Smooth f) (t : ℝ) (x : V) :
    grad (fun x => t * f x) x = t • grad f x := by
  funext i
  unfold grad
  rw [((h.differentiable (by simp) _).hasFDerivAt.const_mul t).fderiv]
  rfl

theorem grad_plus (h : Smooth f) (g : Smooth u) (x : V) :
    grad (fun x => f x + u x) x = grad f x + grad u x := by
  funext i
  simpa only [one_mul] using grad_lin h g 1 x i

theorem grad_minus (h : Smooth f) (g : Smooth u) (x : V) :
    grad (fun x => f x - u x) x = grad f x - grad u x := by
  funext i
  simpa only [neg_one_mul,sub_eq_add_neg,add_comm,Pi.sub_apply] using grad_lin g h (-1) x i

theorem grad_prod (h : Smooth f) (g : Smooth u) (x : V) :
    grad (fun x => f x * u x) x = f x • grad u x + u x • grad f x := by
  funext i
  have w := ((h.differentiable (by simp) x).hasFDerivAt.mul
     (g.differentiable (by simp) x).hasFDerivAt)
  unfold grad
  rw [show (fun x => f x * u x) = f*u from rfl,w.fderiv]
  rfl

theorem grad_proj (i : Fin 3) (x : V) : grad (fun x => x i) x i = 1 := by
  have h := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i).hasFDerivAt (x:=x)
  unfold grad
  rw [show (fun x : V => x i) = (ContinuousLinearMap.proj (R:=ℝ)
    (φ:=fun _ : Fin 3 => ℝ) i : V →L[ℝ] ℝ) from rfl,h.fderiv]
  simp

#print axioms grad_minus
#print axioms grad_prod
#print axioms grad_proj
end FHE.Interior
