/-
FH.E9_Smooth8. The two smooth tests, with the full mixed Hessian remainder.
-/
import FH.E9_Chain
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

theorem curv_mul (a : Smooth f) (b : Smooth g) (y z : V) :
    curvature (fun x => f x*g x) y z =
      f y * curvature g y z + g y * curvature f y z +
      2 * dot (grad f y) z * dot (grad g y) z := by
  simp only [curvature,form,hess,mv,dot,second_mul a b,Fin.sum_univ_three]
  ring

theorem curv_test (a : Smooth f) (b : Smooth u) (y z : V) :
    curvature (fun x => f x * (u x * u x)) y z =
      (u y)^2 * curvature f y z + 4*u y*dot (grad f y) z * dot (grad u y) z +
      2 * f y * (dot (grad u y) z)^2 + 2 * f y * u y * curvature u y z := by
  rw [curv_mul a (b.mul b),curv_mul b b,grad_prod b b,dot_add_left,
    dot_smul_left]
  ring

def E8 (F : V → ℝ) (f : V → ℝ) (x : V) (d w : ℝ) (p z : V) :=
  f x * w^2 * d - w^2 * curvature f x z -
  2*w*dot (grad f x) z * (2*dot p z-F p) - 2*f x*(dot p z*(dot p z-F p))

def smooth8 (F : V → ℝ) (A : V → V) (f : V → ℝ) (x : V) (d w : ℝ) (p z : V) (D : Tensor) :=
  E8 F f x d w p z - 2*f x*w*dot (z-A p) (mv D z)

theorem smooth8_exp (F : V → ℝ) (A : V → V) (a : Smooth f) (b : Smooth u)
    (x z : V) (d : ℝ) :
    (f x * (u x * u x) * d - curvature (fun y => f y * (u y*u y)) x z) +
    2 * dot z (cutgrad (fun y => f y*u y) (fun y => F (grad u y))
      (fun y => tmul (hess u y) (A (grad u y))) x) =
    smooth8 F A f x d (u x) (grad u x) z (hess u x) := by
  rw [curv_test a b,cutgrad,grad_prod a b,dot_add,dot_smul,dot_smul,tmul_pair,
    dot_add,dot_smul,dot_smul,smooth8,E8,dot_sub_left,dot_comm z (grad u x),
    dot_comm z (grad f x)]
  unfold curvature form
  ring

theorem smooth8_balance (hs : s < R) (a : Test (Qs s x) f) (b : Smooth u)
    (h : Law C F A t L) (p : Jac (Qs R x) J Y) (d : DivFree (Qs R x) J) :
    Balance (Qs s x) (fun y => smooth8 F A f y (mu (Y y)) (u y)
      (grad u y) (J y) (hess u y)) := by
  have e := jac_balance hs (a.prod (b.mul b)) p d
  have k := Balance.cut hs (a.prod b) (h.weak_chain b _ _) p.field d
  exact (e.plus (k.times 2)).of_eq (fun y => smooth8_exp F A a.1 b y (J y) _)

#print axioms smooth8_balance
end FHE.Interior
