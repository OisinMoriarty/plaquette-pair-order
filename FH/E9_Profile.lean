/-
FH.E9_Profile. Product estimates for first and second derivatives with a common transition length.
-/
import FH.E9_Affine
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

def second (f : V → ℝ) (x : V) (i j : Fin 3) := grad (fun y => grad f y i) x j

theorem second_mul (hf : Smooth f) (hg : Smooth g) (x : V) (i j : Fin 3) :
    second (fun y => f y * g y) x i j =
      f x * second g x i j + grad g x i * grad f x j +
      (g x * second f x i j + grad f x i * grad g x j) := by
  unfold second
  simp only [grad_prod hf hg,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    grad_plus (hf.mul (grad_sm hg i)) (hg.mul (grad_sm hf i)),
    grad_prod hf (grad_sm hg i),grad_prod hg (grad_sm hf i)]

structure Profile (δ K : ℝ) (f : V → ℝ) : Prop where
  sm : Smooth f
  val : ∀ x, |f x| ≤ 1
  first : ∀ x i, |grad f x i| ≤ K/δ
  next : ∀ x i j, |second f x i j| ≤ K/δ^2

def grow (K : ℝ) := 2*K+2*K^2
theorem grow_pos (hk : 0 < K) : 0 < grow K := by unfold grow;positivity

theorem Profile.prod (hd : 0 < δ) (hk : 0 < K)
    (a : Profile δ K f) (b : Profile δ K g) :
    Profile δ (grow K) (fun x => f x * g x) where
  sm := a.sm.mul b.sm
  val x := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (a.val x) (b.val x) (abs_nonneg _) zero_le_one
  first x i := by
    rw [grad_prod a.sm b.sm,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (a.val x) (b.first x i) (abs_nonneg _) zero_le_one)
      (mul_le_mul (b.val x) (a.first x i) (abs_nonneg _) zero_le_one)).trans ?_
    unfold grow
    field_simp
    nlinarith [sq_nonneg K]
  next x i j := by
    rw [second_mul a.sm b.sm]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    simp only [abs_mul]
    refine (add_le_add (add_le_add (mul_le_mul (a.val x) (b.next x i j) (abs_nonneg _)
      zero_le_one) (mul_le_mul (b.first x i) (a.first x j) (abs_nonneg _) (by positivity)))
      (add_le_add (mul_le_mul (b.val x) (a.next x i j) (abs_nonneg _) zero_le_one)
      (mul_le_mul (a.first x i) (b.first x j) (abs_nonneg _) (by positivity)))).trans_eq ?_
    unfold grow
    field_simp
    ring

theorem Profile.grad_sq (a : Profile δ K f) (x : V) : sq (grad f x) ≤ 3*(K/δ)^2 := by
  have b : ∀ i, (grad f x i)^2 ≤ (K/δ)^2 := fun i =>
    by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (a.first x i) 2
  rw [sq,Fin.sum_univ_three]
  linarith only [b 0,b 1,b 2]

#print axioms Profile.prod
end FHE.Interior
