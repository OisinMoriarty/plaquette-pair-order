/-
FH.W13_Jet. Commutative ring of mixed responses through order four.
-/
import FH.W13_Slot
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
/-! The coefficient for u is the mixed partial in the slots occupied by u.
Disjoint convolution implements the product rule with no binomial factor. -/
def Jet (α : Type) := Slot α → ℂ

namespace Jet
open Slot
variable {α : Type}

instance : AddCommGroup (Jet α) := inferInstanceAs (AddCommGroup (Slot α → ℂ))
instance : CoeFun (Jet α) (fun _ => Slot α → ℂ) := ⟨fun x => x⟩

@[ext] theorem ext {A B : Jet α} (h : ∀ u, A u = B u) : A = B := funext h
@[simp] theorem zero_cf (u : Slot α) : (0 : Jet α) u = 0 := rfl
@[simp] theorem add_cf (A B : Jet α) (u : Slot α) : (A+B) u = A u + B u := rfl
@[simp] theorem sub_cf (A B : Jet α) (u : Slot α) : (A-B) u = A u - B u := rfl
@[simp] theorem neg_cf (A : Jet α) (u : Slot α) : (-A) u = - A u := rfl
@[simp] theorem sum_cf {ι : Type*} (s : Finset ι) (A : ι → Jet α) (u : Slot α) :
    (∑ i ∈ s, A i) u = ∑ i ∈ s, A i u :=
  Finset.sum_apply u s (fun i => (A i : Slot α → ℂ))

def base (z : ℂ) : Jet α := fun u => if u = vacant then z else 0

@[simp] theorem base_cf (z : ℂ) (u : Slot α) :
    (base z) u = if u = vacant then z else 0 := rfl

instance : One (Jet α) := ⟨base 1⟩
@[simp] theorem one_cf (u : Slot α) :
    (1 : Jet α) u = if u = vacant then 1 else 0 := rfl

variable [Fintype α]

instance : Mul (Jet α) :=
  ⟨fun A B w => ∑ u : Slot α, ∑ v : Slot α,
     if Slot.sep u v ∧ Slot.merge u v = w then A u * B v else 0⟩

theorem prod_cf (A B : Jet α) (w : Slot α) : (A*B) w =
    ∑ u : Slot α, ∑ v : Slot α, if Slot.sep u v ∧ Slot.merge u v = w then A u * B v else 0 := rfl

theorem prod_comm (A B : Jet α) : A * B = B * A := by
  ext w
  rw [prod_cf, prod_cf, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [sep_comm v u, mul_comm (B v)]
  by_cases h : Slot.sep u v
  · rw [merged h]
  · simp [h]

@[simp] theorem base_mul (z : ℂ) (A : Jet α) (w : Slot α) : (base z * A : Jet α) w = z * A w := by
  rw [prod_cf, Finset.sum_eq_single vacant]
  · simp [base_cf]
  · intro u _ h
    simp [base_cf, h]
  · simp

theorem one_prod (A : Jet α) : 1 * A = A := by
  ext w
  exact (base_mul 1 A w).trans (one_mul _)

theorem prod_add (A B C : Jet α) : A * (B+C) = A*B + A*C := by
  ext w
  simp only [prod_cf, add_cf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split <;> simp [mul_add]

theorem prod_zero (A : Jet α) : A * 0 = 0 := by
  ext w
  simp [prod_cf]

theorem pair_sum (A B : Jet α) (t : Slot α → ℂ) :
    ∑ p, (A*B) p * t p =
    ∑ u, ∑ v, if Slot.sep u v then A u * B v * t (Slot.merge u v) else 0 := by
  simp only [prod_cf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : Slot.sep u v <;> simp [h, ite_mul]

theorem prod_assoc (A B C : Jet α) : (A*B)*C = A*(B*C) := by
  ext w
  rw [prod_cf, prod_comm A (B*C), prod_cf]
  have aux (U V W : Jet α) (x : Slot α) :
      (∑ p : Slot α, if Slot.sep p x ∧ Slot.merge p x = w then (U*V) p * W x else 0) =
      ∑ i, ∑ j, if Slot.sep i j ∧ Slot.sep (Slot.merge i j) x ∧ Slot.merge (Slot.merge i j) x = w
        then U i * V j * W x else 0 := by
    have h := pair_sum U V (fun p => if Slot.sep p x ∧ Slot.merge p x = w then W x else 0)
    simpa only [mul_ite, mul_zero, ite_and] using h
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun p u =>
    if Slot.sep p u ∧ Slot.merge p u = w then (B*C) p * A u else 0)]
  simp only [aux]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
  rw [sep_comm (Slot.merge v x) u, sep_left, sep_right, merge_assoc]
  by_cases huv : Slot.sep u v <;> by_cases hux : Slot.sep u x <;> by_cases hvx : Slot.sep v x
  · rw [merged ((sep_right u v x).2 ⟨huv,hux⟩)]
    simp only [huv, hux, hvx, true_and]
    split <;> ring
  all_goals simp [huv, hux, hvx]

instance : CommRing (Jet α) where
  mul_assoc := prod_assoc
  mul_comm := prod_comm
  one_mul := one_prod
  mul_one A := (prod_comm _ _).trans (one_prod A)
  left_distrib := prod_add
  right_distrib A B C := by rw [prod_comm, prod_add, prod_comm C A, prod_comm C B]
  mul_zero := prod_zero
  zero_mul A := (prod_comm _ _).trans (prod_zero A)

end Jet
#print axioms Jet.prod_assoc
end FH.W13
