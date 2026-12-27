/-
FH.W13_Mass. Dimension-free product bounds for finite probe kernels.
-/
import FH.W13_Jet
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
namespace Jet
open Slot
variable {α : Type} [Fintype α]

/-- Total variation of all labelled coefficients. The label set and its
cardinality play no part in the product constant. -/
def mass (A : Jet α) : ℝ := ∑ u, ‖A u‖

theorem mass_nn (A : Jet α) : 0 ≤ mass A :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem le_mass (A : Jet α) (u : Slot α) : ‖A u‖ ≤ mass A :=
  Finset.single_le_sum (f := fun v => ‖A v‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ u)

@[simp] theorem mass_zero : mass (0 : Jet α) = 0 := by simp [mass]
@[simp] theorem mass_base (z : ℂ) : mass (base z : Jet α) = ‖z‖ := by
  simp [mass, apply_ite norm]
@[simp] theorem mass_one : mass (1 : Jet α) = 1 := (mass_base 1).trans norm_one

theorem mass_add (A B : Jet α) : mass (A+B) ≤ mass A + mass B := by
  simp only [mass, add_cf, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => norm_add_le _ _

theorem mass_sub (A B : Jet α) : mass (A-B) ≤ mass A + mass B := by
  simp only [mass, sub_cf, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => norm_sub_le _ _

theorem mass_sum {ι : Type*} (s : Finset ι) (A : ι → Jet α) :
    mass (∑ i ∈ s, A i) ≤ ∑ i ∈ s, mass (A i) := by
  unfold mass
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_le_sum fun u _ => by rw [sum_cf]; exact norm_sum_le _ _

theorem mass_scale (z : ℂ) (A : Jet α) : mass (base z * A : Jet α) = ‖z‖ * mass A := by
  simp [mass, base_mul, Finset.mul_sum]

theorem mass_mul (A B : Jet α) : mass (A*B) ≤ mass A * mass B := by
  unfold mass
  let f := fun (w u v : Slot α) =>
    if Slot.sep u v ∧ Slot.merge u v = w then A u * B v else 0
  calc
    _ ≤ ∑ w, ∑ u, ∑ v, ‖f w u v‖ := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [prod_cf]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : Slot.sep u v
      · simp [f, h, apply_ite norm]
      · simp [f, h, mul_nonneg (norm_nonneg _) (norm_nonneg _)]

theorem mass_pow (A : Jet α) (n : ℕ) : mass (A^n) ≤ mass A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (mass_nn A))

theorem mass_prod {ι : Type*} (s : Finset ι) (A : ι → Jet α) :
    mass (∏ i ∈ s, A i) ≤ ∏ i ∈ s, mass (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_left ih (mass_nn _))

theorem constant_mul (A B : Jet α) : (A*B) vacant = A vacant * B vacant := by
  rw [prod_cf]
  simp only [merge_vacant_iff]
  rw [Finset.sum_eq_single vacant]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

/-- Extract the unperturbed coefficient. -/
def zeroProbe : Jet α →+* ℂ where
  toFun A := A vacant
  map_zero' := rfl
  map_one' := by simp
  map_add' _ _ := rfl
  map_mul' := constant_mul

theorem base_product (a b : ℂ) : (base (a*b) : Jet α) = base a * base b := by
  ext w
  rw [base_mul]
  simp [mul_ite]

def scalar : ℂ →+* Jet α where
  toFun := base
  map_zero' := by ext u; simp
  map_one' := rfl
  map_add' a b := by ext u; simp [ite_add_ite]
  map_mul' := base_product

@[simp] theorem zeroProbe_base (z : ℂ) : zeroProbe (base z : Jet α) = z := by
  change (base z) (vacant : Slot α) = z
  simp

end Jet
#print axioms Jet.mass_mul
#print axioms Jet.mass_prod
end FH.W13
