/-
FH.W13_Dilate. Use the cardinality of occupied slots to dilate mixed probes.
-/
import FH.W13_Exp
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
namespace Jet
open Slot
variable {α : Type} [Fintype α]

def dilate (t : ℝ) : Jet α →+* Jet α where
  toFun A := fun u => (t:ℂ)^(supp u).card * A u
  map_zero' := by ext u; simp
  map_add' A B := by ext u; simp [mul_add]
  map_one' := by ext u; by_cases h : u = vacant <;> simp [h]
  map_mul' A B := by
    ext w
    simp only [prod_cf,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : sep u v ∧ Slot.merge u v = w
    · rw [if_pos h, if_pos h, ← h.2, degree h.1,pow_add]
      ring
    · simp [h]

theorem dilate_cf (A : Jet α) (t : ℝ) (u : Slot α) :
    dilate t A u = (t:ℂ)^(supp u).card * A u := rfl
@[simp] theorem dilate_scalar (z : ℂ) (t : ℝ) :
    dilate t (scalar z : Jet α) = scalar z := by
  ext u
  by_cases h : u = vacant <;> simp [dilate_cf,scalar_cf,h]
@[simp] theorem dilate_vacant (A : Jet α) (t : ℝ) : dilate t A vacant = A vacant := by
  simp [dilate_cf]
theorem dilate_part (A : Jet α) (t : ℝ) : dilate t (part A) = part (dilate t A) := by
  change dilate t (A - scalar (A vacant)) = dilate t A - scalar (dilate t A vacant)
  rw [map_sub,dilate_scalar,dilate_vacant]

theorem dilate_exp (A : Jet α) (t : ℝ) : dilate t (expJ A) = expJ (dilate t A) := by
  simp only [expJ,taylor,numerator,map_mul,map_add,map_ofNat,map_pow,dilate_part,
    dilate_vacant,dilate_scalar]

variable {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
include ht ht'
theorem dilate_upper {A : Jet α} (hz : A vacant = 0) :
    mass (dilate t A) ≤ t * mass A := by
  rw [mass,mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [dilate_cf,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht]
  by_cases h : u = vacant
  · simp [h,hz]
  · have hp : 1 ≤ (supp u).card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (mt supp_eq_empty.mp h))
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one ht ht' hp).trans_eq (pow_one _)) (norm_nonneg _)

theorem dilate_lower (A : Jet α) : t^4 * mass A ≤ mass (dilate t A) := by
  rw [mass,mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [dilate_cf,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht]
  have hd : (supp u).card ≤ 4 := by simpa using Finset.card_le_univ (supp u)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht' hd) (norm_nonneg _)

end Jet
#print axioms Jet.dilate_upper
#print axioms Jet.dilate_lower
#print axioms Jet.dilate_exp
end FH.W13
