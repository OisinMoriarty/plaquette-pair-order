/-
FH.W13_Bare. One factor per event and exact polynomial growth for any finite list.
-/
import FH.W13_Residual
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
namespace Jet
open Slot
variable {α : Type} [Fintype α]

variable {ι : Type*}
theorem shifted_product (s : Finset ι) (X : ι → Jet α) :
    mass (∏ i ∈ s, (1+X i)) ≤ Real.exp (∑ i ∈ s, mass (X i)) := by
  rw [Real.exp_sum]
  refine (mass_prod _ _).trans (Finset.prod_le_prod (fun _ _ => mass_nn _) fun i _ => ?_)
  refine (mass_add _ _).trans ?_
  rw [mass_one,add_comm]
  exact Real.add_one_le_exp _

def bare (s : Finset ι) (X : ι → Jet α) (V : Jet α) :=
  (∏ i ∈ s, (1+X i)) * expJ V

theorem bare_vacant {s : Finset ι} {X : ι → Jet α} (V : Jet α)
    (hx : ∀ i ∈ s, X i vacant = 0) :
    bare s X V vacant = Complex.exp (V vacant) := by
  rw [bare,constant_mul,exp_vacant]
  have h : zeroProbe (∏ i ∈ s, (1+X i)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    rw [map_add,map_one,unperturbed,hx i hi,add_zero]
  rw [unperturbed] at h
  rw [h, one_mul]

variable {s : Finset ι} {X : ι → Jet α} {V : Jet α} {C : ℝ}
theorem dilated_bare (hC : 1 ≤ C) (hx : ∀ i ∈ s, X i vacant = 0)
    (ho : ∑ i ∈ s, mass (X i) ≤ C) (hv : mass (part V) ≤ C) :
    mass (dilate C⁻¹ (bare s X V)) ≤
      Real.exp 1 * (Real.exp (V vacant).re * 3) := by
  have hp := zero_lt_one.trans_le hC
  have hn := (inv_pos.mpr hp).le
  have hi : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hx' : ∑ i ∈ s, mass (dilate C⁻¹ (X i)) ≤ 1 := by
    refine (Finset.sum_le_sum (fun i h => dilate_upper hn hi (hx i h))).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left ho hn).trans_eq (inv_mul_cancel₀ hp.ne')
  have hv' : mass (part (dilate C⁻¹ V)) ≤ 1 := by
    rw [← dilate_part]
    exact (dilate_upper hn hi (part_vacant V)).trans
      ((mul_le_mul_of_nonneg_left hv hn).trans_eq (inv_mul_cancel₀ hp.ne'))
  rw [bare,map_mul,map_prod,dilate_exp,← dilate_vacant V C⁻¹]
  simp only [map_add,map_one]
  exact (mass_mul _ _).trans (mul_le_mul
    ((shifted_product _ _).trans (Real.exp_le_exp.mpr hx')) (exp_small hv') (mass_nn _)
    (Real.exp_pos _).le)

theorem bare_bound (hC : 1 ≤ C) (hx : ∀ i ∈ s, X i vacant = 0)
    (ho : ∑ i ∈ s, mass (X i) ≤ C) (hv : mass (part V) ≤ C) :
    mass (bare s X V) ≤ Real.exp (V vacant).re * (3 * Real.exp 1 * C^4) := by
  have hp := zero_lt_one.trans_le hC
  have b := (dilate_lower (inv_pos.mpr hp).le
    (inv_le_one_of_one_le₀ hC) _).trans (dilated_bare hC hx ho hv)
  rw [inv_pow,inv_mul_le_iff₀ (pow_pos hp _)] at b
  exact b.trans_eq (by ring)
end Jet
#print axioms Jet.bare_bound
#print axioms Jet.bare_vacant
end FH.W13
