/-
FH.W13_Recip. Exact division and the fourth-order response bound at an admitted ratio.
-/
import FH.W13_Order
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
namespace Jet
open Slot
variable {α : Type} [Fintype α]

/-- Positive orders of the denominator, divided by the unperturbed value. -/
def rel (D : Jet α) := scalar (D vacant)⁻¹ * part D

def geom (X : Jet α) := 1 - X + X^2 - X^3 + X^4

/-- Used only at a nonzero constant term. -/
def recip (D : Jet α) := scalar (D vacant)⁻¹ * geom (rel D)

theorem geom_mul (X : Jet α) (hx : X vacant = 0) : (1+X) * geom X = 1 := by
  calc
    _ = 1 + X^5 := by unfold geom; ring
    _ = _ := by rw [pow5 hx, add_zero]

theorem normalize {D : Jet α} (h : D vacant ≠ 0) :
    D * scalar (D vacant)⁻¹ = 1 + rel D := by
  have q : (scalar (D vacant) * scalar (D vacant)⁻¹ : Jet α) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h, map_one]
  calc
    _ = (scalar (D vacant) + part D) * scalar (D vacant)⁻¹ := by rw [partition]
    _ = _ := by rw [add_mul, q, mul_comm (part D)]; rfl

theorem recip_mul {D : Jet α} (h : D vacant ≠ 0) : D * recip D = 1 := by
  rw [recip, ← mul_assoc, normalize h]
  apply geom_mul
  rw [rel, constant_mul, part_vacant, mul_zero]

theorem solved {D X Y : Jet α} (h : D vacant ≠ 0) :
    D * X = Y ↔ X = Y * recip D := by
  constructor
  · rintro rfl
    rw [mul_comm D X, mul_assoc, recip_mul h, mul_one]
  · rintro rfl
    rw [mul_left_comm, recip_mul h, mul_one]

theorem recip_vacant {D : Jet α} (h : D vacant ≠ 0) :
    recip D vacant = (D vacant)⁻¹ := by
  have e := congrArg zeroProbe (recip_mul h)
  rw [map_mul, map_one, unperturbed, unperturbed] at e
  exact mul_left_cancel₀ h (e.trans (mul_inv_cancel₀ h).symm)

theorem geom_bound {X : Jet α} {b : ℝ} (hb : 1 ≤ b) (hx : mass X ≤ b) :
    mass (geom X) ≤ 5*b^4 := by
  have pow (k : ℕ) (hk : k ≤ 4) : mass (X^k) ≤ b^4 :=
    ((mass_pow _ _).trans (pow_le_pow_left₀ (mass_nn X) hx _)).trans
      (pow_le_pow_right₀ hb hk)
  have h1 := pow 1 (by decide)
  have h0 := pow 0 (by decide)
  rw [pow_one] at h1
  rw [pow_zero] at h0
  unfold geom
  refine (mass_add _ _).trans ?_
  linarith only [h0,h1,pow 2 (by decide), pow 3 (by decide),pow 4 le_rfl,
    mass_sub (1 - X + X^2) (X^3),mass_add (1-X) (X^2),mass_sub 1 X]

/-- Reciprocal estimate of H.6, with no restriction on the alphabet. -/
theorem recip_bound {D : Jet α} {b : ℝ} (hb : 1 ≤ b) (hD : D vacant ≠ 0)
    (h : mass D ≤ b * ‖D vacant‖) :
    mass (recip D) ≤ 5*b^4 / ‖D vacant‖ := by
  have d : 0 < ‖D vacant‖ := norm_pos_iff.mpr hD
  have r : mass (rel D) ≤ b := by
    rw [rel, mass_scalar, norm_inv, inv_mul_le_iff₀ d, mul_comm]
    exact (mass_part D).trans h
  rw [recip, mass_scalar, norm_inv, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (geom_bound hb r) (by positivity)

theorem quotient_bound {D N : Jet α} {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hD : D vacant ≠ 0) (h : mass D ≤ b * ‖D vacant‖)
    (hN : mass N ≤ a * b * ‖D vacant‖) :
    mass (N * recip D) ≤ 5*a*b^5 := by
  have d : 0 < ‖D vacant‖ := norm_pos_iff.mpr hD
  refine (mass_mul _ _).trans ?_
  calc
    _ ≤ (a * b * ‖D vacant‖) * (5*b^4 / ‖D vacant‖) :=
      mul_le_mul hN (recip_bound hb hD h) (mass_nn _) (mul_nonneg (mul_nonneg ha (by linarith)) d.le)
    _ = _ := by field_simp

end Jet
#print axioms Jet.solved
#print axioms Jet.recip_bound
#print axioms Jet.quotient_bound
end FH.W13
