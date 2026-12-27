/-
FH.W13_Exp. The exact exponential on the truncated algebra and its multiplicative law.
-/
import FH.W13_Recip
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
namespace Jet
open Slot
variable {α : Type} [Fintype α]

/-- The fourth Taylor polynomial with its denominators cleared. -/
def numerator (X : Jet α) := 24 + 24*X + 12*X^2 + 4*X^3 + X^4

def taylor (X : Jet α) := scalar ((24:ℂ)⁻¹) * numerator X

def expJ (A : Jet α) := scalar (Complex.exp (A vacant)) * taylor (part A)

theorem mixed_high {X Y : Jet α} (hx : X vacant = 0) (hy : Y vacant = 0)
    (k n : ℕ) (h : 4 < k+n) : X^k * Y^n = 0 :=
  (((low_one.mpr hx).pow k).mul ((low_one.mpr hy).pow n)).eq_zero h

theorem num_add {X Y : Jet α} (hx : X vacant = 0) (hy : Y vacant = 0) :
    numerator X * numerator Y = 24 * numerator (X+Y) := by
  have h14 : X * Y^4 = 0 := by simpa using mixed_high hx hy 1 4 (by decide)
  have h41 : X^4 * Y = 0 := by simpa using mixed_high hx hy 4 1 (by decide)
  have a : X^2 * Y^3 = 0 := mixed_high hx hy 2 3 (by decide)
  have b : X^3 * Y^2 = 0 := mixed_high hx hy 3 2 (by decide)
  unfold numerator
  linear_combination
    (24 : Jet α)*h14 + (24:Jet α)*h41 + (48+12*Y)*a +
    (48+16*Y+4*Y^2)*b + (4*Y+Y^2)*mixed_high hx hy 4 2 (by decide) +
    12*mixed_high hx hy 4 2 (by decide)

theorem inv_24 : (scalar ((24:ℂ)⁻¹) * 24 : Jet α) = 1 := by
  have h : (24 : Jet α) = scalar (24:ℂ) := by
    simpa only [Nat.cast_ofNat] using (map_natCast (scalar (α:=α)) 24).symm
  rw [h, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]

theorem taylor_add {X Y : Jet α} (hx : X vacant = 0) (hy : Y vacant = 0) :
    taylor (X+Y) = taylor X * taylor Y := by
  unfold taylor
  rw [mul_mul_mul_comm, num_add hx hy, ← mul_assoc,
    mul_assoc (scalar _) (scalar _) 24, inv_24, mul_one]

theorem exp_add (A B : Jet α) : expJ (A+B) = expJ A * expJ B := by
  unfold expJ
  rw [add_cf, part_add, Complex.exp_add, map_mul,
    taylor_add (part_vacant A) (part_vacant B), mul_mul_mul_comm]

@[simp] theorem taylor_zero : taylor (0 : Jet α) = 1 := by
  simp [taylor, numerator, inv_24]

@[simp] theorem exp_base (a : ℂ) : expJ (scalar a : Jet α) = scalar (Complex.exp a) := by
  have h : part (scalar a : Jet α) = 0 := by
    rw [part, scalar_0]
    exact sub_self _
  rw [expJ, h, taylor_zero, mul_one, scalar_0]

@[simp] theorem exp_zero : expJ (0 : Jet α) = 1 := by
  simpa using (exp_base (α:=α) 0)

theorem exp_sum {ι : Type*} (s : Finset ι) (A : ι → Jet α) :
    expJ (∑ i ∈ s, A i) = ∏ i ∈ s, expJ (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, exp_add, ih]

theorem exp_neg (A : Jet α) : expJ A * expJ (-A) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

end Jet
#print axioms Jet.exp_add
#print axioms Jet.exp_neg
end FH.W13
