/-
FH.W13_TaylorBound. Control the Taylor tail without a dimension or history dependent constant.
-/
import FH.W13_Dilate
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
namespace Jet
open Slot
variable {α : Type} [Fintype α]

theorem mass_nat (n : ℕ) : mass (n : Jet α) = n := by
  rw [← map_natCast (scalar (α:=α)) n]
  change mass (base (n:ℂ) : Jet α) = n
  rw [mass_base]; simp

theorem mass_small_pow {X : Jet α} (h : mass X ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    mass (X^k) ≤ mass X :=
  (mass_pow _ _).trans ((pow_le_pow_of_le_one (mass_nn _) h hk).trans_eq (pow_one _))

theorem mass_ofNat24 : mass (24 : Jet α) = 24 := by simpa using mass_nat (α:=α) 24
theorem mass_ofNat12 : mass (12 : Jet α) = 12 := by simpa using mass_nat (α:=α) 12
theorem mass_ofNat4 : mass (4 : Jet α) = 4 := by simpa using mass_nat (α:=α) 4

theorem taylor_lip {X : Jet α} (h : mass X ≤ 1) :
    mass (taylor X - 1) ≤ 2 * mass X := by
  let Y := 24*X + 12*X^2 + 4*X^3 + X^4
  have eq : taylor X - 1 = scalar ((24:ℂ)⁻¹) * Y := by
    rw [taylor,← inv_24]; unfold numerator Y; ring
  have two := (mass_mul 12 (X^2)).trans
    (mul_le_mul_of_nonneg_left (mass_small_pow h (by decide)) (mass_nn _))
  have three := (mass_mul 4 (X^3)).trans
    (mul_le_mul_of_nonneg_left (mass_small_pow h (by decide)) (mass_nn _))
  have one := mass_mul 24 X
  rw [mass_ofNat12] at two
  rw [mass_ofNat4] at three
  rw [mass_ofNat24] at one
  have hy : mass Y ≤ 41 * mass X := by
    unfold Y
    refine (mass_add _ _).trans ?_
    linarith only [one,two,three,mass_small_pow h (k:=4) (by decide),
      mass_add (24*X + 12*X^2) (4*X^3), mass_add (24*X) (12*X^2)]
  rw [eq,mass_scalar,norm_inv]
  norm_num
  linarith [mass_nn X]

theorem taylor_small {X : Jet α} (h : mass X ≤ 1) : mass (taylor X) ≤ 3 := by
  have hx := mass_add (taylor X - 1) 1
  rw [sub_add_cancel,mass_one] at hx
  linarith only [hx,h,taylor_lip h]

theorem mass_neg (X : Jet α) : mass (-X) = mass X := by simp [mass]

theorem exp_small {X : Jet α} (h : mass (part X) ≤ 1) :
    mass (expJ X) ≤ Real.exp (X vacant).re * 3 := by
  rw [expJ,mass_scalar,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (taylor_small h) (Real.exp_pos _).le

end Jet
#print axioms Jet.exp_small
#print axioms Jet.taylor_lip
end FH.W13
