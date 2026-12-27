/-
FH.W13_Tilt. C.14 interpolation for the local H.6 ratio, without a large-clock split.
-/
import FH.W13_Exp
import FH.CN_GA
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
open FH.C FH.R6

/-- This interpolation parameter costs a constant in (C14). -/
def tilt (R : ℝ) : ℝ := (2*R^3)⁻¹

def price (c : Cst) (B R : ℝ) : ℝ :=
  B * 8^4 * R^12 * Real.exp (4*Csh c)

variable {c : Cst} {B R k K f : ℝ}

theorem tilt_range (hR : 1 ≤ R) : 0 < tilt R ∧ tilt R ≤ 1/2 := by
  have h3 : 1 ≤ R^3 := one_le_pow₀ hR
  unfold tilt
  exact ⟨by positivity, by rw [inv_eq_one_div]; gcongr; linarith⟩

theorem tilt_cost (hR : 1 ≤ R) (c : Cst) :
    tilt R * (Csh c * (8*R^3)) = 4 * Csh c := by
  have : 0 < R := by linarith
  unfold tilt
  field_simp
  ring

theorem tilt_polynomial (hR : 1 ≤ R) (hk : 0 ≤ k) (hK : 0 ≤ K) :
    (1 + R^3 + K + k)^4 ≤ 8^4 * R^12 * Real.exp (k/2 + tilt R*K) := by
  have h3 : 1 ≤ R^3 := one_le_pow₀ hR
  have hpos : 0 < R := by linarith
  let x := (k/2 + tilt R*K)/4
  have h : 1 + R^3 + K + k ≤ 8 * R^3 * Real.exp x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by positivity : 0 ≤ 8 * R^3))
    have e : 8 * R^3 * (x+1) = R^3 * k + K + 8*R^3 := by
      unfold x tilt
      field_simp
      ring
    rw [e]
    linarith only [h3, mul_le_mul_of_nonneg_right h3 hk]
  refine (pow_le_pow_left₀ (by positivity) h 4).trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
  norm_num [x]
  left; ring

theorem tilt_total (hc : c.Ok) (hR : 1 ≤ R) (hk : 0 ≤ k) (hf : 0 ≤ f) :
    (1-tilt R) * (c.Ccl*k - c.ccl*f) + tilt R * (Csh c * (8 * R^3)) +
      (k/2 - (c.κ-1/2)*k) ≤ 4*Csh c + -(c.c₀*f) := by
  obtain ⟨ht,h1⟩ := tilt_range hR
  have a : (1-tilt R)*c.Ccl ≤ c.κ-1 := by
    calc
      _ ≤ (1-tilt R)*max c.Ccl 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      _ ≤ 1*max c.Ccl 0 :=
        mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
      _ ≤ _ := by linarith [hc.k]
  have b : c.c₀ ≤ (1-tilt R)*c.ccl := by
    have p : 0 ≤ c.ccl := by linarith [hc.c0.1, hc.c0.2]
    linarith only [hc.c0.2, mul_le_mul_of_nonneg_right h1 p]
  rw [tilt_cost hR]
  linarith only [mul_le_mul_of_nonneg_right a hk, mul_le_mul_of_nonneg_right b hf]

/-- The flag discount pays for the full fourth-order polynomial with a
single power R^12. κ = max(Ccl,0)+1 is sufficient. -/
theorem tilt_price (hc : c.Ok) (hR : 1 ≤ R) (hk : 0 ≤ k) (hf : 0 ≤ f)
    {A : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (B * (8^4 * R^12) * A * Real.exp (k/2 - (c.κ-1/2)*k)) *
        Real.exp ((1-tilt R) * (c.Ccl*k - c.ccl*f) + tilt R * (Csh c * (8*R^3)))
      ≤ price c B R * (A * Real.exp (-(c.c₀*f))) := by
  unfold price
  rw [mul_assoc (_ * A), ← Real.exp_add]
  have h := Real.exp_le_exp.mpr (tilt_total hc hR hk hf)
  rw [add_comm (k/2 - _)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B * (8^4*R^12) * A)).trans_eq ?_
  rw [Real.exp_add]
  ring

#print axioms tilt_polynomial
#print axioms tilt_price
end FH.W13
