/-
V84K_Num. The numerical conditions of `V84KF.field_use` for K = |Λ|^5,
η = |Λ|^-40 and sample constant 1. No hypothesis is open here.
-/
import FH.V84K_Use

noncomputable section
namespace FH.V84KF
open FH.HI FH.V84S

theorem nn_ge {L : ℕ} (h : 4 ≤ L) : 16 ≤ Nn L := by
  have h' : (4:ℝ) ≤ L := by exact_mod_cast h
  unfold Nn; nlinarith

/-- the density moment: the error is at most 1 -/
theorem num_sample {L : ℕ} [NeZero L] (h : 4 ≤ L) : 2 * dErr L (Nn L ^ 5) (Nn L ^ 40)⁻¹ ≤ 1 := by
  have h1 := nn_ge h
  unfold dErr
  set x := Nn L
  have x0 : 0 < x := by linarith
  have a : 2 * ((x^5)^2 + (x^5 * (6*x+1))^2) ≤ x^40 := by
    have b1 : (6*x+1)^2 ≤ 49*x^2 := by nlinarith
    have b2 : 2 * ((x^5)^2 + (x^5 * (6*x+1))^2) ≤ 100 * x^12 := by
      have p : 0 ≤ x^10 := by positivity
      have q : x^10 ≤ x^12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have r := mul_le_mul_of_nonneg_left b1 p
      nlinarith
    have b3 : 100 * x^12 ≤ x^14 := by
      have : (100:ℝ) ≤ x^2 := by nlinarith
      have p : 0 ≤ x^12 := by positivity
      nlinarith
    exact b2.trans (b3.trans (pow_le_pow_right₀ (by linarith) (by norm_num)))
  rw [← mul_assoc, mul_inv_le_iff₀ (by positivity), one_mul]
  exact a

/-- third derivative -/
theorem num_third {L : ℕ} (h : 4 ≤ L) {b : ℝ} (hb : 1 ≤ Nn L * b) :
    2 * Nn L * ((Nn L ^ 5)^2 * (Nn L ^ 40)⁻¹) < Nn L * b := by
  have h1 := nn_ge h
  set x := Nn L
  have x0 : 0 < x := by linarith
  refine lt_of_lt_of_le ?_ hb
  rw [← mul_assoc, mul_inv_lt_iff₀ (by positivity), one_mul]
  have e : 2 * x * (x^5)^2 = 2 * x^11 := by ring
  rw [e]
  calc 2 * x^11 < x * x^11 := by have : 0 < x^11 := by positivity
                                 nlinarith
    _ = x^12 := by ring
    _ ≤ x^40 := pow_le_pow_right₀ (by linarith) (by norm_num)

/-- fourth derivative -/
theorem num_fourth {L : ℕ} (h : 4 ≤ L) {b : ℝ} (hb : 1 ≤ Nn L * b) :
    (2 * Nn L)^2 * ((Nn L ^ 5)^2 * (Nn L ^ 40)⁻¹) < Nn L * b := by
  have h1 := nn_ge h
  set x := Nn L
  have x0 : 0 < x := by linarith
  refine lt_of_lt_of_le ?_ hb
  rw [← mul_assoc, mul_inv_lt_iff₀ (by positivity), one_mul]
  have e : (2 * x)^2 * (x^5)^2 = 4 * x^12 := by ring
  rw [e]
  calc 4 * x^12 < x * x^12 := by have : 0 < x^12 := by positivity
                                 nlinarith
    _ = x^13 := by ring
    _ ≤ x^40 := pow_le_pow_right₀ (by linarith) (by norm_num)
end FH.V84KF
#print axioms FH.V84KF.num_sample
#print axioms FH.V84KF.num_third
#print axioms FH.V84KF.num_fourth
