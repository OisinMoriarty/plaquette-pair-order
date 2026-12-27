/-
FH.HX_TE: Steps 4 and 5 of Proposition H.15 for the pure model: `wedge_core`. Input: energies of `b_q g`, `b_q† g` and the crossed field bound.
-/
import FH.HX_TD

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section wr
variable {M w I r A : ℝ} (M0 : 0 < M) (w0 : 0 < w) (w1 : w ≤ 1) (wM : 1 ≤ w * M) (hI : 0 ≤ I) (r0 : 0 ≤ r) (A1 : 1 ≤ A) (h1 : I^2 ≤ (w^4)^2 * M^8 * r^2)
include M0 w0 w1 wM hI r0 A1 h1
lemma wr1 (k : M^16 * w^8 * r^4 ≤ A * I) : I ≤ A * w^2 := by
  have A0 : 0 < A := by linarith
  have ab : 0 ≤ A * w^2 := by positivity
  have k2 : I^4 ≤ w^8 * (A * I) := by
    calc I^4 = (I^2)^2 := by ring
      _ ≤ ((w^4)^2 * M^8 * r^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = w^8 * (M^16 * w^8 * r^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)
  rcases hI.eq_or_lt with z | z
  · rw [← z]; exact ab
  have k3 : I^3 ≤ w^8 * A := by
    refine le_of_mul_le_mul_right ?_ z
    calc I^3 * I = I^4 := by ring
      _ ≤ _ := k2
      _ = _ := by ring
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) ab (k3.trans ?_)
  have t : w^8 ≤ w^6 := pow_le_pow_of_le_one w0.le w1 (by norm_num)
  have c3 : A ≤ A^3 := le_self_pow₀ A1 (by norm_num)
  calc w^8 * A ≤ w^6 * A^3 := mul_le_mul t c3 (by positivity) (by positivity)
    _ = _ := by ring
lemma wr2 (k : M^16 * w^8 * r^4 ≤ A * (M * r)) : I ≤ A * w^2 := by
  have A0 : 0 < A := by linarith
  have ab : 0 ≤ A * w^2 := by positivity
  rcases r0.eq_or_lt with z | z
  · rw [← z] at h1
    have : I = 0 := by have : I^2 ≤ 0 := by simpa using h1
                       exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
    rw [this]; exact ab
  have k3 : M^15 * w^8 * r^3 ≤ A := by
    refine le_of_mul_le_mul_right ?_ (mul_pos M0 z)
    calc _ = M^16 * w^8 * r^4 := by ring
      _ ≤ _ := k
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) ab ?_
  have i6 : I^6 * M^6 ≤ w^8 * A^2 := by
    calc I^6 * M^6 = (I^2)^3 * M^6 := by ring
      _ ≤ ((w^4)^2 * M^8 * r^2)^3 * M^6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h1 3) (by positivity)
      _ = w^8 * (M^15 * w^8 * r^3)^2 * 1 := by ring
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) k3 2) (by positivity)
  have wM6 : 1 ≤ (w*M)^6 := one_le_pow₀ wM
  refine le_of_mul_le_mul_right (i6.trans ?_) (show 0 < M^6 by positivity)
  have c6 : A^2 ≤ A^6 := pow_le_pow_right₀ A1 (by norm_num)
  have w86 : w^8 ≤ w^6 := pow_le_pow_of_le_one w0.le w1 (by norm_num)
  calc w^8 * A^2 ≤ w^6 * A^6 * 1 := by rw [mul_one]; exact mul_le_mul w86 c6 (by positivity) (by positivity)
    _ ≤ w^6 * A^6 * (w*M)^6 := mul_le_mul_of_nonneg_left wM6 (by positivity)
    _ = w^6 * A^6 * (w^6 * M^6) := by rw [mul_pow w M]
    _ = _ := by ring
lemma wr3 (k : M^16 * w^8 * r^4 ≤ A * (M^4 * r^2)) : I ≤ A * w^2 := by
  have A0 : 0 < A := by linarith
  have ab : 0 ≤ A * w^2 := by positivity
  rcases r0.eq_or_lt with z | z
  · rw [← z] at h1
    have : I = 0 := by have : I^2 ≤ 0 := by simpa using h1
                       exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
    rw [this]; exact ab
  have k3 : M^12 * w^8 * r^2 ≤ A := by
    refine le_of_mul_le_mul_right ?_ (show 0 < M^4 * r^2 by positivity)
    calc _ = M^16 * w^8 * r^4 := by ring
      _ ≤ _ := k
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) ab ?_
  have i2 : I^2 * M^4 ≤ A := by
    calc I^2 * M^4 ≤ ((w^4)^2 * M^8 * r^2) * M^4 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M^12 * w^8 * r^2 := by ring
      _ ≤ _ := k3
  have wM4 : 1 ≤ (w*M)^4 := one_le_pow₀ wM
  refine le_of_mul_le_mul_right (i2.trans ?_) (show 0 < M^4 by positivity)
  calc A ≤ A^2 * 1 := by rw [mul_one]; exact le_self_pow₀ A1 (by norm_num)
    _ ≤ A^2 * (w*M)^4 := mul_le_mul_of_nonneg_left wM4 (by positivity)
    _ = A^2 * (w^4 * M^4) := by rw [mul_pow w M]
    _ = _ := by ring
end wr
/-- the arithmetic of (H31): `N = M^8` -/
theorem wedge_real {M u I S C : ℝ} (hM : 1 ≤ M) (hu : 0 < u) (hu1 : u ≤ 1) (hMu : 1 ≤ u * M^4) (hI : 0 ≤ I) (hS : 0 ≤ S) (hC : 1 ≤ C)
    (h1 : I^2 ≤ u^2 * M^8 * S) (h2 : M^16 * u^2 * S^2 ≤ C * (I + M * Real.sqrt S + M^4 * S)) : I ≤ 3 * C * Real.sqrt u := by
  have M0 : 0 < M := by linarith
  set w := Real.sqrt (Real.sqrt u) with hw
  have w0 : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu)
  have w2 : w^2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg _)
  have w4 : w^4 = u := by rw [show w^4 = (w^2)^2 by ring, w2, Real.sq_sqrt hu.le]
  have w1 : w ≤ 1 := by
    by_contra h; push_neg at h
    have : 1 < w^4 := one_lt_pow₀ h (by norm_num)
    rw [w4] at this; linarith
  have wM : 1 ≤ w * M := by
    by_contra h; push_neg at h
    have : (w*M)^4 < 1 := pow_lt_one₀ (by positivity) h (by norm_num)
    rw [mul_pow, w4] at this; linarith
  set r := Real.sqrt S with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r^2 = S := Real.sq_sqrt hS
  rw [← w2]; rw [← w4, ← r2] at h1 h2
  have h3 : M^16 * w^8 * r^4 ≤ C * (I + M * r + M^4 * r^2) := by
    calc _ = M^16 * (w^4)^2 * (r^2)^2 := by ring
      _ ≤ _ := h2
  have C1 : 1 ≤ 3 * C := by linarith
  have up : ∀ z, I ≤ z → M * r ≤ z → M^4 * r^2 ≤ z → M^16 * w^8 * r^4 ≤ 3 * C * z := fun z a b c => h3.trans (by
    calc _ ≤ C * (3 * z) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = _ := by ring)
  rcases le_total (M * r) I with a | a
  · rcases le_total (M^4 * r^2) I with b | b
    · exact wr1 M0 w0 w1 wM hI r0 C1 h1 (up _ le_rfl a b)
    · exact wr3 M0 w0 w1 wM hI r0 C1 h1 (up _ b (a.trans b) le_rfl)
  · rcases le_total (M^4 * r^2) (M * r) with b | b
    · exact wr2 M0 w0 w1 wM hI r0 C1 h1 (up _ a le_rfl b)
    · exact wr3 M0 w0 w1 wM hI r0 C1 h1 (up _ (a.trans b) b le_rfl)
end FH.HX
#print axioms FH.HX.wedge_real
