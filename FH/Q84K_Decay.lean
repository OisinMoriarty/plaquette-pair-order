/- Single-band estimate for H.11. The grid factor cancels after summation
   by parts. Near distance zero we use only the zeroth-order estimate. -/
import FH.Q84K_Size
import FH.Q84K_Phase
import FH.Q84K_Chord

open FH.HI FH.HR FH.HX
open scoped ComplexConjugate
noncomputable section
namespace FH.Q84
variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma phase_weight {s : ℝ} (hs : 0 < s) (y : HI.Site L) (j : Bool)
    (hj : 4 * (dinf y : ℝ) / L ≤ ‖conj (HI.chi (e1 L j) y) - 1‖) :
    s * dinf y * (2 * Real.pi / L / s) ≤ 2 * ‖conj (HI.chi (e1 L j) y) - 1‖ := by
  calc _ = 2 * (Real.pi * dinf y / L) := by field_simp
       _ ≤ 2 * (4 * (dinf y : ℝ) / L) := by gcongr; exact Real.pi_le_four
       _ ≤ _ := mul_le_mul_of_nonneg_left hj (by norm_num)

lemma weighted_size {s A : ℝ} (hs : 0 < s) (n : ℕ) (y : HI.Site L)
    (f : HI.Site L → ℂ)
    (hf : ∀ j, ‖four (fd (e1 L j) n f) y‖ ≤ A * (2 * Real.pi / L / s)^n) :
    (s * dinf y)^n * ‖four f y‖ ≤ 2^n * A := by
  obtain ⟨j, hj⟩ := largest_phase y
  have h := hf j
  rw [four_fd, norm_mul, norm_pow] at h
  have hL : 0 < (L:ℝ) := Lpos
  have hg : 0 < 2 * Real.pi / L / s := by positivity
  refine le_of_mul_le_mul_right ?_ (pow_pos hg n)
  calc _ = (s * dinf y * (2 * Real.pi / L / s))^n * ‖four f y‖ := by
            rw [mul_pow]
            ring
       _ ≤ (2 * ‖conj (HI.chi (e1 L j) y) - 1‖)^n * ‖four f y‖ :=
         mul_le_mul_of_nonneg_right
           (pow_le_pow_left₀ (by positivity) (phase_weight hs y j hj) n) (norm_nonneg _)
       _ = 2^n * (‖conj (HI.chi (e1 L j) y) - 1‖^n * ‖four f y‖) := by
            rw [mul_pow, mul_assoc]
       _ ≤ 2^n * (A * (2 * Real.pi / L / s)^n) :=
         mul_le_mul_of_nonneg_left h (by positivity)
       _ = _ := by ring

lemma combine_sizes {s D F A B T : ℝ} (n : ℕ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hT : 0 ≤ T)
    (h0 : F ≤ A * T) (hw : (s * D)^n * F ≤ B * T) :
    F ≤ (3^n * max A B) * T * (1 + s * (1 + D))^(-(n:ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm F]
  rcases le_total (s * D) 1 with h|h
  · have k : 1 + s * (1 + D) ≤ 3 := by linarith
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) k n) hF).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT)) (by positivity)
  · have k : 1 + s * (1 + D) ≤ 3 * (s * D) := by linarith
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) k n) hF).trans ?_
    rw [mul_pow, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT)) (by positivity)

/-- The same estimate covers both the periodic top and the lower bands.
    The constant depends on the order alone. -/
theorem decayBands (hc : CountBands) (hm : SmoothBands) : DecayBands := by
  intro n
  obtain ⟨A, hA, a⟩ := band_fd_size hc hm 0
  obtain ⟨B, hB, b⟩ := band_fd_size hc hm n
  refine ⟨3^n * max A (2^n * B), by positivity, fun L _ top s t H i d y => ?_⟩
  have hs := H.1
  refine combine_sizes n hs H.2.1 (Nat.cast_nonneg _) (norm_nonneg _) (by positivity) ?_ ?_
  · simpa only [fd, pow_zero, mul_one] using a L top s t H i d false y
  · rw [mul_assoc]
    exact weighted_size hs n y _ fun j => b L top s t H i d j y

end FH.Q84

#print axioms FH.Q84.weighted_size
#print axioms FH.Q84.decayBands
