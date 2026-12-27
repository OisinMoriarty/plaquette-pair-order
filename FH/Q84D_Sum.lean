/- H.11. Uniform summation of band decay for the kernel and first spatial difference. -/
import FH.Q84D_Split

open FH.HI
noncomputable section
namespace FH.Q84

/-- A bounded increasing function whose dyadic increments dominate both
z/(1+z)^3 and z²/(1+z)^3. -/
def dyadicWeight (z : ℝ) : ℝ := 2 * z / (1 + z)

lemma dyadicWeight_step (d : Option Bool) {z : ℝ} (hz : 0 ≤ z) :
    z ^ deg d * ((1 + z)^3)⁻¹ ≤ dyadicWeight z - dyadicWeight (z / 2) := by
  have hd : z ^ deg d ≤ z * (1 + z) := by
    cases d <;> simp only [deg, Option.isSome, Bool.false_eq_true, if_false, if_true, pow_one] <;>
      nlinarith
  calc
    _ ≤ z * (1 + z) * ((1 + z)^3)⁻¹ := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = z / ((1 + z) * (1 + z)) := by field_simp
    _ ≤ z / ((1 + z) * (1 + z / 2)) :=
      div_le_div_of_nonneg_left hz (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = _ := by unfold dyadicWeight; field_simp; ring

/-- The first K powers can be evaluated at the cutoff a. The remaining three
pay for both the spatial power and a summable dyadic increment. -/
lemma dyadic_decay_step (K : ℕ) (d : Option Bool) {C r a s : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (ha : 0 ≤ a) (has : a ≤ s) :
    C * s ^ deg d * (1 + s * r)^(-((K + 3 : ℕ) : ℤ)) ≤
      C * (r ^ deg d)⁻¹ * (1 + a * r)^(-(K : ℤ)) * dyadicWeight (s * r) -
      C * (r ^ deg d)⁻¹ * (1 + a * r)^(-(K : ℤ)) * dyadicWeight (s / 2 * r) := by
  have hs := ha.trans has
  have hpow : s ^ deg d = (r ^ deg d)⁻¹ * (s * r) ^ deg d := by
    rw [mul_comm s r, mul_pow, inv_mul_cancel_left₀ (by positivity)]
  have hK : ((1 + s * r)^K)⁻¹ ≤ ((1 + a * r)^K)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_right has hr.le)) K)
  calc
    _ = C * (r ^ deg d)⁻¹ * ((1 + s * r)^K)⁻¹ *
        ((s * r) ^ deg d * ((1 + s * r)^3)⁻¹) := by
      rw [zpow_neg, zpow_natCast, pow_add, mul_inv, hpow]
      ring
    _ ≤ C * (r ^ deg d)⁻¹ * ((1 + a * r)^K)⁻¹ *
        (dyadicWeight (s * r) - dyadicWeight (s * r / 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity))
        (dyadicWeight_step d (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [← mul_sub, zpow_neg, zpow_natCast, show s / 2 * r = s * r / 2 by ring]

/-- Quantitative transfer for fixed data, with all constants displayed. -/
theorem decayFull_bound {L : ℕ} [NeZero L] {K : ℕ} {C a : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ha1 : a ≤ 1) (b : Bool) (d : Option Bool) (y : HI.Site L)
    (hb : ∀ (top : Bool) (s t : ℝ), Band top s t →
      ‖four (piece top s t b d) y‖ ≤
        C * s ^ deg d * (1 + s * (1 + dinf y : ℝ))^(-((K + 3 : ℕ) : ℤ))) :
    let r : ℝ := 1 + dinf y
    ‖four (full a b d) y‖ ≤ 2 * C * (r ^ deg d)⁻¹ * (1 + a * r)^(-(K : ℤ)) := by
  let r : ℝ := 1 + dinf y
  have hr : 0 < r := by unfold r; positivity
  let A := C * (r ^ deg d)⁻¹ * (1 + a * r)^(-(K : ℤ))
  have hA : 0 ≤ A := by unfold A; rw [zpow_neg, zpow_natCast]; positivity
  have hW : dyadicWeight (1 * r) ≤ 2 := by
    rw [dyadicWeight, div_le_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ A * dyadicWeight (1 * r) :=
      four_telescope ha1 b d y (fun s => A * dyadicWeight (s * r))
        (fun s hs => by unfold dyadicWeight; positivity)
        (fun top s t H has => (hb top s t H).trans (dyadic_decay_step K d hC hr ha has))
    _ ≤ A * 2 := mul_le_mul_of_nonneg_left hW hA
    _ = _ := by dsimp only [A, r]; ring

/-- Uniform pointwise estimate for the complete Fourier multiplier. For each
K the order K+3 band constant suffices, with a factor of 2. -/
theorem decayFull (h : DecayBands) : DecayFull := by
  intro K
  obtain ⟨C, hC, hb⟩ := h (K + 3)
  refine ⟨2 * C, by positivity, ?_⟩
  intro L _ a ha ha1 b d y
  exact decayFull_bound (K := K) hC ha ha1 b d y (fun top s t H => hb L top s t H b d y)

end FH.Q84
#print axioms FH.Q84.dyadic_decay_step
#print axioms FH.Q84.decayFull_bound
#print axioms FH.Q84.decayFull
