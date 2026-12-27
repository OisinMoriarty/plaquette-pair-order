/-
  Analytic cost of the controlled anchors. The factor 4 counts the
  children that touch any one raw face. The extra 20σ in Wc makes
  their total cost contract strictly.
-/
import FH.SH_AStep
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P P₀ : Params} {s a σ : ℝ}

def factor : ℝ := 2 * large^2 + 1
def ratio (σ : ℝ) := max (1/2) (4 / (2 : ℝ) ^ (2 + 20 * σ))
def extra (σ : ℝ) := 8 * factor / (1 - ratio σ)

theorem factor_pos : 0 < factor := by unfold factor; positivity
theorem ratio_nn (σ : ℝ) : 0 ≤ ratio σ := (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left _ _)
theorem ratio_lt (hσ : 0 < σ) : ratio σ < 1 := by
  refine max_lt (by norm_num) ((div_lt_one (by positivity)).2 ?_)
  have ht := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (show (2:ℝ) < 2 + 20 * σ by linarith)
  norm_num at ht
  exact ht
theorem extra_pos (hσ : 0 < σ) : 0 < extra σ :=
  div_pos (mul_pos (by norm_num) factor_pos) (sub_pos.2 (ratio_lt hσ))
theorem extra_def (hσ : 0 < σ) :
    8 * factor + extra σ * ratio σ = extra σ := by
  have hc : extra σ * (1 - ratio σ) = 8 * factor :=
    div_mul_cancel₀ _ (sub_pos.2 (ratio_lt hσ)).ne'
  linarith only [hc]

theorem wc_nn (P : Params) (hs : 0 ≤ s) (a : ℝ) : 0 ≤ Wc P s a := by
  unfold Wc; positivity
theorem wc_reg (hσ : 0 < P.σ) (hs : 1 ≤ s) (a : ℝ) :
    Wc P s (large * rate a s) ≤ factor * Wc P s a := by
  have hp : 0 < s := by linarith
  have he : s^2 ≤ s ^ (2 + 20 * P.σ) := by
    have ht := Real.rpow_le_rpow_of_exponent_le hs
      (show (2:ℝ) ≤ 2 + 20 * P.σ by linarith)
    norm_num at ht
    exact ht
  have hs2 : (1 / √s)^2 = 1 / s := by rw [div_pow, one_pow, Real.sq_sqrt hp.le]
  have hu : (rate a s)^2 ≤ 2 * (a^2 + 1/s) := by
    rw [← hs2, rate]
    nlinarith only [sq_nonneg (a - 1 / √s)]
  have hw : 1 / s * s^3 = s^2 := by field_simp
  have ht : (rate a s)^2 * s^3 ≤ 2 * Wc P s a := by
    have := mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le 3)
    unfold Wc
    linarith only [this,hw,he]
  rw [Wc, mul_pow, mul_assoc, factor, add_mul, one_mul, mul_comm (2:ℝ),
    mul_assoc (large ^ 2) 2]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (sq_nonneg large))
    (le_add_of_nonneg_left (by positivity))

theorem wc_half (hs : 0 ≤ s) (a : ℝ) (P : Params) :
    4 * Wc P (s/2) a ≤ ratio P.σ * Wc P s a := by
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (1/2)
    (4 / (2:ℝ) ^ (2 + 20 * P.σ))) (show 0 ≤ a^2 * s^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (1/2)
    (4 / (2:ℝ) ^ (2 + 20 * P.σ))) (show 0 ≤ s ^ (2 + 20 * P.σ) by positivity)
  unfold Wc ratio
  rw [Real.div_rpow hs (by norm_num)]
  rw [div_mul_eq_mul_div, mul_div_assoc] at h2
  linarith only [h1,h2]

theorem wc_step (hσ : 0 < P.σ) (hs : 0 ≤ s) (a : ℝ) (m : ℝ) (hm : 1 ≤ m) :
    (8 * factor + m * 4 * extra P.σ) * Wc P (s/2) a ≤
      (factor + m * extra P.σ) * Wc P s a := by
  have hp := factor_pos
  have he := extra_pos hσ
  have h0 := wc_nn P hs a
  have hc := wc_half hs a P
  have h1 : Wc P (s/2) a ≤ Wc P s a := by
    have := mul_le_mul_of_nonneg_right (ratio_lt hσ).le h0
    linarith only [this,hc,h0]
  have h2 : 8 * factor * Wc P (s/2) a ≤ m * (8 * factor) * Wc P s a :=
    mul_le_mul (le_mul_of_one_le_left (by positivity) hm) h1
      (wc_nn P (by positivity) a) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hc (show 0 ≤ m * extra P.σ by positivity)
  have h4 := congrArg (fun x => m * x * Wc P s a) (extra_def hσ)
  dsimp only at h4
  linarith only [h2,h3,h4,mul_nonneg hp.le h0]

#print axioms wc_reg
#print axioms wc_step
end FH.QG.SH.A
