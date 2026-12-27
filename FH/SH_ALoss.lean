/-
  Sum the analytic costs over the eight children. The separation loss
  for gluing is paid once per raw box per level, with no multiplicity
  beyond the number of raw faces.
-/
import FH.SH_ACost
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P P₀ : Params} {s a δ L K : ℝ} {I : Finset Face}

def delay (P : Params) (K : ℝ) :=
  K + (288 + 8 * ((P.B:ℝ)^2 + 8) * (1 + |Real.log (P.τ/2)|)) / Real.log 2
def timeFactor (δ : ℝ) := 1 + |Real.log δ|
def area (s : ℝ) := s^2 * (1 + Real.log s)
def loss (P : Params) (K δ L a s : ℝ) (I : Finset Face) :=
  L * (factor + I.card * extra P.σ) * Wc P s a +
    delay P K * timeFactor δ * I.card * area s

theorem time_pos (δ : ℝ) : 0 < timeFactor δ := by unfold timeFactor; positivity
theorem area_one_le (hs : 1 ≤ s) : 1 ≤ area s := by
  have ht := Real.log_nonneg hs
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) (by linarith)
theorem delay_le (h : SameFixed P₀ P) (K : ℝ) : delay P K = delay P₀ K := by
  rw [delay, delay, h.B, h.τ]
theorem delay_K (P : Params) (K : ℝ) : K ≤ delay P K := by
  unfold delay
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact le_add_of_nonneg_right (by positivity)
theorem delay_nn (P : Params) (hK : 0 ≤ K) : 0 ≤ delay P K :=
  hK.trans (delay_K _ _)
theorem card_real (hI : I.Nonempty) : 1 ≤ (I.card : ℝ) := by
  exact_mod_cast card_pos.mpr hI
theorem regular_loss (hσ : 0 < P.σ) (hs : 1 ≤ s) (a δ K : ℝ) (hL : 0 ≤ L) :
    L * Wc P s (large * rate a s) ≤ loss P K δ L a s ∅ := by
  simp only [loss, card_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_assoc]
  exact mul_le_mul_of_nonneg_left (wc_reg hσ hs a) hL
theorem terminal_loss (hσ : 0 < P.σ) (hI : I.Nonempty) (hs : 1 ≤ s) (a δ : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) : K * timeFactor δ ≤ loss P K δ L a s I := by
  have hm := card_real hI
  have ht := time_pos δ
  have hp := delay_nn P hK
  have h0 := wc_nn P (show 0 ≤ s by linarith) a
  have h1 := factor_pos
  have h2 := extra_pos hσ
  have hh : K * timeFactor δ ≤ delay P K * timeFactor δ :=
    mul_le_mul_of_nonneg_right (delay_K P K) ht.le
  have hx : K * timeFactor δ ≤ delay P K * timeFactor δ * I.card :=
    hh.trans (le_mul_of_one_le_right (by positivity) hm)
  exact (hx.trans (le_mul_of_one_le_right (by positivity) (area_one_le hs))).trans
    (le_add_of_nonneg_left (by positivity))

theorem split_loss (P : Params) (hK : 0 ≤ K) (hI : I.Nonempty) (δ : ℝ) (hs : 0 < s) :
    delay P K * timeFactor δ * (I.card * 4) * area (s/2) + splitLoss P δ s ≤
      delay P K * timeFactor δ * I.card * area s := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : area s - 4 * area (s/2) = Real.log 2 * s^2 := by
    rw [area, area, Real.log_div hs.ne' (by norm_num)]
    ring
  let B := 8 * ((P.B:ℝ)^2 + 8)
  let T := |Real.log (P.τ/2)|
  have hB : 0 ≤ B := by unfold B; positivity
  have hT : 0 ≤ T := abs_nonneg _
  have hd := abs_nonneg (Real.log δ)
  have h1 : 288 + B * (T + |Real.log δ|) ≤ (288 + B * (1 + T)) * timeFactor δ := by
    rw [timeFactor]
    linarith only [hB,hd,mul_nonneg (mul_nonneg hB hT) hd]
  have h2 : 288 + B * (1 + T) ≤ delay P K * Real.log 2 := by
    rw [delay, add_mul, div_mul_cancel₀ _ hl.ne']
    exact le_add_of_nonneg_left (mul_nonneg hK hl.le)
  have ht := time_pos δ
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 ht.le)
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg s)
  have hp := delay_nn P hK
  have h5 := le_mul_of_one_le_right (show 0 ≤ delay P K * Real.log 2 * timeFactor δ * s^2
    by positivity) (card_real hI)
  have h6 := congrArg (fun x => delay P K * timeFactor δ * I.card * x) he
  dsimp only at h6
  unfold B T at h4
  unfold splitLoss
  linarith only [h4,h5,h6]

theorem loss_step (hσ : 0 < P.σ) (hI : I.Nonempty) (hs : 0 < s) (a δ : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) :
    ∑ v, loss P K δ L a (s/2) (junior I v) + splitLoss P δ s ≤ loss P K δ L a s I := by
  have hm : ∑ v, ((junior I v).card : ℝ) = (I.card:ℝ) * 4 := by
    exact_mod_cast four_sum I
  have hc : Fintype.card V8 = 8 := by decide
  have hw := mul_le_mul_of_nonneg_left (wc_step hσ hs.le a _ (card_real hI)) hL
  have hg := split_loss P hK hI δ hs
  unfold loss
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum, sum_add_distrib,
    ← sum_mul, hm, sum_const, card_univ, hc, nsmul_eq_mul]
  push_cast
  linarith only [hw,hg]

#print axioms regular_loss
#print axioms terminal_loss
#print axioms loss_step
end FH.QG.SH.A
