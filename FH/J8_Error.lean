/- Explicit choices of the cost budgets, in order of limits j then n. -/
import FH.J8_Price
import FH.J8_Shell
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.T.U FH.R8 FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

variable {ε D κ u r δ a p C N t : ℝ} {j : ℕ}

lemma choose_index (hε : 0 < ε) (hκ : 0 < κ) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, 3 * (1/2:ℝ)^j ≤ κ ∧
      (9*C*κ⁻¹^2) * (1/2:ℝ)^j ≤ ε/3 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)
  exact ((h.const_mul 3).eventually_le_const (by simpa using hκ :
    (3:ℝ) * 0 < κ)).and ((h.const_mul (9*C*κ⁻¹^2)).eventually_le_const (by
      rw [mul_zero]; positivity : 9*C*κ⁻¹^2 * 0 < ε/3))

lemma room (hκ : 0 < κ) (hD : 0 < D) (hs : 3 * (1/2:ℝ)^j ≤ κ)
    (hl : D / 2^(j+1) ≤ u) (hu : u ≤ D / 2^j) :
    3*u ≤ κ*D ∧ D/κ ≤ (κ⁻¹ * 2^(j+1))*u := by
  constructor
  · have h : u ≤ (1/2:ℝ)^j * D := by rwa [div_pow, one_pow, one_div, inv_mul_eq_div]
    linarith only [h, mul_le_mul_of_nonneg_right hs hD.le]
  · rw [div_le_iff₀ (by positivity)] at hl
    rw [div_eq_inv_mul]
    calc κ⁻¹ * D ≤ κ⁻¹ * (u * 2^(j+1)) := by gcongr
      _ = _ := by ring

lemma error_budget (hκ : 0 < κ) (hD : 0 < D) (hδ : 0 < δ)
    (e1 : δ * κ⁻¹ ^ 3 ≤ ε/3) (hC : 0 ≤ C)
    (e2 : 9*C*κ⁻¹^2 * (1/2:ℝ)^j ≤ ε/3) (hu : u ≤ D / 2^j)
    (e3 : t * (9+3*N) * κ⁻¹^2 * D^2 ≤ (ε/3) * (a^2 * D^3))
    {Q : Box} (hv : Q.vol ≤ (D/κ)^3) :
    t * ((9 + 3*N) * (D/κ)^2) + p * Q.vol + a^2 * (r + δ) * Q.vol +
      a^2 * C * (9 * u * (D/κ)^2) ≤
    p * Q.vol + a^2 * Q.vol * r + ε * (a^2 * D^3) := by
  have h1 := mul_le_mul_of_nonneg_left hv (show 0 ≤ a^2 * δ by positivity)
  have h2 : u ≤ (1/2:ℝ)^j * D := by rwa [div_pow, one_pow, one_div, inv_mul_eq_div]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a^2 * C * 9 * (D/κ)^2 by positivity)
  simp only [div_eq_inv_mul D κ] at h1 h3 ⊢
  linarith only [e3,h1,h3,mul_le_mul_of_nonneg_right e1 (show 0 ≤ a^2 * D^3 by positivity),
    mul_le_mul_of_nonneg_right e2 (show 0 ≤ a^2 * D^3 by positivity)]

lemma seam_ev (R : Run A P₀ c) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, K * R.D n ^ 2 ≤ ε * TR (R.S n).P (R.D n) := by
  have h := exps R
  filter_upwards [R.top.eventually (dom0 h.2.2.1 h.2.2.2 |K| hε)] with n hn
  unfold TR aR
  rw [(R.ok n).same.γ]
  exact (mul_le_mul (le_abs_self K) (FHGR.sq_le_rpow (R.one n) h.2.2.1.le)
    (sq_nonneg _) (abs_nonneg _)).trans hn

end FH.J8
#print axioms FH.J8.error_budget
