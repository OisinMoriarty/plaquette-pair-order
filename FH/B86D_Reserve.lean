import FH.CN_KP2
open Filter
noncomputable section
namespace FH.B86D
open C R6

private theorem big (c : Cst) (hc : c.Ok) (D : ℕ) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ B ≤ Real.log (2*x) ∧
      B + D * (2 * Real.log (2*x) + 2 * Real.log c.ϱ) ≤ x ^ c.ν / 4 := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Real.exp B),
    (tendsto_rpow_atTop hc.n.1).eventually_ge_atTop
      (8 * (B + D * (2 * Real.log 2 + 2 * Real.log c.ϱ))),
    (isLittleO_log_rpow_atTop hc.n.1).bound (show (0:ℝ) < 1 / (16 * (D + 1 : ℝ)) by positivity)]
    with x hx he ha hb
  refine ⟨hx, Real.exp_le_exp.mp ?_, ?_⟩
  · rw [Real.exp_log (by linarith : 0 < 2*x)]
    linarith
  · have hp : 0 < x := by linarith
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
      abs_of_nonneg (Real.rpow_nonneg hp.le c.ν)] at hb
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hb
    rw [Real.log_mul (by norm_num) hp.ne']
    nlinarith [Real.log_nonneg hx]

theorem reserve (c : Cst) (hc : c.Ok) (D : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ,
    h 0 = B ∧ Monotone h ∧ (∀ j, 0 ≤ h j) ∧
    (∀ j, c.Rj R₀ j ^ D ≤ Real.exp ((h (j+1) - h j) * (2:ℝ)^j)) ∧
    (∀ j, h j + c.Rj R₀ j ^ c.ν / 2^j ≤ c.lam R₀ j) := by
  obtain ⟨R₁, hr⟩ := eventually_atTop.1 (big c hc D B)
  refine ⟨R₁, (hr R₁ le_rfl).1, fun R₀ hR => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hr R₀ hR
  let t (j : ℕ) := D * (2 * Real.log (2 * c.Rj R₀ j) + 2 * Real.log c.ϱ) / 2 ^ j
  let h (j : ℕ) := B + t 0 - t j
  have h0 : h 0 = B := by unfold h; ring
  have step (j : ℕ) : (h (j+1) - h j) * 2^j = D * Real.log (2 * c.Rj R₀ j) := by
    unfold h t
    rw [CN.log2 hc h1 j 1, pow_succ]
    push_cast
    field_simp
    ring
  have log0 (j : ℕ) := Real.log_nonneg (by linarith [Rj1 hc h1 j] : 1 ≤ 2 * c.Rj R₀ j)
  have hm : Monotone h := by
    apply monotone_nat_of_le_succ
    intro j
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (by positivity : (0:ℝ) < 2 ^ j)
    rw [step]
    exact mul_nonneg (Nat.cast_nonneg _) (log0 j)
  refine ⟨h, h0, hm, fun j => hB.trans (h0 ▸ hm (Nat.zero_le j) : B ≤ h j), ?_, ?_⟩
  · intro j
    have r := Rj0 hc h1 j
    rw [step, Real.exp_nat_mul, Real.exp_log (by positivity)]
    exact pow_le_pow_left₀ r.le (by linarith) _
  · intro j
    rw [CN.lam_eq hc h1]
    have cp := hc.P
    have rho := rh4 hc h1
    have l := Real.log_nonneg (by linarith : 1 ≤ c.ϱ)
    have lg := log0 j
    by_cases e : j = 0
    · rw [e, h0]
      simp only [Cst.Rj, pow_zero, mul_one, div_one]
      nlinarith [mul_nonneg (by linarith : 0 ≤ c.CP - 1)
        (by linarith : 0 ≤ 2 * Real.log (2 * R₀) + 2 * Real.log c.ϱ)]
    have t0 : B + t 0 ≤ R₀ ^ c.ν / 4 := by simpa [t, Cst.Rj] using h3
    have ht : 0 ≤ t j := by unfold t; positivity
    have hj : h j ≤ R₀ ^ c.ν / 4 := by unfold h; linarith
    have hp : 0 < R₀ := by linarith
    have rh : 0 < c.ϱ := by linarith
    have hq : c.ϱ ^ c.ν / 2 ≤ 3 / 4 := by
      have hs : Real.sqrt 2 ≤ 3/2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith [hc.n.2.1]
    have hj' : c.Rj R₀ j ^ c.ν / 2^j ≤ R₀ ^ c.ν * (3/4) := by
      unfold Cst.Rj
      rw [Real.mul_rpow hp.le (by positivity), ← Real.rpow_natCast_mul rh.le,
        mul_comm (j:ℝ), Real.rpow_mul_natCast rh.le, mul_div_assoc, ← div_pow]
      exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity)
        (by linarith : c.ϱ ^ c.ν / 2 ≤ 1) e).trans hq) (by positivity)
    have hcp : 0 < c.CP := by linarith
    exact le_trans (by linarith : _ ≤ 1 + R₀ ^ c.ν) (le_add_of_nonneg_right (by positivity))

#print axioms reserve
end FH.B86D
