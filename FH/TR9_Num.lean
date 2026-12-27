/-
FH.TR9_Num: the numbers of Theorem G.9(b): one threshold for `d`, before `Λ, R₀, ε` (`num`, `room`). No axioms, no `sorry`.
-/
import FH.TR9_Tilt
open MeasureTheory Filter Topology
set_option linter.all false
noncomputable section
namespace FH.TR9
open FH.C FHG
/-- `λ_K 2^K ≥ R_K^ν` -/
theorem lam_ge {c : Cst} (hc : c.Ok) {R₀ : ℝ} (h1 : 1 ≤ R₀) (K : ℕ) : c.Rj R₀ K ^ c.ν ≤ c.lam R₀ K * 2 ^ K := by
  have ϱ1 : 1 ≤ c.ϱ := by linarith [hc.r.1]
  have r1 : 1 ≤ c.Rj R₀ K := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ ϱ1)
  have a : R₀ ^ c.ν ≤ c.lam R₀ K := by
    rw [FH.R6.lam_eq hc h1]
    have h1 : 0 ≤ Real.log (2 * c.Rj R₀ K) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log c.ϱ := Real.log_nonneg ϱ1
    have h3 : 0 ≤ c.CP := by linarith [hc.P]
    have : 0 ≤ c.CP * (2 * Real.log (2 * c.Rj R₀ K) + 2 * Real.log c.ϱ) / 2 ^ K := by positivity
    linarith
  have s2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have p0 : 0 ≤ c.ϱ ^ c.ν := Real.rpow_nonneg (by linarith) _
  have e : c.Rj R₀ K ^ c.ν = R₀ ^ c.ν * (c.ϱ ^ c.ν) ^ K := by
    unfold Cst.Rj
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm (K:ℝ), Real.rpow_mul (by linarith), Real.rpow_natCast]
  rw [e]
  exact mul_le_mul a (pow_le_pow_left₀ p0 (hc.n.2.1.le.trans s2) K) (by positivity) ((Real.rpow_nonneg (by linarith) _).trans a)
theorem num (F : Fix3) (hF : F.Ok) (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (hθ : θ ≤ 1) : ∃ d0 : ℕ, 4 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d → ∀ (c : Cst) (R₀ : ℝ) (K : ℕ), c.Ok → 1 ≤ R₀ → c.ν = F.νt → Real.log (2 + d) ^ F.M < c.Rj R₀ K →
    ∀ J : ℕ, (J : ℝ) ≤ F.Cp * d → 32 / θ * (Real.exp (4 * ((d:ℝ) ^ 2 * J) * Real.exp (-(c.lam R₀ K * 2 ^ K))) - 1) ≤ (d:ℝ) ^ (-(n:ℝ)) := by
  refine ⟨max 4 (max ⌈Real.exp (n + 5)⌉₊ ⌈256 * F.Cp / θ⌉₊), le_max_left _ _, fun d hd c R₀ K hc h1 hν hK J hJ => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨d4, d5, d6⟩ := hd
  have d5 : Real.exp (n + 5) ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast d5)
  have d6 : 256 * F.Cp / θ ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast d6)
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have dp : (0:ℝ) < d := by linarith
  set l := Real.log (2 + (d:ℝ)) with hl
  have l5 : (n:ℝ) + 5 ≤ l := by rw [hl, Real.le_log_iff_exp_le (by linarith)]; linarith
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have l1 : 1 ≤ l := by linarith
  have big : ((n:ℝ) + 5) * l ≤ c.lam R₀ K * 2 ^ K := by
    refine le_trans ?_ (lam_ge hc h1 K)
    have a1 : (l ^ F.M) ^ c.ν ≤ c.Rj R₀ K ^ c.ν := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hK.le hc.n.1.le
    refine le_trans ?_ a1
    rw [← Real.rpow_mul (by linarith), hν]
    have a2 : l ^ (2:ℝ) ≤ l ^ (F.M * F.νt) := Real.rpow_le_rpow_of_exponent_le l1 (by linarith [hF.s.2.2.2.1])
    refine le_trans ?_ a2
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; nlinarith
  have ex : Real.exp (-(c.lam R₀ K * 2 ^ K)) ≤ ((d:ℝ) ^ (n + 5))⁻¹ := by
    refine (Real.exp_le_exp.2 (neg_le_neg big)).trans ?_
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have : Real.exp (((n:ℝ) + 5) * l) = (2 + (d:ℝ)) ^ (n + 5) := by
      rw [show ((n:ℝ) + 5) * l = ((n + 5 : ℕ) : ℝ) * l by push_cast; ring, Real.exp_nat_mul, hl, Real.exp_log (by linarith)]
    rw [this]; exact pow_le_pow_left₀ dp.le (by linarith) _
  have Cp := hF.cp
  set x := 4 * ((d:ℝ) ^ 2 * J) * Real.exp (-(c.lam R₀ K * 2 ^ K)) with hx
  have x0 : 0 ≤ x := by positivity
  have xb : 64 / θ * x ≤ ((d:ℝ) ^ n)⁻¹ := by
    have b1 : x ≤ 4 * ((d:ℝ) ^ 2 * (F.Cp * d)) * ((d:ℝ) ^ (n + 5))⁻¹ := mul_le_mul (by gcongr) ex (Real.exp_pos _).le (by positivity)
    refine (mul_le_mul_of_nonneg_left b1 (by positivity)).trans ?_
    have e : 64 / θ * (4 * ((d:ℝ) ^ 2 * (F.Cp * d)) * ((d:ℝ) ^ (n + 5))⁻¹) = 256 * F.Cp / θ * ((d:ℝ) ^ 2)⁻¹ * ((d:ℝ) ^ n)⁻¹ := by
      rw [pow_add]; field_simp; ring
    rw [e]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have r : (d:ℝ) ^ (-(n:ℝ)) = ((d:ℝ) ^ n)⁻¹ := by rw [Real.rpow_neg dp.le, Real.rpow_natCast]
  rw [r]
  have x1 : x ≤ 1 := by
    have a : ((d:ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ d1)
    have b : 1 ≤ 64 / θ := by rw [le_div_iff₀ h0]; linarith
    nlinarith
  have e2 : Real.exp x - 1 ≤ 2 * x := by
    have h := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg x0]; exact x1)
    rw [abs_of_nonneg x0] at h3; exact (le_abs_self _).trans h3
  refine le_trans ?_ xb
  calc _ ≤ 32 / θ * (2 * x) := mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = _ := by ring
theorem room (F : Fix3) (hF : F.Ok) (Cy : ℝ) (hC : 0 < Cy) : ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → Cy * (d:ℝ) ^ (-F.γ) ≤ 1 / 24 ∧ 2 * (d:ℝ) ^ (-F.γ) ≤ 1 ∧ 200 * F.rh * Real.log (2 + d) ^ F.M ≤ d ∧
    4 * (Cy * (d:ℝ) ^ (-F.γ)) * (Real.log (2 + d) ^ F.M) ^ 11 ≤ 1 ∧ (Real.log (2 + d) ^ F.M) ^ 11 ≤ d := by
  obtain ⟨d0, h2, h⟩ := FH.CY.GT.tilt_room F hF (4 * Cy) (by linarith)
  obtain ⟨r, hr⟩ := eventually_atTop.1 ((FH.C.log_small F.M (show (0:ℝ) < 1 / 11 by norm_num)).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨max d0 ⌈r⌉₊, fun d hd => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h d ((le_max_left _ _).trans hd)
  obtain ⟨b1, b2⟩ := hr d ((Nat.le_ceil r).trans (by exact_mod_cast (le_max_right _ _).trans hd))
  have l0 : 0 ≤ Real.log (2 + (d:ℝ)) ^ F.M := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  refine ⟨by linarith, a2, a3, by rw [show 4 * (Cy * (d:ℝ) ^ (-F.γ)) = 4 * Cy * (d:ℝ) ^ (-F.γ) by ring]; exact a4, ?_⟩
  refine (pow_le_pow_left₀ l0 (by linarith : _ ≤ (d:ℝ) ^ (1 / 11 : ℝ)) 11).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
#print axioms num
#print axioms room
end FH.TR9
