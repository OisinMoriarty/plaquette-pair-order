/-
Uniform scale choices for D.14. Only the last threshold depends on ω.
The data carried by the state, the phase and the field are chosen later.
-/
import FH.QF_Family
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin

structure Ready (Pal : Palette) (B : ℕ) (g cP k gb Hb ω : ℝ) (J : ℕ) (s : ℝ) : Prop where
  s0 : 1 ≤ s
  s1 : 4 * (2 ^ J) ^ 2 ≤ s
  s2 : cP * 2 ^ J ≤ s
  s3 : 4 * B * 2 ^ J * κG k cP J ≤ s
  s4 : 2 * B * k ≤ s
  s5 : 2 * (B:ℝ) * 2 ^ J ≤ s
  l1 : Ku B k cP (κG k cP J) (2 ^ J) * (1 + Real.log s) ≤ s / 2
  log16 : 16 * (B:ℝ)^2 * (1 + Real.log s) ≤ s / 2
  phase : Cphase (2^J) ≤ s
  tm : 4 * (Cavoid (2^J) + Ctime (2^J) + 1) / Pal.len ≤ s
  gap : (s ^ 6)⁻¹ ≤ Pal.gap
  a1 : s ^ (-g) ≤ 1
  a2 : 1 / √s ≤ s ^ (-g)
  gb1 : 16 * B ^ 2 * gb * s ^ (-g) ≤ 1 / 2
  Hb1 : 16 * B ^ 2 * Hb * s ^ (-g) ≤ 1 / 2
  l2 : (Ke B k cP (κG k cP J) (2 ^ J) + 2 * cP * Hb) * (4 * (2 ^ J) ^ 2) * (1 + Real.log s) ≤ ω * √s

theorem log_bound {ρ ω : ℝ} (hr : 0 < ρ) (hw : 0 < ω) (K : ℝ) :
    ∀ᶠ s : ℝ in atTop, K * (1 + Real.log s) ≤ ω * s ^ ρ := by
  have h := ((tendsto_rpow_neg_atTop hr).add (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).const_mul K
  rw [add_zero, mul_zero] at h
  filter_upwards [eventually_gt_atTop (0:ℝ), h.eventually_le_const hw] with s hs e
  rw [Real.rpow_neg hs.le, ← one_div, ← add_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at e
  exact e

theorem log_half (K : ℝ) : ∀ᶠ s : ℝ in atTop, K * (1 + Real.log s) ≤ s / 2 := by
  filter_upwards [log_bound (ρ:=1) (ω:=1/2) one_pos (by norm_num) K] with s e
  rw [Real.rpow_one] at e
  linarith

theorem ev_rpow {g : ℝ} (hg : 0 < g) (K : ℝ) : ∀ᶠ s : ℝ in atTop, K * s ^ (-g) ≤ 1 / 2 := by
  have h := (tendsto_rpow_neg_atTop hg).const_mul K
  rw [mul_zero] at h
  exact h.eventually_le_const (by norm_num)

set_option maxHeartbeats 900000 in
theorem ready (Pal : Palette) (B : ℕ) (g cP k gb Hb ω : ℝ) (J : ℕ) (hw : 0 < ω) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, 0 < g → g ≤ 1 / 2 → Ready Pal B g cP k gb Hb ω J s := by
  by_cases hg : 0 < g
  case neg => exact ⟨0, fun _ _ h => absurd h hg⟩
  apply eventually_atTop.1
  have gap : ∀ᶠ s : ℝ in atTop, (s ^ 6)⁻¹ ≤ Pal.gap := by
    filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop Pal.gap⁻¹] with s s1 h
    exact (inv_le_inv₀ (by positivity) (inv_pos.mpr Pal.hgap)).2
      (h.trans (le_self_pow₀ s1 (by norm_num))) |>.trans (inv_inv Pal.gap).le
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (4 * ((2:ℝ) ^ J) ^ 2),
    eventually_ge_atTop (cP * 2 ^ J), eventually_ge_atTop (4 * B * 2 ^ J * κG k cP J),
    eventually_ge_atTop (2 * B * k), eventually_ge_atTop (2 * (B:ℝ) * 2 ^ J),
    log_half (Ku B k cP (κG k cP J) (2 ^ J)), log_half (16 * (B:ℝ)^2),
    eventually_ge_atTop (Cphase (2^J)), eventually_ge_atTop (4 * (Cavoid (2^J) + Ctime (2^J) + 1) / Pal.len),
    gap, ev_rpow hg (16 * B ^ 2 * gb), ev_rpow hg (16 * B ^ 2 * Hb),
    log_bound (ρ:=1/2) (by norm_num) hw ((Ke B k cP (κG k cP J) (2 ^ J) + 2 * cP * Hb) * (4 * (2 ^ J) ^ 2))]
    with s s0 s1 s2 s3 s4 s5 l1 l16 ph tm hgap b1 b2 e _ g2
  refine ⟨s0,s1,s2,s3,s4,s5,l1,l16,ph,tm,hgap,?_,?_,b1,b2,?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos s0 (neg_nonpos.mpr hg.le)
  · rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (show 0 ≤ s by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le s0 (neg_le_neg g2)
  · rw [Real.sqrt_eq_rpow]
    exact e

end FH.QF
#print axioms FH.QF.ready
