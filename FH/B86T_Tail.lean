import FH.HR_Path
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Topology Real
noncomputable section
namespace FH.B86T
open FH.HR

/-- Absorb any fixed power. All constants precede the threshold. -/
theorem absorb (C p : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ x : ℝ in atTop, C * x ^ p * exp (-(x ^ v) / 2) ≤ 1 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p/v) (1/2)
    (by norm_num)).comp (tendsto_rpow_atTop hv)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop (0:ℝ)] with x hx hx0
  change C * ((x ^ v) ^ (p/v) * exp (-(1/2) * x ^ v)) < 1 at hx
  rw [← rpow_mul hx0, mul_div_cancel₀ _ hv.ne', ← mul_assoc, show -(1/2) * x ^ v = -(x ^ v) / 2 by ring] at hx
  exact hx.le

def Large (C p v R : ℝ) : Prop :=
  1 ≤ R ∧ ∀ x ≥ R, C * x ^ (p + 1) * exp (-(x ^ v) / 2) ≤ 1

theorem large (C p : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ R in atTop, Large C p v R := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (absorb C (p+1) hv)
  exact eventually_atTop.2 ⟨max a 1, fun _ h => ⟨le_trans (le_max_right _ _) h,
    fun _ hx => ha _ ((le_max_left _ _).trans (h.trans hx))⟩⟩

variable {C p v R r : ℝ}

theorem radius (hR : 1 ≤ R) (hr : 1 < r) (j : ℕ) : R ≤ R * r^j :=
  le_mul_of_one_le_right (by linarith) (one_le_pow₀ hr.le)

theorem major (h : Large C p v R) (hr : 1 < r) (j : ℕ) {y : ℝ}
    (hy : y ≤ (R * r^j)^v) :
    C * (R * r^j)^p * exp (-((R * r^j)^v)) ≤ exp (-y/2) * (r⁻¹)^j := by
  let x := R * r^j
  have hrj : 0 < r^j := pow_pos (by linarith) _
  have hx := radius h.1 hr j
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (h.1.trans hx)
  have ha := h.2 x hx
  rw [rpow_add_one hx0.ne', ← mul_assoc C] at ha
  rw [inv_pow, ← div_eq_mul_inv]
  apply le_trans _ (div_le_div_of_nonneg_left (exp_pos _).le hrj
    (show r^j ≤ x from le_mul_of_one_le_left hrj.le h.1))
  apply (le_div_iff₀ hx0).2
  calc
    _ = (C * x ^ p * x * exp (-(x ^ v)/2)) * exp (-(x ^ v)/2) := by
      change C * x^p * exp (-(x^v)) * x = _
      rw [mul_assoc (C * x ^ p * x), ← exp_add, add_halves]; ring
    _ ≤ 1 * exp (-(x ^ v)/2) := mul_le_mul_of_nonneg_right ha (exp_pos _).le
    _ ≤ exp (-y/2) := by rw [one_mul]; exact exp_le_exp.mpr (by change y ≤ x ^ v at hy; linarith)

def budget (r : ℝ) := ∑' j : ℕ, (r⁻¹)^j

theorem geom (hr : 1 < r) : Summable (fun j : ℕ => (r⁻¹)^j) :=
  summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hr)

theorem budget_one (hr : 1 < r) : 1 ≤ budget r := by
  simpa [budget] using (geom hr).sum_le_tsum {0} (fun j _ => pow_nonneg (inv_nonneg.mpr (by linarith)) j)

def term (C p v r R : ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then C * (R * r^j)^p * exp (-((R * r^j)^v)) else 0

theorem term_nn (hc : 0 ≤ C) (hR : 1 ≤ R) (hr : 1 < r) (i j : ℕ) :
    0 ≤ term C p v r R i j := by
  have : 0 < R := by linarith
  have : 0 < r := by linarith
  unfold term; split <;> positivity

theorem series (hc : 0 ≤ C) (hv : 0 < v) (hr : 1 < r) (h : Large C p v R) (i : ℕ) :
    Summable (term C p v r R i) ∧
    ∑' j, term C p v r R i j ≤ exp (-(R^v)/2) * budget r := by
  have hr0 : 0 < r := by linarith
  have hb (j : ℕ) : term C p v r R i j ≤ exp (-(R^v)/2) * (r⁻¹)^j := by
    unfold term; split
    · exact major h hr j (rpow_le_rpow (zero_le_one.trans h.1) (radius h.1 hr j) hv.le)
    · positivity
  have hs := (geom hr).mul_left (exp (-(R^v)/2))
  have ht := Summable.of_nonneg_of_le (term_nn hc h.1 hr i) hb hs
  exact ⟨ht, by simpa [tsum_mul_left, budget] using ht.tsum_le_tsum hb hs⟩

theorem lim (hc : 0 ≤ C) (hv : 0 < v) (hr : 1 < r) (D : ℝ) (k : ℕ) :
    H_6_lim C D v r k := by
  have ht : Tendsto (fun R : ℝ => exp (-(R^v)/2) * budget r) atTop (𝓝 0) := by
    have t := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop hv).atTop_div_const (by norm_num : (0:ℝ) < 2))).mul_const (budget r)
    simpa [Function.comp_def, neg_div] using t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    exact tsum_nonneg (term_nn hc hR hr 0)
  · filter_upwards [large C (D + 9 + k) hv] with R h
    exact (series hc hv hr h 0).2

#print axioms absorb
#print axioms large
#print axioms radius
#print axioms major
#print axioms geom
#print axioms budget_one
#print axioms term_nn
#print axioms series
#print axioms lim
end FH.B86T
