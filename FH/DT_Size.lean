/-
FH.DT_Size. Uniform finite-size estimates for extraction of the repeatable cell. The comparison of potentials only needs a fixed surface-order bound.
-/
import FH.DT_Outer
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal

theorem charge_bd {x τ T κ ε : ℝ} (hx : 1 ≤ x) (hτ : 0 < τ) (hT : 0 ≤ T)
    (hT' : T ≤ κ⁻¹ ^ 2 * x ^ 3) (hε : 0 < ε) (k : ℕ) :
    charge x τ (ε * T) k ≤ x ^ 2 * Real.log 16 + k * (|Real.log (528 * (2 * ε * κ⁻¹ ^ 2 + 1) * τ)| + 6 * Real.log x) + Real.log 2 := by
  have x0 : 0 < x := zero_lt_one.trans_le hx
  have hL : (⌊2 * (ε * T)⌋₊ + 1 : ℝ) ≤ (2 * ε * κ⁻¹ ^ 2 + 1) * x ^ 3 := by
    have h1 := Nat.floor_le (show 0 ≤ 2 * (ε * T) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hT' (show 0 ≤ 2 * ε by positivity)
    linarith [one_le_pow₀ hx (n := 3)]
  have h : 528 * x ^ 3 * (⌊2 * (ε * T)⌋₊ + 1 : ℝ) * τ ≤ (528 * (2 * ε * κ⁻¹ ^ 2 + 1) * τ) * x ^ 6 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 528 * x ^ 3)) hτ.le).trans (le_of_eq ?_)
    ring
  unfold charge
  refine add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)) _) _
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  exact add_le_add_right (le_abs_self _) _

/-- All surface and recording charges fit in the budget uniformly over the allowed amplitudes. -/
theorem size_main {σ κ ε A B C : ℝ} (hσ : 0 < σ) (h1 : 50 * σ < 1) (hκ : 0 < κ) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ ∀ T : ℝ, κ ^ 2 * x ^ (2 + 20 * σ) ≤ T →
      x ^ σ * T / x ≤ ε / 2 * T ∧
      ∀ k : ℕ, (2 * k : ℝ) ≤ x ^ (2 + 3 * σ) →
      C * x ^ 2 + k * (A * x ^ (4 * σ) + B + 6 * Real.log x) ≤ ε / 2 * T := by
  let K := C + A + B + 6 / (4 * σ)
  have t0 := (tendsto_rpow_atTop (show 0 < 13 * σ by positivity)).eventually_ge_atTop (K / (ε / 2 * κ ^ 2))
  have t1 := (tendsto_rpow_neg_atTop (show 0 < 1 - σ by linarith)).eventually_le_const (show 0 < ε / 2 by positivity)
  filter_upwards [eventually_ge_atTop 1,t0,t1] with x hx h0 h2
  have x0 : 0 < x := zero_lt_one.trans_le hx
  have x1 : 1 ≤ x ^ (4 * σ) := Real.one_le_rpow hx (by positivity)
  rw [div_le_iff₀' (by positivity)] at h0
  refine ⟨hx, fun T hT => ⟨?_, fun k c => ?_⟩⟩
  · have h : x ^ σ / x ≤ ε / 2 := by rw [show -(1 - σ) = σ - 1 by ring, Real.rpow_sub_one x0.ne'] at h2; exact h2
    rw [mul_comm, mul_div_assoc, mul_comm T]
    exact mul_le_mul_of_nonneg_right h (le_trans (by positivity) hT)
  have k1 : (k : ℝ) ≤ x ^ (2 + 3 * σ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have q : A * x ^ (4 * σ) + B + 6 * Real.log x ≤ (A + B + 6 / (4 * σ)) * x ^ (4 * σ) := by
    have h := Real.log_le_rpow_div x0.le (show 0 < 4 * σ by positivity)
    rw [div_eq_mul_inv] at h
    rw [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left x1 hB]
  have sq : x ^ 2 ≤ x ^ (2 + 7 * σ) := by
    rw [← Real.rpow_natCast x 2]; exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  calc
    _ ≤ C * x ^ (2 + 7 * σ) + x ^ (2 + 3 * σ) * ((A + B + 6 / (4 * σ)) * x ^ (4 * σ)) :=
      add_le_add (mul_le_mul_of_nonneg_left sq hC) (mul_le_mul k1 q (by have := Real.log_nonneg hx; positivity) (by positivity))
    _ = K * x ^ (2 + 7 * σ) := by
      rw [mul_left_comm (x ^ (2 + 3 * σ)), ← Real.rpow_add x0, show 2 + 3 * σ + 4 * σ = 2 + 7 * σ by ring]
      unfold K; ring
    _ ≤ ε / 2 * κ ^ 2 * x ^ (13 * σ) * x ^ (2 + 7 * σ) := mul_le_mul_of_nonneg_right h0 (by positivity)
    _ = ε / 2 * (κ ^ 2 * x ^ (2 + 20 * σ)) := by
      rw [mul_assoc (ε / 2 * κ ^ 2), ← Real.rpow_add x0, show 13 * σ + (2 + 7 * σ) = 2 + 20 * σ by ring]
      ring
    _ ≤ ε / 2 * T := mul_le_mul_of_nonneg_left hT (by positivity)

theorem size_aux {σ τ κ ε A C : ℝ} (hσ : 0 < σ) (h1 : 50 * σ < 1) (hτ : 0 < τ) (hκ : 0 < κ) (hε : 0 < ε) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ ∀ T : ℝ, κ ^ 2 * x ^ (2 + 20 * σ) ≤ T → T ≤ κ⁻¹ ^ 2 * x ^ 3 →
      ∀ k : ℕ, (2 * k : ℝ) ≤ x ^ (2 + 3 * σ) →
      (k : ℝ) * (A * x ^ (4 * σ) + 6 * Real.log x + 7) + x ^ σ * T / x ≤ ε * T ∧
      charge x τ (ε * T) k + C * x ^ 2 ≤ ε / 2 * T ∧ (k : ℝ) ≤ x ^ 6 := by
  let B := |Real.log (528 * (2 * ε * κ⁻¹ ^ 2 + 1) * τ)|
  have hB : 0 ≤ B := abs_nonneg _
  have l16 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)
  have l2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hh := size_main hσ h1 hκ hε hA (by positivity : 0 ≤ B + 7) (by positivity : 0 ≤ C + Real.log 16 + Real.log 2)
  filter_upwards [hh] with x h
  obtain ⟨hx, h⟩ := h
  have x0 : 0 < x := zero_lt_one.trans_le hx
  refine ⟨hx, fun T hT hT' k c => ?_⟩
  obtain ⟨h2,h3⟩ := h T hT
  have h3 := h3 k c
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have z1 := mul_le_mul_of_nonneg_left (one_le_pow₀ hx (n := 2)) l2
  have z2 := mul_nonneg k0 (show 0 ≤ A * x ^ (4 * σ) by positivity)
  refine ⟨?_,?_,?_⟩
  · have z3 : 0 ≤ (C + Real.log 16 + Real.log 2) * x ^ 2 := by positivity
    linarith [mul_nonneg k0 hB]
  · have q := charge_bd hx hτ (le_trans (by positivity) hT) hT' hε k
    change _ ≤ x ^ 2 * Real.log 16 + k * (B + 6 * Real.log x) + Real.log 2 at q
    linarith
  · rw [← Real.rpow_natCast x 6]
    exact (show (k : ℝ) ≤ x ^ (2 + 3 * σ) by linarith).trans (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith))
end FH.DT
#print axioms FH.DT.size_aux
