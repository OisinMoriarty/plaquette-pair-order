/-
Summable normalized failure costs for both width ranges in D.10.3.
-/
import FH.DT_Power
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

variable {σ κ η R : ℝ}

/-- The four comparisons, before monotonicity in the tile width and in T. -/
theorem bd_power (hσ : 0 < σ) (h1 : 50*σ < 1) (hκ : 0 < κ) (hη : 0 < η) (R K : ℝ) :
    ∀ᶠ d : ℝ in atTop,
    K * d^(σ/2) * (d^(3*(σ/8)) * (1/d) * (R*(κ⁻¹ ^ 2 * d^(2+20*σ)))) ≤
        η/2 * dx σ d * (d^(zeta σ))^2 ∧
    K * d^(σ/2) * d^(2+5*σ) ≤ η/2 * dx σ d * (d^(zeta σ))^3 ∧
    K * d^(σ/2) * (d^(3*(σ/8)) * (d^(zeta σ)/d) * R) ≤ η/2 * dx σ d * d^(-(9*σ)) ∧
    K * d^(σ/2) * d^(2+5*σ) ≤
        η/2 * dx σ d * (d^(-(9*σ))*(κ^2*d^(2+20*σ))) := by
  have e : 0 < η/2 := by positivity
  have hA := ev_power (show σ/2+3*(σ/8)+(2+20*σ)-1 < -(σ/4)+zeta σ*↑(2 : ℕ) by
    unfold zeta; push_cast; linarith) (K * R * κ⁻¹ ^ 2) e
  have hB := ev_power (show σ/2+(2+5*σ) < -(σ/4)+zeta σ*↑(3 : ℕ) by
    unfold zeta; push_cast; linarith) K e
  have hC := ev_power (show σ/2+3*(σ/8)+zeta σ-1 < -(σ/4) + -(9*σ) by
    unfold zeta; linarith) (K * R) e
  have hD := ev_power (show σ/2+(2+5*σ) < -(σ/4) + -(9*σ) + (2+20*σ) by
    linarith) K (show 0 < η/2*κ^2 by positivity)
  filter_upwards [eventually_gt_atTop 0,hA,hB,hC,hD] with d d0 a b c f
  unfold dx
  constructor
  · rw [Real.rpow_sub_one d0.ne',Real.rpow_add d0 _ (2+20*σ),Real.rpow_add d0 _ (3*(σ/8)),
      Real.rpow_add d0 (-(σ/4)),Real.rpow_mul_natCast d0.le] at a
    convert a using 1 <;> ring
  refine ⟨?_,?_,?_⟩
  · rw [Real.rpow_add d0 _ (2+5*σ),Real.rpow_add d0 (-(σ/4)),Real.rpow_mul_natCast d0.le] at b
    convert b using 1 <;> ring
  · rw [Real.rpow_sub_one d0.ne',Real.rpow_add d0 _ (zeta σ),Real.rpow_add d0 _ (3*(σ/8)),
      Real.rpow_add d0 (-(σ/4))] at c
    convert c using 1 <;> ring
  · rw [Real.rpow_add d0 _ (2+5*σ),Real.rpow_add d0 _ (2+20*σ),Real.rpow_add d0 (-(σ/4))] at f
    convert f using 1 <;> ring

def bdCost (C σ d T R r : ℝ) : ℝ :=
  2*|C| * (1+Real.log d)^2 * (d^(3*(σ/8)) * (r/d) * (R*T) + d^(2+5*σ))

theorem bd_limit (hσ : 0 < σ) (h1 : 50*σ < 1) (hκ : 0 < κ) (hη : 0 < η) (hR : 0 ≤ R) (C : ℝ) :
    ∀ᶠ d : ℝ in atTop, ∀ T, κ^2 * d^(2+20*σ) ≤ T → T ≤ κ⁻¹ ^ 2 * d^(2+20*σ) →
      ∀ r > 0, bdCost C σ d T R r ≤ η * dx σ d * quota σ d T r := by
  filter_upwards [eventually_ge_atTop 1,ev_ln (show 0 < σ/4 by positivity) zero_le_one,
    bd_power hσ h1 hκ hη R (2*|C|)] with d d1 l h T lo hi r hr
  obtain ⟨a,b,c,f⟩ := h
  have d0 : 0 < d := by linarith
  have T0 : 0 ≤ T := le_trans (by positivity) lo
  have x0 : 0 < dx σ d := by unfold dx; positivity
  have l2 : (1+Real.log d)^2 ≤ d^(σ/2) := by
    rw [one_mul] at l
    rw [show σ/2 = σ/4 * ↑(2 : ℕ) by push_cast; ring, Real.rpow_mul_natCast d0.le]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1)) l 2
  unfold bdCost
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l2
    (show 0 ≤ 2 * |C| by positivity)) (by positivity)) ?_
  rw [mul_add,show η*dx σ d*quota σ d T r = η/2*dx σ d*quota σ d T r + η/2*dx σ d*quota σ d T r by ring]
  unfold quota
  split
  next z =>
    refine add_le_add ?_ (b.trans (by gcongr))
    have e := mul_le_mul_of_nonneg_right a hr.le
    calc
      _ ≤ 2*|C| * d^(σ/2) * (d^(3*(σ/8)) * (r/d) * (R*(κ⁻¹ ^ 2 * d^(2+20*σ)))) := by gcongr
      _ = _ := by exact (show _ = (2*|C| * d^(σ/2) * (d^(3*(σ/8)) * (1/d) * (R*(κ⁻¹ ^ 2 * d^(2+20*σ)))))*r by ring)
      _ ≤ _ := e
      _ = η/2*dx σ d*((d^(zeta σ))^2*r) := by ring
      _ ≤ η/2*dx σ d*(r^2*r) := by gcongr
      _ = _ := by ring
  next z =>
    have z' : r ≤ d^(zeta σ) := (not_le.1 z).le
    refine add_le_add ?_ (f.trans (by gcongr))
    calc
      _ ≤ 2*|C| * d^(σ/2) * (d^(3*(σ/8)) * (d^(zeta σ)/d) * (R*T)) := by gcongr
      _ = 2*|C| * d^(σ/2) * (d^(3*(σ/8)) * (d^(zeta σ)/d) * R)*T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c T0
      _ = _ := by ring

end FH.DT
#print axioms FH.DT.bd_limit

