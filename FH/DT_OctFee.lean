/-
Numerical bridge to the pressure budget on the dyadic time mesh. Both the total division expense and the number of unit fallback cells have the required size.
-/
import FH.DT_OctCost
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

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

variable [NeZero m] {P : Params}
open Squares

def mass (m i : ℕ) (σ : ℝ) := (m:ℝ)^3 / (2:ℝ)^i * ((2:ℝ)^i)^σ

theorem mass_fee (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) :
    mass m i P.σ ≤ 2 * Net.fee P m i := by
  have g : (m:ℝ) ≤ 2 * (2:ℝ)^Nat.log 2 m := by
    rw [mul_comm,← pow_succ]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have d : (2:ℝ)^i ≤ rj m (Nat.log 2 m - i) := by
    rw [rj,le_div_iff₀ (by positivity),← pow_add,Nat.add_sub_of_le hi]
    exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne m)
  have e := Real.rpow_le_rpow (by positivity) d hσ.le
  unfold mass Net.fee reserve
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (m:ℝ)^3 * (rj m (Nat.log 2 m - i))^P.σ :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = (m:ℝ) * ((m:ℝ)^2 * (rj m (Nat.log 2 m - i))^P.σ) := by ring
    _ ≤ (2*(2:ℝ)^Nat.log 2 m) * ((m:ℝ)^2 * (rj m (Nat.log 2 m - i))^P.σ) :=
      mul_le_mul_of_nonneg_right g (mul_nonneg (sq_nonneg _) ((show 0 ≤ ((2:ℝ)^i)^P.σ by positivity).trans e))
    _ = _ := by
      rw [show (2:ℝ)^Nat.log 2 m = 2^i * 2^(Nat.log 2 m-i) by
        rw [← pow_add,Nat.add_sub_of_le hi]]
      ring

theorem fee_ratio (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) :
    (m:ℝ)^3 / (2:ℝ)^i ≤ 2 * Net.fee P m i :=
  (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (Net.size_one i) hσ.le)).trans (mass_fee hσ hi)

theorem fee_seam (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) :
    (m:ℝ)^2 ≤ 2 * Net.fee P m i := by
  refine le_trans ?_ (fee_ratio hσ hi)
  rw [le_div_iff₀ (by positivity),show (m:ℝ)^3 = (m:ℝ)^2 * m by ring]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Net.size_le hi) (sq_nonneg _)

theorem fee_singletons (s : Sparse m i G C) (c : 1 ≤ C) (a : 8 ≤ i)
    (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) :
    ((tier m i 0 G).card:ℝ) ≤ 512*C * Net.fee P m i := by
  have h := tier_size s c a (Nat.zero_le i)
  rw [pow_zero,mul_one] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (fee_ratio hσ hi)
    (show (0:ℝ) ≤ 256*C by positivity)).trans_eq (by ring))

theorem fee_net (s : Sparse m i G C) (c : 1 ≤ C) (a : 8 ≤ i)
    (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) :
    weightCost Pad.box (leaves m i G) P.σ ≤ 512*C * Net.geom P.σ * Net.fee P m i := by
  refine (cost_raw s c a hσ).trans ?_
  have g := Net.geom_one hσ
  have k := mul_le_mul_of_nonneg_left (mass_fee hσ hi)
    (show 0 ≤ 256*C*Net.geom P.σ by positivity)
  unfold mass at k
  linarith only [k]

end Oct
end FH.DT
#print axioms FH.DT.Oct.fee_net
#print axioms FH.DT.Oct.fee_singletons

