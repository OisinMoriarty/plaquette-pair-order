/-
An affine function of the number of halvings controls both boundary errors once the side is large enough.
-/
import FH.C8_Built
import FH.C8_Reduce
import FH.D_Cite17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {Pal : Palette} {P₀ : Params} {A : PriorPreds} {ok : State → ℝ → Prop} {R : Run A P₀ c}
  {j : ℕ} {hk : 5 ≤ k} {v : V3_D} {M c₁ ε ω a C₅ Cξ κ B r s D : ℝ}


def over (κ B : ℝ) :=
  2*κ + 4 * B + 2 * (13 * (2*B)^2 + 6) + 20 + 2*(256+κ)
def shellErr (j : ℕ) (κ B : ℝ) := 256*(j:ℝ) + over κ B

theorem err_bound (hκ : 0 ≤ κ) (hb : 0 ≤ B) (hr : 1 ≤ r) (ha : ε*a ≤ 1)
    (h : shellErr j κ B ≤ ε*a*r/8) :
    rimErr j κ B r ≤ ε*a*r^2 ∧ 1 ≤ ε*a*r^2 := by
  let H := shellErr j κ B
  have h1 : 1 ≤ H := by unfold H shellErr over; have := Nat.cast_nonneg (α:=ℝ) j; nlinarith
  have h2 : 256+κ ≤ H := by unfold H shellErr over; have := Nat.cast_nonneg (α:=ℝ) j; nlinarith
  have h3 : H ≤ r := by
    change H ≤ _ at h
    nlinarith
  have he : rimErr j κ B r ≤ H * (3*r) + H * (3*r) := by
    unfold rimErr
    refine add_le_add (mul_le_mul ?_ ?_ ?_ ?_) (mul_le_mul h2 ?_ ?_ ?_)
    all_goals
      unfold fuzz H shellErr over at *
      have := Nat.cast_nonneg (α:=ℝ) j
      nlinarith
  have h4 : 8 * (H * r) ≤ ε*a*r^2 := by
    change H ≤ _ at h
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ r)]
  have h5 : 1 ≤ H * r := one_le_mul_of_one_le_of_one_le h1 hr
  constructor <;> linarith

theorem count_log (h : (2:ℝ)^j ≤ D) :
    shellErr j κ B ≤ (256/Real.log 2) * Real.log D + over κ B := by
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at he
  unfold shellErr
  refine add_le_add ?_ le_rfl
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  linarith
end FH.C8
#print axioms FH.C8.err_bound
#print axioms FH.C8.count_log

