/-
FH.R7_Prof: a cutoff `FH.HI.Profile` exists: `ℓ(v) = g(v₁) g(v₂)`, `g(x) = T(4(1-x²)/3)`, `T` the smooth step. No axioms, no `sorry`.
-/
import FH.H_Stmt
import FH.HX_WM.Analysis.SpecialFunctions.SmoothTransition
noncomputable section
namespace FH.R7
def cut1 (x : ℝ) : ℝ := Real.smoothTransition (4 * (1 - x ^ 2) / 3)
def prof (v : ℝ × ℝ) : ℝ := cut1 v.1 * cut1 v.2
theorem cut1_one {x : ℝ} (h : |x| ≤ 1 / 2) : cut1 x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := sq_le_sq' (by linarith [abs_nonneg x] : -(1 / 2 : ℝ) ≤ |x|) h
  rw [sq_abs] at this; linarith
theorem cut1_zero {x : ℝ} (h : 1 ≤ |x|) : cut1 x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ |x| ^ 2 := one_le_pow₀ h
  rw [sq_abs] at this; linarith
theorem prof_ok : FH.HI.Profile prof where
  smooth := by
    unfold prof cut1
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  even v := by simp [prof, cut1]
  range v := ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  one v h := by unfold prof; rw [cut1_one ((le_max_left _ _).trans h), cut1_one ((le_max_right _ _).trans h), one_mul]
  zero v h := by
    unfold prof
    rcases le_max_iff.1 h with h | h
    · rw [cut1_zero h, zero_mul]
    · rw [cut1_zero h, mul_zero]
end FH.R7
#print axioms FH.R7.prof_ok
