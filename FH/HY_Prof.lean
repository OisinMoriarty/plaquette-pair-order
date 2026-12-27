/-
FH.HY_Prof: a cutoff profile exists: some `ℓ` satisfies `HI.Profile ℓ` (Part H, before (H17)). `ℓ(v) = χ(v₁) χ(v₂)`, `χ(t) = s(4(1-t²)/3)`, `s` the smooth step. No axioms, no `sorry`.
-/
import FH.H_Stmt
import FH.HX_WM.Analysis.SpecialFunctions.SmoothTransition
noncomputable section
namespace FH.HY
open FH.HI
def cut1 (t : ℝ) : ℝ := Real.smoothTransition (4 * (1 - t ^ 2) / 3)
def prof (v : ℝ × ℝ) : ℝ := cut1 v.1 * cut1 v.2
lemma cut1_range (t : ℝ) : 0 ≤ cut1 t ∧ cut1 t ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
lemma cut1_one {t : ℝ} (h : |t| ≤ 1 / 2) : cut1 t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := pow_le_pow_left₀ (abs_nonneg t) h 2
  rw [sq_abs] at this; linarith
lemma cut1_zero {t : ℝ} (h : 1 ≤ |t|) : cut1 t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := pow_le_pow_left₀ zero_le_one h 2
  rw [sq_abs] at this; linarith
lemma cut1_smooth : ContDiff ℝ (⊤ : ℕ∞) cut1 := by
  unfold cut1; exact Real.smoothTransition.contDiff.comp (by fun_prop)
theorem prof_ok : Profile prof where
  smooth := (cut1_smooth.comp contDiff_fst).mul (cut1_smooth.comp contDiff_snd)
  even v := by simp [prof, cut1]
  range v := ⟨mul_nonneg (cut1_range _).1 (cut1_range _).1, mul_le_one₀ (cut1_range _).2 (cut1_range _).1 (cut1_range _).2⟩
  one v h := by unfold prof; rw [cut1_one ((le_max_left _ _).trans h), cut1_one ((le_max_right _ _).trans h), mul_one]
  zero v h := by
    unfold prof
    rcases le_max_iff.1 h with h | h
    · rw [cut1_zero h, zero_mul]
    · rw [cut1_zero h, mul_zero]
theorem prof_ex : ∃ ℓ : ℝ × ℝ → ℝ, Profile ℓ := ⟨prof, prof_ok⟩
end FH.HY
#print axioms FH.HY.prof_ex
