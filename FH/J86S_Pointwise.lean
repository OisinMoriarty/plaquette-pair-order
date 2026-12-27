/-
A uniform bound for an undifferenced density column in items 7–11
and H19(ii),(iv). The constant is chosen before all volume parameters.
-/
import FH.HY_H13c
import FH.Q84M_H18

open FH.HI FH.Q84M
noncomputable section
namespace FH.J86S

theorem pointwise {ℓ : ℝ × ℝ → ℝ} (h : HI.H_11 ℓ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u →
      ∀ f : Link L → HI.Site L → ℝ, PartOf ℓ p u f →
      ∀ i x, |f i x| ≤ K := by
  obtain ⟨C,hC⟩ := h.1 0
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro L nz ev p u hu f hf i x
  have hpart : |f i x| ≤ ‖fker ℓ (u^8) p i x‖ := by
    rcases hf with rfl | rfl
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  rw [fker, norm_mul, RCLike.norm_conj, HX.chi_n1, mul_one] at hpart
  have hc := ((hC L nz ev p u hu).1 i x).1
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hc
  refine (hpart.trans hc).trans ?_
  have hr : 1 ≤ 1 + (dinf (i.1 - x) : ℝ) :=
    le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hr))

end FH.J86S
#print axioms FH.J86S.pointwise
