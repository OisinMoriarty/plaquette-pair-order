/-
Column estimate of H.11 for either component of (H17).
The constant is fixed before the torus, momentum and choice of component.
-/
import FH.Q84M_H18

open FH.HI
noncomputable section
namespace FH.J86

/-- The column estimate is for the actual positively oriented links. -/
def Columns {L : ℕ} [NeZero L] (f : Link L → HI.Site L → ℝ) (C : ℝ) : Prop :=
  ∀ x y, ∑ i, (f i x - f i y)^2 ≤ (C * dinf (x - y))^2

theorem columns_of_H11 {ℓ : ℝ × ℝ → ℝ} (h : H_11 ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ (f : Link L → HI.Site L → ℝ),
        Q84M.PartOf ℓ p u f → Columns f C := by
  obtain ⟨A, hA⟩ := h.2.2
  refine ⟨Real.sqrt |A|, Real.sqrt_nonneg _, ?_⟩
  intro L nz ev p u hu f hf x y
  rw [mul_pow, Real.sq_sqrt (abs_nonneg A)]
  refine le_trans ?_ ((hA L nz ev p u hu x y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _)))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs (f i x - f i y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf.diff i x y) 2

end FH.J86
#print axioms FH.J86.columns_of_H11
