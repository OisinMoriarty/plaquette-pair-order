/- Fourier sums on the torus. Translation and the forward spatial difference have
   the conjugate phase for the positive-exponential convention in HI.fgt. -/
import FH.Q84K_Bands
import FH.HY_H13c

open FH.HI FH.HR FH.HX
open scoped ComplexConjugate
noncomputable section
namespace FH.Q84
variable {L : ℕ} [NeZero L]

lemma four_sub (f g : HI.Site L → ℂ) (y : HI.Site L) :
    four (fun q => f q - g q) y = four f y - four g y := by
  simp only [four, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- The change of variables is a bijection on the whole grid, including the seam. -/
theorem four_translate (v y : HI.Site L) (f : HI.Site L → ℂ) :
    four (fun q => f (q + v)) y = conj (HI.chi v y) * four f y := by
  have h : ∑ q, f (q + v) * HI.chi (q + v) y = ∑ q, f q * HI.chi q y :=
    Equiv.sum_comp (Equiv.addRight v) (fun q => f q * HI.chi q y)
  unfold four
  rw [← h, mul_left_comm]
  apply congrArg (((Nn L)⁻¹ : ℂ) * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [chi_add']
  calc f (q + v) * HI.chi q y = f (q + v) * HI.chi q y * (conj (HI.chi v y) * HI.chi v y) := by
         rw [chi_unit, mul_one]
       _ = _ := by ring

/-- Summation by parts to any order, with no division by a possibly zero phase. -/
theorem four_fd (v y : HI.Site L) (n : ℕ) (f : HI.Site L → ℂ) :
    four (fd v n f) y = (conj (HI.chi v y) - 1)^n * four f y := by
  induction n with
  | zero => simp [fd]
  | succ n ih =>
    rw [fd, four_sub, four_translate, ih, pow_succ]
    ring

lemma four_full (a : ℝ) (i : Link L) (x : HI.Site L) :
    four (full a i.2 none) (i.1 - x) = fgt HY.prof a i x := by
  unfold four fgt
  apply congrArg (((Nn L)⁻¹ : ℂ) * ·)
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q = 0
  · simp [h, full, lam]
  · rw [if_neg h, Pm.chi_e1]
    unfold full symbol adj
    ring

lemma four_full_step (a : ℝ) (i : Link L) (x : HI.Site L) (j : Bool) :
    four (full a i.2 (some j)) (i.1 - x) =
      fgt HY.prof a i (x + e1 L j) - fgt HY.prof a i x := by
  rw [← four_full, ← four_full, ← sub_sub, sub_eq_add_neg (i.1 - x)]
  unfold four
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  apply congrArg (((Nn L)⁻¹ : ℂ) * ·)
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [chi_add, ← chi_conj]
  simp only [full, symbol, adj]
  ring

/-- Both estimates use the same constant, chosen before the period. -/
theorem pointwise_of_full (h : DecayFull) : HY.H11pt HY.prof := by
  intro K
  obtain ⟨C, _, hC⟩ := h K
  refine ⟨C, fun L _ _ p u hu i x => ?_⟩
  have hu' : 0 ≤ u ∧ u ≤ 1/2 := by
    rcases hu with ⟨_, h, h'⟩ | ⟨_, rfl⟩
    · exact ⟨(Pm.pinf0 p).trans h, h'⟩
    · exact ⟨le_rfl, by norm_num⟩
  have ha : u^8 ≤ 1 := pow_le_one₀ hu'.1 (by linarith [hu'.2])
  have hh := hC L (u^8) (pow_nonneg hu'.1 _) ha i.2
  constructor
  · simpa only [four_full, deg, Option.isSome_none, Bool.false_eq_true, if_false, pow_one]
      using hh none (i.1 - x)
  · intro j
    simpa only [four_full_step, deg, Option.isSome_some, if_true]
      using hh (some j) (i.1 - x)

theorem h11_of_full (h : DecayFull) : H_11 HY.prof :=
  HY.H_11_pt (pointwise_of_full h)

end FH.Q84

#print axioms FH.Q84.four_fd
#print axioms FH.Q84.four_full_step
#print axioms FH.Q84.pointwise_of_full
#print axioms FH.Q84.h11_of_full
