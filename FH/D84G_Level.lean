import FH.D84G_Grid

/-! Finite-grid moments for one weight and one field. Only the increments
actually used at the d+1 levels enter the hypotheses. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {F : Link L → ℕ → ℝ → Q.Ω → ℝ}
  {w : Link L → ℝ} {k d : ℕ}

theorem grid_meas (hm : ∀ j ≤ d, ∀ i < 2^j,
    Measurable (Q.X F w k (tick j i) (tick j (i+1)))) :
    Measurable (grid Q F w k d) := by
  unfold grid level
  refine Measurable.sqrt (measurable_const.mul (Finset.measurable_sum _ fun j hj =>
    Finset.measurable_sum _ fun i hi => ?_))
  exact (hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) i (Finset.mem_range.mp hi)).pow_const 2

/-- The second moment of the grid majorant costs at most the square of the
number of levels times the common bound on the partition energies. -/
theorem grid_L2 {B : ℝ}
    (hi : ∀ j ≤ d, ∀ i < 2^j, Integrable
      (fun ω => (Q.X F w k (tick j i) (tick j (i+1)) ω)^2) Q.ℙ)
    (hb : ∀ j ≤ d, ∑ i ∈ Finset.range (2^j),
      ∫ ω, (Q.X F w k (tick j i) (tick j (i+1)) ω)^2 ∂Q.ℙ ≤ B) :
    Integrable (fun ω => grid Q F w k d ω ^ 2) Q.ℙ ∧
      ∫ ω, grid Q F w k d ω ^ 2 ∂Q.ℙ ≤ ((d:ℝ)+1)^2 * B := by
  have li (j : ℕ) (hj : j ∈ Finset.range (d+1)) : Integrable (level Q F w k j) Q.ℙ := by
    unfold level
    exact integrable_finset_sum _ fun i hi' =>
      hi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) i (Finset.mem_range.mp hi')
  have lb (j : ℕ) (hj : j ∈ Finset.range (d+1)) : ∫ ω, level Q F w k j ω ∂Q.ℙ ≤ B := by
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold level
    rw [integral_finset_sum _ fun i hi' => hi j hj' i (Finset.mem_range.mp hi')]
    exact hb j hj'
  simp only [grid_sq]
  refine ⟨(integrable_finset_sum _ li).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finset_sum _ li]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum lb) (by positivity : 0 ≤ (d:ℝ)+1)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    ← mul_assoc, pow_two]

/-- Apply (c) only to the d+1 dyadic partitions. -/
theorem grid_signed {C η : ℝ} (h : Signed Q F k C η)
    (hi : ∀ j ≤ d, ∀ i < 2^j, Integrable
      (fun ω => (Q.X F w k (tick j i) (tick j (i+1)) ω)^2) Q.ℙ) :
    Integrable (fun ω => grid Q F w k d ω ^ 2) Q.ℙ ∧
      ∫ ω, grid Q F w k d ω ^ 2 ∂Q.ℙ ≤
        ((d:ℝ)+1)^2 * (C * ∑ i, w i ^ 2 + C * η * (∑ i, |w i|)^2) :=
  grid_L2 hi fun j _ => h w _ _ _ (tick_part j)

#print axioms grid_meas
#print axioms grid_L2
#print axioms grid_signed

end FH.HR.D84G
