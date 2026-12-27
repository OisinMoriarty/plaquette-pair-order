import BrRoot
/-! Attempts to show the statement is empty or trivial. Each `fail_if_success` records that the tactic does NOT prove it. -/
noncomputable section
namespace Audit
open FH.A
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
example (h : ¬ False) : Theorem_0_1 ∨ True := by
  fail_if_success (left; solve | simp [Theorem_0_1] | (unfold Theorem_0_1; tauto) | (unfold Theorem_0_1; aesop))
  fail_if_success (left; unfold Theorem_0_1; intro r hr; exfalso; solve | (simp [IsRoot] at hr; done) | (obtain ⟨a, b, d, hd, hv⟩ := hr; linarith))
  fail_if_success (left; intro r hr; refine ⟨1, one_pos, fun ε h h' => ⟨fun η hη => ⟨0, fun L _ _ _ n b g => ?_⟩, fun η hη => ⟨0, fun L _ _ _ n b g y => ?_⟩⟩⟩ <;> solve | (simp [expect]; done) | positivity | linarith)
  exact Or.inr trivial
/-- an empty basis does not help: with `n = 0` both inequalities are false for small `η` -/
theorem empty_no_help {M : Type} [Fintype M] [DecidableEq M] (b : Fin 0 → Vec M) (A : Op M) : ¬ (0.09 - (0.01:ℝ) ≤ (expect b A).re) := by
  unfold expect; norm_num
/-- the hypotheses can be met at arbitrarily large even sizes, at the actual root -/
theorem not_vacuous : ∃ r, IsRoot r ∧ ∀ ε : ℝ, ∀ L₀ : ℕ, ∃ (L : ℕ) (_ : NeZero L), L₀ ≤ L ∧ Even L ∧ ∃ n b, 1 ≤ n ∧ IsGround L r ε n b := by
  obtain ⟨⟨r, hr, -⟩, g, -⟩ := FH.Main.final
  refine ⟨r, hr, fun ε L₀ => ⟨2*(L₀+1), ⟨by omega⟩, by omega, even_two_mul _, ?_⟩⟩
  haveI : NeZero (2*(L₀+1)) := ⟨by omega⟩
  exact g _ r ε
/-- the frozen file's own `PairOrder` also fails without links, for every `r` -/
theorem root_disconnected (r : ℝ) : ¬ FixedHopping.PairOrder r 0 := fun h => by
  obtain ⟨K, h⟩ := h.2 (1/20) (by norm_num)
  haveI : NeZero (2*(K+1)) := ⟨by omega⟩
  haveI : Fact (1 < 2*(K+1)) := ⟨by omega⟩
  obtain ⟨n, b, g, -, e⟩ := Bridge.intensity_eq (2*(K+1)) (even_two_mul _) r 0
  have k := h K le_rfl ((1, 0) : Tor (2*(K+1)))
  have e' := e (1, 0)
  rw [corr_zero g (by intro h; exact zero_ne_one (congrArg Prod.fst h)), Complex.zero_re] at e'
  have k' : (1/20:ℝ) ≤ FixedHopping.pairCorr (2*(K+1)) r 0 0 ((1, 0) : Tor (2*(K+1))) := k
  rw [e'] at k'; norm_num at k'
#print axioms not_vacuous
#print axioms root_disconnected
end Audit
