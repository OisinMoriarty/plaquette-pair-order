/-
FH.Final. THE FORM TO QUOTE, without hypotheses:
(1) r_* exists and is unique; (2) for every L, r, ε the ground space at the filling of Section 0 exists and is nonzero,
so "for every ground basis" in Theorem 0.1 is never empty; (3) Theorem 0.1 of the working text.
-/
import FH.Theorem_0_1
import FH.AR_Ground
namespace FH.Main
theorem final : (∃! r, FH.A.IsRoot r) ∧ (∀ (L : ℕ) [NeZero L] (r ε : ℝ), ∃ n b, 1 ≤ n ∧ FH.A.IsGround L r ε n b) ∧ FH.A.Theorem_0_1 :=
  ⟨full.1, fun L _ r ε => FH.AR.isGround_exists L r ε, full.2⟩
end FH.Main
#print axioms FH.Main.final
