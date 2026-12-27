/-
FH.W8_Pot. Uniform open potential comparison for the two
time boxes. The norm is charged only on the end layers.
-/
import FH.W8_Diff
noncomputable section
namespace FH.W8
open FH FH.HX.Sh
variable {R W : Box} {P : Params} {Φ : MPot}

theorem pot (h : Thin R W) (hp : PotOkM P.ε₀ Φ) (v : History) :
    |PhiOnM Φ W .open_ [] v - PhiOnM Φ R .open_ [] v| ≤ 6 * (R.sites.card:ℝ) := by
  classical
  obtain ⟨β,b1,b2⟩ := hp.norm
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X v [])
  obtain ⟨s1,s2⟩ := supp_sum b0 b2 (fringe R W)
  let g := fun (Q : Box) (X : Finset Cell) => if Q.inside X then Φ X v [] else 0
  have sm : ∀ Q, Summable (g Q) := fun Q =>
    sel_summable (DR.potOk_of_M (P := P) hp) Q .open_ v
  let f := fun X => g W X - g R X
  have c : ∀ X, ‖f X‖ ≤ if ∃ z ∈ fringe R W, z ∈ X then β X else 0 := by
    intro X
    unfold f g
    by_cases i : W.inside X
    · by_cases r : R.inside X
      · rw [if_pos i,if_pos r,sub_self,norm_zero]
        split; exacts [b0 X,le_rfl]
      · rw [if_pos i,if_neg r, if_pos (collision h i r),sub_zero,Real.norm_eq_abs]
        exact b1 _ _ _
    · rw [if_neg i,if_neg (mt h.inside i),sub_self,norm_zero]
      split; exacts [b0 X,le_rfl]
  have sf : Summable (fun X => ‖f X‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) c s1
  change |∑' X, g W X - ∑' X, g R X| ≤ _
  rw [← (sm W).tsum_sub (sm R), ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm sf).trans ((sf.tsum_le_tsum c s1).trans (s2.trans ?_))
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hp.small).trans
    (by exact_mod_cast fringe_bound R W)

#print axioms pot
end FH.W8
