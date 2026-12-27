/-
RQ_Truth. Small checks for the truth test of `StageP`, `IndepP`, `C3`, `C4` (FH/R19_All.lean). Not used by the proof.
* `early_per`  `EarlierT` contains the period condition and `ThU` at EVERY stage used (i < N): "R₀ versus d, J" is not missing in `IndepP`;
* `indep_zero` `Indep` at N = 0 holds without hypotheses;
* `early_zero` `EarlierT` at N = 0 is empty: no condition on d, J is available there, and none is needed;
* `aacorr_mono`, `lcorr_mono`  the current cost may be increased.
-/
import FH.RQ_Close
open MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace FH.RQ.Truth
open Classical FH.PA FH.PB FH.R6 FH.HI FH.C FH.W13 FH.C86Z

theorem early_per {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}
    (h : RQ.EarlierT b ε P hor d J c R₀ A N) : ∀ i < N,
      200 * (R6.CN.thin c A).Rj R₀ i ≤ (pmC d J P hor).per ∧ CN.ThU (R6.CN.thin c A) R6.c5 R₀ :=
  fun i hi => ⟨(h i hi).st.per, (h i hi).th⟩

theorem early_zero {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} :
    RQ.EarlierT b ε P hor d J c R₀ A 0 := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem indep_zero {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ}
    {S E : Type} [Fintype S] [Fintype E] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} :
    FH.W14.Reduce.Indep b ε P hor d J (T := S) c R₀ ρ τ 0 := fun _ _ => rfl

section
open FH.J86.E
variable {L J : ℕ} [NeZero L] {α γ V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {R : FH.J86.Book L J γ} {B : FH.J86.Book L J α} {f : Link L → HI.Site L → ℝ} {A D D' : ℝ} {U : Shifts J} {a : γ} {k l : Fin J} {i j : Link L} {z : V}
theorem aacorr_mono (h : D ≤ D') (hR : 0 ≤ R.mass a) (H : AACorr R D a B f A U k l i j z) : AACorr R D' a B f A U k l i j z := by
  obtain ⟨m, h1, h2, h3⟩ := H
  exact ⟨m, h1, h2.trans (mul_le_mul_of_nonneg_right h hR), h3⟩
theorem lcorr_mono (h : D ≤ D') (hR : 0 ≤ R.mass a) (H : LCorr R D a B f A U k i z) : LCorr R D' a B f A U k i z := by
  obtain ⟨m, h1, h2, h3⟩ := H
  exact ⟨m, h1, h2.trans (mul_le_mul_of_nonneg_right h hR), h3⟩
end
#print axioms early_per
#print axioms indep_zero
#print axioms aacorr_mono
#print axioms lcorr_mono
end FH.RQ.Truth
