/-
FH.W8_Admit. Admission at infinite price for the frame wall.
Tests involving incidences have empty sums.
-/
import FH.W8_Test5
open scoped ENNReal
noncomputable section
namespace FH.W8
open FH
variable {P : Params} {Q : Box}

theorem admit (h : Setup P Q) (h₀ : 0 < P.h₀) (hC : 0 < P.C₀) (hp : 0 < P.σ)
    (e : 192 * Q.s ^ (2 + P.σ) ≤ TT P ⊤ Q.s)
    (ht : ∀ j : ℤ, η < |Q.t0-j| ∧ η < |Q.t1-j|) :
    ClassA P 1 1 Q (ends P Q) := by
  classical
  have s : 0 < Q.s := lt_of_lt_of_le (by linarith [h.B]) h.bs
  have a := amp_pos P ⊤ s
  have t : 0 < TT P ⊤ Q.s := by unfold TT; positivity
  refine ⟨?_,⟨?_,?_,?_,?_,fun _ => ⟨test5_ok h hp e, ?_, ?_⟩⟩, ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp [WellFormed, ends, bare]
  · exact ⟨⟨ht, by simp [ends,bare]⟩, Nat.zero_le _, by simp [netParity,ends,bare],
      fun _ => by simp [netCount,ends,bare,sumDn]⟩
  · simp [test2, KP, onTile, ends, bare, tolD17]
    all_goals positivity
  · refine ⟨⟨?_, capOrd_of_nocap (by simp [ends,bare])⟩,?_⟩ <;> simp [ends,bare,Record.clock]
  · simp [test4,ends,bare,Record.clock,gaps,tolD17]
    all_goals split <;> positivity
  · have eq : (allTiles P.B Q).filter (Bad P (tolD17 P 1).h Q (ends P Q)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ hT => not_bad h hT
    refine ⟨fun _ hT hb => (not_bad h hT hb).elim, ?_⟩
    rw [eq, Finset.sum_empty]
    simp only [tolD17]
    positivity
  · unfold test7
    apply le_trans (b := 0)
    · refine Finset.sum_nonpos fun i _ => ?_
      have g : -(2*P.C₀*Q.s^(2*P.σ)*i.width Q^2) ≤ 0 := neg_nonpos.mpr (by positivity)
      simp [KP,onTile,ends,bare,tolD17,max_eq_left g]
    · simp only [tolD17]
      positivity
  all_goals simp [Record.added,ends,bare,CondQ,nAdded,onTile,κad]
  all_goals intros; positivity

#print axioms admit
end FH.W8
