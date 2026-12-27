/-
Pointwise agreement of the two physical measures, at arbitrary supplied
rate and exterior record, after adding any fixed background list.
-/
import FH.C_Defs
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Audit
open Classical
variable {M : PM} {g : ℝ} {L K : Label M g} {U : Pot M} {F H : Fam M g}
variable {R : ℝ} {j W : ℕ} {c₀ δ : ℝ}

variable {X Y Z T : ML M}

def Physical (M : PM) (X Y : ML M) : Prop :=
  ∀ (g : ℝ) (B : ML M), M.mu g (B ∪ X) = M.mu g (B ∪ Y) ∧
    ∀ Q e, M.ker g Q (B ∪ X) e = M.ker g Q (B ∪ Y) e

theorem Physical.refl (M : PM) (X : ML M) : Physical M X X :=
  fun _ _ => ⟨rfl,fun _ _ => rfl⟩

theorem Physical.join (h : Physical M X Y) (k : Physical M Z T) :
    Physical M (X ∪ Z) (Y ∪ T) := by
  intro g B
  have a := h g (B ∪ Z)
  have b := k g (B ∪ Y)
  rw [Finset.union_assoc,Finset.union_assoc,Finset.union_comm Z X,Finset.union_comm Z Y] at a
  rw [Finset.union_assoc,Finset.union_assoc] at b
  exact ⟨a.1.trans b.1,fun Q e => (a.2 Q e).trans (b.2 Q e)⟩

theorem Physical.pack {ι : Type} [Fintype ι] {A C : ι → ML M}
    (h : ∀ i, Physical M (A i) (C i)) :
    Physical M (Finset.univ.biUnion A) (Finset.univ.biUnion C) := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp; exact Physical.refl _ _
  | insert i s hi ih =>
    rw [Finset.biUnion_insert,Finset.biUnion_insert]
    exact (h i).join ih

end FH.RiskH.Audit
#print axioms FH.RiskH.Audit.Physical.pack
