/-
The three families use disjoint numerical tags. Within each family the
head mark recovers every index of its corresponding copy.
-/
import FH.Wire_Heads
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
namespace Batch
variable (B : Batch b ε hor d J)
variable {x : Sl d} {j : Fin J}

abbrev Ticket :=
  (Σ k : B.I, Σ x : B.X k, Fin (B.S k x.1)) ⊕
  (Σ k : B.I, Fin (B.R k)) ⊕
  (Σ x : Sl d, Σ j : Fin J, Fin (B.vcost x j))

def headOf : B.Ticket → MkB d J
  | .inl ⟨k,x,l⟩ => B.spoke k x.1 l.val
  | .inr (.inl ⟨k,l⟩) => B.acrossHead k l.val
  | .inr (.inr ⟨x,j,l⟩) => upHead x j l.val

theorem head_mem (h : B.Regular) (p : B.Ticket) : B.headOf p ∈ B.H := by
  rcases p with ⟨k,x,l⟩|⟨k,l⟩|⟨x,j,l⟩
  · exact B.pay_spoke k x.2 l.isLt
  · exact B.pay_across k l.isLt
  · exact B.pay_rise h l.isLt

theorem head_inj : Function.Injective B.headOf := by
  rintro (⟨k,x,l⟩|⟨k,l⟩|⟨x,j,l⟩) (⟨k',x',l'⟩|⟨k',l'⟩|⟨x',j',l'⟩) he
  all_goals simp only [headOf,spoke,acrossHead,upHead,MkB.ed.injEq,Prod.mk.injEq] at he
  all_goals try omega
  · obtain rfl : k = k' := Fin.ext (by omega)
    obtain rfl : x = x' := Subtype.ext he.2.1.2.1
    obtain rfl : l = l' := Fin.ext (by omega)
    rfl
  · obtain rfl : k = k' := Fin.ext (by omega)
    obtain rfl : l = l' := Fin.ext (by omega)
    rfl
  · obtain rfl : x = x' := he.1.1.1
    obtain rfl : j = j' := he.1.1.2
    obtain rfl : l = l' := Fin.ext (by omega)
    rfl

omit [NeZero J] in
theorem ticket_card : Fintype.card B.Ticket = B.fullCost := by
  simp only [Ticket,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,fullCost,fee,
    Finset.sum_add_distrib,add_assoc]
  congr 2
  exact funext fun k => Finset.sum_attach (B.X k) (B.S k)

theorem covered (h : B.Regular) : B.fullCost ≤ B.H.card := by
  rw [← B.ticket_card,← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun p => (⟨_,B.head_mem h p⟩ : B.H))
    (fun _ _ he => B.head_inj (congrArg Subtype.val he))

end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.covered

