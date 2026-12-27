import FH.CT_Vtag
import FH.CT_Wtime
import FH.CT_Connected
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}

namespace Room
variable (h : Room a b ε hor ω)
include h

open Tags

lemma wires (s : a.Spare) {χ : Bool} {z : Token d J} (m : hasW b ε hor d J ω χ z) :
    hasW b ε hor e K (a.move b ε hor ω) χ (a.tok z) := by
  obtain ⟨⟨x,j⟩,q,hz⟩ := m
  have hx := (h.live q).2.2.1
  obtain ⟨p,v,w⟩ := h.clock_push s q
  dsimp only at p v
  refine ⟨(a.xy.fr.u x,a.clk.u j),?_,?_⟩
  · show stt _ (level _ _) _ ≠ none
    rw [w,h.stt_on _ hx]
    exact q
  · change W (a.xy.fr.u x) (a.clk.u j) _
    have e₁ := s.st x (l:=(j.val:ℤ)) (by omega) (by omega)
    have e₂ := s.st x (l:=(j.val:ℤ)+1) (by omega) (by omega)
    rw [← v] at e₁
    rw [show (j.val:ℤ)+1+a.k = (a.clk.u j).val+1 by omega] at e₂
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact .inl (Prod.ext e₁.symm rfl)
    · exact .inr (.inl (Prod.ext e₂.symm rfl))
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl (Prod.ext e₁.symm rfl))))
    · exact .inr (.inr (.inr (.inr (Prod.ext e₂.symm rfl))))

lemma sends (s : a.Spare) (χ : Bool) :
    a.Sends (mkB b ε hor d J (ω,χ)) (mkB b ε hor e K (a.move b ε hor ω,χ)) := by
  intro z hz
  have m : See (mkB b ε hor d J (ω,χ)) (token z) := ⟨_,hz,rfl⟩
  exact (seen h.simplex).2 (((seen h.s).1 m).imp (h.vertex s) (h.wires s))

end Room
end Gate

#print axioms Gate.Room.sends
end FH.CT
