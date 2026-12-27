import FH.CT_Live
import FH.CT_Stack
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

lemma stt_slide (u : ℝ) :
    stt (a.move b ε hor ω) (u+a.k) = a.xy.fr.push none (stt (Y:=Y₁) ω u) := by
  have hi : Nt (a.move b ε hor ω).2 (u+a.k) = Nt ω.2 u := by
    change (Finset.univ.filter fun i => ω.2 i + a.k ≤ u + a.k).card = _
    simp only [add_le_add_iff_right,Nt]
  rw [stt,hi,h.stack,stt]

lemma stt_on (u : ℝ) {x : Sl d} (hx : x ∈ a.xy.fr.X) :
    stt (a.move b ε hor ω) (u+a.k) (a.xy.fr.u x) = stt ω u x := by
  rw [h.stt_slide]; exact Frame.push_on _ _ hx

lemma stt_out (u : ℝ) {y : Sl e} (hy : y ∉ a.xy.fr.Y) :
    stt (a.move b ε hor ω) u y = none := by
  rw [stt,h.stack]; exact if_neg hy

lemma live_cell {u : ℝ} {x : Sl d} (hu : stt ω u x ≠ none) :
    (x, tj J ⌊u⌋) ∈ foot 1 J ω ∧ tj K ⌊u+a.k⌋ = a.clk.u (tj J ⌊u⌋) := by
  obtain ⟨h₁,h₂,_,h₃⟩ := h.live hu
  exact ⟨foot_of b ε hor h₁.le h₂ hu,(slide h₁.le h₂ h₃).2.2⟩

lemma event_cell (i : Fin ω.1.1) {x : Sl d} (hx : x ∈ (Y₁).X (ω.1.2.1 i).1) :
    (x,tj J ⌊ω.2 i⌋) ∈ foot 1 J ω ∧ tj K ⌊ω.2 i+a.k⌋ = a.clk.u (tj J ⌊ω.2 i⌋) :=
  ⟨footprint.2 (.inl ⟨i,hx,cut_slab (h.s.1 i).1.le (h.s.1 i).2⟩),
   (slide (h.s.1 i).1.le (h.s.1 i).2 (h.spot i).2).2.2⟩
end Room
end Gate

#print axioms Gate.Room.live_cell
end FH.CT
