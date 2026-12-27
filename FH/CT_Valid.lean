import FH.CT_Inverse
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


lemma input (i : Fin ω.1.1) {x : Sl d} (hx : x ∈ a.xy.fr.X) :
    ((a.move b ε hor ω).1.2.1 i).2.1 (a.xy.fr.u x) = (ω.1.2.1 i).2.1 x :=
  Frame.push_on _ _ hx

lemma output (i : Fin ω.1.1) {x : Sl d} (hx : x ∈ a.xy.fr.X) :
    ((a.move b ε hor ω).1.2.1 i).2.2 (a.xy.fr.u x) = (ω.1.2.1 i).2.2 x :=
  Frame.push_on _ _ hx

lemma moved_base (y : Sl e) : (a.move b ε hor ω).1.2.2 y = none := by
  change a.xy.fr.push none ω.1.2.2 y = none
  unfold Frame.push
  split
  · exact h.base _
  · rfl

theorem valid : Valid true (a.move b ε hor ω) := by
  refine ⟨fun i y hy => ?_,fun i y hy => ?_,fun y p m => ?_,?_⟩
  · by_cases m : y ∈ a.xy.fr.Y
    · obtain ⟨x,hx,rfl⟩ : ∃ x ∈ a.xy.fr.X, a.xy.fr.u x = y :=
        ⟨_,a.xy.fr.back _ m,a.xy.fr.uv _ m⟩
      rw [h.input i hx,h.output i hx]
      exact h.v.off i x (mt (h.member i hx).mpr hy)
    · exact ⟨if_neg m,if_neg m⟩
  · have m : y ∈ a.xy.fr.Y  := Classical.byContradiction fun n => h.untouched i n hy
    obtain ⟨x,hx,rfl⟩ : ∃ x ∈ a.xy.fr.X, a.xy.fr.u x = y :=
      ⟨_,a.xy.fr.back _ m,a.xy.fr.uv _ m⟩
    rw [h.stack,Frame.push_on _ _ hx,h.input i hx]
    exact h.v.inp i x ((h.member i hx).mp hy)
  · rw [h.moved_base] at m; contradiction
  · have g := h.v.seam
    rw [if_pos rfl] at g
    rw [if_pos rfl,h.stack]
    exact congrArg (a.xy.fr.push none) g

end Room
end Gate

#print axioms Gate.Room.valid
end FH.CT
