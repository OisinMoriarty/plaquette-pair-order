import FH.CT_Wire
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Tags
open Classical


variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {ω : (Ysy b ε hor d).Ω} {χ : Bool}
def hasV (b : SBas D) (ε : ℝ) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (ω : (Ysy b ε hor d).Ω) (χ : Bool) (z : Token d J) : Prop :=
  ∃ i : Fin ω.1.1, ∃ x ∈ (Ysy b ε hor d).X (ω.1.2.1 i).1,
    V ((Ysy b ε hor d).X (ω.1.2.1 i).1) x (lvl χ (ω.2 i)) (ω.2 i)
      (b.prox ((ω.1.2.1 i).2.1 x)) (b.prox ((ω.1.2.1 i).2.2 x)) (ω.1.2.1 i).1.src z

def hasW (b : SBas D) (ε : ℝ) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (ω : (Ysy b ε hor d).Ω) (χ : Bool) (z : Token d J) : Prop :=
  ∃ c : Sl d × Fin J, stt ω (level c.2 χ) c.1 ≠ none ∧ W c.1 c.2 z

lemma seen {z : Token d J} (h : ω.2 ∈ Simp ω.1.1 J) :
    See (mkB b ε hor d J (ω,χ)) z ↔ hasV b ε hor d J ω χ z ∨ hasW b ε hor d J ω χ z := by
  rw [mk,see_union,see_bi,see_bi]
  simp only [Finset.mem_univ,true_and]
  apply or_congr
  · apply exists_congr
    intro i
    rw [dif_pos (h.1 i), see_bi]
    exact exists_congr fun x => and_congr_right fun _ => see_vertex
  · apply exists_congr
    intro c
    by_cases g : stt ω (level c.2 χ) c.1 = none
    · simp [g,see_empty]
    · simp only [if_false,see_wire,ne_eq,g,not_false_eq_true,true_and]

end Tags

#print axioms Tags.seen
end FH.CT
