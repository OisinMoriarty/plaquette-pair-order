import FH.CT_Cubes
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}


def unp (x : Pl d) : Site := (x.1.val,x.2.val)

lemma tp_unp (x : Pl d) : tp d (unp x) = x := Prod.ext (tj_plain _) (tj_plain _)

lemma unp_tp {x : Site} (h : x ∈ (FHG.tbox d 1).sites) : unp (tp d x) = x := by
  obtain ⟨i,rfl⟩ := dom_eq h
  exact congrArg unp (tp_unp i)

lemma dom {d : ℕ} (x : Pl d) : unp x ∈ (FHG.tbox d 1).sites := dom_mem x

def Deep (A : Tile d J L) (x : Site) : Prop := A.s.Pad x.1 ∧ A.s.Pad x.2

lemma Deep.dom {x : Site} (h : A.Deep x) : x ∈ (FHG.tbox d 1).sites := by
  have := h.1.range; have := h.2.range
  rw [mem_dom]; omega

lemma Deep.shift {x : Site} (h : A.Deep x) (B : Tile e K L) : B.Deep (x + A.shift B) :=
  ⟨h.1.shift _,h.2.shift _⟩

lemma deep {x : Pl d} : x ∈ A.s.sites ↔ A.Deep (unp x) := Axis.site

lemma Deep.site {x : Site} (h : A.Deep x) : tp d x ∈ A.s.sites := by
  rw [deep,unp_tp h.dom]; exact h

lemma Deep.xy {x : Site} (h : A.Deep x) (B : Tile e K L) :
    A.s.xy B.s (tp d x) = tp e (x+A.shift B) := by
  change tp e (unp (tp d x) + A.shift B) = _
  rw [unp_tp h.dom]

lemma unp_map (B : Tile e K L) {x : Pl d} (h : x ∈ A.s.sites) :
    unp (A.s.xy B.s x) = unp x + A.shift B :=
  unp_tp ((deep.1 h).shift B).dom

lemma shift_back (A : Tile d J L) (B : Tile e K L) : B.shift A = - A.shift B :=
  Prod.ext (Axis.off_neg _ _) (Axis.off_neg _ _)

end Tile
#print axioms Tile.Deep.xy
#print axioms Tile.unp_map
end FH.CT
