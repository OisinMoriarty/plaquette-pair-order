import FH.CT_Inner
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

variable {Q Q' : Box}
namespace Inner
variable (h : A.Inner Q)
include h


lemma wide {x : RC d J} (u : x ∈ cls' Q) : A.Wide x.1 := by
  obtain ⟨a,b,c⟩ := (Finset.mem_filter.1 u).2
  exact ⟨h.x.pad (at_pos x).1 a.le,h.y.pad (at_pos x).2.1 b.le,
    h.t.pad (at_pos x).2.2 c.le⟩

lemma broad_diff {x : RC d J} (g : A.Wide x.1) :
    rlc Q d J (pos x) = ((pos x).1 - (center Q).1,
      (pos x).2.1 - (center Q).2.1, (pos x).2.2 - (center Q).2.2) :=
  Prod.ext (h.x.diff (g.1.broad (at_pos x).1)) (Prod.ext
    (h.y.diff (g.2.1.broad (at_pos x).2.1)) (h.t.diff (g.2.2.broad (at_pos x).2.2)))

lemma rel (B : Tile e K L) {x : RC d J} (g : A.Wide x.1) :
    rlc (A.box B Q) e K (pos ((A.gate B).phi x)) = rlc Q d J (pos x) := by
  have m : B.Wide ((A.gate B).phi x).1 :=
    ⟨g.1.fwd _,g.2.1.fwd _,g.2.2.fwd _⟩
  rw [(h.shifted B).broad_diff m,h.broad_diff g,pos_map B g,center_box]
  simp [trans]

lemma depth (B : Tile e K L) {x : RC d J} (g : A.Wide x.1) :
    dep (A.box B Q) ((A.gate B).phi x) = dep Q x := by
  unfold dep
  rw [h.rel B g]; rfl

lemma cls_send (B : Tile e K L) {x : RC d J} (u : x ∈ cls' Q) :
    (A.gate B).phi x ∈ cls' (A.box B Q) := by
  have m := (Finset.mem_filter.1 u).2
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_univ _,?_⟩
  rw [h.rel B (h.wide u)]
  exact m

lemma cls_map (B : Tile e K L) :
    cls' (d:=e) (J:=K) (A.box B Q) = (cls' Q).image (A.gate B).phi := by
  refine Finset.Subset.antisymm ?_ (Finset.image_subset_iff.2 fun _ m => h.cls_send B m)
  intro x hx
  have u := (h.shifted B).cls_send A hx
  rw [box_back] at u
  exact Finset.mem_image.2 ⟨_,u,undo A ((h.shifted B).wide hx)⟩

end Inner
end Tile
#print axioms Tile.Inner.cls_map
#print axioms Tile.Inner.depth
end FH.CT
