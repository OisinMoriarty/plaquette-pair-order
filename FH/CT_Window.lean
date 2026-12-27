import FH.CT_Tile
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


def Base (A : Tile d J L) (z : Pl d × Fin J) : Prop :=
  A.s.Core z.1.1.val ∧ A.s.Core z.1.2.val ∧ A.t.Core z.2.val

def Wide (A : Tile d J L) (z : Pl d × Fin J) : Prop :=
  A.s.Pad z.1.1.val ∧ A.s.Pad z.1.2.val ∧ A.t.Pad z.2.val

open Classical in
def W (A : Tile d J L) : Finset (RC d J) := Finset.univ.filter fun c => A.Base c.1

lemma mem {x : RC d J} : x ∈ A.W ↔ A.Base x.1 := by
  classical
  simp [W]

lemma Base.wide {x : Pl d × Fin J} (h : A.Base x) : A.Wide x :=
  ⟨h.1.wide,h.2.1.wide,h.2.2.wide⟩

lemma wide (A : Tile d J L) (B : Tile e K L) {x : Pl d × Fin J} :
    x ∈ (A.gate B).nodes.X ↔ A.Wide x := by
  rw [(A.gate B).mem]
  exact ⟨fun h => ⟨(Axis.site.1 h.1).1,(Axis.site.1 h.1).2,Axis.mem.1 h.2⟩,
    fun h => ⟨Axis.site.2 ⟨h.1,h.2.1⟩,Axis.mem.2 h.2.2⟩⟩

lemma cov (B : Tile e K L) {x : RC d J} (h : x ∈ A.W) : x.1 ∈ (A.gate B).nodes.X :=
  (wide _ _).2 (mem.1 h).wide

lemma puts (B : Tile e K L) {x : RC d J} (h : x ∈ A.W) : (A.gate B).phi x ∈ B.W :=
  mem.2 ⟨(mem.1 h).1.fwd _,(mem.1 h).2.1.fwd _,(mem.1 h).2.2.fwd _⟩

lemma undo (B : Tile e K L) {x : RC d J} (h : A.Wide x.1) :
    (B.gate A).phi ((A.gate B).phi x) = x := by
  rw [← gate_rev]; exact Gate.cell_back ((wide _ _).2 h)

lemma inj (A : Tile d J L) (B : Tile e K L) :
    Set.InjOn (A.gate B).phi A.W :=
  fun _ h _ h' p => (undo B (mem.1 h).wide).symm.trans
    ((congrArg (B.gate A).phi p).trans (undo B (mem.1 h').wide))

lemma img (A : Tile d J L) (B : Tile e K L) : A.W.image (A.gate B).phi = B.W := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 h
    exact puts _ hy
  · intro h
    exact Finset.mem_image.2 ⟨_,puts _ h,undo A (mem.1 h).wide⟩

end Tile
#print axioms Tile.img
end FH.CT
