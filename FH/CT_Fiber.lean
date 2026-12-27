import FH.CT_Moving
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


variable {X : Finset Cell} {S : Finset (RC d J)}

lemma img_sub (B : Tile e K L) (h : S ⊆ A.W) : S.image (A.gate B).phi ⊆ B.W :=
  Finset.image_subset_iff.2 fun _ m => puts B (h m)

lemma img_back (B : Tile e K L) (h : S ⊆ A.W) :
    (S.image (A.gate B).phi).image (B.gate A).phi = S := by
  rw [Finset.image_image]
  exact (Finset.image_congr (g:=id) fun _ m => undo B (mem.1 (h m)).wide).trans Finset.image_id

lemma hull (B : Tile e K L) (h : S ⊆ A.W) :
    hul (S.image (A.gate B).phi) = (hul S).image (A.go B) := by
  refine Finset.Subset.antisymm ?_ (Finset.image_subset_iff.2 fun _ hx => hul_push B h hx)
  intro x hx
  have h' := img_sub B h
  have y := hul_push A h' hx
  rw [img_back B h] at y
  exact Finset.mem_image.2 ⟨_,y,back A (hul_wide h' hx)⟩

lemma Standard.hul_iff (h : A.Standard X) (g : B.Standard X) (s : S ⊆ A.W) :
    hul S = PA.img d J X ↔ hul (S.image (A.gate B).phi) = PA.img e K X := by
  constructor
  · intro p; rw [hull B s,p,h.im g]
  · intro p
    have e := hull A (img_sub B s)
    rwa [img_back B s,p,g.im h] at e

end Tile
#print axioms Tile.Standard.hul_iff
end FH.CT
