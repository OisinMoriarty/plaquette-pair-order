import FH.CT_Fit
import FH.CT_Hull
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


variable {X : Finset Cell}

lemma Standard.deltas (h : A.Standard X) (g : B.Standard X) :
    (sA d X).1 + A.s.off B.s = (sA e X).1 ∧
    (sA d X).2 + A.s.off B.s = (sA e X).2 ∧
    sT J X + A.t.off B.t = sT K X := by
  simp only [sA,sT,Axis.off,h.sx,g.sx,h.tm,g.tm]; omega

def pt (d J : ℕ) (X : Finset Cell) (x : Cell) : Cell :=
  ((x.1.1+(sA d X).1,x.1.2+(sA d X).2),x.2+sT J X)

lemma Standard.projected (h : A.Standard X) (g : B.Standard X)
    {x : Cell} (hx : x ∈ X) :
    A.go B (prj (pt d J X x)) = prj (pt e K X x) := by
  have h₀ : pt d J X x ∈ CN.Sc d J X := Finset.mem_image_of_mem _ hx
  obtain ⟨p,q,r⟩ := h.coords h₀
  let y := pt d J X x
  let z := pt e K X x
  change ( (tj e (((tj d y.1.1).val:ℤ)+A.s.off B.s),
    tj e (((tj d y.1.2).val:ℤ)+A.s.off B.s)),
    tj K (((tj J y.2).val:ℤ)+A.t.off B.t)) =
    ((tj e z.1.1,tj e z.1.2),tj K z.2)
  rw [project p,project q,project r]
  simp only [z,pt,add_assoc,(h.deltas g).1,(h.deltas g).2.1,(h.deltas g).2.2]

lemma Standard.im (h : A.Standard X) (g : B.Standard X) :
    (PA.img d J X).image (A.go B) = PA.img e K X := by
  unfold PA.img shiftCells
  rw [Finset.image_image,Finset.image_image,Finset.image_image]
  exact Finset.image_congr fun _ hx => h.projected g hx

end Tile
#print axioms Tile.Standard.im
end FH.CT
