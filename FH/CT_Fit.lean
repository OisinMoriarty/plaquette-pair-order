import FH.CT_Window
import FH.CN_Can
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


/-- Normalized lattice coordinates in the same central interval for every period. -/
structure Standard (A : Tile d J L) (X : Finset Cell) : Prop where
  sx : A.s.o = 2*((d:ℤ)/8)
  tm : A.t.o = (J:ℤ)/4
  size : FH.cdiam X+2 ≤ L

variable {X : Finset Cell}

lemma Standard.coords (h : A.Standard X) {x : Cell} (m : x ∈ CN.Sc d J X) :
    A.s.Core x.1.1 ∧ A.s.Core x.1.2 ∧ A.t.Core x.2 := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 m
  have ne : X.Nonempty := ⟨_,hz⟩
  obtain ⟨⟨p,hp,ep⟩,lp⟩ := CN.lo_at ne fun z => z.1.1
  obtain ⟨⟨q,hq,eq⟩,lq⟩ := CN.lo_at ne fun z => z.1.2
  obtain ⟨⟨r,hr,er⟩,lr⟩ := CN.lo_at ne fun z => z.2
  have c₁ := abs_le.1 (CN.crd hz hp).1
  have c₂ := abs_le.1 (CN.crd hz hq).2.1
  have c₃ := abs_le.1 (CN.crd hz hr).2.2
  have l₁ := lp z hz; have l₂ := lq z hz; have l₃ := lr z hz
  have hl := h.size
  simp only [Axis.Core,h.sx,h.tm,sA,sT] at *
  omega

lemma project {U : Axis d L} {x : ℤ} (h : U.Core x) : ((tj d x).val : ℤ) = x := by
  have := h.wide.range
  exact Gate.tj_exact (by omega) (by omega)

lemma Standard.base (h : A.Standard X) {z : Pl d × Fin J} (m : z ∈ PA.img d J X) :
    A.Base z := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 m
  obtain ⟨x,y,t⟩ := h.coords hz
  change A.Base ((tj d z.1.1,tj d z.1.2),tj J z.2)
  simp only [Base,project x,project y,project t]
  exact ⟨x,y,t⟩

lemma Standard.contain (h : A.Standard X) {S : Finset (RC d J)}
    (m : hul S = PA.img d J X) : S ⊆ A.W :=
  fun _ g => mem.2 (h.base (m ▸ SY.hul_self g))

end Tile
#print axioms Tile.Standard.contain
end FH.CT
