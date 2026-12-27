import FH.CT_Distance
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


lemma same_band {C : Axis d L} {x t : ℝ} (h : C.Band x) (p : C.Band t) :
    |x-t| ≤ L+1 := by
  unfold Axis.Band at h p
  rw [abs_le]; constructor <;> linarith

lemma small_dist {p q : Point} (h : A.Inside p) (g : A.Inside q) :
    dP d J p q ≤ L+1 := by
  have h₁ : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have h₂ : (0:ℝ) < J := by exact_mod_cast NeZero.pos J
  refine max_le ((cdf_le h₁ _).trans (same_band h.1 g.1))
    (max_le ((cdf_le h₁ _).trans (same_band h.2.1 g.2.1))
      ((cdf_le h₂ _).trans (same_band h.2.2 g.2.2)))

lemma origin (C : Axis d L) : ((tj d C.o).val:ℤ) = C.o := project (U:=C) (x:=C.o) (by
  unfold Axis.Core; omega)

lemma rim (C : Axis d L) : ((tj d (C.o+L+1)).val:ℤ) = C.o+L+1 := by
  have := C.lo; have := C.hi; have := C.big
  exact Gate.tj_exact (by omega) (by omega)

lemma outside (A : Tile d J L) : ∃ x : RC d J, x ∉ A.W ∧ A.Inside (pos x) := by
  let x : RC d J := (((tj d (A.s.o+L+1),tj d A.s.o),tj J A.t.o),none)
  refine ⟨x,?_,?_⟩
  · intro m
    have b : A.s.Core ((tj d (A.s.o+L+1)).val:ℤ) := (mem.1 m).1
    rw [rim] at b; unfold Axis.Core at b; omega
  · have a : ((tj d (A.s.o+L+1)).val:ℝ) = (A.s.o:ℝ)+L+1 := by exact_mod_cast rim A.s
    have b : ((tj d A.s.o).val:ℝ) = A.s.o := by exact_mod_cast origin A.s
    have c : ((tj J A.t.o).val:ℝ) = A.t.o := by exact_mod_cast origin A.t
    have := A.t.bounds
    simp only [Inside,Axis.Band,pos,x,a,b,c,reduceCtorEq,if_false]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma ball_lim {p : Point} {r : ℝ} (h : A.Inside p) (q : Bl p r ⊆ A.W) :
    r+1/2 < L+1 := by
  obtain ⟨x,hx,m⟩ := A.outside
  by_contra! u
  exact hx (q (Finset.mem_filter.2 ⟨Finset.mem_univ _,(small_dist m h).trans u⟩))

end Tile
#print axioms Tile.ball_lim
end FH.CT
