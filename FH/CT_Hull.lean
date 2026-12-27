import FH.CT_Window
import FH.SY_Conn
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


lemma at_next {V : Axis d L} {j : Fin d} (g : V.Core j.val) :
    V.Pad (tj d (j.val+1)).val := by
  have h := g.adj.range
  rw [Gate.tj_exact (by omega) (by omega)]
  exact g.adj

lemma Base.after {x : Pl d × Fin J} (h : A.Base x) (i : Fin 3) : A.Wide (nxt x i) := by
  unfold nxt; split
  · change A.Wide ((tj d (x.1.1.val+1),tj d x.1.2.val),x.2)
    rw [tj_plain]; exact ⟨at_next h.1,h.2.1.wide,h.2.2.wide⟩
  · split
    · change A.Wide ((tj d x.1.1.val,tj d (x.1.2.val+1)),x.2)
      rw [tj_plain]; exact ⟨h.1.wide,at_next h.2.1,h.2.2.wide⟩
    · exact ⟨h.1.wide,h.2.1.wide,at_next h.2.2⟩

def go (A : Tile d J L) (B : Tile e K L) (x : Pl d × Fin J) : Pl e × Fin K :=
  (A.gate B).nodes.u x

lemma back (B : Tile e K L) {x : Pl d × Fin J} (h : A.Wide x) :
    B.go A (A.go B x) = x := (A.gate B).nodes.vu _ ((wide _ _).2 h)

lemma step (B : Tile e K L) {x : Pl d × Fin J} (h : A.Base x) (i : Fin 3) :
    nxt (A.go B x) i = A.go B (nxt x i) :=
  Gate.next_eq ((wide A B).2 h.wide) ((wide A B).2 (h.after i))

open Classical in
lemma hul_mem {X : Finset (RC d J)} {x : Pl d × Fin J} :
    x ∈ hul X ↔ (x,none) ∈ X ∨ ∃ i, (x,some i) ∈ X ∨ ∃ y, nxt y i = x ∧ (y,some i) ∈ X :=
  ⟨fun h => (Finset.mem_filter.1 h).2,fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩⟩

lemma hul_wide {X : Finset (RC d J)} (h : X ⊆ A.W) {x : Pl d × Fin J} (m : x ∈ hul X) :
    A.Wide x := by
  rcases hul_mem.1 m with m|⟨i,m|⟨y,rfl,hm⟩⟩
  · exact (mem.1 (h m)).wide
  · exact (mem.1 (h m)).wide
  · have u : A.Base y := (mem (x:=(y,some i))).1 (h hm)
    exact Base.after (x:=y) u i

lemma hul_push (B : Tile e K L) {X : Finset (RC d J)} (h : X ⊆ A.W)
    {x : Pl d × Fin J} (m : x ∈ hul X) :
    A.go B x ∈ hul (X.image (A.gate B).phi) := by
  apply hul_mem.2
  rcases hul_mem.1 m with m|⟨i,m|⟨y,rfl,hm⟩⟩
  · exact .inl (Finset.mem_image_of_mem _ m)
  · exact .inr ⟨i,.inl (Finset.mem_image_of_mem _ m)⟩
  · have u : A.Base y := (mem (x:=(y,some i))).1 (h hm)
    exact .inr ⟨i,.inr ⟨A.go B y,step B u i,Finset.mem_image_of_mem _ hm⟩⟩

end Tile
#print axioms Tile.hul_push
end FH.CT
