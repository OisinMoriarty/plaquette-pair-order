/-
The same deterministic word on both sides of each free time plane.
-/
import FH.C8_Columns
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
namespace Wall
open Finset Classical
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile
  old layer Good amount mem_layer mem_old diff plane side Port xp yp tile_box tile_card
  oriented paint child paint_children child_bounds valAt val_root val_children actual_flux add_down)
variable {Q V W : Box} {k m n b : ℕ} {P : Params} {c : DConst} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u y : N3} {f : Face}
    {p : ZMod 2} {N : ℤ} {l r : Record} {x : Site} {t : ℝ} {T : Tile} {E : List Ev}
    {w : ℝ → Word}
variable {hk : 5 ≤ k} {lam : Record} {d : CoreDatum}
open FH.QG.SH.B (faceWord)

namespace Sites
variable (g : Fit c Q V k)
local notation "C" => (coreBox V k hk)
local notation "Wo" => (cell Q V k u)
include g

local notation "ww" => (words Pal P Q V k F Fp w)

theorem internal (h : Occurs Q V k x t u) : Q.t0 < t ∧ t < Q.t1 := by
  obtain ⟨hp,_,hz⟩ := (free_iff _ _ _).mp h.1
  have h' := (mem_skin.mp hz).1 2
  rw [h.2.2,← g.Z0,← g.ZN]
  exact ⟨g.t_strict hp h'.le,g.t_strict h' le_rfl⟩

theorem fixed (hw : Ends Q C lam d w) : Ends Q C lam d ww := by
  constructor
  · intro x hx
    rw [words,dif_neg];exact hw.w0 x hx
    rintro ⟨_,h⟩;exact lt_irrefl _ (internal g h).1
  · intro x hx
    rw [words,dif_neg];exact hw.w1 x hx
    rintro ⟨_,h⟩;exact lt_irrefl _ (internal g h).2
  · intro x hx
    rw [words,dif_neg];exact hw.lo x hx
    rintro ⟨_,h⟩;exact (inner_free (hk:=hk) g h hx).1 rfl
  · intro x hx
    rw [words,dif_neg];exact hw.hi x hx
    rintro ⟨_,h⟩;exact (inner_free (hk:=hk) g h hx).2 rfl

theorem at_free (h : Occurs Q V k x t u) :
    ww t x = seamWord Pal P (dep P V k) Wo (F 2 u) (Fp 2 u) x := by
  have ex : ∃ i, Occurs Q V k x t i := ⟨u,h⟩
  rw [words,dif_pos ex,column g (Classical.choose_spec ex) h]


end Sites
namespace Law
variable (H : Law Pal P c Q V k F A)
local notation "Wo" => (cell Q V k u)
include H

local notation "ww" => (words Pal P Q V k F Fp w)
theorem words_tem (hf : Loose k u f) (ht : f.temporal = true) (i j : Idx (dep P V k))
    (hx : x ∈ (dotTile f i j).sites Wo) :
    faceWord Wo ww f x = tw Pal P Wo (F (axis f) (plane u f)) (Fp (axis f) (plane u f)) (dotTile f i j) x := by
  have hu := loose_mem hf
  cases f <;> simp [Face.temporal] at ht
  · have hp : Occurs Q V k x (Wo).t0 u := ⟨hf,(mem_filter.1 hx).1,(c0 Q V k u).2.2⟩
    rw [faceWord,if_pos rfl,Sites.at_free H.toFit hp]
    exact seam_at (H.nq hu).lat (i,j) hx
  · have hp : Occurs Q V k x (Wo).t1 (QF.nx 2 u) := by
      refine ⟨hf,(mem_filter.1 hx).1,?_⟩
      rw [nx_s]; exact (H.toFit.ends (mem_skin.mp hu).1).2.2.2
    rw [faceWord, if_neg (by decide),Sites.at_free H.toFit hp]
    exact seam_at (H.nq ((free_iff _ _ _).mp hp.1).2.2).lat (i,j) hx

theorem temporal (hf : Loose k u f) (ht : f.temporal = true) (i j : Idx (dep P V k)) :
    Leaf Pal P Wo (layer Wo r ww E) (F (axis f) (plane u f)) (Fp (axis f) (plane u f)) (dotTile f i j) :=
  H.leaf_tem ht hf i j _ fun _ hx => H.words_tem hf ht i j hx

end Law
end Wall
end FH.C8
#print axioms FH.C8.Wall.Sites.fixed
#print axioms FH.C8.Wall.Law.temporal
