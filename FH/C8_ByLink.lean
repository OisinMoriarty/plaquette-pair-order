/-
Flux and parity of the ordinary spatial tiles after sorting the global list.
-/
import FH.C8_Roster
import FH.SH_BLateral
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
open FH.QG.SH.B (InSlot Through event)
variable {i j : Entry k n F Fp} {t' : ℝ} {a : Action} {hk : 5 ≤ k}
open FH.QG.SH.B (Play mem_side tile_side)
variable {s : Entry k (dep P V k) F Fp → ℝ} {lam : Record} {L : List Ev}
    {x : Tag k (dep P V k)} {z : Fin 2}
open FH.QG.SH.B (pos_fh pos_fl port_sums)

theorem view_side (N : ℤ) (π : Bool) (q : Link k) (z : Fin 2) :
    ((portLetters N π true).map (chooseSide z)).Perm
      (portLetters (if pos (q.face z) then N else -N) π (z == 0)) := by
  rcases f2 z with rfl | rfl
  · rw [q.fc0, pos_fh]
    simp [show chooseSide 0 = id from rfl]
  · rw [q.fc1, pos_fl]
    exact swap_port N π true

namespace Reads
variable (h : Reads Pal P c Q V k A lam s L)
local notation "Wo" => (cell Q V k u)
include h
theorem by_link (hu : u = x.1.pt z) (w : ℝ → Word) :
    Leaf Pal P Wo (layer Wo lam w L)
      (F x.1.dim x.1.right) (Fp x.1.dim x.1.right) (faceTile (x.1.face z) x.2) := by
  have e := (h.letters hu w).trans (view_side _ _ x.1 z)
  have ht : (faceTile (x.1.face z) x.2).f.temporal = false := x.1.lateral z
  have hs := port_sums (N := unitsN F x) (p := unitsP Fp x) ht e
  refine ⟨fun _ => ⟨⟨_, _, _, e⟩, fun _ ha => h.schedule hu ha⟩, ?_, ?_, hs.2⟩
  · intro he
    exact (Bool.false_ne_true (ht.symm.trans he)).elim
  · rw [lat_target]
    exact hs.1

theorem lateral (hf : Loose k u f) (ht : f.temporal = false) (i j : Idx (dep P V k)) (w : ℝ → Word) :
    Leaf Pal P Wo (layer Wo lam w L)
      (F (axis f) (plane u f)) (Fp (axis f) (plane u f)) (dotTile f i j) := by
  obtain ⟨q,z,rfl,rfl⟩ := Link.find hf ht
  rw [q.axes z F, q.axes z Fp]
  exact h.by_link (x := (q,i,j)) (z := z) rfl w

end Reads
end Wall
end FH.C8
#print axioms FH.C8.Wall.Reads.lateral
