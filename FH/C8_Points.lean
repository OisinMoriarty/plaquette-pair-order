/-
Free moves occur one site into the elementary tangential interval, in both directions.
-/
import FH.C8_Links
import FH.SH_BPoint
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
open FH.QG.SH.B (middle)
def midX (W : Box) (i : Idx n) := xp W (n) i + 1
def midY (W : Box) (i : Idx n) := yp W (n) i + 1
def point (W : Box) (δ z : Fin 2) (i : Idx n) : Site :=
  if δ = 0 then (if z = 0 then W.x1 + W.L1 - 1 else W.x1, midY W i)
  else (midX W i, if z = 0 then W.x2 + W.L2 - 1 else W.x2)

namespace Law
variable (H : Law Pal P c Q V k F A)
local notation "Wo" => (cell Q V k u)
include H

variable (hu : u ∈ skin (2^k))
include hu
theorem point_x (i : Idx (dep P V k)) :
    ((Wo).x1 < midX Wo i ∧ midX Wo i < (Wo).x1 + (Wo).L1 - 1) ∧
    (midX Wo i : ℝ) ∈ ivl1 Wo (dep P V k) i := by
  have e := middle (p := xp Wo) (halving1 (H.nq hu).lat .tlo) i.isLt (H.gap1 hu i)
  exact ⟨by simpa [midX, xp, xplane] using e.1, e.2⟩
theorem point_y (i : Idx (dep P V k)) :
    ((Wo).x2 < midY Wo i ∧ midY Wo i < (Wo).x2 + (Wo).L2 - 1) ∧
    (midY Wo i : ℝ) ∈ ivl2 Wo (dep P V k) i := by
  have e := middle (p := yp Wo) (halving2 (H.nq hu).lat .tlo) i.isLt (H.gap2 hu i)
  exact ⟨by simpa [midY, yp, xplane] using e.1, e.2⟩

theorem point_mem (δ z : Fin 2) (i : Idx (dep P V k)) : point Wo δ z i ∈ (Wo).sites := by
  have hx := (H.point_x hu i).1
  have hy := (H.point_y hu i).1
  rw [mem_s]
  unfold point
  split_ifs <;> simp only <;> omega

theorem point_region (δ z : Fin 2) (q : Pair (dep P V k)) (ht : t ∈ ivlt Wo (dep P V k) q.2) :
    faceFoot (QG.Fc δ z) (point Wo δ z q.1) t ∈ (faceTile (QG.Fc δ z) q).region Wo := by
  rcases f2 δ with rfl | rfl <;> rcases f2 z with rfl | rfl
  · exact ⟨(H.point_y hu q.1).2, ht⟩
  · exact ⟨(H.point_y hu q.1).2, ht⟩
  · exact ⟨(H.point_x hu q.1).2, ht⟩
  · exact ⟨(H.point_x hu q.1).2, ht⟩

theorem point_inj (δ z z' : Fin 2) (i j : Idx (dep P V k))
    (he : point Wo δ z i = point Wo δ z' j) : z = z' := by
  have hx := (H.point_x hu i).1
  have hy := (H.point_y hu i).1
  rcases f2 z with rfl | rfl <;> rcases f2 z' with rfl | rfl <;> first | rfl |
    (rcases f2 δ with rfl | rfl <;> simp [point] at he <;> omega)
end Law
end Wall
end FH.C8
#print axioms FH.C8.Wall.Law.point_inj
