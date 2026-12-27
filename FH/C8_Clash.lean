/-
Two crossings closer than the palette gap at the same site have the same link, elementary tile, and index.
-/
import FH.C8_Bonds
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

theorem entry_eq (e : i.1 = j.1) (ek : i.2.val = j.2.val) : i = j := by
  rcases i with ⟨i, k⟩
  rcases j with ⟨j, l⟩
  change i = j at e
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext ek)

namespace Law
variable (H : Law Pal P c Q V k F A)
local notation "Wo" => (cell Q V k u)
include H
variable {i j : Entry k (dep P V k) F Fp}
theorem collision (hi : SlotAt Pal Wo i t) (hj : SlotAt Pal Wo j t')
    {z z' : Fin 2} (ei : u = i.1.1.pt z) (ej : u = j.1.1.pt z')
    (ex : point Wo i.1.1.dir z i.1.2.1 = point Wo j.1.1.dir z' j.1.2.1)
    (hg : |t - t'| < Pal.gap) : i = j := by
  obtain ⟨et, ed, ek⟩ := hi.clash hj hg
  rw [ed] at ex
  have hu : u ∈ skin (2^k) := ei.symm ▸ i.1.1.skn z
  have ez := H.point_inj hu _ _ _ _ _ ex
  subst z'
  have ef : i.1.1.face z = j.1.1.face z := congrArg (fun δ => QG.Fc δ z) ed
  have el := (Link.loc (ei.symm.trans ej) ef).1
  have h1 := H.point_region hu i.1.1.dir z i.1.2 hi.iv
  have h2 := H.point_region hu j.1.1.dir z j.1.2
    (show t ∈ ivlt Wo (dep P V k) j.1.2.2 by rw [← et]; exact hi.iv)
  rw [ed, ex] at h1
  exact entry_eq (Prod.ext el (dot_uniq (H.nq hu).lat h1 h2)) ek


end Law
end Wall
end FH.C8
#print axioms FH.C8.Wall.Law.collision
