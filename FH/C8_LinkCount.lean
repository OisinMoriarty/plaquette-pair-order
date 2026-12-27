/-
Bound on the number of free crossings in the entire shell.
-/
import FH.C8_Links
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


def budget (k : ℕ) := 10 * ((2:ℝ)^k)^3
namespace Law
variable (H : Law Pal P c Q V k F A)
local notation "Wo" => (cell Q V k u)
include H
theorem short (x : Tag k (dep P V k)) : (signal F Fp x).length ≤ 5 := by
  have hl := H.lateral (x.1.free_side 0) (x.1.lateral 0) x.2.1 x.2.2
  rw [x.1.axes 0 F] at hl
  have hb : (unitsN F x).natAbs ≤ 3 := by
    rw [← lat_target (cell Q V k (x.1.pt 0)) x 0]; exact hl
  exact (port_len _ _ _).trans (Nat.add_le_add_right hb 2)
theorem slot_index (i : Entry k (dep P V k) F Fp) : 2*i.2.val + i.1.1.dir.val < Pal.N := by
  have := H.short (Fp := Fp) i.1
  have := H.slots
  omega

theorem count : (Fintype.card (Entry k (dep P V k) F Fp) : ℝ) ≤ budget k * V.s^2 := by
  have ht : Fintype.card (Tag k (dep P V k)) ≤ 2 * (2 ^ k)^3 * (2^dep P V k)^2 := by
    simp only [Tag, Pair, Idx, Fintype.card_prod, Fintype.card_fin]
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (count_links k)
  have ne : Fintype.card (Entry k (dep P V k) F Fp) ≤ Fintype.card (Tag k (dep P V k)) * 5 := by
    rw [Fintype.card_sigma]
    exact le_trans (sum_le_sum (g := fun _ => 5) fun x _ =>
      (Fintype.card_fin _).trans_le (H.short x)) (by simp)
  have nh : (Fintype.card (Entry k (dep P V k) F Fp) : ℝ) ≤
      2 * (2 ^ k)^3 * (2^dep P V k)^2 * 5 := by
    exact_mod_cast ne.trans (Nat.mul_le_mul_right _ ht)
  have ns : (2:ℝ)^dep P V k ≤ V.s := H.small_dep.trans_eq H.same
  refine nh.trans ?_
  rw [show 2 * ((2:ℝ) ^ k)^3 * (2^dep P V k)^2 * 5 = budget k * (2^dep P V k)^2 by unfold budget;ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ns 2) (by unfold budget;positivity)

end Law
end Wall
end FH.C8
#print axioms FH.C8.Wall.Law.count
