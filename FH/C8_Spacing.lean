/-
Same-site and plane separation for the new crossings. Only the prescribed face may carry an old action in a contact cell.
-/
import FH.C8_Ready
import FH.SH_BSlots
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

open FH.QG.SH.B (Pick hv_time)
variable {r₀ : Record} {Cm δ : ℝ}

namespace Reads
variable (h : Reads Pal P c Q V k A lam s L)
local notation "Wo" => (cell Q V k u)
include h

variable (hu : u ∈ skin (2^k))
include hu
variable {i j : Entry k (dep P V k) F Fp}

theorem near_plane (i : Entry k (dep P V k) F Fp)
    (ha : a ∈ hv1 Wo (s i,event (stdE Q V Pal i))) (n : ℕ) :
    Pal.gap ≤ |a.t - tplane Wo (dep P V k) n| := by
  obtain ⟨z,e,rfl⟩ := (h.law.hit hu (h.std i)).mp ha
  exact (h.law.slot (h.std i) e).plane n

theorem near_site {b : Action} (hne : i ≠ j)
    (ha : a ∈ hv1 Wo (s i,event (stdE Q V Pal i))) (hb : b ∈ hv1 Wo (s j,event (stdE Q V Pal j)))
    (ex : a.u.x = b.u.x) : Pal.gap ≤ |a.t - b.t| := by
  obtain ⟨z,ei,rfl⟩ := (h.law.hit hu (h.std i)).mp ha
  obtain ⟨z',ej,rfl⟩ := (h.law.hit hu (h.std j)).mp hb
  exact le_of_not_gt fun hg => hne (h.law.collision (h.law.slot (h.std i) ei) (h.law.slot (h.std j) ej)
    ei ej ex hg)

theorem at_contact (ho : ∀ b ∈ old Wo lam, b.f = f) (w : ℝ → Word) :
    SiteGap Pal (layer Wo lam w L) {f} := by
  refine h.play.each _ ?_ ?_ ?_ _
  · exact (List.pairwise_of_forall_mem_list (fun b hb _ _ hn => (hn (mem_singleton.mpr (ho b hb))).elim))
  · exact fun _ _ _ b hb hn => (hn (mem_singleton.mpr (ho b hb))).elim
  · exact fun _ _ hn _ ha _ hb _ _ => h.near_site hu hn ha hb

theorem sep (ho : ∀ b ∈ old Wo lam, b.f = f) (dg : delta V.s ≤ Pal.gap)
    (av : ∀ i, ∀ t ∈ r₀.clock, delta V.s ≤ |s i - t|)
    (ds : ∀ i j, i ≠ j → delta V.s ≤ |s i - s j|) (w : ℝ → Word) :
    SepStd P 6 V r₀ Wo (layer Wo lam w L) {f} := by
  have dr : V.s ^ (-(6:ℝ)) = delta V.s := by
    rw [Real.rpow_neg (by linarith [h.law.vpos]),delta]
    norm_cast
  unfold SepStd
  rw [dr]
  constructor
  · intro b hb hn
    rcases mem_layer.mp hb with hb|hb
    · exact (hn (mem_singleton.mpr (ho b hb))).elim
    obtain ⟨i,hi⟩ := h.play.fresh.mp hb
    exact ⟨by rw [hv_time hi];exact av i,fun n _ => dg.trans (h.near_plane hu i hi n)⟩
  · refine h.play.each _ ?_ ?_ ?_ _
    · exact (List.pairwise_of_forall_mem_list (fun b hb _ _ hn => (hn (mem_singleton.mpr (ho b hb))).elim))
    · exact fun _ _ _ b hb hn => (hn (mem_singleton.mpr (ho b hb))).elim
    · intro i j hn b hb a ha _ _
      rw [hv_time hb,hv_time ha]
      exact ds i j hn

end Reads
end Wall
end FH.C8
#print axioms FH.C8.Wall.Reads.sep
#print axioms FH.C8.Wall.Reads.at_contact

