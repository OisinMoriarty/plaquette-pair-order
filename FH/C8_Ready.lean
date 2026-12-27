/-
The words and sorted exchanges realize the simultaneous integer and parity tables.
-/
import FH.C8_ByLink
import FH.C8_Clash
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


def anchors (P : Params) (Q V : Box) (k : ℕ) (F : Fin 3 → N3 → ℤ) (u : N3) (f : Face) :=
  anchor P (cell Q V k u) f (F (axis f) (plane u f))

namespace Reads
variable (h : Reads Pal P c Q V k A lam s L)
local notation "Wo" => (cell Q V k u)
include h
local notation "ww" => (words Pal P Q V k F Fp w)
local notation "recW" => (layer (cell Q V k u) lam (words Pal P Q V k F Fp w) L)

theorem moves (hu : u ∈ skin (2^k)) : Moves k u Wo L := by
  intro b hb
  obtain ⟨i,hi⟩ := h.play.fresh.mp hb
  obtain ⟨z,rfl,rfl⟩ := (h.law.hit hu (h.std i)).mp hi
  exact i.1.1.free_side z

theorem halves (hu : u ∈ skin (2^k)) (w : ℝ → Word) :
    WellFormed Wo (layer Wo lam w L) ∧ ∀ a ∈ (layer Wo lam w L).acts, a.kind = .half :=
  h.play.halves (Q:=Q) (fun i => (h.law.crosses (h.std i)).1.1)
    (fun x hx => (h.fixed _ hu x hx).1) w

theorem feet (hu : u ∈ skin (2^k)) : FeetOn Wo recW ∧ ∀ x ∈ (recW).acts, x.f.temporal = false := by
  obtain ⟨hw, hh⟩ := h.halves hu ww
  refine ⟨feetOn_of_wf _ hw ?_, fun x hx => ((hw x hx).2.2.2.1 (hh x hx)).1⟩
  intro x hx
  obtain ⟨hg, ha⟩ := List.mem_filter.1 hx
  have ha' : x.kind = .added := by simpa using ha
  rw [hh _ hg] at ha'
  contradiction

theorem free_port (hu : u ∈ skin (2^k)) (hf : Loose k u f) :
    Port Pal P Wo recW u f (anchor P Wo f (F (axis f) (plane u f))) F Fp := by
  have leaves : ∀ T ∈ tilesAt (dep P V k), T.f = f →
      Leaf Pal P Wo recW (F (axis f) (plane u f)) (Fp (axis f) (plane u f)) T := by
    intro T hT ef
    obtain ⟨i,j,rfl⟩ := dot_cases hT ef
    cases ht : f.temporal
    · exact h.lateral hf ht i j _
    · exact h.law.temporal hf ht i j
  obtain ⟨he, hl⟩ := h.feet hu
  have hs : 0 < (Wo).s := h.law.toFit.tall
  obtain ⟨h1,h2,h3⟩ := for_all (h.law.nq hu).lat hs hl he leaves
  exact ⟨h1,h2,h3⟩


theorem ready (hu : u ∈ skin (2^k)) :
    Ready Pal P Q V k lam ww A F Fp (anchors P Q V k F) u L :=
  ⟨h.moves hu,(h.halves hu ww).1,(h.halves hu ww).2,fun _ hf => h.law.anchors hf,
    fun _ hf => h.free_port hu hf⟩

end Reads
end Wall
end FH.C8
#print axioms FH.C8.Wall.Reads.ready

