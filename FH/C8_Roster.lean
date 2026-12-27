/-
Reading back the free moves after sorting the times gives the assigned list on each elementary tile up to permutation.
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
open FH.QG.SH.B (Play mem_side tile_side)
variable {s : Entry k (dep P V k) F Fp → ℝ} {lam : Record} {L : List Ev}
    {x : Tag k (dep P V k)} {z : Fin 2}


def act (W : Box) (s : Entry k n F Fp → ℝ) (z : Fin 2) (i : Entry k n F Fp) :=
  sideAct W i z (s i)

structure Reads (Pal : Palette) (P : Params) (c : DConst) (Q V : Box) (k : ℕ)
    (A : ℝ) (lam : Record)
    (s : Entry k (dep P V k) F Fp → ℝ) (L : List Ev) : Prop where
  law : Law Pal P c Q V k F A
  fixed : ∀ u ∈ skin (2^k), ∀ a ∈ old (cell Q V k u) lam, Good (cell Q V k u) a ∧ ¬ Loose k u a.f
  std : ∀ i, InSlot Pal (stdLo Q V Pal i) (s i)
  play : Play (stdE Q V Pal) s L
  inj : Function.Injective s

namespace Reads
variable (h : Reads Pal P c Q V k A lam s L)
local notation "Wo" => (cell Q V k u)
include h

theorem no_old (hu : u = x.1.pt z) (ha : a ∈ old Wo lam) : a.f ≠ x.1.face z := by
  subst u
  intro e
  exact (h.fixed _ (x.1.skn z) a ha).2 (e.symm ▸ x.1.free_side z)

theorem by_face (hu : u = x.1.pt z) :
    a ∈ side (layer Wo lam w L) (x.1.face z) ↔
      ∃ i : Entry k (dep P V k) F Fp, i.1.1 = x.1 ∧ a = act Wo s z i := by
  rw [mem_side, mem_layer, h.play.fresh]
  constructor
  · rintro ⟨ha | ⟨i, ha⟩, ef⟩
    · exact (h.no_old hu ha ef).elim
    · obtain ⟨z', e, rfl⟩ := (h.law.hit (hu.symm ▸ x.1.skn z) (h.std i)).1 ha
      obtain ⟨el, rfl⟩ := Link.loc (e.symm.trans hu) ef
      exact ⟨i, el, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨Or.inr ⟨i, (h.law.hit (hu.symm ▸ x.1.skn z) (h.std i)).2 ⟨z, ?_, rfl⟩⟩, ?_⟩
    · rw [hi]; exact hu
    · change i.1.1.face z = x.1.face z
      rw [hi]

theorem tile (hu : u = x.1.pt z) :
    a ∈ onTile Wo (layer Wo lam w L) (faceTile (x.1.face z) x.2) ↔
      ∃ k : Fin (signal F Fp x).length, act Wo s z ⟨x,k⟩ = a := by
  rw [tile_side, List.mem_filter, decide_eq_true_eq]
  change (a ∈ side _ (x.1.face z) ∧ _) ↔ _
  rw [h.by_face hu]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, ht⟩
    have eu : u = i.1.1.pt z := by rw [hi]; exact hu
    have el : i.1.1.face z = x.1.face z := by rw [hi]
    rw [← el] at ht
    have hy := h.law.point_region (hu.symm ▸ x.1.skn z) i.1.1.dir z i.1.2 (h.law.slot (h.std i) eu).iv
    have ep : i.1 = x := Prod.ext hi (dot_uniq (h.law.nq (hu.symm ▸ x.1.skn z)).lat hy ht)
    rcases i with ⟨y,k⟩
    change y = x at ep
    subst y
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨⟨x,k⟩, rfl, rfl⟩, h.law.point_region (hu.symm ▸ x.1.skn z) x.1.dir z x.2 (h.law.slot (h.std ⟨x,k⟩) hu).iv⟩

theorem perm (hu : u = x.1.pt z) (w : ℝ → Word) :
    (onTile Wo (layer Wo lam w L) (faceTile (x.1.face z) x.2)).Perm
      (List.ofFn fun k : Fin (signal F Fp x).length => act Wo s z ⟨x,k⟩) := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 (fun a => by rw [List.mem_ofFn]; exact h.tile hu)
  · rw [tile_side]
    exact (h.play.side_nd _ w fun _ ha => h.no_old hu ha).filter _
  · refine List.nodup_ofFn.2 (fun k l he => ?_)
    have e := h.inj (congrArg Action.t he)
    exact eq_of_heq (Sigma.mk.inj_iff.1 e).2

theorem letters (hu : u = x.1.pt z) (w : ℝ → Word) :
    ((onTile Wo (layer Wo lam w L) (faceTile (x.1.face z) x.2)).map fun a => (a.u.a, a.u.a')).Perm
      ((signal F Fp x).map (chooseSide z)) := by
  have e := (h.perm hu w).map fun a => (a.u.a, a.u.a')
  rw [List.map_ofFn] at e
  conv_rhs => rw [← List.ofFn_get (signal F Fp x), List.map_ofFn]
  exact e

theorem schedule (hu : u = x.1.pt z)
    (ha : a ∈ onTile Wo (layer Wo lam w L) (faceTile (x.1.face z) x.2)) :
    ∃ v < Pal.N, tplane Wo (dep P V k) x.2.2 + Pal.lo v ≤ a.t ∧
      a.t ≤ tplane Wo (dep P V k) x.2.2 + Pal.lo v + Pal.len := by
  obtain ⟨k, rfl⟩ := (h.tile hu).1 ha
  have hs := h.law.slot (h.std ⟨x,k⟩) hu
  exact ⟨_, hs.num, hs.ok⟩

end Reads
end Wall
end FH.C8
#print axioms FH.C8.Wall.Reads.letters
#print axioms FH.C8.Wall.Reads.schedule

