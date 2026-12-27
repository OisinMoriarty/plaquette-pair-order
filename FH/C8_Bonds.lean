/-
Each selected crossing legally joins its two shell cells, misses the core, and contributes precisely the two assigned actions.
-/
import FH.C8_Adjacent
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

def ltr (i : Entry k n F Fp) := (signal F Fp i.1).get i.2
def chooseSide (z : Fin 2) (p : Letter × Letter) := if z = 0 then p else p.swap
def stdE (Q V : Box) (Pal : Palette) (i : Entry k n F Fp) : CutEv where
  hor := decide (i.1.1.dir = 0)
  xhi := point (cell Q V k (i.1.1.pt 0)) i.1.1.dir 0 i.1.2.1
  xlo := point (cell Q V k (i.1.1.pt 1)) i.1.1.dir 1 i.1.2.1
  a := (ltr i).1
  a' := (ltr i).2
  b := (ltr i).2
  b' := (ltr i).1
  lo := stdLo Q V Pal i
  len := Pal.len
def sideAct (W : Box) (i : Entry k n F Fp) (z : Fin 2) (t : ℝ) : Action :=
  let x := point W i.1.1.dir z i.1.2.1
  let f := i.1.1.face z
  let p := chooseSide z (ltr i)
  ⟨t, ⟨x, p.1, p.2⟩, f, faceFoot f x t, .half⟩

theorem legal_swap {N : ℤ} {π s : Bool} {l : Letter × Letter} (hl : l ∈ portLetters N π s) :
    ordMove l.1 l.2 l.2 l.1 = true := by
  unfold portLetters at hl
  rcases List.mem_append.1 hl with h | h
  · have := (List.mem_replicate.1 h).2; split_ifs at this <;> rw [this] <;> decide
  · cases π <;> cases s <;> simp at h <;> rcases h with rfl | rfl <;> decide

theorem side_0 (Q V : Box) (Pal : Palette) (i : Entry k n F Fp) (t : ℝ) :
    (stdE Q V Pal i).actHi t = sideAct (cell Q V k (i.1.1.pt 0)) i 0 t := by
  simp [CutEv.actHi, CutEv.fhi, stdE, sideAct, chooseSide, Link.face, QG.Fc]
theorem side_1 (Q V : Box) (Pal : Palette) (i : Entry k n F Fp) (t : ℝ) :
    (stdE Q V Pal i).actLo t = sideAct (cell Q V k (i.1.1.pt 1)) i 1 t := by
  simp [CutEv.actLo, CutEv.flo, stdE, sideAct, chooseSide, Link.face, QG.Fc]

namespace Law
variable (H : Law Pal P c Q V k F A)
local notation "Wo" => (cell Q V k u)
include H
variable {i j : Entry k (dep P V k) F Fp}

theorem through (hi : InSlot Pal (stdLo Q V Pal i) t) :
    Through (boxes Q V k H.big) (some (sk (i.1.1.skn 0))) (some (sk (i.1.1.skn 1))) (stdE Q V Pal i) t := by
  refine ⟨?_,Sites.nbr_point H.toFit _ _,legal_swap (List.get_mem _ i.2),?_,?_,?_,?_⟩
  · exact fun he => i.1.1.neq ((sk_eq _ _).mp (Option.some.inj he))
  · rw [some_sk]; exact H.point_mem (i.1.1.skn 0) _ _ _
  · rw [some_sk]; exact H.point_mem (i.1.1.skn 1) _ _ _
  · rw [some_sk]; exact (H.slot hi (z := 0) rfl).within
  · rw [some_sk]; exact (H.slot hi (z := 1) rfl).within

theorem crosses (hi : InSlot Pal (stdLo Q V Pal i) t) :
    passes univ (boxes Q V k H.big) Q (Sm3 (grid Q V k)) t (event (stdE Q V Pal i)) ∧
      ¬ Kc (coreBox V k H.big) t (event (stdE Q V Pal i)) := by
  have e := H.through hi
  have D := H.toFit.layout.D
  refine ⟨⟨(e.ok D).1,(e.ok D).2,(e.inside D).1,(e.inside D).2,
    Sites.away H.toFit (i.1.1.skn 0) (H.slot hi (z:=0) rfl).within,e.cr D⟩,?_⟩
  apply not_not.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a
  change a ∉ hv1 (boxes Q V k H.big none) (t,event (stdE Q V Pal i))
  intro ha
  simpa using (e.hv_mem D).mp ha

theorem hit (hu : u ∈ skin (2^k)) (hi : InSlot Pal (stdLo Q V Pal i) t) :
    a ∈ hv1 Wo (t,event (stdE Q V Pal i)) ↔ ∃ z, u = i.1.1.pt z ∧ a = sideAct Wo i z t := by
  have he := (H.through hi).hv_mem H.toFit.layout.D (k:=some (sk hu)) (a:=a)
  rw [some_sk,Option.some.injEq,Option.some.injEq,sk_eq,sk_eq,side_0,side_1] at he
  rw [he]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
  · rintro ⟨z, rfl, rfl⟩
    rcases f2 z with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

end Law
end Wall
end FH.C8
#print axioms FH.C8.Wall.Law.hit
#print axioms FH.C8.Wall.Law.crosses
