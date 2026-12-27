/-
A slot indexed by direction and exchange number is shared by both cells of the link.
-/
import FH.C8_LinkCount
import FH.C8_Points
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

def serial (i : Entry k n F Fp) := 2*i.2.val + i.1.1.dir.val
def stdLo (Q V : Box) (Pal : Palette) (i : Entry k n F Fp) :=
  tplane (cell Q V k i.1.1.left) (n) i.1.2.2 + Pal.lo (serial i)

structure SlotAt (Pal : Palette) (W : Box) (i : Entry k n F Fp) (t : ℝ) : Prop where
  num : serial i < Pal.N
  fit : Pal.lo Pal.N ≤ W.len / 2^n
  ok : InSlot Pal (tplane W (n) i.1.2.2 + Pal.lo (serial i)) t

namespace SlotAt
variable (h : SlotAt Pal W i t)
include h

theorem mid : tplane W (n) i.1.2.2 + Pal.gap ≤ t ∧
    t + Pal.gap ≤ tplane W (n) (i.1.2.2+1) := by
  constructor
  · exact (add_le_add_left (lo_ge Pal _) _).trans h.ok.1
  · refine le_trans ?_ (tplane_lt W _ (Nat.lt_succ_self i.1.2.2.val))
    linarith only [h.ok.2, h.fit, lo_mono Pal h.num]

theorem iv : t ∈ ivlt W (n) i.1.2.2 :=
  ⟨by linarith only [h.mid.1, Pal.hgap], by linarith only [h.mid.2, Pal.hgap]⟩

theorem within : W.t0 < t ∧ t < W.t1 := by
  have a := tplane_le W (n) (Nat.zero_le i.1.2.2.val)
  have b := tplane_le W (n) (show i.1.2.2.val+1 ≤ 2^n from i.1.2.2.isLt)
  rw [(halving_t _).zero] at a
  rw [(halving_t _).last] at b
  have a' : W.t0 ≤ tplane W (n) i.1.2.2 := by simpa [tplane] using a
  have b' : tplane W (n) (i.1.2.2+1) ≤ W.t1 := by simpa [tplane, Box.t1] using b
  constructor <;> linarith only [h.mid.1, h.mid.2, Pal.hgap, a', b']

theorem plane (k : ℕ) : Pal.gap ≤ |t - tplane W (n) k| := by
  rcases le_or_gt k i.1.2.2.val with hk | hk
  · refine le_trans ?_ (le_abs_self _)
    linarith only [h.mid.1, tplane_le W (n) hk]
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith only [h.mid.2, tplane_le W (n) (show i.1.2.2.val+1 ≤ k from hk)]

theorem clash (h' : SlotAt Pal W j t') (hs : |t - t'| < Pal.gap) :
    i.1.2.2 = j.1.2.2 ∧ i.1.1.dir = j.1.1.dir ∧ i.2.val = j.2.val := by
  rw [abs_lt] at hs
  have he : i.1.2.2 = j.1.2.2 := by
    rcases lt_trichotomy i.1.2.2.val j.1.2.2.val with a | a | a
    · have g := tplane_le W (n) (show i.1.2.2.val+1 ≤ j.1.2.2.val from a)
      linarith only [hs.1, h.mid.2, h'.mid.1, Pal.hgap, g]
    · exact Fin.ext a
    · have g := tplane_le W (n) (show j.1.2.2.val+1 ≤ i.1.2.2.val from a)
      linarith only [hs.2, h.mid.1, h'.mid.2, Pal.hgap, g]
  have ek : serial i = serial j := by
    have e := h.ok
    rw [he] at e
    rcases lt_trichotomy (serial i) (serial j) with a | a | a
    · linarith only [hs.1, e.2, h'.ok.1, lo_mono Pal a]
    · exact a
    · linarith only [hs.2, e.1, h'.ok.2, lo_mono Pal a]
  unfold serial at ek
  exact ⟨he, Fin.ext (by omega), by omega⟩

end SlotAt


namespace Law
variable (H : Law Pal P c Q V k F A)
local notation "Wo" => (cell Q V k u)
include H

theorem capacity (hu : u ∈ skin (2^k)) : Pal.lo Pal.N ≤ (Wo).len / 2 ^ dep P V k := by
  have h := H.nq hu
  have r : unit P V k - 1 ≤ (Wo).len / 2 ^ dep P V k := by
    rw [h.er,div_sub_one (by positivity : (2:ℝ)^dep P V k ≠ 0)]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h.len).1,h.kJ]) (by positivity)
  exact H.fit.trans (by linarith [H.b8,H.unit_bound.1])

theorem slot {i : Entry k (dep P V k) F Fp} (hi : InSlot Pal (stdLo Q V Pal i) t)
    {z : Fin 2} (hu : u = i.1.1.pt z) : SlotAt Pal Wo i t := by
  subst u
  refine ⟨H.slot_index i,H.capacity (i.1.1.skn z),?_⟩
  simp only [stdLo,tplane,cell,Gd.bx,Link.pt_t] at hi ⊢
  exact hi

end Law
end Wall
end FH.C8
#print axioms FH.C8.Wall.SlotAt.clash
#print axioms FH.C8.Wall.Law.slot
