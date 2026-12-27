/-
  One time slot per exchange and direction in each elementary
  interval. The palette gaps separate the planes including the ends.
-/
import FH.SH_BPoint
noncomputable section
namespace FH.QG.SH.B
open FH FH.QF FH.Fin FH.HX.Cu Finset Classical
variable {Q W : Box} {m b : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A t t' : ℝ} {u : N3}
    {d : Frame Q m b r} {i j : Entry b P m F Fp}

def serial (i : Entry b P m F Fp) := 2*i.2.val + i.1.1.dir.val
def stdLo (d : Frame Q m b r) (Pal : Palette) (i : Entry b P m F Fp) :=
  tplane (cell Q m d.hm r.y i.1.1.left) (dep P m) i.1.2.2 + Pal.lo (serial i)

structure SlotAt (Pal : Palette) (W : Box) (i : Entry b P m F Fp) (t : ℝ) : Prop where
  num : serial i < Pal.N
  fit : Pal.lo Pal.N ≤ W.len / 2^dep P m
  ok : InSlot Pal (tplane W (dep P m) i.1.2.2 + Pal.lo (serial i)) t

namespace SlotAt
variable (h : SlotAt Pal W i t)
include h

theorem mid : tplane W (dep P m) i.1.2.2 + Pal.gap ≤ t ∧
    t + Pal.gap ≤ tplane W (dep P m) (i.1.2.2+1) := by
  constructor
  · exact (add_le_add_left (lo_ge Pal _) _).trans h.ok.1
  · refine le_trans ?_ (tplane_lt W _ (Nat.lt_succ_self i.1.2.2.val))
    linarith only [h.ok.2, h.fit, lo_mono Pal h.num]

theorem iv : t ∈ ivlt W (dep P m) i.1.2.2 :=
  ⟨by linarith only [h.mid.1, Pal.hgap], by linarith only [h.mid.2, Pal.hgap]⟩

theorem within : W.t0 < t ∧ t < W.t1 := by
  have a := tplane_le W (dep P m) (Nat.zero_le i.1.2.2.val)
  have b := tplane_le W (dep P m) (show i.1.2.2.val+1 ≤ 2^dep P m from i.1.2.2.isLt)
  rw [(halving_t _).zero] at a
  rw [(halving_t _).last] at b
  have a' : W.t0 ≤ tplane W (dep P m) i.1.2.2 := by simpa [tplane] using a
  have b' : tplane W (dep P m) (i.1.2.2+1) ≤ W.t1 := by simpa [tplane, Box.t1] using b
  constructor <;> linarith only [h.mid.1, h.mid.2, Pal.hgap, a', b']

theorem plane (k : ℕ) : Pal.gap ≤ |t - tplane W (dep P m) k| := by
  rcases le_or_gt k i.1.2.2.val with hk | hk
  · refine le_trans ?_ (le_abs_self _)
    linarith only [h.mid.1, tplane_le W (dep P m) hk]
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith only [h.mid.2, tplane_le W (dep P m) (show i.1.2.2.val+1 ≤ k from hk)]

theorem clash (h' : SlotAt Pal W j t') (hs : |t - t'| < Pal.gap) :
    i.1.2.2 = j.1.2.2 ∧ i.1.1.dir = j.1.1.dir ∧ i.2.val = j.2.val := by
  rw [abs_lt] at hs
  have he : i.1.2.2 = j.1.2.2 := by
    rcases lt_trichotomy i.1.2.2.val j.1.2.2.val with a | a | a
    · have g := tplane_le W (dep P m) (show i.1.2.2.val+1 ≤ j.1.2.2.val from a)
      linarith only [hs.1, h.mid.2, h'.mid.1, Pal.hgap, g]
    · exact Fin.ext a
    · have g := tplane_le W (dep P m) (show j.1.2.2.val+1 ≤ i.1.2.2.val from a)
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

theorem Law.slot (h : Law d Pal P F A) (hi : InSlot Pal (stdLo d Pal i) t)
    {z : Fin 2} (hu : u = i.1.1.pt z) : SlotAt Pal (cell Q m d.hm r.y u) i t := by
  refine ⟨h.slots i, ?_, ?_⟩
  · exact h.fit.trans (show (P.B : ℝ) / 2 ≤ (m : ℝ) / 2 ^ dep P m by linarith [h.bounds.1])
  · subst u
    simp only [tplane, cell, Link.pt_t]
    exact hi

#print axioms SlotAt.clash
#print axioms Law.slot
end FH.QG.SH.B
