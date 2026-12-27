/-
Place the virtual cube by a lattice translation and a whole number of time units. Its rounding flags are preserved.
-/
import FH.C8_Surface
import FH.C8_Translate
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
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {z : Site} {j : ℤ} {V' : Box}

def moved (V : Box) (z : Site) (j : ℤ) : Box :=
  {V with x1 := V.x1 + z.1, x2 := V.x2 + z.2, t0 := V.t0 + j}

structure Place (V V' : Box) (z : Site) (j : ℤ) : Prop extends QG.SH.B.Shift V V' z where
  t0 : V'.t0 = V.t0 + j

namespace Place
variable (h : Place V V' z j)
include h
theorem tr : Tr z j V V' := ⟨h.x1,h.x2,h.L1,h.L2,h.t0,h.len⟩

theorem lattice (hv : V.OnLattice) : V'.OnLattice := by
  simp only [Box.OnLattice,h.x1,h.x2,h.ph,h.L1,h.L2,add_sub_right_comm]
  exact ⟨dvd_add hv.1 h.dx,dvd_add hv.2.1 h.dy,hv.2.2⟩

theorem cube (hv : V.IsNearCube 0) : V'.IsNearCube 0 := by
  refine ⟨h.lattice hv.1,?_⟩
  rw [h.L1,h.L2,h.s,h.len];exact hv.2

theorem px (k i : ℕ) : pxv V' k i = pxv V k i + z.1 := by
  unfold pxv QG.SH.B.xp
  rw [h.ph,h.x1,h.L1,add_right_comm V.x1 z.1,QG.SH.B.xp_shift _ _ h.dx]

theorem py (k i : ℕ) : pyv V' k i = pyv V k i + z.2 := by
  unfold pyv QG.SH.B.yp
  rw [h.ph,h.x2,h.L2,add_right_comm V.x2 z.2,QG.SH.B.xp_shift _ _ h.dy]

theorem pt (k i : ℕ) : tplane V' k i = tplane V k i + j := by
  unfold tplane; rw [h.t0,h.len]; ring

theorem core (hk : 5 ≤ k) : Place (coreBox V k hk) (coreBox V' k hk) z j := by
  refine ⟨⟨h.px _ _,h.py _ _,?_,?_,?_,?_,h.ph,h.dx,h.dy⟩,h.pt _ _⟩
  · change (pxv V' k (2^k-2) - pxv V' k 2).toNat = (pxv V k (2^k-2) - pxv V k 2).toNat
    rw [h.px,h.px,add_sub_add_right_eq_sub]
  · change (pyv V' k (2^k-2) - pyv V' k 2).toNat = (pyv V k (2^k-2) - pyv V k 2).toNat
    rw [h.py,h.py,add_sub_add_right_eq_sub]
  · simp only [coreBox,h.s]
  · simp only [coreBox,h.len]

theorem sub (k a b t : ℕ) : Place (subBox V k a b t) (subBox V' k a b t) z j := by
  refine ⟨⟨h.px _ _,h.py _ _,?_,?_,?_,?_,h.ph,h.dx,h.dy⟩,h.pt _ _⟩
  · change (pxv V' k (a+1) - pxv V' k a).toNat = (pxv V k (a+1) - pxv V k a).toNat
    rw [h.px,h.px,add_sub_add_right_eq_sub]
  · change (pyv V' k (b+1) - pyv V' k b).toNat = (pyv V k (b+1) - pyv V k b).toNat
    rw [h.py,h.py,add_sub_add_right_eq_sub]
  · simp only [subBox,h.s]
  · simp only [subBox,h.len]

theorem vol : V'.vol = V.vol := by rw [Box.vol,h.L1,h.L2,h.len,Box.vol]
end Place
end FH.C8
#print axioms FH.C8.Place.core
