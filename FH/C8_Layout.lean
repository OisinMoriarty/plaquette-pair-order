/-
The fitted mesh covers the outer box, with the whole core as one piece. The physical shell volume is the exact difference of volumes.
-/
import FH.C8_Grid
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
variable {hk : 5 ≤ k}

abbrev Jx (k : ℕ) := Index (2 ^ k)
def boxes (Q V : Box) (k : ℕ) (hk : 5 ≤ k) : Option (Jx k) → Box
  | none => coreBox V k hk
  | some i => cell Q V k (ix _ i)
def scales (V : Box) (k : ℕ) (hk : 5 ≤ k) : Option (Jx k) → ℝ
  | none => (coreBox V k hk).s
  | some _ => size V k

theorem box_core (Q V : Box) (k : ℕ) (hk : 5 ≤ k) :
    (grid Q V k).bx V.ph (coreBox V k hk).s (start (2^k) none) (stop (2^k) none) =
      coreBox V k hk := by
  have hn : (32:ℕ) ≤ 2^k := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hk
  have le : (2:ℕ) < 2^k := by omega
  have hu : 0 < 2^k - 2 := by omega
  have hl : 2^k - 2 < 2^k := by omega
  have hv : tplane V k (2^k - 2) - tplane V k 2 = V.len * (1-4/2^k) := by
    simp only [tplane, Nat.cast_sub le.le];push_cast;field_simp; ring
  have hx := (coreBox V k hk).hlen
  change 0 < V.len * (1-4/2^k) at hx
  simp only [Gd.bx,grid,start,stop,Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,
    X,Y,Z,warp_in _ _ _ (by decide : (0:ℕ)<2) le,warp_in _ _ _ hu hl,hv,if_pos hx,
    pxv,pyv,QG.SH.B.xp,QG.SH.B.yp,coreBox]

theorem box_eq (Q V : Box) (k : ℕ) (hk : 5 ≤ k) :
    (fun i => (grid Q V k).bx V.ph (scales V k hk i) (start (2^k) i) (stop (2^k) i)) =
      boxes Q V k hk := by
  funext i
  cases i with
  | none => exact box_core Q V k hk
  | some i => rfl

namespace Fit
variable (h : Fit c Q V k)
include h

theorem layout : Lay univ (boxes Q V k h.big) Q (Sm3 (grid Q V k)) (fun i => start (2^k) i 2) := by
  rw [←box_eq]
  exact lay_of h.ok (fam (by have := h.num; omega))

theorem volumes : ∑ i : Jx k, (cell Q V k (ix _ i)).vol = Q.vol - (coreBox V k h.big).vol := by
  have ht := vol_fam h.ok (fam (n := 2^k) (by have := h.num; omega)) V.ph (scales V k h.big)
  have hbox := box_eq Q V k h.big
  change ∑ i, ((fun o => (grid Q V k).bx V.ph (scales V k h.big o) (start (2^k) o) (stop (2^k) o)) i).vol = _ at ht
  rw [hbox,Fintype.sum_option] at ht
  exact eq_sub_of_add_eq' ht

theorem vbound : 0 ≤ (coreBox V k h.big).vol ∧ (coreBox V k h.big).vol ≤ Q.vol := by
  constructor
  · have hlen := (coreBox V k h.big).hlen
    unfold Box.vol;positivity
  apply sub_nonneg.mp
  rw [←h.volumes]
  exact sum_nonneg fun i _ => by
    have ht := (cell Q V k (ix _ i)).hlen
    unfold Box.vol; positivity

theorem count : Fintype.card (Jx k) ≤ 12 * 4 ^ k := by
  rw [show (4:ℕ)^k = (2^k)^2 by rw [←pow_mul,Nat.mul_comm,pow_mul];rfl]
  rw [show Fintype.card (Jx k) = (skin (2^k)).card by simp [Jx,Index]]
  exact card_le (by have := h.num; omega)
end Fit
end FH.C8
#print axioms FH.C8.Fit.layout
