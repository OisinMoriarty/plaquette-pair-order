/-
FH.Ts17_Rows. For any threshold one row of child segments consists of whole or empty tiles. At equality both rows obey the estimate.
-/
import FH.Ts17_Segment
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}

theorem uniform (P : Params) (ht : T.f.temporal = false)
    (a : ∀ x ∈ onTile R lam T, x.t < θ) :
    |seg R lam T b θ| ≤ |flux P R lam T| := by
  rw [lateral P R lam T ht,abs_neg]
  unfold seg
  cases b
  · rw [List.filter_eq_nil_iff.mpr]
    · simp [sumDn]
    intro x hx
    simp [check,not_le.mpr (a x hx)]
  rw [List.filter_eq_self.mpr]
  exact fun x hx => by simp [check,a x hx]

theorem uniform' (P : Params) (ht : T.f.temporal = false)
    (a : ∀ x ∈ onTile R lam T, θ ≤ x.t) :
    |seg R lam T b θ| ≤ |flux P R lam T| := by
  rw [lateral P R lam T ht,abs_neg]
  unfold seg
  cases b
  · rw [List.filter_eq_self.mpr]
    exact fun x hx => by simp [check,a x hx]
  rw [List.filter_eq_nil_iff.mpr]
  · simp [sumDn]
  intro x hx
  simp [check,not_lt.mpr (a x hx)]

def mid (R : Box) (T : Tile) := tplane R (T.j+1) (2*T.k2+1)

theorem row0 (P : Params) (wf : WellFormed R lam) (nil : lam.added = [])
    (ht : T.f.temporal = false) (i : Fin 4) (hi : i.val%2 = 0) (le : mid R T ≤ θ) :
    |seg R lam (subT T i) b θ| ≤ |flux P R lam (subT T i)| := by
  refine uniform P ht fun x hx => lt_of_lt_of_le ?_ le
  simpa only [subT,hi,add_zero,mid] using (on_side (T:=subT T i) wf nil ht hx).2

theorem row1 (P : Params) (wf : WellFormed R lam) (nil : lam.added = [])
    (ht : T.f.temporal = false) (i : Fin 4) (hi : i.val%2 = 1) (le : θ ≤ mid R T) :
    |seg R lam (subT T i) b θ| ≤ |flux P R lam (subT T i)| := by
  refine uniform' P ht fun x hx => le.trans ?_
  simpa only [subT,hi,mid] using (on_side (T:=subT T i) wf nil ht hx).1

#print axioms row0
#print axioms row1
end FH.Ts17
