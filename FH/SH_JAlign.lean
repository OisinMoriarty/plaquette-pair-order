/-
  The lateral jump grid is indexed by the site at the positive end of the crossing bond.
-/
import FH.SH_JTime
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}

namespace Patch

def spot (B : Patch) (V : Box) (i : ℕ) := rot B.dir (B.index V + i•Y)

def active (B : Patch) (V : Box) (z : Site) : Prop :=
  if B.dir = 1 then z.2 = V.x2+B.y ∧ z.1 ∈ Finset.Ico (V.x1+B.x) (V.x1+B.x+B.w)
  else z.1 = V.x1+B.x ∧ z.2 ∈ Finset.Ico (V.x2+B.y) (V.x2+B.y+B.h)

theorem spot_eq (ho : B.dir ≠ 2) (V : Box) (i : ℕ) :
    B.spot V i = if B.dir = 1 then
      (V.x1+B.x+i,V.x2+B.y,⌊V.t0+B.t⌋)
    else (V.x1+B.x,V.x2+B.y+i,⌊V.t0+B.t⌋) := by
  rw [spot,index,rot_add,rot_rot,rot_smul]
  have he : B.dir = 0 ∨ B.dir = 1 := by omega
  rcases he with he|he <;> simp [he,rot,Y,origin]

theorem spot_time (ho : B.dir ≠ 2) (V : Box) (i : ℕ) :
    (B.spot V i).2.2 = ⌊V.t0+B.t⌋ := by
  rw [spot_eq ho];split <;> rfl

open Classical in
theorem sum_spot (ho : B.dir ≠ 2) (V : Box) (z : Site) :
    ∑ i ∈ Finset.range B.along, mark z (xy (B.spot V i)) =
      if B.active V z then 1 else 0 := by
  simp only [spot_eq ho,along,active]
  by_cases hh : B.dir = 1
  · simp only [if_pos hh,xy]; exact mark_col _ _ _ _
  · simp only [if_neg hh,xy]; exact mark_row _ _ _ _

theorem in_time (u v t : ℝ) (h : u ≤ v) :
    gate false v t - gate false u t = if u ≤ t ∧ t < v then 1 else 0 := by
  by_cases ht : t < u
  · simp [gate,ht,ht.trans_le h,ht.not_ge]
  · simp [gate,ht,le_of_not_gt ht]
end Patch

#print axioms Patch.sum_spot
end FH.QG.SH.Avg
