/-
  Each possible integer origin is covered by one measurable unit shift box. Its probability is bounded by the joint density bound.
-/
import FH.SH_JDepth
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

def point (B : Patch) (p : Pos) (V : Box) :=
  let z := rot B.dir p
  hit ((z.1:ℝ)-B.x) ((z.2.1:ℝ)-B.y) ((z.2.2:ℝ)-B.t) 1 1 1 V

theorem point_self (B : Patch) (V : Box) : B.point (B.index V) V = 1 := by
  rw [point,index,rot_rot]
  apply FH.HX.Sh.ind_t
  have ht := Int.floor_le (V.t0+B.t)
  have hu := Int.lt_floor_add_one (V.t0+B.t)
  simp only [origin,Int.cast_add]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem point_meas (B : Patch) (Q : Box) (p : Pos) (k cp : ℕ) (x : Site)
    (i : Draw Q.s k cp) : Measurable fun θ => B.point p (plot Q k cp x i θ) := by
  unfold point hit
  dsimp only [plot]
  apply FH.HX.Sh.ind_meas
  simp only [Set.setOf_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le <;> fun_prop

theorem point_est (B : Patch) (p : Pos) (h : Room Q.s k cp) (x : Site) :
    (∑ i : Draw Q.s k cp, ∫⁻ θ in phases, B.point p (plot Q k cp x i θ)) ≤
      Fintype.card (Draw Q.s k cp) * er (major k cp / Q.s^3) := by
  unfold point
  simpa only [mul_one] using joint h x
    (((rot B.dir p).1:ℝ)-B.x) (((rot B.dir p).2.1:ℝ)-B.y) (((rot B.dir p).2.2:ℝ)-B.t)
    (le_refl 1) (le_refl 1) (le_refl 1)
end Patch

#print axioms Patch.point_self
#print axioms Patch.point_est
#print axioms Patch.point_meas
end FH.QG.SH.Avg
