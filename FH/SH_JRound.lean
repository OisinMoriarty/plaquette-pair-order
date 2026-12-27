/-
  Integer coordinates of a registered patch, with the residual times retained exactly.
-/
import FH.SH_JTrace
import FH.SH_UFree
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

def along (B : Patch) := if B.dir = 1 then B.w else B.h
def tall (B : Patch) := if B.dir = 2 then B.w else ⌊B.dt⌋₊

def origin (B : Patch) (V : Box) : Pos := (V.x1+B.x,V.x2+B.y,⌊V.t0+B.t⌋)
def start (B : Patch) (V : Box) := V.t0+B.t - ⌊V.t0+B.t⌋
def stop (B : Patch) (V : Box) := B.start V + (B.dt - ⌊B.dt⌋₊)
def index (B : Patch) (V : Box) := rot B.dir (B.origin V)

theorem residual (hs : B.Sized r) (V : Box) :
    0 ≤ B.start V ∧ B.start V < 2 ∧ 0 ≤ B.stop V ∧ B.stop V < 2 := by
  have ht : 0 ≤ B.start V := sub_nonneg.mpr (Int.floor_le _)
  have hu : B.start V < 1 := by unfold start;linarith [Int.lt_floor_add_one (V.t0+B.t)]
  rw [stop]
  exact ⟨ht,by linarith,add_nonneg ht (sub_nonneg.mpr (Nat.floor_le hs.1)),
    by linarith [Nat.lt_floor_add_one B.dt]⟩

theorem size (hs : B.Sized r) : (B.along:ℝ) ≤ 2*r ∧ (B.tall:ℝ) ≤ 2*r := by
  unfold along tall
  refine ⟨?_,?_⟩
  · split
    · rename_i he; exact (hs.2.1 (by rw [he];decide)).2
    · rename_i he; exact (hs.2.2.1 he).2
  · split
    · rename_i he; exact (hs.2.1 (by rw [he];decide)).2
    · rename_i he; exact (Nat.floor_le hs.1).trans (hs.2.2.2 he).2

theorem moment_eq (B : Patch) (V : Box) :
    moment (B.start V) (B.origin V) = V.t0+B.t := by
  simp [moment,start,origin]

theorem end_eq (B : Patch) (V : Box) (ho : B.dir ≠ 2) :
    moment (B.stop V) (B.origin V + B.tall•Z) = V.t0+B.t+B.dt := by
  simp [moment,stop,start,origin,tall,ho,Z]
  rw [Int.fract]
  ring
end Patch

#print axioms Patch.residual
#print axioms Patch.size
end FH.QG.SH.Avg
