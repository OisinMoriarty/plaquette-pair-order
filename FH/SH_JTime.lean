/-
  For a temporal plane, summing the registered centered words gives precisely the count in the translated patch.
-/
import FH.SH_JSegment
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

theorem centered_count (I : Finset Site) (w : Word) (P : Params) :
    (count I w:ℝ) - P.ν*I.card = ∑ z ∈ I, (((w z).n:ℝ) - P.ν) := by
  rw [count,Int.cast_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm P.ν]

theorem time_hit (B : Patch) (V : Box) (ho : B.dir = 2) (i j : ℕ) :
    rot 2 (B.index V + i•Y+j•Z) =
      clock (V.x1+B.x+j,V.x2+B.y+i) ⌊V.t0+B.t⌋ := by
  rw [Patch.index,ho,rot_add,rot_add,rot_rot,rot_smul,rot_smul]
  simp [rot,Y,Z,Patch.origin,clock,Fin.ext_iff]

theorem Patch.time (ho : B.dir = 2) (P : Params) (Q V : Box) (lam : Record) (fl : FreeList) :
    face (watch P Q lam) B.dir (B.start V) (B.stop V) B.along B.tall fl (B.index V) =
      B.flux P lam V (eventsOf fl) := by
  simp only [face,along,tall,ho,if_pos,if_false,show ¬(2:Fin 3)=1 by decide,
    plate,roll_apply,turn,time_hit B V ho,level_eq,flux]
  rw [centered_count,←plane_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show moment (B.start V) (clock (V.x1+B.x+j,V.x2+B.y+i) ⌊V.t0+B.t⌋) = V.t0+B.t from
    B.moment_eq V]
  rfl

#print axioms Patch.time
end FH.QG.SH.Avg
