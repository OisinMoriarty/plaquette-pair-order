/-
  Exact signed registration for a translated patch at all real times and placements.
-/
import FH.SH_JMove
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

theorem Patch.register (hd : 0 ≤ B.dt) (P : Params) (Q V : Box) (lam : Record) (fl : FreeList) :
    face (watch P Q lam) B.dir (B.start V) (B.stop V) B.along B.tall fl (B.index V) =
      B.flux P lam V (eventsOf fl) := by
  by_cases ho : B.dir = 2
  · exact B.time ho P Q V lam fl
  rw [face,if_neg ho,flux,if_neg ho,Tr.side,roll_apply]
  change ∑ i ∈ Finset.range B.along,
    bar (watch P Q lam) B.dir (B.start V) (B.stop V) B.tall fl (B.spot V i) = _
  simp only [segment ho hd,eventsOf,lst,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => event_sum ho _ _

#print axioms Patch.register
end FH.QG.SH.Avg
