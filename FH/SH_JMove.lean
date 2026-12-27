/-
  The lateral test counts each signed bond event exactly on the required half-open time interval.
-/
import FH.SH_JAlign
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

def event (B : Patch) (V : Box) (i : ℕ) (e : Ev) :=
  mark (anchor e.2) (xy (B.spot V i)) * BR.mvE (axis B.dir) e.2 *
    (if V.t0+B.t ≤ e.1 ∧ e.1 < V.t0+B.t+B.dt then 1 else 0)

theorem event_sum (ho : B.dir ≠ 2) (V : Box) (e : Ev) :
    ∑ i ∈ Finset.range B.along, B.event V i e = B.move V e := by
  classical
  simp only [event,←Finset.sum_mul,sum_spot ho]
  rcases e with ⟨t,e⟩
  cases e with
  | pin => simp [move,BR.mvE]
  | move z h a₁ a₂ b₁ b₂ =>
    have hh : B.dir = 0 ∨ B.dir = 1 := by omega
    rcases hh with hh|hh <;> cases h <;>
      simp [hh,active,anchor,nbr,axis,BR.mvE,move] <;>
      split_ifs <;> simp_all

theorem segment (ho : B.dir ≠ 2) (hd : 0 ≤ B.dt) (P : Params) (Q V : Box)
    (lam : Record) (fl : FreeList) (i : ℕ) :
    bar (watch P Q lam) B.dir (B.start V) (B.stop V) B.tall fl (B.spot V i) =
      ∑ j, B.event V i (fl.2.1 j,fl.2.2 j) := by
  have he : xy (B.spot V i + B.tall•Z) = xy (B.spot V i) := by simp [xy,Z]
  have hs : moment (B.start V) (B.spot V i) = V.t0+B.t := by
    rw [moment,spot_time ho]
    exact B.moment_eq V
  have ht : moment (B.stop V) (B.spot V i + B.tall•Z) = V.t0+B.t+B.dt := by
    simp only [moment,Prod.snd_add,spot_time ho]
    exact B.end_eq V ho
  unfold moment at hs ht
  simp only [bar,Pi.sub_apply,slide_apply,trigger,he,hs,ht,carry_sub]
  simp only [carry_eq,event,
    in_time _ _ _ (le_add_of_nonneg_right hd)]
end Patch

#print axioms Patch.event_sum
#print axioms Patch.segment
end FH.QG.SH.Avg
