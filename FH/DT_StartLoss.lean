/-
A checkerboard at the start of a short interval gives a transfer discount proportional to its volume. The lateral error is proportional to its perimeter.
-/
import FH.DT_SideActions
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Temporal
open Classical FH.F4 FH.BR Transfer
variable {Q : Box} {a b c s t r : ℝ} {G H : Integrand} {P : Params} {Φ : FHG.MPot}
variable {L L₁ L₂ : List Ev} {u v w : Word} {π l l' : List Timed}
variable {R : Finset Site} {x y z : XR Q.sites}
variable {A B C : Finset ℝ}


theorem at_start {τ cμ cp : ℝ} (ok : POk P τ cμ cp) (hΦ : FHGR.U.PotOkM P.ε₀ Φ)
    (h : Side Q π) (ht : Q.len ≤ Probe.span τ) :
    Bound (observed P Φ Q π {Q.t0})
      (P.p*Q.vol - discount τ cμ cp P.ε₀ * Q.vol +
        Probe.speed τ * (2 * ((Q.L1:ℝ)+Q.L2)) * Q.len + 4) := by
  rw [h.start,vacant]
  have r := checker_loss ok (Φ:=fun Y x => Φ Y x []) (fun w => hΦ.empty w []) ht
    (E:=FH.BR.ring Q) (Finset.filter_subset _ _) (π:=π)
    (fun q hq => ⟨(h.live q hq).1.le,(h.live q hq).2.le,h.loc q hq⟩)
  refine r.mono (fun _ _ => le_rfl) ?_
  have a : ((FH.BR.ring Q).card:ℝ) ≤ 2*((Q.L1:ℝ)+Q.L2) := by exact_mod_cast FH.BR.ring_card Q
  have t : 0 < Probe.speed τ := ok.tau ▸ Probe.speed_pos P
  have l := Q.hlen
  gcongr

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.at_start

