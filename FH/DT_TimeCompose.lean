/-
Upper and lower composition inequalities for the actual screened open transfer. The only loss is the potential seam cost, including a time cut arbitrarily near an integer.
-/
import FH.DT_TimeObserve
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

theorem lists_le {G H : Integrand} (s : ℝ)
    (h : ∀ L : List Ev, Srt L → (∀ q ∈ L, Q.t0 < q.1 ∧ q.1 < Q.t1) →
      (∀ q ∈ L, q.1 ≠ s) → G L ≤ H L) : J Q.t0 Q.t1 G ≤ J Q.t0 Q.t1 H := by
  refine J_le (Set.countable_singleton s) (fun n ts ev m p => ?_)
  rw [ms_list]
  refine h _ (srt_ofFn ev m.1) ?_ ?_
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hq
    exact m.2 i
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hq
    exact p i

theorem split_observed (hs : Interior Q s) (hΦ : FHGR.U.PotOkM P.ε₀ Φ)
    (hp : InRegion Q.sites π) (pu : ∀ q ∈ π, q.t ≠ s)
    (hA : ∀ t ∈ A, t ≤ s) (hB : ∀ t ∈ B, s ≤ t) (x y : XR Q.sites) :
    observed P Φ Q π (A ∪ B) x y ≤
    scale (cost hs P.ε₀)
      (product (observed P Φ (first Q hs) (before s π) A)
        (observed P Φ (last Q hs) (after s π) B)) x y := by
  unfold scale
  rw [← via_eq hs hΦ,← J_mul (via_mm hΦ)]
  exact lists_le s (fun _ h k p => separate hs hΦ hp pu p h k hA hB)

theorem glue_plain (hs : Interior Q s) (hΦ : FHGR.U.PotOkM P.ε₀ Φ)
    (hp : InRegion Q.sites π) (pu : ∀ q ∈ π, q.t ≠ s) (x y : XR Q.sites) :
    product (observed P Φ (first Q hs) (before s π) ∅)
      (observed P Φ (last Q hs) (after s π) ∅) x y ≤
    scale (cost hs P.ε₀) (observed P Φ Q π ∅) x y := by
  unfold scale
  rw [← via_eq hs hΦ]
  unfold observed
  rw [← J_mul (sample_mm hΦ)]
  exact lists_le s (fun _ h k p => reunite hs hΦ hp pu p h k)

theorem compose (hs : Interior Q s) (hΦ : FHGR.U.PotOkM P.ε₀ Φ)
    (hp : InRegion Q.sites π) (pu : ∀ q ∈ π, q.t ≠ s)
    (hA : ∀ t ∈ A, t ≤ s) (hB : ∀ t ∈ B, s ≤ t)
    (l : Bound (observed P Φ (first Q hs) (before s π) A) a)
    (r : Bound (observed P Φ (last Q hs) (after s π) B) b) :
    Bound (observed P Φ Q π (A ∪ B)) (cost hs P.ε₀ + (a+b)) :=
  ((l.mult r).scaled _).mono (split_observed hs hΦ hp pu hA hB) le_rfl

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.compose
#print axioms FH.DT.Temporal.glue_plain

