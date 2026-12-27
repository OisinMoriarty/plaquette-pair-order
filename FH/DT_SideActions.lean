/-
A schedule of lateral actions with distinct nonintegral times is preserved by cutting. At the initial time, observing the checkerboard is exactly restriction to the corresponding initial words.
-/
import FH.DT_Chronology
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

def Thin (l : List Timed) : Prop :=
  ∀ q ∈ l, ∀ x, (q.us.filter fun u => decide (u.x = x)).reverse =
    q.us.filter fun u => decide (u.x = x)

structure Side (Q : Box) (π : List Timed) : Prop where
  loc : ∀ q ∈ π, ∀ u ∈ q.us, u.x ∈ FH.BR.ring Q
  live : ∀ q ∈ π, Q.t0 < q.t ∧ q.t < Q.t1
  ne : π.Pairwise fun x y => x.t ≠ y.t
  nint : ∀ q ∈ π, ∀ j : ℤ, q.t ≠ j
  thin : Thin π

namespace Side
variable (h : Side Q π)
include h

theorem region : InRegion Q.sites π := fun q hq i hi => (Finset.mem_filter.1 (h.loc q hq i hi)).1

theorem fits : Fits Q π := fun q hq => ⟨h.region q hq,(h.live q hq).1.le,(h.live q hq).2.le⟩

theorem left (hs : Interior Q s) : Side (first Q hs) (before s π) := by
  refine ⟨fun q hq => h.loc q (List.mem_filter.1 hq).1,?_,List.Pairwise.filter _ h.ne,
    fun q hq => h.nint q (List.mem_filter.1 hq).1,fun q hq => h.thin q (List.mem_filter.1 hq).1⟩
  intro q hq
  rw [first_end]
  exact ⟨(h.live q (List.mem_filter.1 hq).1).1,of_decide_eq_true (List.mem_filter.1 hq).2⟩

theorem right (hs : Interior Q s) : Side (last Q hs) (after s π) := by
  refine ⟨fun q hq => h.loc q (List.mem_filter.1 hq).1,?_,List.Pairwise.filter _ h.ne,
    fun q hq => h.nint q (List.mem_filter.1 hq).1,fun q hq => h.thin q (List.mem_filter.1 hq).1⟩
  intro q hq
  rw [last_end]
  exact ⟨of_decide_eq_true (List.mem_filter.1 hq).2,(h.live q (List.mem_filter.1 hq).1).2⟩

theorem at_start (p : ∀ e ∈ L, Q.t0 < e.1 ∧ e.1 < Q.t1) (w : Word) :
    wordAt w (order π L) Q.t0 = w := by
  have z : ((order π L).filter fun q => decide (q.t ≤ Q.t0)) = [] := by
    refine List.filter_eq_nil_iff.2 fun q hq k => ?_
    rcases List.mem_append.1 ((chron_perm _).mem_iff.1 hq) with v|v
    · exact (h.live q v).1.not_ge (of_decide_eq_true k)
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 v
    exact (p e he).1.not_ge (of_decide_eq_true k)
  simp [wordAt,z,chron,run]

theorem start (P : Params) (Φ : FHG.MPot) :
    observed P Φ Q π {Q.t0} =
    select (Probe.choices Q.sites) (observed P Φ Q π ∅) := by
  funext x y
  have u : J Q.t0 Q.t1 (fun M => if x ∈ Probe.choices Q.sites then
      sample P Φ Q π ∅ x y M else 0) = select (Probe.choices Q.sites) (observed P Φ Q π ∅) x y := by
    by_cases k : x ∈ Probe.choices Q.sites <;> simp [k,select,observed,J]
  have e (L : List Ev) (k : Srt L) (p : ∀ e ∈ L, Q.t0 < e.1 ∧ e.1 < Q.t1) :
      sample P Φ Q π {Q.t0} x y L =
        if x ∈ Probe.choices Q.sites then sample P Φ Q π ∅ x y L else 0 := by
    rw [sample_list k,sample_list k]
    simp [kept,Flags,Probe.choices,h.at_start p]
  rw [← u]
  exact le_antisymm (lists_le 0 (fun _ k p _ => (e _ k p).le))
    (lists_le 0 (fun _ k p _ => (e _ k p).ge))

end Side
end Temporal
end FH.DT
#print axioms FH.DT.Temporal.Side.start

