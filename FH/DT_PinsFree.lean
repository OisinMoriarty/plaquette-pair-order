/-
A measurable open transfer observed at finitely many deterministic times. The word test is under the full positive history integral.
-/
import FH.DT_TimePrice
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

def Flags (R : Finset Site) (A : Finset ℝ) (w : Word) (l : List Timed) : Prop :=
  ∀ t ∈ A, Squares.frozen R (wordAt w l t)

def kept (P : Params) (Φ : FHG.MPot) (Q : Box) (π : List Timed) (A : Finset ℝ) (L : List Ev)
    (x y : XR Q.sites) : ℝ≥0∞ :=
  if Flags Q.sites A (exw Q.sites x) (order π L) then density P Φ Q π L x y else 0

def sample (P : Params) (Φ : FHG.MPot) (Q : Box) (π : List Timed) (A : Finset ℝ)
    (x y : XR Q.sites) : Integrand :=
  FH.HX.Sh.up fun _ ts ev => kept P Φ Q π A (lst ts ev) x y

def observed (P : Params) (Φ : FHG.MPot) (Q : Box) (π : List Timed) (A : Finset ℝ) :
    Op (XR Q.sites) := fun x y => J Q.t0 Q.t1 (sample P Φ Q π A x y)

theorem sample_list (h : Srt L) : sample P Φ Q π A x y L = kept P Φ Q π A L x y := by
  obtain ⟨n,ts,ev,h',rfl⟩ := srt_get L h
  unfold sample
  rw [← ms_list, up_eq _ _ h']

theorem ordered_tame (π : List Timed) {n : ℕ} (ev : Fin n → FreeEvent) :
    FH.P.TameA fun ts : Fin n → ℝ => order π (lst ts ev) := by
  simp only [order,lst,List.map_ofFn]
  exact ((FH.P.TameA.const π).append
    (FH.P.TameA.ofFn fun i => ((ev i).units,(ev i).isPin))).chron

theorem flags_meas (A : Finset ℝ) (π : List Timed) (R : Finset Site) (w : Word)
    {n : ℕ} (ev : Fin n → FreeEvent) :
    MeasurableSet {ts : Fin n → ℝ | Flags R A w (order π (lst ts ev))} := by
  rw [show {ts : Fin n → ℝ | Flags R A w (order π (lst ts ev))} =
    ⋂ t ∈ A, {ts | Squares.frozen R (wordAt w (order π (lst ts ev)) t)} by ext; simp [Flags]]
  refine MeasurableSet.biInter A.countable_toSet fun t _ => ?_
  have m := (ordered_tame π ev).word w (measurable_const (a:=t)) (fun v => decide (Squares.frozen R v))
  convert (measurableSet_singleton true).preimage m using 1
  ext x; simp

theorem sample_mm (hΦ : FHGR.U.PotOkM P.ε₀ Φ) : MM (sample P Φ Q π A x y) := by
  refine up_meas _ fun n ev => ?_
  unfold kept
  refine Measurable.ite (flags_meas _ _ _ _ ev) ?_ measurable_const
  have h : (fun ts : Fin n → ℝ => density P Φ Q π (lst ts ev) x y) =
      fun ts => weight P 0 0 (FHG.PhiOnM Φ Q .open_ []) Q (exw Q.sites x) (exw Q.sites y) π ts ev :=
    funext fun ts => (weight_wL _ _ _ _ _ _ _ _ ts ev).symm
  rw [h]
  exact FH.P.weight_meas hΦ.toPotOkM P 0 0 Q .open_ _ _ _ ev

theorem vacant (P : Params) (Φ : FHG.MPot) (Q : Box) (π : List Timed) :
    observed P Φ Q π ∅ = Transfer.raw P (FHG.PhiOnM Φ Q .open_ []) Q π := by
  funext x y
  unfold observed sample Transfer.raw kernel
  rw [J_up]
  refine tsum_congr fun n => tsum_congr fun ev => lintegral_congr fun ts => ?_
  simp only [kept,Flags,Finset.notMem_empty,false_implies,implies_true,if_true]
  exact (weight_wL _ _ _ _ _ _ _ _ ts ev).symm

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.sample_mm
#print axioms FH.DT.Temporal.vacant

