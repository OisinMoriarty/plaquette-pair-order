/-
Canonical finite word convention for the periodic unpinned column transfer. Endpoints are exact on all sites after extending by the empty letter.
-/
import FH.DT_TimePath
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

def InRegion (R : Finset Site) (π : List Timed) : Prop :=
  ∀ q ∈ π, ∀ u ∈ q.us, u.x ∈ R

def Valid (R : Finset Site) (L : List Ev) : Prop := ∀ e ∈ L, e.2.ok R

def density (P : Params) (Φ : FHG.MPot) (Q : Box) (π : List Timed) (L : List Ev) :
    Op (XR Q.sites) := fun x y =>
  wL P 0 0 (FHG.PhiOnM Φ Q .open_ []) Q (exw Q.sites x) (exw Q.sites y) π L

theorem ordered_on (hp : InRegion R π) (hL : Valid R L) : InRegion R (order π L) := by
  intro q hq i hi
  rcases List.mem_append.1 ((chron_perm _).mem_iff.1 hq) with h|h
  · exact hp q h i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.1 h
  exact FH.F4.ok_us (hL e he) i hi

theorem outside (h : InRegion R l) (m : run l w = some u) (a : Site) (ha : a ∉ R) :
    u a = w a := by
  induction l generalizing w with
  | nil => simp only [run,Option.some.injEq] at m; rw [m]
  | cons q l ih =>
    rw [run] at m
    cases e : runUnits q.us w with
    | none => simp [e] at m
    | some v =>
      rw [e] at m
      exact (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) m).trans
        (FH.F4.run_off (h q List.mem_cons_self) e a ha)

theorem canonical {i : XR R} (h : InRegion R l) (m : run l (exw R i) = some u) :
    exw R (rsw R u) = u := by
  funext a
  by_cases ha : a ∈ R
  · simp [exw,rsw,ha]
  · have z := outside h m a ha
    simp [exw,ha] at z ⊢
    exact z.symm

theorem hits (hp : InRegion Q.sites π) (p : density P Φ Q π L x y ≠ 0) :
    Valid Q.sites L ∧ run (order π L) (exw Q.sites x) = some (exw Q.sites y) := by
  have ok : Valid Q.sites L ∧ ∃ v, run (order π L) (exw Q.sites x) = some v ∧
      ∀ a ∈ Q.sites, v a = exw Q.sites y a := by
    by_contra m
    apply p
    unfold density wL
    dsimp only
    exact if_neg m
  obtain ⟨h,v,m,z⟩ := ok
  refine ⟨h,m.trans (congrArg some ?_)⟩
  funext a
  by_cases ha : a ∈ Q.sites
  · exact z a ha
  rw [outside (ordered_on hp h) m a ha]
  simp [exw,ha]

def exponent (P : Params) (Φ : FHG.MPot) (Q : Box) (w : Word) (l : List Timed) : ℝ :=
  P.τ * P.μ * occupation Q w l + FHG.PhiOnM Φ Q .open_ [] ⟨w,l⟩

def factor (P : Params) (L : List Ev) := (L.map (ampL P 0 0)).prod

theorem factor_nn (P : Params) (L : List Ev) : 0 ≤ factor P L :=
  FH.QG.pr0 P L

theorem value (h : Valid Q.sites L)
    (m : run (order π L) (exw Q.sites x) = some (exw Q.sites y)) :
    density P Φ Q π L x y =
      er (factor P L) * er (Real.exp (exponent P Φ Q (exw Q.sites x) (order π L))) := by
  unfold density wL
  dsimp only
  rw [if_pos ⟨h,_,m,fun _ _ => rfl⟩,← ENNReal.ofReal_mul (factor_nn P L)]
  simp only [Pi.zero_apply,zero_mul,add_zero]
  rfl

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.hits
#print axioms FH.DT.Temporal.value


