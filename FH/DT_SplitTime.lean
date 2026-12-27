/-
Exact factorization of the event-list integral at one fixed time. The exceptional set of events at the split point has Lebesgue measure zero.
-/
import FH.DT_Unpinned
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
abbrev Integrand := Multiset Ev → ℝ≥0∞
variable {Q : Box} {a b c s t r : ℝ} {G H : Integrand} {P : Params} {Φ : FHG.MPot}
variable {L L₁ L₂ : List Ev} {u v w : Word} {π l l' : List Timed}

def window (a b : ℝ) (t : ℝ) (_ : FreeEvent) := a < t ∧ t < b
def sectionM (a b : ℝ) (M : Multiset Ev) := M.filter fun y => window a b y.1 y.2

def link (a t b : ℝ) (G H : Integrand) : Integrand :=
  fun M => G (sectionM a t M) * H (sectionM t b M)

theorem meas_window (a b : ℝ) (e : FreeEvent) :
    MeasurableSet {t | window a b t e} := measurableSet_Ioo

theorem meas_link (hG : MM G) (hH : MM H) : MM (link a t b G H) :=
  fun n ev => (hG.filt (meas_window a t) n ev).mul (hH.filt (meas_window t b) n ev)

theorem j_window (G : Integrand) (h0 : a ≤ s) (h1 : r ≤ b) :
    J a b (fun M => FH.HX.Sh.ind (∀ y ∈ M, window s r y.1 y.2) * G M) = J s r G := by
  refine le_antisymm (J_window h0 h1 (fun _ _ h => h) _) ?_
  exact QG.J_grow h0 h1 (fun _ _ _ h n => False.elim (n h.2))

theorem integrate_link (h0 : a ≤ t) (h1 : t ≤ b) (hG : MM G) (hH : MM H) :
    J a b (link a t b G H) = J a t G * J t b H := by
  let p (d : Bool) := if d then window a t else window t b
  let f (d : Bool) := if d then G else H
  have hp : ∀ d e, MeasurableSet {u | p d u e} := by
    intro d e
    cases d <;> exact meas_window _ _ e
  have hf : ∀ d, MM (f d) := by rintro (_|_); exact hH; exact hG
  have dv := J_classes a b hp hf Finset.univ (by
    intro i _ j _ u e r s
    cases i <;> cases j <;> simp [p,window] at * <;> linarith)
  simp only [Fintype.prod_bool] at dv
  have id : ∀ {n} {ts : Fin n → ℝ} (ev : Fin n → FreeEvent), ts ∈ Sx a b n →
      (∀ i, ts i ∉ ({t} : Set ℝ)) → ∀ y ∈ ms ts ev, ∃ d ∈ (Finset.univ : Finset Bool), p d y.1 y.2 := by
    intro n ts ev h w
    refine (ms_forall (ts:=ts) (ev:=ev) (p:=fun t e => ∃ d ∈ (Finset.univ : Finset Bool), p d t e)).2 fun i => ?_
    rcases lt_or_gt_of_ne (show ts i ≠ t from w i) with u|u
    · exact ⟨true,Finset.mem_univ _,(h.2 i).1,u⟩
    · exact ⟨false,Finset.mem_univ _,u,(h.2 i).2⟩
  rw [← j_window G (a:=a) (b:=b) le_rfl h1,← j_window H (a:=a) (b:=b) h0 le_rfl]
  refine Eq.trans ?_ dv
  apply le_antisymm
  · refine J_le (Set.countable_singleton t) (fun n ts ev h w => ?_)
    rw [ind_t (id ev h w),one_mul]
    exact le_rfl
  · refine J_le (Set.countable_singleton t) (fun n ts ev h w => ?_)
    rw [ind_t (id ev h w),one_mul]
    exact le_rfl

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.integrate_link

