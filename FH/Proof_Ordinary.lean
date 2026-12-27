/-
Restrict the ordinary partition sum to allowed labels, then open the time circle
using the same interior simplex as the conditional model.
-/
import FH.Proof_Arc
import FH.Proof_Labels
import FH.P_Meas
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

open FH.P (TameA)
open FH.HX.Sh

def boxWeight (P : Params) (g : ℝ) (Q : Box) (l : Record) (n : ℕ)
    (ts : Fin n → ℝ) (ev : Fin n → Ev0 Q) : ℝ≥0∞ :=
  weight P g 0 0 Q l.wlo l.whi l.timed ts (fun i => (ev i).1)

theorem box_meas (P : Params) (g : ℝ) (Q : Box) (l : Record) (n : ℕ) (ev : Fin n → Ev0 Q) :
    Measurable fun ts => boxWeight P g Q l n ts ev := by
  classical
  have hL : TameA fun ts : Fin n → ℝ => allActs l.timed ts (fun i => (ev i).1) :=
    ((TameA.const l.timed).append (TameA.ofFn fun i => ((ev i).1.units,(ev i).1.isPin))).chron
  have hO : Measurable fun ts : Fin n → ℝ =>
      occupation Q l.wlo (allActs l.timed ts (fun i => (ev i).1)) :=
    hL.occ l.wlo (fun v => (count Q.sites v : ℝ)) Q.t0 Q.t1
  unfold boxWeight weight
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  refine Measurable.ite ?_
    (ENNReal.measurable_ofReal.comp
      (Measurable.const_mul (Real.measurable_exp.comp (hO.const_mul _)) _)) measurable_const
  exact (MeasurableSet.const _).inter
    (measurableSet_setOf.mpr (hL.run l.wlo fun o => ∃ v, o = some v ∧ ∀ x ∈ Q.sites, v x = l.whi x))

def okEquiv (Q : Box) (n : ℕ) : (Fin n → Ev0 Q) ≃
    {ev : Fin n → FreeEvent // ∀ i, (ev i).ok Q.sites} where
  toFun ev := ⟨fun i => (ev i).1,fun i => (ev i).2⟩
  invFun ev i := ⟨ev.1 i,ev.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem box_mass (P : Params) (g : ℝ) (Q : Box) (l : Record) :
    Zcirc P g 0 0 Q l = ∑' n : ℕ, ∑' ev : Fin n → Ev0 Q,
      ∫⁻ t in simplex Q n, boxWeight P g Q l n t ev := by
  classical
  refine tsum_congr fun n => ?_
  let F := fun ev : Fin n → FreeEvent =>
    ∫⁻ t in simplex Q n, weight P g 0 0 Q l.wlo l.whi l.timed t ev
  let S : Set (Fin n → FreeEvent) := {ev | ∀ i, (ev i).ok Q.sites}
  have h : (∑' ev : Fin n → Ev0 Q, ∫⁻ t in simplex Q n, boxWeight P g Q l n t ev) =
      ∑' ev : S, F ev.1 := (okEquiv Q n).tsum_eq (fun ev => F ev.1)
  rw [h,tsum_subtype S F]
  refine tsum_congr fun ev => ?_
  by_cases he : ev ∈ S
  · exact (Set.indicator_of_mem he F).symm
  rw [Set.indicator_of_notMem he]
  have hh : ¬ ∀ i, (ev i).ok Q.sites := he
  simp [weight,hh]

theorem box_torus (P : Params) (g : ℝ) (Q : Box) (l : Record) (h : Q.len < J) :
    Zcirc P g 0 0 Q l = ∑' n : ℕ, ∑' ev : Fin n → Ev0 Q,
      ∫⁻ t in Ti Q J n, up (boxWeight P g Q l) (ms (liftClock Q J ∘ t) ev) := by
  rw [box_mass]
  exact tsum_congr fun n => (rotate_ord h (boxWeight P g Q l) (box_meas P g Q l) n).symm

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.box_torus
