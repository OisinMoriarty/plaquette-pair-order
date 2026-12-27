/-
A subbox whose spatial sides are strictly below the torus size can see at most one end of a wrapping bond.
-/
import FH.DT_ExamWall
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


namespace Exam
open Partition Mirror Inspect Temporal FH.F4
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {C e τ D : ℝ} {Ψ : FHG.MPot} {u : ℕ → ℝ} {K : ι → Finset ℕ} {i : ι} {l : ℕ}


theorem apart (ht : ThinPiece m Q) {x : Site} {o : Bool}
    (h : x ∈ (FHG.tbox m 1).sites) (k : FH.nbr x o ∉ (FHG.tbox m 1).sites) :
    x ∉ Q.sites ∨ FHG.redT m (FH.nbr x o) ∉ Q.sites := by
  have a := (mem_bx (d:=m) x).1 h
  have b : ¬ ((0 ≤ (FH.nbr x o).1 ∧ (FH.nbr x o).1 < m) ∧
      (0 ≤ (FH.nbr x o).2 ∧ (FH.nbr x o).2 < m)) := fun t => k ((mem_bx _).2 t)
  by_contra! v
  have d := mem_s.1 v.1
  have e := mem_s.1 v.2
  unfold ThinPiece at ht
  cases o
  · have u : x.2+1 = m := by simp only [FH.nbr,Bool.false_eq_true,if_false] at b; omega
    simp [FHG.redT,FH.nbr,u] at e
    omega
  · have u : x.1+1 = m := by simp only [FH.nbr,if_true] at b; omega
    simp [FHG.redT,FH.nbr,u] at e
    omega

def partT (m : ℕ) (Q : Box) (e : Ev) := (hvT m e).filter fun a => inB Q a

theorem only_one (ht : ThinPiece m Q) (e : Ev) (p : e ∈ wraps m L) :
    Distinct (partT m Q e) := by
  obtain ⟨hw,ho,_⟩ := of_decide_eq_true (List.mem_filter.1 p).2
  obtain ⟨x,o,a,b,c,d,u,h,k⟩ := wr_move ho hw
  unfold partT hvT
  rw [u]
  rcases apart ht h k with v|v <;>
    simp only [Distinct,List.filter_cons,List.filter_nil] <;>
    simp [inB,v] <;> split <;> simp

theorem same_part (e : Ev) (a : Action) (h : a ∈ partT m Q e) : a.t = e.1 := by
  have k := (List.mem_filter.1 h).1
  unfold hvT at k
  split at k <;> simp at k
  rcases k with rfl|rfl <;> rfl

theorem one_cut (Q : Box) (e : Ev) : Distinct (hv1 Q e) ∧ ∀ a ∈ hv1 Q e, a.t = e.1 := by
  unfold hv1 Distinct
  split
  · split
    · split
      · simp
      split <;> simp
    simp
  simp

theorem filter_flat (L : List Ev) (m : ℕ) (Q : Box) :
    ((L.flatMap (hvT m)).filter fun a => inB Q a) = L.flatMap (partT m Q) := by
  induction L with
  | nil => rfl
  | cons e L ih => rw [List.flatMap_cons,List.filter_append,ih,List.flatMap_cons]; rfl

end Exam
end FH.DT
#print axioms FH.DT.Exam.only_one

