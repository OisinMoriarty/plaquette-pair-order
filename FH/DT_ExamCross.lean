/-
Surface prescriptions of valid lists of crossing events have distinct times. The events may be listed in arbitrary order.
-/
import FH.DT_ExamWrap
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


def pieces (m : ℕ) (Q : Box) (L : List Ev) :=
  (wraps m L).flatMap (partT m Q) ++ (cuts m L).flatMap (hv1 Q)

theorem acts_eq (Q : Box) (L : List Ev) (w : Word) (m : ℕ) :
    (piece m w L Q w w).acts = pieces m Q L := by
  simp only [piece,recP,Partition.seam,recT,filter_flat,hv,pieces]

theorem source {a : Action} (h : a ∈ pieces m Q L) : ∃ e ∈ L, a.t = e.1 := by
  rcases List.mem_append.1 h with p|p
  · obtain ⟨e,he,c⟩ := List.mem_flatMap.1 p
    exact ⟨e,(List.mem_filter.1 he).1,same_part _ _ c⟩
  obtain ⟨e,he,c⟩ := List.mem_flatMap.1 p
  exact ⟨e,(List.mem_filter.1 he).1,(one_cut _ _).2 _ c⟩

theorem distinct (ht : ThinPiece m Q)
    (v : ∀ y ∈ L, FHG.okT m y.2 ∧ 0 < y.1 ∧ y.1 < m)
    (h : L.Pairwise (fun a b => a.1 ≠ b.1)) : Distinct (pieces m Q L) := by
  have u := (combine v).symm.pairwise h (fun a => a.symm)
  obtain ⟨l,r,c⟩ := List.pairwise_append.1 u
  rw [Distinct,pieces,List.pairwise_append,List.pairwise_flatMap,List.pairwise_flatMap]
  refine ⟨⟨only_one ht,?_⟩,⟨fun e _ => (one_cut _ _).1,?_⟩,?_⟩
  · refine l.imp fun {e e'} t x hx y hy => ?_
    rw [same_part _ _ hx,same_part _ _ hy]
    exact t
  · refine r.imp fun {e e'} t x hx y hy => ?_
    rw [(one_cut _ _).2 _ hx,(one_cut _ _).2 _ hy]
    exact t
  · intro x hx y hy
    obtain ⟨a,ha,k⟩ := List.mem_flatMap.1 hx
    obtain ⟨b,hb,l⟩ := List.mem_flatMap.1 hy
    rw [same_part _ _ k,(one_cut _ _).2 _ l]
    exact c a ha b hb

end Exam
end FH.DT
#print axioms FH.DT.Exam.distinct

