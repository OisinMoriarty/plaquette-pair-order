/-
Finite exceptional times suffice both to avoid nonreversible events at integers and to place the two cuts surrounding each probe.
-/
import FH.DT_ExamCross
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


def blind (m : ℕ) (τ : ℝ) (u : ℕ → ℝ) (l : ℕ) : Set ℝ :=
  (Int.cast : ℤ → ℝ) '' Set.Icc 0 (m:ℤ) ∪
  (u '' Set.Iio l ∪ (fun i => u i + Probe.span τ) '' Set.Iio l)

theorem finite_blind (m : ℕ) (τ : ℝ) (u : ℕ → ℝ) (l : ℕ) : (blind m τ u l).Finite :=
  ((Set.finite_Icc _ _).image _).union (((Set.finite_Iio _).image _).union
    ((Set.finite_Iio _).image _))

def good (τ : ℝ) (Q : Box) (π : List Timed) (u : ℕ → ℝ) (K : Finset ℕ) :=
  Wall Q π ∧ ∀ i ∈ K, clean τ π (u i)

theorem avoiding (h : blind m τ u l ⊆ S) (hm : 2 ≤ m) (dv : Dv I B (FHG.tbox m m) S)
    (a : i ∈ I) (ht : ThinPiece m (B i)) (rng : ∀ j ∈ K i, j < l)
    (s : L.Pairwise (fun a b => a.1 ≠ b.1))
    (v : ∀ y ∈ L, FHG.okT m y.2 ∧ 0 < y.1 ∧ y.1 < m)
    (n : ∀ y ∈ L, y.1 ∉ S) :
    good τ (B i) (pres m w L (B i)) u (K i) := by
  have d : Unrestricted 0 (B i) (piece m w L (B i) w w) :=
    recP_str le_rfl dv a (seam_str le_rfl hm w L) _ _ _
  have c (x : Action) (hx : x ∈ (piece m w L (B i) w w).acts) : x.t ∉ blind m τ u l := by
    rw [acts_eq] at hx
    obtain ⟨e,he,p⟩ := source hx
    rw [p]
    exact fun t => n e he (h t)
  refine ⟨made d (by rw [acts_eq]; exact distinct ht v s) ?_,?_⟩
  · intro x hx j e
    obtain ⟨_,f,g,_⟩ := d x hx
    have t : (0:ℝ) < x.t := (dv.sub i a).2.1.trans_lt f
    have r : x.t < m := (g.trans_le (dv.sub i a).2.2).trans_eq (tlen hm)
    apply c _ hx
    apply Or.inl
    rw [e] at t r
    exact ⟨j,⟨by exact_mod_cast t.le,by exact_mod_cast r.le⟩,e.symm⟩
  intro j hj q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hq
  exact ⟨fun e => c _ hx (Or.inr (Or.inl ⟨j,rng _ hj,e.symm⟩)),
    fun e => c _ hx (Or.inr (Or.inr ⟨j,rng _ hj,e.symm⟩))⟩

end Exam
end FH.DT
#print axioms FH.DT.Exam.avoiding

