/-
Every record that is unrestricted at depth zero gives a side prescription whenever its action times are distinct and nonintegral.
-/
import FH.DT_ProbeLocal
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


def Distinct (L : List Action) := L.Pairwise (fun a b => a.t ≠ b.t)

theorem on_rim {a : Action} (h : a.u.x ∈ Q.sites) (ht : Q.t0 < a.t) (hu : a.t < Q.t1)
    (k : ∃ f, faceDepth Q f a.u.x a.t ≤ 0) : a.u.x ∈ FH.BR.ring Q := by
  refine Finset.mem_filter.2 ⟨h,?_⟩
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem_s.1 h
  obtain ⟨f,k⟩ := k
  cases f <;> simp only [faceDepth] at k
  · have t : a.u.x.1 ≤ Q.x1 := by exact_mod_cast (sub_nonpos.1 k)
    omega
  · have t : Q.x1 + Q.L1 - 1 ≤ a.u.x.1 := by exact_mod_cast (sub_nonpos.1 k)
    omega
  · have t : a.u.x.2 ≤ Q.x2 := by exact_mod_cast (sub_nonpos.1 k)
    omega
  · have t : Q.x2 + Q.L2 - 1 ≤ a.u.x.2 := by exact_mod_cast (sub_nonpos.1 k)
    omega
  · linarith
  · linarith

theorem made (h : Unrestricted 0 Q lam) (s : Distinct lam.acts)
    (n : ∀ a ∈ lam.acts, ∀ j : ℤ, a.t ≠ j) :
    Wall Q lam.timed := by
  refine ⟨⟨?_,?_,List.pairwise_map.2 s,?_,?_⟩,?_⟩
  · intro q hq u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hq
    obtain rfl := List.mem_singleton.1 hu
    obtain ⟨b,c,d,k⟩ := h a ha
    exact on_rim b c d k
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hq
    exact ⟨(h a ha).2.1,(h a ha).2.2.1⟩
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hq
    exact n a ha
  · intro q hq x
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hq
    simp only [List.filter_cons,List.filter_nil]
    split <;> rfl
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hq
    exact ⟨a.u,rfl,rfl⟩

def pres (m : ℕ) (w : Word) (L : List Ev) (Q : Box) :=
  (piece m w L Q w w).timed

def ThinPiece (m : ℕ) (Q : Box) := Q.L1 < m ∧ Q.L2 < m

end Exam
end FH.DT
#print axioms FH.DT.Exam.made

