/-
  The interior continuity equation with exactly the prescribed and free pin sources, for arbitrary localized tests.
-/
import FH.SH_HRule
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}


def srcAt (H : Observer) (fl : FreeList) (x : Site) (κ : ℝ → ℝ) :=
  rawSrc fl x κ + forced H x κ

theorem raw_eq (hf : good H fl) (x : Site) (κ : ℝ → ℝ) :
    rawSrc fl x κ =
      (∑ i, impact x κ (tmE (fl.2.1 i,fl.2.2 i))) +
      (∑ i, span x true κ (move 0 (fl.2.1 i,fl.2.2 i))) +
      ∑ i, span x false κ (move 1 (fl.2.1 i,fl.2.2 i)) := by
  simp only [←Finset.sum_add_distrib,rawSrc]
  exact Finset.sum_congr rfl fun i _ => (move_src (Q:=H.Q)
    (y:=(fl.2.1 i,fl.2.2 i)) (hf i) x κ).symm

theorem forced_eq (hg : GraphOk H.Q H.G) (hw : Unrestricted 16 H.Q H.lam)
    {x : Site} (hi : Inner H.Q x κ) (fl : FreeList) :
    forced H x κ =
      record x κ (H.hist fl).pres + ((∑ e ∈ active H, stem x κ H.G e) +
      (∑ e ∈ active H, span x true κ (hop 0 H.G e)) +
      ∑ e ∈ active H, span x false κ (hop 1 H.G e)) := by
  rw [hi.pres_sum hw,←hi.rule hg,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun e _ => (hop_src hg e x κ).symm)

theorem balance (hg : GraphOk H.Q H.G) (hw : Unrestricted 16 H.Q H.lam)
    (hf : good H fl) {x : Site} (hi : Inner H.Q x κ) :
    response H fl x κ +
      (carry H 0 fl κ (nbr x true) - carry H 0 fl κ x) +
      (carry H 1 fl κ (nbr x false) - carry H 1 fl κ x) = srcAt H fl x κ := by
  rw [response,carry_span,carry_span,stock,stock,record_total,srcAt,raw_eq hf,forced_eq hg hw hi fl]
  ring

theorem src_empty (hg : H.G = Graph.empty) (hf : ∀ i, (fl.2.2 i).isPin = false)
    (x : Site) (κ : ℝ → ℝ) : srcAt H fl x κ = 0 := by
  have h₁ : rawSrc fl x κ = 0 := by simp [rawSrc,localSrc,hf]
  have h₂ : forced H x κ = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h : H.G.N = 0 := by rw [hg];rfl
    have := i.isLt
    omega
  rw [srcAt,h₁,h₂,add_zero]

#print axioms balance
#print axioms src_empty
end FH.QG.SH.MF.Tr
