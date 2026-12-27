/-
Passing from the finite torus prefix to the reference potential on a tested subbox costs a uniform additive constant.
-/
import FH.DT_ExamLocal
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
variable {π : List Timed} {T : Finset ℕ} {R : Finset Site}

variable {a v : Word}

theorem raw_le (g : ∀ x, FHG.PhiOnM Φ Q .open_ [] x ≤ FHG.PhiOnM Ψ Q .open_ [] x + D) :
    wL P 0 0 (FHG.PhiOnM Φ Q .open_ []) Q a v π ℓ ≤
      er (Real.exp D) * wL P 0 0 (FHG.PhiOnM Ψ Q .open_ []) Q a v π ℓ := by
  unfold wL
  dsimp only
  split
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (by rw [add_left_comm D]; exact add_le_add_left ((g _).trans_eq (add_comm _ D)) _)) (amp_prod0 _ _))
  rw [mul_zero]

theorem local_le (g : ∀ x, FHG.PhiOnM Φ Q .open_ [] x ≤ FHG.PhiOnM Ψ Q .open_ [] x + D)
    (p : good τ Q π u T) (h : ∀ x, x ∉ Q.sites → a x = .e ∧ v x = .e)
    (k : Flags Q.sites (tests Q u T) a (order π ℓ)) (s : Srt ℓ) :
    wL P 0 0 (FHG.PhiOnM Φ Q .open_ []) Q a v π ℓ ≤ admissible P Ψ τ D Q π u T ℓ := by
  rw [admissible,if_pos p]
  refine (raw_le g).trans (mul_le_mul_left' ?_ _)
  let z : Wd Q.sites := ⟨(a,v),h⟩
  refine le_trans ?_ (ENNReal.le_tsum z)
  unfold sampled
  rw [sample_list s,kept]
  dsimp only [z]
  rw [restore (fun x hx => (h x hx).1),if_pos k,density,
    restore (fun x hx => (h x hx).1),restore (fun x hx => (h x hx).2)]

end Exam
end FH.DT
#print axioms FH.DT.Exam.local_le

