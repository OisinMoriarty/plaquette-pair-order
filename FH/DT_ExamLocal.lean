/-
Local majorants for the observed partition. Ill-formed crossing schedules are assigned zero before integrating any interior paths.
-/
import FH.DT_ExamSafe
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


def restrict (R : Finset Site) (w : Word) : XR R := fun x => w x

theorem restore (h : ∀ x, x ∉ R → w x = .e) : exw R (restrict R w) = w := by
  funext x
  by_cases k : x ∈ R <;> simp [exw,restrict,k,h]

def sampled (P : Params) (Φ : FHG.MPot) (Q : Box) (π : List Timed)
    (u : ℕ → ℝ) (T : Finset ℕ) (z : Wd Q.sites) :=
  sample P Φ Q π (tests Q u T) (restrict Q.sites z.1.1) (restrict Q.sites z.1.2)

def admissible (P : Params) (Φ : FHG.MPot) (τ D : ℝ) (Q : Box) (π : List Timed)
    (u : ℕ → ℝ) (T : Finset ℕ) : Integrand :=
  if good τ Q π u T then fun M => er (Real.exp D) * ∑' z, sampled P Φ Q π u T z M
  else fun _ => 0

def ceiling (P : Params) (τ C e D : ℝ) (Q : Box) (T : Finset ℕ) :=
  er (Real.exp ((4 * (Q.sites.card:ℝ) + D) + Inspect.charge P τ C e Q T))

theorem local_mm (h : FHGR.U.PotOkM P.ε₀ Φ) :
    MM (admissible P Φ τ D Q π u T) := by
  unfold admissible
  split
  · intro n ev
    exact measurable_const.mul (Measurable.ennreal_tsum fun z =>
      (show MM (sampled P Φ Q π u T z) from sample_mm h) n ev)
  exact fun _ _ => measurable_const

theorem ceiling_le (h : FHGR.U.PotOkM P.ε₀ Φ)
    (c : Local P Φ m τ C e) (r : PieceDomain m Q) (s : Spaced u)
    (v : ∀ j ∈ T, Q.t0 ≤ u j ∧ u j ≤ Q.t1) :
    J Q.t0 Q.t1 (admissible P Φ τ D Q π u T) ≤ ceiling P τ C e D Q T := by
  have a : ∀ z, MM (sampled P Φ Q π u T z) := fun z => sample_mm h
  have b : MM (fun M => ∑' z, sampled P Φ Q π u T z M) :=
    fun n ev => Measurable.ennreal_tsum fun z => a z n ev
  unfold admissible
  split
  · rename_i g
    rw [J_mul b,J_tsum a]
    have d : (∑' z, J Q.t0 Q.t1 (sampled P Φ Q π u T z)) ≤
        16 ^ Q.sites.card * er (Real.exp (Inspect.charge P τ C e Q T)) :=
      (ENNReal.tsum_le_tsum fun z : Wd Q.sites => c r g.1 s v g.2 (restrict Q.sites z.1.1)
        (restrict Q.sites z.1.2)).trans (Wd_sum _ _)
    refine le_trans (mul_le_mul_left' (d.trans (mul_le_mul_right' (pow16 _) _)) _) ?_
    unfold ceiling
    rw [er_exp,er_exp,← add_assoc,add_comm D]
  simp [J]

end Exam
end FH.DT
#print axioms FH.DT.Exam.ceiling_le

