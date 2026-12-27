/-
Summing the active rates in both directions proves the supersolution inequality for the zero-field probe.
-/
import FH.DT_ProbeRate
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

namespace Probe
open Classical FH.F4 FH.BR
variable {X ι : Type} [Fintype X] [DecidableEq X]
variable {v : X → ℝ} {I : Finset ι} {k : ι → ℝ} {m : ι → X → Option X}
variable {r s t T : ℝ}

variable {R : Finset Site} {a b : ℝ} {P : Params} {Q : Box} {W : Word} {σ ρ : XR R} {x y : Site}
variable {E : Finset Site} {d : Bool} {A B C D : Letter} {u : Timed}

def jump (P : Params) (u : Eu (XR R)) (σ : XR R) (e : FreeEvent) : ℝ :=
  kE P 0 0 R e * opt u (stR R e.units σ)

theorem single_axis (hw : Squares.frozen R W) (ht : t ∈ Set.Icc 0 (span P.τ))
    (σ : XR R) (E : Finset Site) (d : Bool) :
    ∑ x ∈ R, ∑ q : Letter × Letter, ∑ q' : Letter × Letter,
      jump P (envelope (charge P E W) t) σ (.move x d q.1 q.2 q'.1 q'.2) ≤
      512 * (scar E W σ).card * (P.τ * (Real.exp 1 * envelope (charge P E W) t σ)) := by
  let U := scar E W σ
  let z := P.τ * (Real.exp 1 * envelope (charge P E W) t σ)
  let ok (x : Site) := x ∈ U ∨ nbr x d ∈ U
  have hp := P.hτ
  have nn : 0 ≤ envelope (charge P E W) t σ := (Real.exp_pos _).le
  have hz : 0 ≤ z := by unfold z; positivity
  have a : ((R.filter ok).card:ℝ) ≤ (U.card:ℝ) + U.card := by
    exact_mod_cast scar_contacts (R:=R) U d
  refine le_trans (b:=∑ x ∈ R, if ok x then 256 * z else 0) ?_ ?_
  · refine Finset.sum_le_sum fun x _ => ?_
    refine le_trans (b:=∑ _ : Letter × Letter, ∑ _ : Letter × Letter, if ok x then z else 0) ?_ ?_
    · exact Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ =>
        unit_rate hw ht x d q.1 q.2 q'.1 q'.2
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,show Fintype.card Letter = 4 from rfl,
        nsmul_eq_mul]
      split <;> norm_num
      linarith
  · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 256*z)).trans (le_of_eq ?_)
    change _ = 512 * U.card * z
    ring

theorem all_moves (hw : Squares.frozen R W) (ht : t ∈ Set.Icc 0 (span P.τ))
    (σ : XR R) (E : Finset Site) :
    ∑ e ∈ evs R, jump P (envelope (charge P E W) t) σ e ≤
    envelope (charge P E W) t σ * (speed P.τ * (scar E W σ).card) := by
  rw [evs_sum, Finset.sum_comm]
  have zero (x : Site) (q : Letter × Letter) :
      jump P (envelope (charge P E W) t) σ (.pin x q.1 q.2) = 0 := by
    simp [jump,kE,amplitude]
  simp only [zero,Finset.sum_const_zero,add_zero]
  refine (Finset.sum_le_sum fun d _ => single_axis hw ht σ E d).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,speed]
  ring

theorem upper (hw : Squares.frozen R W) (P : Params) (E : Finset Site) :
    Upper (fun σ => vE P 0 R (exw R σ)) (evs R) (kE P 0 0 R)
      (fun e => stR R e.units) (charge P E W) (span P.τ) := by
  intro t ht σ
  rw [gn_ap]
  have ha := mul_le_mul_of_nonneg_right (diagonal P R (exw R σ))
    (show 0 ≤ envelope (charge P E W) t σ from (Real.exp_pos _).le)
  refine (add_le_add ha (all_moves hw ht σ E)).trans (le_of_eq ?_)
  change _ = envelope (charge P E W) t σ * (diag P R + speed P.τ * (scar E W σ).card)
  ring

theorem neutral (h : ∀ v ∈ u.us, v.x ∈ E) (W : Word) (P : Params) :
    Neutral (R:=R) (charge P E W) u := by
  intro σ ρ ha
  simp only [charge,scar_stay ha h W]

end Probe
end FH.DT
#print axioms FH.DT.Probe.upper

