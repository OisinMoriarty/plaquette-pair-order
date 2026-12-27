/-
A comparison function for the bare generator in the checkerboard probe. The jump rate pays only for disagreements and boundary sites.
-/
import FH.DT_Defects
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

def speed (τ : ℝ) : ℝ := 1024 * τ * Real.exp 1
def span (τ : ℝ) : ℝ := 1 / (2*(1+speed τ))
def diag (P : Params) (R : Finset Site) : ℝ := P.τ * |P.μ| * (2 * R.card)
def charge (P : Params) (E : Finset Site) (W : Word) {R : Finset Site} (σ : XR R) : ℝ :=
  diag P R + speed P.τ * (scar E W σ).card

theorem speed_pos (P : Params) : 0 < speed P.τ := by have := P.hτ; unfold speed; positivity
theorem span_pos (P : Params) : 0 < span P.τ := by have := speed_pos P; unfold span; positivity
theorem span_small (P : Params) : span P.τ ≤ 1/2 := by
  have h := speed_pos P
  rw [span,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem bump (ht : t ∈ Set.Icc 0 (span P.τ))
    (h : stR R (.move x d A B C D : FreeEvent).units σ = some ρ) :
    envelope (charge P E W) t ρ ≤ Real.exp 1 * envelope (charge P E W) t σ := by
  have sp := speed_pos P
  have a := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scar_jump h E W) sp.le) ht.1
  have b := (le_div_iff₀ (by positivity : 0 < 2*(1+speed P.τ))).1 ht.2
  change Real.exp _ ≤ _ * Real.exp _
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold charge
  linarith [ht.1]

theorem unit_rate (hw : Squares.frozen R W) (ht : t ∈ Set.Icc 0 (span P.τ))
    (x : Site) (d : Bool) (A B C D : Letter) :
    let e := FreeEvent.move x d A B C D
    kE P 0 0 R e * opt (envelope (charge P E W) t) (stR R e.units σ) ≤
      if x ∈ scar E W σ ∨ nbr x d ∈ scar E W σ then
        P.τ * (Real.exp 1 * envelope (charge P E W) t σ) else 0 := by
  let e := FreeEvent.move x d A B C D
  have he : 0 ≤ envelope (charge P E W) t σ := (Real.exp_pos _).le
  have hp := P.hτ
  have nn : 0 ≤ (if x ∈ scar E W σ ∨ nbr x d ∈ scar E W σ then
      P.τ * (Real.exp 1 * envelope (charge P E W) t σ) else 0) := by split <;> positivity
  change kE P 0 0 R e * opt _ (stR R e.units σ) ≤ _
  by_cases ok : e.ok R
  · cases h : stR R e.units σ with
    | none => simpa only [opt,mul_zero] using nn
    | some ρ =>
      rw [if_pos (scar_bond hw ok h E),kE,if_pos ok]
      simp only [e,amplitude,mvE,Pi.zero_apply,ite_self,zero_mul,Real.exp_zero,mul_one,opt]
      exact mul_le_mul (by linarith) (bump ht h) (Real.exp_pos _).le hp.le
  · rw [kE,if_neg ok,zero_mul]
    exact nn

theorem diagonal (P : Params) (R : Finset Site) (w : Word) :
    vE P 0 R w ≤ diag P R := by
  have l : 0 ≤ (count R w:ℝ) := by exact_mod_cast (count_bounds R w).1
  have u : (count R w:ℝ) ≤ 2*R.card := by exact_mod_cast (count_bounds R w).2
  have hp := P.hτ
  simp only [vE,Pi.zero_apply,add_zero,diag]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le) u l (by positivity)

end Probe
end FH.DT
#print axioms FH.DT.Probe.unit_rate

