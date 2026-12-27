/-
The top majorant, even spin coefficients, and static lower estimate
transfer to the retained model without any changed constants.
-/
import FH.Clip_NP_Track_Base
import FH.HY_All
open MeasureTheory FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG (er)
open scoped ENNReal NNReal
noncomputable section
namespace FH.RiskH.NP.Spin
open FH.PF FH.HY FH.RiskH.NP.Part FH.RiskH.Part
open FH.R6.CN (LCrS LokS)
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {A C₅ R₀ : ℝ}
  {U : Pot M} {F : Fam M g} {i k N : ℕ}

variable {E : M.Ext → Prop} {S : Set M.Hist} (h : Cover M g S E)
include h

theorem top {r₀ r₁ Ct ct : ℝ} (t : TopR M ok g U r₀ r₁ Ct ct) :
    TopR (keep M S) ok g (pot S U) r₀ r₁ Ct ct := by
  have z : Z00 (keep M S) g (pot S U) = Z00 M g U :=
    lint_val h.ms (h.mu ∅) (fun ω => ‖M.w 0 ω * Complex.exp (U.tot 0 ω ∅)‖ₑ)
  unfold TopR
  rw [z]
  intro G hg n x r p d m a
  refine le_trans ?_ (t G hg n x r p d m a)
  exact (lint_val h.ms (h.mu G) (fun ω =>
    ‖M.w 0 ω * Complex.exp (U.tot 0 ω G)‖ₑ *
      ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i)))).le

theorem full (u : 1 ≤ M.mu g ∅ Set.univ) :
    1 ≤ (keep M S).mu g ∅ Set.univ := by
  have a := congrArg (fun μ : Measure M.Hist => μ Set.univ) (map_val h.ms (h.mu ∅))
  simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,Set.preimage_univ] at a
  exact u.trans a.symm.le

theorem zero (F : Fam M g) (y : Fld) :
    Zrep (Pot.zero (keep M S)) (fam S F) y = Zrep (Pot.zero M) F y := by
  have e : Pot.zero (keep M S) = pot S (Pot.zero M) := by
    dsimp only [pot,Pot.zero]
    congr 2
    all_goals funext a;exact a.elim
  rw [e,h.zrep]

omit h in
theorem spin {κ : ℝ} {Θ} (a : SpinFac F κ N Θ) :
    SpinFac (fam S F) κ N Θ := ⟨a.meas,a.low,fun i ω => a.bd i ω.1⟩

theorem mul_zero (F : Fam M g) (Θ : ∀ i, (F.lab i).Θ₀ → ℝ) (y : Fld) :
    Zrep (Pot.zero (keep M S)) (mulF (fam S F) Θ) y = Zrep (Pot.zero M) (mulF F Θ) y :=
  zero h (mulF F Θ) y

end FH.RiskH.NP.Spin
#print axioms FH.RiskH.NP.Spin.top
#print axioms FH.RiskH.NP.Spin.mul_zero
