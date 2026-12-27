/-
FH.W13_Law. The first two clauses of `Interface.H7`: Z_per is positive and finite, and the law of (H10) is a
probability measure. The third clause (comparison with the exact trace) is NOT proved here; `h7_of` names it.
-/
import FH.W13_Need
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  {c : Cst} {A R₀ : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {h : ℕ → ℝ} {N : ℕ}

theorem scal_le (o : Output b ε P hor d J c A R₀ r ρ τ h N) (γ : HB d J) :
    |((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re| ≤ Fintype.card (RC d J) := by
  have e : Jet.zeroProbe ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) =
      (Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ := by
    unfold PotJ.on
    rw [FH.C86Z.zero_sumJ]
    unfold Pot.on
    refine tsum_congr fun a => ?_
    unfold PotJ.read
    split
    · exact map_zero _
    · exact (C86Z.Physical.torus_proj b ε P hor d J c.κ r ρ τ c R₀ N).1 a γ ∅
  rw [← e]
  exact (Complex.abs_re_le_norm _).trans ((FH.V84Z.zero_le_mass _).trans (pot_sum o Finset.univ γ ∅))

theorem law_ok (hτ : 0 ≤ P.τ) (o : Output b ε P hor d J c A R₀ r ρ τ h N) :
    0 < Interface.Zeff b ε P hor d J c R₀ N ∧ IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N) := by
  haveI : IsFiniteMeasure (muB (d := d) P J 0 ∅) := FH.PF.finB hτ le_rfl zero_le_one ∅
  have m : Measurable fun γ : HB d J => Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re :=
    Real.measurable_exp.comp (scal_meas o)
  have i : Integrable (fun γ : HB d J => Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
      (muB P J 0 ∅) := by
    refine Integrable.of_bound (C := Real.exp (Fintype.card (RC d J))) m.aestronglyMeasurable (ae_of_all _ fun γ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (scal_le o γ))
  have hz : muB (d := d) P J 0 ∅ ≠ 0 := by
    intro h0
    have := FH.HY.static_low (d := d) (J := J) P 0
    rw [h0] at this
    simp at this
  have p : 0 < Interface.Zeff b ε P hor d J c R₀ N := by
    unfold Interface.Zeff
    haveI : NeZero (muB (d := d) P J 0 ∅) := ⟨hz⟩
    exact integral_exp_pos i
  refine ⟨p,⟨?_⟩⟩
  unfold Interface.law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (i.div_const _)
    (ae_of_all _ fun γ => div_nonneg (Real.exp_pos _).le p.le), integral_div]
  change ENNReal.ofReal (Interface.Zeff b ε P hor d J c R₀ N / Interface.Zeff b ε P hor d J c R₀ N) = 1
  rw [div_self p.ne', ENNReal.ofReal_one]

/-- H7 is reduced to its third clause; that clause is INPUT and is a hypothesis here. -/
theorem h7_of (hτ : 0 ≤ P.τ) (o : Output b ε P hor d J c A R₀ r ρ τ h N) {η : ℝ} {Zex : Jet (Coord T (Pl d) E)}
    (compare : (Zex - Interface.effJ b ε P hor d J c R₀ r ρ τ N).mass ≤ η * Interface.Zeff b ε P hor d J c R₀ N) :
    Interface.H7 b ε P hor d J c R₀ r ρ τ N η Zex :=
  ⟨(law_ok hτ o).1,(law_ok hτ o).2,compare⟩

#print axioms law_ok
end FH.W13.Phys
