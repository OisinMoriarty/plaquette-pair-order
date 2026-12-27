/-
H.13, analytic steps at fixed site, bond and cell labels.
First bound a complete coefficient representation at one history.
Only then use Cauchy on the two simultaneous measurable majorants.
-/
import FH.J86M_BV
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology
noncomputable section
namespace FH.J86M

/-- Integrability is part of the conclusion. A zero integral by
convention for a nonintegrable function cannot discharge this property. -/
structure L1Budget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℂ) (b : ℝ) : Prop where
  int : Integrable Z P
  le : (∫ ω, ‖Z ω‖ ∂P) ≤ b

namespace L1Budget
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z Y : Ω → ℂ} {b c : ℝ}

theorem mono (h : L1Budget P Z b) (hbc : b ≤ c) : L1Budget P Z c :=
  ⟨h.int, h.le.trans hbc⟩

theorem congr (h : L1Budget P Z b) (he : Z =ᵐ[P] Y) : L1Budget P Y b := by
  refine ⟨h.int.congr he, ?_⟩
  rw [integral_congr_ae (show (fun ω => ‖Y ω‖) =ᵐ[P] (fun ω => ‖Z ω‖) from
    he.symm.mono fun _ hx => congrArg norm hx)]
  exact h.le

theorem norm_integral (h : L1Budget P Z b) : ‖∫ ω, Z ω ∂P‖ ≤ b :=
  (norm_integral_le_integral_norm _).trans h.le

theorem real_part (h : L1Budget P Z b) : |(∫ ω, Z ω ∂P).re| ≤ b :=
  (Complex.abs_re_le_norm _).trans h.norm_integral

theorem sum {ι : Type*} (s : Finset ι) (Z : ι → Ω → ℂ) (b : ι → ℝ)
    (h : ∀ i ∈ s, L1Budget P (Z i) (b i)) :
    L1Budget P (fun ω => ∑ i ∈ s, Z i ω) (∑ i ∈ s, b i) := by
  have hi := integrable_finset_sum s fun i hi => (h i hi).int
  have hj : ∀ i ∈ s, Integrable (fun ω => ‖Z i ω‖) P := fun i hi => (h i hi).int.norm
  refine ⟨hi, (integral_mono hi.norm (integrable_finset_sum s hj) (fun _ => norm_sum_le _ _)).trans ?_⟩
  rw [integral_finset_sum s hj]
  exact Finset.sum_le_sum fun i hi => (h i hi).le

end L1Budget

/-- Test against any two bounds on the two interval families, at a
single history. No integral over histories occurs in this definition. -/
def Controls (G H : ℝ → ℝ → ℝ) (z : ℂ) (m : ℝ) : Prop :=
  ∀ b c, Bounds G b → Bounds H c → ‖z‖ ≤ m * (b * c)

namespace Controls
variable {G H : ℝ → ℝ → ℝ} {z : ℂ} {m M : ℝ}

theorem mono (h : Controls G H z m) (hm : m ≤ M) : Controls G H z M :=
  fun b c hb hc => (h b c hb hc).trans
    (mul_le_mul_of_nonneg_right hm (mul_nonneg hb.nonneg hc.nonneg))

theorem sum {ι : Type*} (s : Finset ι) (Z : ι → ℂ) (a : ι → ℝ)
    (h : ∀ i ∈ s, Controls G H (Z i) (a i)) (ha : (∑ i ∈ s, a i) ≤ M) :
    Controls G H (∑ i ∈ s, Z i) M := by
  refine Controls.mono ?_ ha
  intro b c hb hc
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi b c hb hc)

/-- A representation can be chosen separately at each history.
Integrability of its complex integrand follows from its scalar mass bound
whenever the interval families have finite bounds. -/
theorem integrate {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    {Z : Θ → ℂ} {a : Θ → ℝ}
    (hZ : AEStronglyMeasurable Z ν) (hi : Integrable a ν)
    (h : ∀ᵐ i ∂ν, Controls G H (Z i) (a i)) (ha : (∫ i, a i ∂ν) ≤ M) :
    (∀ b c, Bounds G b → Bounds H c → Integrable Z ν) ∧
    Controls G H (∫ i, Z i ∂ν) M := by
  have core (b c : ℝ) (hb : Bounds G b) (hc : Bounds H c) :
      ∀ᵐ i ∂ν, ‖Z i‖ ≤ a i * (b * c) :=
    h.mono fun _ h' => h' b c hb hc
  constructor
  · exact fun b c hb hc => (hi.mul_const (b*c)).mono' hZ (core b c hb hc)
  · intro b c hb hc
    refine (norm_integral_le_of_norm_le (hi.mul_const (b*c)) (core b c hb hc)).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right ha (mul_nonneg hb.nonneg hc.nonneg)

/-- Also covers a limiting value, or an infimum over representations
approximated by a sequence of costs. -/
theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {Z : ι → ℂ} {a : ι → ℝ}
    (h : ∀ᶠ i in l, Controls G H (Z i) (a i)) (hz : Tendsto Z l (𝓝 z))
    (ha : Tendsto a l (𝓝 M)) : Controls G H z M := by
  intro b c hb hc
  exact le_of_tendsto_of_tendsto hz.norm (ha.mul tendsto_const_nhds)
    (h.mono fun _ h' => h' b c hb hc)

end Controls

section Outer
variable {L : ℕ} {Q : FH.HR.Path L}
  {G H : ℝ → ℝ → Q.Ω → ℝ} {b c m : ℝ}

/-- A nonnegative representative can be obtained even though SupL2
directly assumes measurability only for the square of its witness. -/
theorem majorant (h : Q.SupL2 G b) :
    ∃ g : Q.Ω → ℝ, MemLp g 2 Q.ℙ ∧ (∀ ω, 0 ≤ g ω) ∧
      (∀ᵐ ω ∂Q.ℙ, Bounds (fun s t => G s t ω) (g ω)) ∧
      0 ≤ b ∧ ∫ ω, g ω ^ 2 ∂Q.ℙ ≤ b ^ 2 := by
  obtain ⟨g, hi, hm, hb, he⟩ := h
  refine ⟨fun ω => |g ω|, ?_, fun _ => abs_nonneg _, ?_, hb, ?_⟩
  · have me : AEStronglyMeasurable (fun ω => |g ω|) Q.ℙ := by
      simpa only [Real.sqrt_sq_eq_abs] using Real.continuous_sqrt.comp_aestronglyMeasurable hi.1
    refine (integrable_norm_rpow_iff me two_ne_zero ENNReal.ofNat_ne_top).mp ?_
    simpa using hi
  · filter_upwards [hm] with ω hω
    exact fun s t hs hst ht => (hω s t hs hst ht).trans (le_abs_self _)
  · simpa only [sq_abs] using he

/-- Cauchy with the product of the actual two budgets. The resulting
integrable envelope is simultaneous in all sample and coefficient choices. -/
theorem cauchy_envelope (hG : Q.SupL2 G b) (hH : Q.SupL2 H c) :
    ∃ e : Q.Ω → ℝ, Integrable e Q.ℙ ∧ (∀ ω, 0 ≤ e ω) ∧
      (∫ ω, e ω ∂Q.ℙ) ≤ b * c ∧
      ∀ᵐ ω ∂Q.ℙ, ∀ z m, Controls (fun s t => G s t ω) (fun s t => H s t ω) z m →
        ‖z‖ ≤ m * e ω := by
  obtain ⟨g, mg, g0, hg, hb, eg⟩ := majorant hG
  obtain ⟨h, mh, h0, hh, hc, eh⟩ := majorant hH
  refine ⟨fun ω => g ω * h ω, mg.integrable_mul mh, fun ω => mul_nonneg (g0 ω) (h0 ω), ?_, ?_⟩
  · have step := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (f := g) (g := h) (μ := Q.ℙ) (Eventually.of_forall g0) (Eventually.of_forall h0)
      (by simpa using mg) (by simpa using mh)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at step
    refine step.trans ?_
    have x := Real.sqrt_le_sqrt eg
    have y := Real.sqrt_le_sqrt eh
    rw [Real.sqrt_sq hb] at x
    rw [Real.sqrt_sq hc] at y
    exact mul_le_mul x y (Real.sqrt_nonneg _) hb
  · filter_upwards [hg, hh] with ω hω hω'
    exact fun _ _ hz => hz _ _ hω hω'

theorem cauchy_fixed {Z : Q.Ω → ℂ} (hG : Q.SupL2 G b) (hH : Q.SupL2 H c)
    (hm : 0 ≤ m) (hZ : AEStronglyMeasurable Z Q.ℙ)
    (hz : ∀ᵐ ω ∂Q.ℙ, Controls (fun s t => G s t ω) (fun s t => H s t ω) (Z ω) m) :
    L1Budget Q.ℙ Z (m * (b * c)) := by
  obtain ⟨e, hi, -, he, hu⟩ := cauchy_envelope hG hH
  have h : ∀ᵐ ω ∂Q.ℙ, ‖Z ω‖ ≤ m * e ω := by
    filter_upwards [hu, hz] with ω hω hω'
    exact hω _ _ hω'
  have int := (hi.const_mul m).mono' hZ h
  refine ⟨int, (integral_mono_ae int.norm (hi.const_mul m) h).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hm

/-- Uniformly charged approximants may converge on a single event.
The limit is measurable and integrable, and the expectations converge. -/
theorem cauchy_limit {Z : ℕ → Q.Ω → ℂ} {Y : Q.Ω → ℂ}
    (hG : Q.SupL2 G b) (hH : Q.SupL2 H c) (hm : 0 ≤ m)
    (hZ : ∀ n, AEStronglyMeasurable (Z n) Q.ℙ)
    (hz : ∀ n, ∀ᵐ ω ∂Q.ℙ, Controls (fun s t => G s t ω) (fun s t => H s t ω) (Z n ω) m)
    (hl : ∀ᵐ ω ∂Q.ℙ, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))) :
    L1Budget Q.ℙ Y (m * (b * c)) ∧
    Tendsto (fun n => ∫ ω, Z n ω ∂Q.ℙ) atTop (𝓝 (∫ ω, Y ω ∂Q.ℙ)) := by
  constructor
  · refine cauchy_fixed hG hH hm (aestronglyMeasurable_of_tendsto_ae atTop hZ hl) ?_
    filter_upwards [ae_all_iff.mpr hz, hl] with ω hω hω'
    exact Controls.limit (Eventually.of_forall hω) hω' tendsto_const_nhds
  · obtain ⟨e, hi, -, -, hu⟩ := cauchy_envelope hG hH
    refine tendsto_integral_of_dominated_convergence (fun ω => m * e ω) hZ (hi.const_mul m) ?_ hl
    intro n
    filter_upwards [hu, hz n] with ω hω hω'
    exact hω _ _ hω'

end Outer
end FH.J86M
#print axioms FH.J86M.L1Budget.mono
#print axioms FH.J86M.L1Budget.congr
#print axioms FH.J86M.L1Budget.norm_integral
#print axioms FH.J86M.L1Budget.real_part
#print axioms FH.J86M.L1Budget.sum
#print axioms FH.J86M.Controls.mono
#print axioms FH.J86M.Controls.sum
#print axioms FH.J86M.Controls.integrate
#print axioms FH.J86M.Controls.limit
#print axioms FH.J86M.majorant
#print axioms FH.J86M.cauchy_envelope
#print axioms FH.J86M.cauchy_fixed
#print axioms FH.J86M.cauchy_limit
