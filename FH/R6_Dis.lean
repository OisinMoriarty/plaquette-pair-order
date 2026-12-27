/-
FH.R6_Dis: if `∫⁻ H dμ = ∫⁻ (∫⁻ H dκ_e) ρ(de)` for every measurable `H ≥ 0`, then for every integrable complex `F`: `e ↦ ∫ F dκ_e` is `ρ`-integrable and `∫ F dμ = ∫ (∫ F dκ_e) ρ(de)` (`dis`). No axioms, no `sorry`.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R6
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} {ρ : Measure E} {κ : E → Measure Ω}
structure Dg (μ : Measure Ω) (ρ : Measure E) (κ : E → Measure Ω) : Prop where
  me : ∀ H : Ω → ℝ≥0∞, Measurable H → Measurable fun e => ∫⁻ ω, H ω ∂κ e
  eq : ∀ H : Ω → ℝ≥0∞, Measurable H → ∫⁻ ω, H ω ∂μ = ∫⁻ e, ∫⁻ ω, H ω ∂κ e ∂ρ
theorem Dg.ae (h : Dg μ ρ κ) {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) : ∀ᵐ e ∂ρ, ∀ᵐ ω ∂κ e, p ω := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have q := h.eq (N.indicator 1) (measurable_one.indicator h2)
  rw [lintegral_indicator_one h2, h3] at q
  have := (lintegral_eq_zero_iff (h.me _ (measurable_one.indicator h2))).1 q.symm
  filter_upwards [this] with e he
  rw [lintegral_indicator_one h2] at he
  exact measure_mono_null h1 he
theorem Dg.int (h : Dg μ ρ κ) {F : Ω → ℂ} (mF : Measurable F) (hF : Integrable F μ) : ∀ᵐ e ∂ρ, Integrable F (κ e) := by
  have m : Measurable fun ω => ‖F ω‖ₑ := mF.enorm
  have q := h.eq _ m
  have f : ∫⁻ ω, ‖F ω‖ₑ ∂μ < ⊤ := hF.2
  rw [q] at f
  filter_upwards [ae_lt_top (h.me _ m) f.ne] with e he
  exact ⟨mF.aestronglyMeasurable, he⟩
theorem Dg.real (h : Dg μ ρ κ) {f : Ω → ℝ} (mf : Measurable f) (hf : Integrable f μ) (hi : ∀ᵐ e ∂ρ, Integrable f (κ e)) :
    Integrable (fun e => ∫ ω, f ω ∂κ e) ρ ∧ ∫ ω, f ω ∂μ = ∫ e, ∫ ω, f ω ∂κ e ∂ρ := by
  have m1 : Measurable fun ω => ENNReal.ofReal (f ω) := ENNReal.measurable_ofReal.comp mf
  have m2 : Measurable fun ω => ENNReal.ofReal (-f ω) := ENNReal.measurable_ofReal.comp mf.neg
  have b : ∀ {φ : Ω → ℝ}, Integrable φ μ → ∫⁻ ω, ENNReal.ofReal (φ ω) ∂μ < ⊤ := fun {φ} hφ =>
    lt_of_le_of_lt (lintegral_mono fun ω => by rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)) hφ.2
  have f1 := b hf; have f2 := b hf.neg
  have f2 : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ < ⊤ := f2
  have q1 := h.eq _ m1; have q2 := h.eq _ m2
  have g1 := f1; have g2 := f2
  rw [q1] at g1; rw [q2] at g2
  have i1 := integrable_toReal_of_lintegral_ne_top (h.me _ m1).aemeasurable g1.ne
  have i2 := integrable_toReal_of_lintegral_ne_top (h.me _ m2).aemeasurable g2.ne
  have e : (fun e => ∫ ω, f ω ∂κ e) =ᵐ[ρ] fun e => (∫⁻ ω, ENNReal.ofReal (f ω) ∂κ e).toReal - (∫⁻ ω, ENNReal.ofReal (-f ω) ∂κ e).toReal := by
    filter_upwards [hi] with e he
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part he
  refine ⟨(i1.sub i2).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_sub i1 i2, integral_toReal (h.me _ m1).aemeasurable (ae_lt_top (h.me _ m1) g1.ne), integral_toReal (h.me _ m2).aemeasurable (ae_lt_top (h.me _ m2) g2.ne), ← q1, ← q2]
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf
theorem Dg.meas (h : Dg μ ρ κ) {F : Ω → ℂ} (mF : Measurable F) (hF : Integrable F μ) :
    Integrable (fun e => ∫ ω, F ω ∂κ e) ρ ∧ ∫ ω, F ω ∂μ = ∫ e, ∫ ω, F ω ∂κ e ∂ρ := by
  have hi := h.int mF hF
  have r := h.real (Complex.measurable_re.comp mF) hF.re (hi.mono fun e he => he.re)
  have i := h.real (Complex.measurable_im.comp mF) hF.im (hi.mono fun e he => he.im)
  have sp : ∀ ν : Measure Ω, Integrable F ν → ∫ ω, F ω ∂ν = ((∫ ω, (F ω).re ∂ν : ℝ) : ℂ) + ((∫ ω, (F ω).im ∂ν : ℝ) : ℂ) * Complex.I := fun ν hν => (integral_re_add_im hν).symm
  have e : (fun e => ∫ ω, F ω ∂κ e) =ᵐ[ρ] fun e => ((∫ ω, (F ω).re ∂κ e : ℝ) : ℂ) + ((∫ ω, (F ω).im ∂κ e : ℝ) : ℂ) * Complex.I := hi.mono fun e he => sp _ he
  have i1 : Integrable (fun e => ((∫ ω, (F ω).re ∂κ e : ℝ) : ℂ)) ρ := r.1.ofReal
  have i2 : Integrable (fun e => ((∫ ω, (F ω).im ∂κ e : ℝ) : ℂ) * Complex.I) ρ := i.1.ofReal.mul_const _
  refine ⟨(i1.add i2).congr e.symm, ?_⟩
  have r2 : ∫ ω, (F ω).re ∂μ = ∫ e, ∫ ω, (F ω).re ∂κ e ∂ρ := r.2
  have i2' : ∫ ω, (F ω).im ∂μ = ∫ e, ∫ ω, (F ω).im ∂κ e ∂ρ := i.2
  rw [integral_congr_ae e, integral_add i1 i2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, sp μ hF, r2, i2']
/-- **the complex form** -/
theorem dis (h : Dg μ ρ κ) {F : Ω → ℂ} (hF : Integrable F μ) : Integrable (fun e => ∫ ω, F ω ∂κ e) ρ ∧ ∫ ω, F ω ∂μ = ∫ e, ∫ ω, F ω ∂κ e ∂ρ := by
  obtain ⟨F', s, a⟩ := hF.1
  have k := h.meas s.measurable (hF.congr a)
  have e : (fun e => ∫ ω, F ω ∂κ e) =ᵐ[ρ] fun e => ∫ ω, F' ω ∂κ e := (h.ae a).mono fun e he => integral_congr_ae he
  exact ⟨k.1.congr e.symm, by rw [integral_congr_ae a, integral_congr_ae e]; exact k.2⟩
end FH.R6
#print axioms FH.R6.dis
