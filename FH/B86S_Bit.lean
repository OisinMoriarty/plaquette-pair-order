import FH.B86S_Law
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.PB FH.R6
open scoped ENNReal
noncomputable section
namespace FH.B86S

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d

/-- Transport an H13 majorant through the exact orientation and tilted law
on the original indexing subtype. The dominating observable f is on ν. -/
theorem primitive_clock (κ g : ℝ) (Z : (F0B b ε P hor d J κ g).ι)
    (H : 𝐘.Ω × Bool → ℝ≥0∞) (f : 𝐘.Ω → ℝ≥0∞) (hf : Measurable f)
    (h : ∀ θ, H θ ≤ GZ b ε P hor d J κ Z.1 *
      (ENNReal.ofReal (FH.AR.tilt κ 18 1 (gtF D ε) J Z.1 θ.1))⁻¹ * f θ.1) :
    (∫⁻ θ, H θ ∂((famC (F0B b ε P hor d J κ g)).lab Z).π₀) ≤
    ∫⁻ ω, f ω ∂FH.AR.nu 𝐘 (P.τ * P.μ) 1 J Z.1 := by
  let bit := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)
  haveI : IsProbabilityMeasure bit := ⟨by
    unfold bit; rw [Measure.smul_apply, Measure.count_univ]; simp [ENNReal.inv_mul_cancel]⟩
  let μ := piZ 𝐘 (P.τ * P.μ) κ 18 1 (gtF D ε) J Z.1
  let u := fun ω : 𝐘.Ω => GZ b ε P hor d J κ Z.1 *
      (ENNReal.ofReal (FH.AR.tilt κ 18 1 (gtF D ε) J Z.1 ω))⁻¹ * f ω
  have hm : Measurable u :=
    (measurable_const.mul ((FH.AR.tilt_meas (by norm_num : (0:ℝ) ≤ 1)).ennreal_ofReal.inv)).mul hf
  calc
    _ ≤ ∫⁻ θ, u θ.1 ∂μ.prod bit := lintegral_mono h
    _ = ∫⁻ ω, u ω ∂μ := ignore_bit μ bit u hm
    _ = _ := pi_cancel 𝐘 (by norm_num : (0:ℝ) ≤ 1) Z.2.2.2.1 Z.2.2.2.2 f hf
end FH.B86S
#print axioms FH.B86S.primitive_clock
