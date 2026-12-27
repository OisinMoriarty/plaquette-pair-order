/-
Signed scalar on the shared law.  Off the regular part both original
scalars vanish, so no division by Γ for an absent label is needed.
-/
import FH.Axis_Scale
open MeasureTheory FH.C FH.AR FH.PA FH.PB FH.HI
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
variable (d J : ℕ) (κ g : ℝ)
local notation "𝐘" => Ysy b ε hor d
local notation "𝐙" => Ysy b ε false d

variable [NeZero d] (Z : Finset (Sl d × Fin J))

def value (ω : Hs d) (θ : (𝐘).Ω) : ℂ :=
  (((AR.tilt (Y:=(𝐘)) κ 18 1 (gtF D ε) J Z θ)⁻¹ : ℝ) : ℂ) *
    (swF b ε P hor d J 0 θ / jet (Y:=(𝐘)) (P.τ * P.μ) (J * 1) θ) *
    if veto b ε hor d J ω θ then 1 else 0

theorem cost (ω : Hs d) (θ : (𝐘).Ω) :
    f0 b ε P hor d J κ Z ω θ 0 =
    ((GZ b ε P hor d J κ Z).toReal : ℂ) * value b ε P hor d J κ Z ω θ := by
  unfold f0 value
  simp only [mul_assoc]

theorem missing (ω : Hs d) (θ : (𝐘).Ω) (h : θ ∉ Clear b ε hor d) :
    value b ε P hor d J κ Z ω θ = 0 := by
  unfold value
  rw [killed b ε P hor d J θ h,zero_div,mul_zero,zero_mul]

theorem ident (ω : Hs d) (θ : (𝐘).Ω) :
    value b ε P hor d J κ Z ω θ = value b ε P false d J κ Z ω θ := by
  by_cases h : θ ∈ Clear b ε hor d
  · unfold value
    rw [uncrossed_sw b ε P hor d J θ h,uncrossed_jet b ε hor d θ h,
      incline b ε hor d J κ Z θ, if_congr (same_veto b ε hor d J ω θ) rfl rfl]
  · exact (missing b ε P hor d J κ Z ω θ h).trans
      (missing b ε P false d J κ Z ω θ h).symm

theorem amputate (h0 : GZ b ε P hor d J κ Z ≠ 0) (h1 : GZ b ε P hor d J κ Z ≠ ⊤)
    (ω : Hs d) (θ : (𝐘).Ω) :
    (if cfg b ε false d J Z θ then value b ε P false d J κ Z ω θ else 0) =
    (if cfg b ε hor d J Z θ then f0 b ε P hor d J κ Z ω θ 0 else 0) /
      ((GZ b ε P hor d J κ Z).toReal : ℂ) := by
  have h : ((GZ b ε P hor d J κ Z).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos h0 h1).ne'
  rw [cost,ident b ε P hor d J κ Z ω θ]
  by_cases hc : cfg b ε hor d J Z θ
  · rw [if_pos hc, if_pos ((marked b ε hor d J θ).mp hc),mul_div_cancel_left₀ _ h]
  · rw [if_neg hc, if_neg (mt (marked b ε hor d J θ).mpr hc),zero_div]

omit [NeZero d] in
theorem pairLaw (h0 : GZ b ε P hor d J κ Z ≠ 0) (h1 : GZ b ε P hor d J κ Z ≠ ⊤) :
    (cropped b ε P false d J κ Z).prod ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) =
    ENNReal.ofReal (GZ b ε P hor d J κ Z).toReal •
      ((piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J Z).prod
        ((2 : ℝ≥0∞)⁻¹ • Measure.count)).restrict (Clear b ε hor d ×ˢ Set.univ) := by
  haveI : IsFiniteMeasure (piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J Z) :=
    ⟨(piZ_prob h0 h1).trans_lt ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) :=
    Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (by norm_num))
  rw [← joint b ε P hor d J κ Z,← unscaled b ε P hor d J κ Z h0 h1,product]
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.amputate
#print axioms FH.RiskH.Axis.pairLaw
