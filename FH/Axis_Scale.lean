/-
The common primitive law on uncrossed histories.  The cost Γ cancels
before the additional fair bit is attached.  Γ=0 gives the zero law.
-/
import FH.Axis_Clean
import FH.Axis_Ratio
open MeasureTheory FH.C FH.AR FH.PA FH.PB FH.HI
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
variable (d J : ℕ) (κ g : ℝ)
local notation "𝐘" => Ysy b ε hor d
local notation "𝐙" => Ysy b ε false d

variable (Z : Finset (Sl d × Fin J))

def raw : Measure (𝐘).Ω :=
  (nu (𝐘) (P.τ * P.μ) 1 J Z).withDensity
    (fun ω => ENNReal.ofReal (AR.tilt (Y:=(𝐘)) κ 18 1 (gtF D ε) J Z ω))

def cropped : Measure (𝐘).Ω :=
  (raw b ε P hor d J κ Z).restrict (Clear b ε hor d)

theorem total : raw b ε P hor d J κ Z Set.univ = GZ b ε P hor d J κ Z := by
  unfold raw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rfl

theorem vanish (h : GZ b ε P hor d J κ Z = 0) : cropped b ε P hor d J κ Z = 0 := by
  have z : raw b ε P hor d J κ Z = 0 :=
    Measure.measure_univ_eq_zero.mp ((total b ε P hor d J κ Z).trans h)
  simp [cropped,z]

theorem finite (h : GZ b ε P hor d J κ Z ≠ ⊤) :
    IsFiniteMeasure (cropped b ε P hor d J κ Z) := by
  haveI : IsFiniteMeasure (raw b ε P hor d J κ Z) := ⟨by
    rw [total]
    exact lt_top_iff_ne_top.mpr h⟩
  unfold cropped
  infer_instance

theorem factor :
    piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J Z =
    (GZ b ε P hor d J κ Z)⁻¹ • raw b ε P hor d J κ Z :=
  withDensity_smul _ (AR.tilt_meas (Y:=(𝐘)) zero_le_one).ennreal_ofReal

theorem unscaled (h0 : GZ b ε P hor d J κ Z ≠ 0) (h1 : GZ b ε P hor d J κ Z ≠ ⊤) :
    ENNReal.ofReal (GZ b ε P hor d J κ Z).toReal •
      (piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J Z).restrict (Clear b ε hor d) =
    cropped b ε P hor d J κ Z := by
  rw [factor b ε P hor d J κ Z,ENNReal.ofReal_toReal h1,Measure.restrict_smul,
    smul_smul,ENNReal.mul_inv_cancel h0 h1, one_smul]
  rfl

def dn (ω : (𝐘).Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (jet (Y:=(𝐘)) (P.τ * P.μ) (J * 1) ω) *
    ENNReal.ofReal (AR.tilt (Y:=(𝐘)) κ 18 1 (gtF D ε) J Z ω)

theorem density :
    raw b ε P hor d J κ Z = (FH.PC.refZ b ε hor d J Z).withDensity (dn b ε P hor d J κ Z) :=
  (withDensity_mul _ ((AR.jet_meas (Y:=(𝐘)) (P.τ * P.μ) (β:=J*1) (by positivity)).ennreal_ofReal)
    (AR.tilt_meas (Y:=(𝐘)) zero_le_one).ennreal_ofReal).symm

theorem coincide (ω : (𝐘).Ω) (h : ω ∈ Clear b ε hor d) :
    dn b ε P hor d J κ Z ω = dn b ε P false d J κ Z ω := by
  unfold dn
  rw [uncrossed_jet b ε hor d ω h, incline b ε hor d J κ Z ω]

theorem joint : cropped b ε P hor d J κ Z = cropped b ε P false d J κ Z := by
  unfold cropped
  ext B hB
  have hc := clear_meas b ε hor d
  rw [density,density,Measure.restrict_apply hB,Measure.restrict_apply hB,
    withDensity_apply _ (hB.inter hc), withDensity_apply _ (hB.inter (clear_meas b ε false d)),
    support b ε hor d J Z]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hB.inter hc)] with ω hω
  exact coincide b ε P hor d J κ Z ω hω.2

end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.joint
#print axioms FH.RiskH.Axis.unscaled
