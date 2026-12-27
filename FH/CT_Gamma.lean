import FH.CT_Ref
import FH.CT_Weight
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

theorem map_density {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} {p : A → ℝ≥0∞} {q : B → ℝ≥0∞}
    (mf : Measurable f) (mq : Measurable q) (mv : μ.map f = ν)
    (he : ∀ᵐ x ∂μ, q (f x) = p x) :
    (μ.withDensity p).map f = ν.withDensity q := by
  ext E hE
  rw [Measure.map_apply mf hE,withDensity_apply _ (mf hE),withDensity_apply _ hE,
    ← mv,setLIntegral_map hE mq mf]
  exact lintegral_congr_ae (ae_restrict_of_ae (he.mono fun _ h => h.symm))

open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}


theorem map_nu (hD : D.Good) (hz : Z ⊆ a.nodes.X) (μ : ℝ) :
    (nu (Y₁) μ 1 J Z).map (a.move b ε hor) =
      nu (Y₂) μ 1 K (Z.image a.nodes.u) := by
  refine map_density (a.move_meas b ε hor)
    ((jet_meas μ (by positivity)).ennreal_ofReal) (map_ref hD hz) ?_
  filter_upwards [area_ae] with ω hw
  exact congrArg ENNReal.ofReal ((room hD hz hw).abs_jet μ)

theorem gamma (hD : D.Good) (hz : Z ⊆ a.nodes.X) (P : Params) (κ : ℝ) :
    GZ b ε P hor e K κ (Z.image a.nodes.u) = GZ b ε P hor d J κ Z := by
  unfold GZ GamZ
  rw [← map_nu (b:=b) (ε:=ε) (hor:=hor) hD hz,
      lintegral_map (tilt_meas zero_le_one).ennreal_ofReal (a.move_meas b ε hor)]
  apply lintegral_congr_ae
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [area_ae] with ω hw
  exact congrArg ENNReal.ofReal ((room hD hz hw).tilted hz _ _ _)

theorem map_pi (hD : D.Good) (hz : Z ⊆ a.nodes.X) (P : Params) (κ : ℝ) :
    (piZ (Y₁) (P.τ * P.μ) κ 18 1 (gtF D ε) J Z).map (a.move b ε hor) =
      piZ (Y₂) (P.τ * P.μ) κ 18 1 (gtF D ε) K (Z.image a.nodes.u) := by
  rw [PC.piZ_eq,PC.piZ_eq]
  refine map_density (a.move_meas b ε hor) (PC.rho_meas ..) (map_ref hD hz) ?_
  filter_upwards [area_ae] with ω hw
  have h := room hD hz hw
  rw [PC.rhoZ,PC.rhoZ,h.abs_jet,h.tilted hz, gamma hD hz]
end Gate

#print axioms Gate.gamma
#print axioms Gate.map_pi
end FH.CT
