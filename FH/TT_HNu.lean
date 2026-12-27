/-
TT: copy of FH.CY_HNu with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Change of variables for the primitive activity and its actual tilted probability.
-/
import FH.TT_HReference
import FH.CT_Bridge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.P FH.PA FH.PB FH.AR FH.CT
variable {d J n : ℕ} {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {x : Sl d}
  {c : Fin (J+1)} {j : Fin (n+1)} {u : Fin n → ℝ}
local notation "𝐘" => Ysy b ε hor d

variable {a : Board d} {w : (Ysy b ε hor d).V}
    {v : Fin n → (Ysy b ε hor d).V} {η : Sl d → Option b.Λ}

variable {Z : Finset (Sl d × Fin J)} {i : Fin J} {t : ℝ} {P : Params} {κ g : ℝ}

open FH.CN

theorem Board.density_map (a : Board d) (c : Fin (J+1)) (hD : D.Good)
    (Z : Finset (Sl d × Fin J))
    {p q : (Ysy b ε hor d).Ω → ℝ≥0∞} (mq : Measurable q)
    (he : ∀ ω ν, Orbit a c ω ν → q ν = p ω) :
    ((PC.refZ b ε hor d J Z).withDensity p).map (a.transport c) =
      (PC.refZ b ε hor d J (a.image c Z)).withDensity q := by
  ext E hE
  have mf := a.meas (b:=b) (ε:=ε) (hor:=hor) c
  rw [Measure.map_apply mf hE,withDensity_apply _ (mf hE),withDensity_apply _ hE,
    ← a.ref_map hD,setLIntegral_map hE mq mf]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [retained_ae] with ω hw
  exact (he ω _ ⟨hw.1,hw.2.2,rfl⟩).symm

theorem Board.nu_map (hD : D.Good) (a : Board d) (c : Fin (J+1))
    (Z : Finset (Sl d × Fin J)) (μ : ℝ) :
    (nu (Ysy b ε hor d) μ 1 J Z).map (a.transport c) =
      nu (Ysy b ε hor d) μ 1 J (a.image c Z) :=
  a.density_map c hD Z (jet_meas μ (by positivity)).ennreal_ofReal
    (fun _ _ h => congrArg ENNReal.ofReal (h.jet_eq hD μ))

theorem Board.activity (hD : D.Good) (a : Board d) (c : Fin (J+1))
    (Z : Finset (Sl d × Fin J)) (P : Params) (κ : ℝ) :
    GZ b ε P hor d J κ (a.image c Z) = GZ b ε P hor d J κ Z := by
  unfold GZ GamZ
  rw [← a.nu_map (b:=b) (ε:=ε) (hor:=hor) hD,
    lintegral_map (tilt_meas zero_le_one).ennreal_ofReal (a.meas c)]
  refine lintegral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  filter_upwards [retained_ae] with ω hw
  have h : Orbit a c ω (a.transport c ω) := ⟨hw.1,hw.2.2,rfl⟩
  exact congrArg ENNReal.ofReal (h.tilt_eq hD _ _ _ Z)

def primLaw (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ)
    (κ : ℝ) (Z : Finset (Sl d × Fin J)) : Measure (Ysy b ε hor d).Ω :=
  piZ (Ysy b ε hor d) (P.τ * P.μ) κ 18 1 (gtF D ε) J Z

theorem Board.prob_map [NeZero d] [NeZero J] (hD : D.Good) (a : Board d) (c : Fin (J+1))
    (Z : Finset (Sl d × Fin J)) (P : Params) (κ : ℝ) :
    (primLaw b ε P hor d J κ Z).map (a.transport c) =
      primLaw b ε P hor d J κ (a.image c Z) := by
  unfold primLaw
  rw [PC.piZ_eq,PC.piZ_eq]
  refine a.density_map c hD Z (PC.rho_meas ..) ?_
  intro ω ν h
  rw [PC.rhoZ,PC.rhoZ,h.jet_eq hD,h.tilt_eq hD,a.activity hD]

#print axioms Board.activity
#print axioms Board.prob_map
end FH.CY.GT
