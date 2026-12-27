import FH.CT_Gamma
import FH.CT_Bridge
import FH.IX_Orient
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}

open FH.CN

def law (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) (κ : ℝ)
    (Z : Finset (Sl d × Fin J)) :=
  piZ (Ysy b ε hor d) (P.τ * P.μ) κ 18 1 (gtF D ε) J Z

def coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

lemma coin_pair : TrC coin coin (· = ·) :=
  ⟨Bool,inferInstance,coin,PC.half_prob,id,id,ME.id,ME.id,Measure.map_id,Measure.map_id,
    Filter.Eventually.of_forall fun _ => rfl⟩

def link (a : Gate d J e K) (b : SBas D) (ε : ℝ) (hor : Bool)
    (Z : Finset (Sl d × Fin J))
    (θ : (Ysy b ε hor d).Ω × Bool) (θ' : (Ysy b ε hor e).Ω × Bool) : Prop :=
  (Room a b ε hor θ.1 ∧ foot 1 J θ.1 = Z ∧ a.move b ε hor θ.1 = θ'.1 ∧
    NoTicks θ.1 ∧ NoTicks θ'.1) ∧ θ.2 = θ'.2

theorem TrC_link (hD : D.Good) (hz : Z ⊆ a.nodes.X)
    (h₀ : GZ b ε P hor d J κ Z ≠ 0) (h₁ : GZ b ε P hor d J κ Z ≠ ⊤) :
    TrC ((law b ε P hor d J κ Z).prod coin)
       ((law b ε P hor e K κ (Z.image a.nodes.u)).prod coin) (a.link b ε hor Z) := by
  haveI : IsProbabilityMeasure (law b ε P hor d J κ Z) := ⟨piZ_prob h₀ h₁⟩
  have a₁ : ∀ᵐ x ∂(law b ε P hor d J κ Z), x ∈ area b ε hor d J Z := by
    unfold law
    rw [PC.piZ_eq]
    exact (withDensity_absolutelyContinuous _ _).ae_le area_ae
  have mf := a.move_meas b ε hor
  have em := map_pi (b:=b) (ε:=ε) (hor:=hor) hD hz P κ
  have a₂ : ∀ᵐ x ∂(law b ε P hor d J κ Z), NoTicks (a.move b ε hor x) := by
    apply (ae_map_iff mf.aemeasurable (noTicks_meas (Y₂))).mp
    unfold law; rw [em]; exact noTicks_piZ _ _ _ _ _ _ _ _
  have a₀ : ∀ᵐ x ∂(law b ε P hor d J κ Z), NoTicks x := noTicks_piZ _ _ _ _ _ _ _ _
  have t : TrC (law b ε P hor d J κ Z) (law b ε P hor e K κ (Z.image a.nodes.u))
      (fun x y => Room a b ε hor x ∧ foot 1 J x = Z ∧ a.move b ε hor x = y ∧
        NoTicks x ∧ NoTicks y) := by
    refine bridge area_m a₁ mf (a.rev.move_meas b ε hor) ?_
      (fun _ hx => (room hD hz hx).round_trip) em ?_
    · rw [image_area hD hz]; exact area_m
    · filter_upwards [a₁,a₀,a₂] with x hx u v
      exact ⟨room hD hz hx,hx.1.2,rfl,u,v⟩
  exact t.prod coin_pair

end Gate

#print axioms Gate.TrC_link
end FH.CT
