/-
TT: copy of FH.CY_HTrial with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
A genuine coupling by measurable embeddings, including the unchanged orientation coin.
-/
import FH.TT_HNu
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

theorem Board.range (hD : D.Good) (a : Board d) (c : Fin (J+1))
    (Z : Finset (Sl d × Fin J)) :
    a.transport c '' retained b ε hor d J Z = retained b ε hor d J (a.image c Z) := by
  ext ν
  constructor
  · rintro ⟨ω,hω,rfl⟩
    exact (Orbit.forward (a:=a) (c:=c) ⟨hω.1,hω.2.2,rfl⟩ hD hω.2.1)
  intro hν
  have h : Orbit a.rev (other c) ν (a.rev.transport (other c) ν) :=
    ⟨hν.1,hν.2.2,rfl⟩
  have hω := h.forward hD hν.2.1
  rw [Board.image_back] at hω
  refine ⟨_,hω,?_⟩
  simpa only [Board.rev_rev,other_other] using (h.rev hD).eq

def PrimitiveMatch (a : Board d) (c : Fin (J+1)) (Z : Finset (Sl d × Fin J))
    (θ ν : (Ysy b ε hor d).Ω × Bool) :=
  (Orbit a c θ.1 ν.1 ∧ foot 1 J θ.1 = Z) ∧ θ.2 = ν.2

def coinLaw : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

theorem coin_coupling : TrC coinLaw coinLaw (· = ·) :=
  ⟨Bool,inferInstance,coinLaw,PC.half_prob,id,id,ME.id,ME.id,Measure.map_id,Measure.map_id,
    Filter.Eventually.of_forall fun _ => rfl⟩

theorem Board.primitive [NeZero d] [NeZero J] (hD : D.Good) (a : Board d) (c : Fin (J+1))
    (h₀ : GZ b ε P hor d J κ Z ≠ 0) (h₁ : GZ b ε P hor d J κ Z ≠ ⊤) :
    TrC ((primLaw b ε P hor d J κ Z).prod coinLaw)
      ((primLaw b ε P hor d J κ (a.image c Z)).prod coinLaw) (PrimitiveMatch a c Z) := by
  haveI : IsProbabilityMeasure (primLaw b ε P hor d J κ Z) := ⟨piZ_prob h₀ h₁⟩
  have h : ∀ᵐ ω ∂primLaw b ε P hor d J κ Z, ω ∈ retained b ε hor d J Z := by
    unfold primLaw
    rw [PC.piZ_eq]
    exact (withDensity_absolutelyContinuous _ _).ae_le retained_ae
  have hh : TrC (primLaw b ε P hor d J κ Z) (primLaw b ε P hor d J κ (a.image c Z))
      (fun ω ν => Orbit a c ω ν ∧ foot 1 J ω = Z) := by
    refine CT.bridge retained_meas h (a.meas c) (a.rev.meas (other c)) ?_
      (fun _ hw => transport_back hD a c hw.1 hw.2.2) (a.prob_map hD c Z P κ) ?_
    · rw [a.range hD];exact retained_meas
    filter_upwards [h] with ω hw
    exact ⟨⟨hw.1,hw.2.2,rfl⟩,hw.2.1⟩
  exact hh.prod coin_coupling

#print axioms Board.primitive
end FH.CY.GT
