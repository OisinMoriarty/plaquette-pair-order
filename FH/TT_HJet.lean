/-
TT: copy of FH.CY_HJet with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Covariance of the signed and unsigned label weights, with the full field dependence.
-/
import FH.TT_HPeriod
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

def Board.nodes (a : Board d) (c : Fin (J+1)) : Sl d × Fin J ≃ Sl d × Fin J :=
  Equiv.prodCongr a.site (advance c)

def Board.image (a : Board d) (c : Fin (J+1)) (Z : Finset (Sl d × Fin J)) :=
  Z.map (a.nodes c).toEmbedding

theorem Board.image_back (a : Board d) (c : Fin (J+1)) (Z : Finset (Sl d × Fin J)) :
    a.rev.image (other c) (a.image c Z) = Z := by
  have h : a.rev.nodes (other c) = (a.nodes c).symm := by rw [Board.nodes,advance_other];rfl
  unfold Board.image
  rw [h,Finset.map_map]
  simp

theorem Orbit.jet_eq (h : Orbit a c ω ν) (hD : D.Good) (μ : ℝ) :
    jet μ (J*1) ν = jet μ (J*1) ω := by
  simp only [jet,mul_one]
  refine congrArg₂ (·*·) (h.price hD) ?_
  unfold decay
  exact congrArg (fun t : ℝ => Real.exp (-t))
    (h.process hD fun l => l.elim 0 fun x => 𝐘.en x - μ * 𝐘.q x)

theorem Orbit.sw_eq [NeZero d] (h : Orbit a c ω ν) (hD : D.Good)
    (P : Params) (y : Fld) :
    swF b ε P hor d J y ν = swF b ε P hor d J y ω := by
  have e₀ := h.process hD fun l => l.elim 0 fun x => 𝐘.en x + 6*ysF - P.τ*P.μ*b.q x
  have e₁ : qin b ε hor d J ν = qin b ε hor d J ω :=
    h.process hD fun l => l.elim 0 fun x => b.q x
  unfold swF
  refine congrArg₂ (·*·) (h.signs hD y) ?_
  erw [e₀,e₁]
  rfl

theorem Orbit.tilt_eq (h : Orbit a c ω ν) (hD : D.Good)
    (κ Cs gt : ℝ) (Z : Finset (Sl d × Fin J)) :
    AR.tilt κ Cs 1 gt J (a.image c Z) ν = AR.tilt κ Cs 1 gt J Z ω := by
  unfold AR.tilt AR.kZ Board.image
  rw [mul_one,h.failed hD,h.degree hD,Finset.card_map]

#print axioms Orbit.sw_eq
#print axioms Orbit.jet_eq
end FH.CY.GT
