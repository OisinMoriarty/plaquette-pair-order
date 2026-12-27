import FH.CT_Sign
import FH.CT_Integrals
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


lemma card (hz : Z ⊆ a.nodes.X) : (Z.image a.nodes.u).card = Z.card :=
  Finset.card_image_of_injOn (a.nodes.inj.mono hz)

namespace Room
variable (h : Room a b ε hor ω)
include h

theorem tilted (hz : Z ⊆ a.nodes.X) (κ Cs gt : ℝ) :
    AR.tilt κ Cs 1 gt K (Z.image a.nodes.u) (a.move b ε hor ω) =
    AR.tilt κ Cs 1 gt J Z ω := by
  unfold AR.tilt AR.kZ
  rw [h.degree,h.time_fail,Gate.card hz]

theorem abs_jet (μ : ℝ) :
    jet μ (K*1) (a.move b ε hor ω) = jet μ (J*1) ω := by
  unfold jet
  rw [h.decays]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg₂ (·+·) (congrArg norm (h.amp₀ i)) (congrArg norm (h.amp₁ i))

theorem signed (P : Params) (y : FH.C.Fld) :
    swF b ε P hor e K y (a.move b ε hor ω) = swF b ε P hor d J y ω := by
  unfold swF
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have e : (((a.move b ε hor ω).1.2.1 i).1.fy y) = (ω.1.2.1 i).1.fy y :=
      a.xy.fy y _
    rw [h.sign,h.enter,e]
  · have h₁ := h.int (fun c => c.elim 0 (fun l => (Y₁).en l + 6*ysF - P.τ * P.μ * b.q l)) rfl
    have h₂ : qin b ε hor e K (a.move b ε hor ω) = qin b ε hor d J ω :=
      h.int (fun c => c.elim 0 b.q) rfl
    dsimp only [Ysy] at h₁ ⊢
    rw [h₁,h₂]

end Room
end Gate

#print axioms Gate.Room.signed
#print axioms Gate.Room.tilted
#print axioms Gate.Room.abs_jet
end FH.CT
