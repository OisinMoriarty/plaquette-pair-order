import FH.CT_Probe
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

open Classical

theorem link.value {θ : (Ysy b ε hor d).Ω × Bool} {θ' : (Ysy b ε hor e).Ω × Bool}
    (h : a.link b ε hor Z θ θ') {η : Hs d} {η' : Hs e} (P : Params) (κ : ℝ) (y : C.Fld)
    (u : a.Probe (SZr d J Z) η η') (u' : a.rev.Probe (SZr e K (Z.image a.nodes.u)) η' η) :
    (if cfg b ε hor d J Z θ.1 then f0 b ε P hor d J κ Z η θ.1 y else 0) =
    (if cfg b ε hor e K (Z.image a.nodes.u) θ'.1 then
      f0 b ε P hor e K κ (Z.image a.nodes.u) η' θ'.1 y else 0) := by
  obtain ⟨⟨r,hz,e₁,_⟩,_⟩ := h
  rw [← e₁,if_pos (show cfg b ε hor d J Z θ.1 from ⟨r.v,r.s,by rw [hz]⟩),
    if_pos (show cfg b ε hor e K (Z.image a.nodes.u) (a.move b ε hor θ.1)
      from ⟨r.valid,r.simplex,by rw [r.foot_image,hz]⟩)]
  have hx : Z ⊆ a.nodes.X := hz ▸ r.f
  unfold f0
  rw [gamma r.hd hx,r.tilted hx,r.signed,r.abs_jet,propext (r.veto_iff hz u u')]

end Gate
#print axioms Gate.link.value
end FH.CT
