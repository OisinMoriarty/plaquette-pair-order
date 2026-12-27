import FH.CT_Active
import FH.CT_Valid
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

namespace Room
variable (h : Room a b ε hor ω)
include h


lemma lands : foot 1 K (a.move b ε hor ω) ⊆ (foot 1 J ω).image a.nodes.u := by
  rintro ⟨y,j⟩ hj
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ a.xy.fr.X, a.xy.fr.u x = y := by
    suffices hy : y ∈ a.xy.fr.Y from ⟨_,a.xy.fr.back _ hy,a.xy.fr.uv _ hy⟩
    by_contra hy
    rcases footprint.1 hj with ⟨i,hx,_⟩|⟨u,_,hu⟩
    · exact h.untouched i hy hx
    · exact hu (h.stt_out u hy)
  rcases footprint.1 hj with ⟨i,hi,hj⟩|⟨u,hu,hw⟩
  · obtain ⟨c,e⟩ := h.event_cell i ((h.member i hx).1 hi)
    exact Finset.mem_image.2 ⟨_,c,Prod.ext rfl (e.symm.trans (cut_back hj))⟩
  · obtain ⟨u,rfl⟩ : ∃ r : ℝ, u = r+a.k := ⟨u-a.k,by ring⟩
    rw [h.stt_on u hx] at hw
    obtain ⟨c,e⟩ := h.live_cell hw
    exact Finset.mem_image.2 ⟨_,c,Prod.ext rfl (e.symm.trans (cut_back hu))⟩

theorem moved : Room a.rev b ε hor (a.move b ε hor ω) := by
  refine ⟨h.hd,h.valid,h.simplex,h.lands.trans ?_⟩
  rw [a.nodes_rev]
  exact Finset.image_subset_iff.2 fun x hx => a.nodes.forth _ (h.f hx)

theorem foot_image : foot 1 K (a.move b ε hor ω) = (foot 1 J ω).image a.nodes.u := by
  refine Finset.Subset.antisymm h.lands ?_
  have u := h.moved.lands
  rw [h.round_trip,a.nodes_rev] at u
  refine Finset.image_subset_iff.2 fun x hx => ?_
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 (u hx)
  have m := h.moved.f hy
  rw [a.nodes_rev] at m
  rwa [show a.nodes.u (a.nodes.rev.u y) = y from a.nodes.uv y m]

end Room
end Gate

#print axioms Gate.Room.foot_image
end FH.CT
