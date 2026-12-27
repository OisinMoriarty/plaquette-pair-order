import FH.CT_Wtag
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

lemma Sends.restrict {G : Finset (MkB d J)} {G' : Finset (MkB e K)} (h : a.Sends G G')
    {X : Finset (RC d J)} {X' : Finset (RC e K)} (e₁ : X' = X.image a.phi) :
    a.Sends (G.filter fun z => z.cell ∈ X) (G'.filter fun z => z.cell ∈ X') := by
  intro z hz
  obtain ⟨hz,m⟩ := Finset.mem_filter.1 hz
  obtain ⟨z',hz',e₂⟩ := h z hz
  refine ⟨_,Finset.mem_filter.2 ⟨hz',?_⟩,e₂⟩
  rw [e₁,show z'.cell = a.phi z.cell from congrArg Prod.fst e₂]
  exact Finset.mem_image_of_mem _ m

lemma link.marks {θ : (Ysy b ε hor d).Ω × Bool} {θ' : (Ysy b ε hor e).Ω × Bool}
    (h : a.link b ε hor Z θ θ') (s : a.Spare) (cov : a.Covers Z) :
    a.MR ((mkB b ε hor d J (orient θ)).filter fun z => z.cell ∈ SZr d J Z)
      ((mkB b ε hor e K (orient θ')).filter fun z => z.cell ∈ SZr e K (Z.image a.nodes.u)) := by
  rcases θ with ⟨ω,χ⟩
  rcases θ' with ⟨ω',χ'⟩
  obtain ⟨⟨u,_,eq,h₀,h₁⟩,eχ⟩ := h
  rw [orient_fixed _ h₀, orient_fixed _ h₁]
  dsimp only at eq eχ
  subst ω' χ'
  refine ⟨(u.sends s χ).restrict (sz_img cov), ?_⟩
  have v := u.moved.sends s.rev χ
  rw [u.round_trip] at v
  apply v.restrict
  rw [← sz_img cov.mapped,rtn cov.sub]

end Gate

#print axioms Gate.link.marks
end FH.CT
