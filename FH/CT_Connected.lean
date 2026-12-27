import FH.CT_Star
import FH.CT_Labels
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


lemma Covers.mapped (g : a.Covers Z) : a.rev.Covers (Z.image a.nodes.u) := by
  intro c hc
  rw [sz_img g] at hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
  rw [a.nodes_rev]
  exact a.nodes.forth _ (g x hx)

lemma rtn (h : Z ⊆ a.nodes.X) :
    (Z.image a.nodes.u).image a.rev.nodes.u = Z := by
  rw [a.nodes_rev,Finset.image_image]
  exact (Finset.image_congr (g:=id) fun _ hx => a.nodes.vu _ (h hx)).trans Finset.image_id

lemma connected (hz : Z ⊆ a.nodes.X) (g : A.Hist.CConn (cadj (nbS d) J true) Z) :
    A.Hist.CConn (cadj (nbS e) K true) (Z.image a.nodes.u) := by
  refine ⟨g.1.image _,fun x hx y hy => ?_⟩
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  clear hx hy
  have m : Relation.ReflTransGen
      (fun p q => p ∈ Z ∧ q ∈ Z ∧ cadj (nbS d) J true p q) u v := g.2 u hu v hv
  clear hu hv
  induction m with
  | refl => exact .refl
  | @tail b c _ h ih =>
    obtain ⟨hb,hc,he⟩ := h
    refine ih.tail ⟨Finset.mem_image_of_mem _ hb, Finset.mem_image_of_mem _ hc,?_⟩
    rw [cadj_iff] at he ⊢
    rcases he with ⟨i,e|e⟩
    · exact ⟨i,.inl ((next_eq (i:=i) (hz hb) (by rw [e]; exact hz hc)).trans (congrArg a.nodes.u e))⟩
    · exact ⟨i,.inr ((next_eq (i:=i) (hz hc) (by rw [e]; exact hz hb)).trans (congrArg a.nodes.u e))⟩

lemma makeLabel (hD : D.Good) (Z : (F0B b ε P hor d J κ g).ι)
    (h : a.Covers Z.val) :
    ∃ Z' : (F0B b ε P hor e K κ g).ι, Z'.val = Z.val.image a.nodes.u := by
  refine ⟨⟨_,Z.property.1.image _,connected h.sub Z.property.2.1,?_⟩,rfl⟩
  rw [gamma hD h.sub]
  exact Z.property.2.2

end Gate

#print axioms Gate.connected
#print axioms Gate.makeLabel
end FH.CT
