import FH.CT_Next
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
open Classical

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}


def phi (a : Gate d J e K) (c : RC d J) : RC e K := (a.nodes.u c.1,c.2)

def Covers (a : Gate d J e K) (Z : Finset (Sl d × Fin J)) : Prop :=
  ∀ c ∈ SZr d J Z, c.1 ∈ a.nodes.X

lemma cell_back {c : RC d J} (hc : c.1 ∈ a.nodes.X) : a.rev.phi (a.phi c) = c := by
  simp only [phi,nodes_rev]
  exact Prod.ext (a.nodes.vu _ hc) rfl

lemma node_mem {z : Sl d × Fin J} :
    (z,none) ∈ SZr d J Z ↔ z ∈ Z :=
  ⟨fun h => (Finset.mem_filter.1 h).2,
   fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩⟩

def step (z : Sl d × Fin J) (i : Fin 3) : Sl d × Fin J := nxt (d:=d) z i

lemma mid_mem {z : Sl d × Fin J} {i : Fin 3} :
    (z,some i) ∈ SZr d J Z ↔ z ∈ Z ∨ step z i ∈ Z :=
  ⟨fun h => (Finset.mem_filter.1 h).2,
   fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩⟩

lemma Covers.sub (h : a.Covers Z) : Z ⊆ a.nodes.X :=
  fun _ hz => h _ (node_mem.2 hz)

theorem sz_img (h : a.Covers Z) :
    SZr e K (Z.image a.nodes.u) = (SZr d J Z).image a.phi := by
  ext ⟨z,k⟩
  constructor
  · cases k with
    | none =>
      intro g
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 (node_mem.1 g)
      exact Finset.mem_image.2 ⟨_,node_mem.2 hx,rfl⟩
    | some i =>
      intro g
      rcases mid_mem.1 g with m|m
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 m
        exact Finset.mem_image.2 ⟨(x,some i),mid_mem.2 (.inl hx),rfl⟩
      · obtain ⟨x,hx,ex⟩ := Finset.mem_image.1 m
        obtain ⟨y,rfl⟩ := Finite.surjective_of_injective (PC.nxt_inj d J i) x
        have hm : (y,some i) ∈ SZr d J Z := mid_mem.2 (.inr hx)
        exact Finset.mem_image.2 ⟨_,hm, Prod.ext
          (PC.nxt_inj e K i ((next_eq (i:=i) (h _ hm) (h.sub hx)).trans ex)) rfl⟩
  · intro g
    obtain ⟨⟨x,p⟩,hx,he⟩ := Finset.mem_image.1 g
    rw [← he]
    cases p with
    | none => exact node_mem.2 (Finset.mem_image_of_mem _ (node_mem.1 hx))
    | some i =>
      apply mid_mem.2
      rcases mid_mem.1 hx with m|m
      · exact .inl (Finset.mem_image_of_mem _ m)
      · exact .inr (Finset.mem_image.2 ⟨_,m,(next_eq (i:=i) (h _ hx) (h.sub m)).symm⟩)

end Gate

#print axioms Gate.sz_img
end FH.CT
