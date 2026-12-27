import FH.CT_Action
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}


lemma neighbor {x : Site} (hx : x ∈ (FHG.tbox d 1).sites) (b : Bool) :
    tp d (nbr x b) = bsn (CT.link (tp d x) b) := by
  rw [← unp_tp hx,tp_unp]
  cases b with
  | true => exact (step_true _).symm
  | false => exact (step_false _).symm

lemma neighbor_shift (B : Tile e K L) {x : Site} (hx : x ∈ (FHG.tbox d 1).sites)
    (hg : tp d x ∈ A.s.sites) (b : Bool) :
    tp e (nbr (A.anchor B x) b) = A.s.xy B.s (tp d (nbr x b)) := by
  rw [neighbor (show A.anchor B x ∈ (FHG.tbox e 1).sites from dom _),neighbor hx,
    anchor,tp_unp,Axis.xy_next B.s hg]

lemma Safe.units (B : Tile e K L) {a : Ac d} (h : A.Safe a) :
    uo (A.act B a) = (uo a).map (A.single B) := by
  rcases a with ⟨x,hx⟩|p
  · have ok := evo_mem.1 hx
    cases x with
    | pin x m p =>
      simp only [uo,act,carry,bear,FreeEvent.units,List.map_cons,List.map_nil,
        anchor,tp_unp,single]
    | move x b m n p q =>
      have g : tp d x ∈ A.s.sites := h (_,m,p) (List.mem_cons_self)
      simp only [uo,act,carry,bear,FreeEvent.units,List.map_cons,List.map_nil,
        neighbor_shift B ok.1 g,single]
      rw [anchor,tp_unp]
  · rfl

lemma Safe.fwd (B : Tile e K L) {a : Ac d} (h : A.Safe a) : B.Safe (A.act B a) := by
  intro u hu
  rw [h.units B] at hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hu
  exact (A.s.spatial B.s).forth _ (h _ hx)

lemma touched {a : Ac d} (h : gd a) : ∃ x, x ∈ uo a := by
  rcases a with ⟨_|_,_⟩|p
  · exact ⟨_,List.mem_cons_self⟩
  · exact ⟨_,List.mem_cons_self⟩
  · obtain ⟨x,l,r,s,rfl⟩ := h
    exact ⟨_,List.mem_cons_self⟩

end Tile
#print axioms Tile.Safe.units
end FH.CT
