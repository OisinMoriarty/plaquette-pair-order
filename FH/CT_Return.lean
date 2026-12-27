import FH.CT_Inside
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

namespace Route
variable {s t : FHG.Shape} {r : Route s t} {r' : Route t s}

lemma pair_list (he : r'.fr = r.fr.rev) (l : List (At s × At s))
    (h : ∀ p ∈ l, XA s p.1 ⊆ r.fr.X ∧ XA s p.2 ⊆ r.fr.X) :
    (l.map r.pair).map r'.pair = l := by
  rw [List.map_map]
  exact (List.map_congr_left (g:=id) fun p hp => pair_back he (h p hp)).trans (List.map_id _)

theorem letM_back (he : r'.fr = r.fr.rev) {l : Lt s} (h : l.X D ⊆ r.fr.X) :
    r'.letM (r.letM l) = l := by
  rcases l with a|p|b|p|p|p|p|p <;> simp only [letM]
  · rw [at_back he h]
  · rw [pair_back he (Finset.union_subset_iff.1 h)]
  · rw [link_back he (h <| Finset.mem_insert_self _ _)]
  · rw [link_back he (h <| Finset.mem_insert_self _ _)]
  · rw [link_back he (h <| Finset.mem_insert_self _ _)]
  · rw [he]
    have v := r.fr.vu p.1 (h <| Finset.mem_singleton_self _)
    simp [Frame.rev,v]
  · obtain ⟨ha,hl,hk⟩ := (ser1_in (D:=D) (a:=p.1) (l:=p.2.1) (k:=p.2.2)).1 h
    have eq : (p.2.1.map r.atH).map r'.atH = p.2.1 := by
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) fun a ha => at_back he (hl a ha)).trans (List.map_id _)
    rw [eq,pair_list he _ hk,at_back he ha]
  · obtain ⟨hp,hk⟩ := (ser2_in (D:=D) (p:=p.1) (k:=p.2)).1 h
    rw [pair_list he _ hk,pair_back he hp]

end Route

#print axioms Route.letM_back
end FH.CT
