/-
The three-edge insertion satisfies the graph conditions, including the unchanged history of every end.
-/
import FH.DT_Station
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

theorem oldgraph (he : ∀ i, Interior Q (ts i) (ev i)) (ht : StrictMono ts) :
    FH.GraphOk Q (inserted ts ev Λ) := by
  have hnode : (inserted ts ev Λ).node = node ts ev := rfl
  refine ⟨?_,kind he,?_,?_,fun v _ => incidence v,?_,?_,fun v _ => rule he v⟩
  · intro e
    obtain ⟨i,rfl|rfl|rfl⟩ := edges e <;> simp only [edge_l,edge_c,edge_r,link] <;> exact (he i).lab
  · intro e
    have b : (0:ℝ) ≤ 1+η/2 := by norm_num [η]
    obtain ⟨i,rfl|rfl|rfl⟩ := edges e
    all_goals
      simp only [edge_l,edge_c,edge_r,link,hnode,sub_self,abs_zero]
      exact ⟨trivial,trivial,b,b⟩
  · intro v x u a a' s b h
    have z := (node_free (ts:=ts) (ev:=ev) v).1
    rw [← hnode,h] at z
    exact Or.inl z
  · intro v x u a a' s j h
    exact absurd h ((node_free (ts:=ts) (ev:=ev) v).2 x u a a' s j)
  · intro v v' h h1 h2 hS hT
    obtain ⟨i,b,rfl|rfl⟩ := vertex v <;> obtain ⟨i',b',rfl|rfl⟩ := vertex v'
    all_goals simp only [hnode,node_phys,node_stat,nd,Node.isPhys,Bool.false_eq_true] at h1 h2 hS hT
    have hi : ts i = ts i' := hT
    obtain rfl := ht.injective hi
    cases b <;> cases b'
    · exact h rfl
    · exact (he i).ne hS
    · exact (he i).ne hS.symm
    · exact h rfl

theorem graph_ok (he : ∀ i, Interior Q (ts i) (ev i)) (ht : StrictMono ts) :
    FH.U.GraphOk Q (inserted ts ev Λ) := by
  constructor
  · exact oldgraph he ht
  · exact incidence
  · intro v x u a a' s j h
    exact absurd h ((node_free (ts:=ts) (ev:=ev) v).2 x u a a' s j)
  all_goals
    intro e
    obtain ⟨i,rfl|rfl|rfl⟩ := edges e
    all_goals
      simp only [edge_l,edge_c,edge_r,link,show (inserted ts ev Λ).node = node ts ev from rfl,node_phys,node_stat]
      exact ⟨rfl,rfl⟩

end Charge
end FH.DT
#print axioms FH.DT.Charge.graph_ok

