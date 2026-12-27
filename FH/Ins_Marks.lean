/-
FH.Ins_Marks. Outside the new cells, filtering retains the old marker list in its original order.
-/
import FH.Ins_Trace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

def stations (G : Graph) : Marks :=
  ((List.finRange G.N).filter fun v => !(G.node v).isPhys).map
    (fun v => ((G.node v).site, (G.node v).time))
def ends (G : Graph) : Marks :=
  (List.finRange G.E).flatMap fun e =>
    [((G.node (G.edge e).tl).site, (G.node (G.edge e).tl).time),
     ((G.node (G.edge e).hd).site, (G.node (G.edge e).hd).time)]

theorem marks_join (G L : Graph) : (join G L).marks =
    stations G ++ stations L ++ (ends G ++ ends L) := by
  simp only [Graph.marks,join,finL G.N L.N,finL G.E L.E,List.filter_append,List.filter_map,
    List.map_append,List.map_map,List.flatMap_append,List.flatMap_map,Function.comp_def,
    reindex,Fin.append_left,Fin.append_right,stations,ends]

theorem marks_read (G : Graph) (m : Marks) {X : Finset Cell} (h : ¬ ∃ z ∈ mt L.marks, z ∈ X) :
    ((m ++ G.marks).filter fun p => decide ((p.1,⌊p.2⌋) ∈ X)) =
    ((m ++ (join G L).marks).filter fun p => decide ((p.1,⌊p.2⌋) ∈ X)) := by
  let f := fun p : Site × ℝ => decide ((p.1,⌊p.2⌋) ∈ X)
  have a : L.marks.filter f = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    have u : (p.1,⌊p.2⌋) ∉ X :=
      fun e => h ⟨_,List.mem_toFinset.2 (List.mem_map.2 ⟨p,hp,rfl⟩),e⟩
    simp [f,u]
  change (stations L ++ ends L).filter f = [] at a
  rw [List.filter_append,List.append_eq_nil_iff] at a
  rw [marks_join]
  change (m ++ (stations G ++ ends G)).filter f = (m ++ (stations G ++ stations L ++ (ends G ++ ends L))).filter f
  simp only [List.filter_append,a.1,a.2,List.append_nil]

#print axioms marks_read
end FH.Ins
