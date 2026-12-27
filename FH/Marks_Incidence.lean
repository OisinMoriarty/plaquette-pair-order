/-
Each distinct ordinary marked cell comes from an edge endpoint. The list
also contains the stations, which have an incident edge by NoIso.
-/
import FH.Marks_Shift
noncomputable section
namespace FH.RiskH.Prim
open FH.R6.CN Classical

def nodeCell (G : FHG.Graph) (v : Fin G.N) : Cell :=
  atMark ((G.node v).site,(G.node v).time)

def ends (G : FHG.Graph) : Finset Cell :=
  Finset.univ.biUnion fun e : Fin G.E =>
    {nodeCell G (G.edge e).tl,nodeCell G (G.edge e).hd}

theorem incident (G : FHG.Graph) (h : FHGR.U.NoIso G) (v : Fin G.N) :
    nodeCell G v ∈ ends G := by
  obtain ⟨e,hv⟩ := h v
  exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,by rcases hv with rfl|rfl <;> simp⟩

theorem marks_sub (G : FHG.Graph) (h : FHGR.U.NoIso G) : hit G.marks ⊆ ends G := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
    exact incident G h v
  · obtain ⟨e,_,hp⟩ := List.mem_flatMap.mp hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact incident G h (G.edge e).tl
    rw [List.mem_singleton.mp hp]
    exact incident G h (G.edge e).hd

theorem hit_le (G : FHG.Graph) (h : FHGR.U.NoIso G) : (hit G.marks).card ≤ 2 * G.E := by
  refine (Finset.card_le_card (marks_sub G h)).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _e : Fin G.E, (2:ℕ) := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = _ := by simp [mul_comm]

theorem graph_shift {s : Data} {k : ℕ} (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (Q : Box) (e : FHG.ExtM) (G : FHG.Graph) (h : FHGR.U.NoIso G) (ω : History) :
    |FHG.PhiOnM (s.Φ k) Q e G.marks ω - FHG.PhiOnM (s.Φ k) Q e [] ω| ≤
      (G.E:ℝ) / 10 := by
  have hn : ((hit G.marks).card:ℝ) ≤ 2 * G.E := by exact_mod_cast hit_le G h
  exact (shift hv prev Q e G.marks ω).trans (by linarith)

end FH.RiskH.Prim
#print axioms FH.RiskH.Prim.graph_shift

