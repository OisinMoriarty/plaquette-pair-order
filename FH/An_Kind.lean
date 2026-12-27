/-
FH.An_Kind. Edge kinds are unchanged by shifting both original ends by an integer vector.
-/
import FH.An_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J N : ℕ} {G : FHG.Graph} {e : GEdge N} {p q : Site × ℝ} {node : Fin N → FHG.Node}

theorem kind_translate (k : FHG.EdgeKind p q) (x : Site) (t : ℤ) :
    FHG.EdgeKind (p.1+x,p.2+t) (q.1+x,q.2+t) := by
  unfold FHG.EdgeKind
  simp only [add_left_inj,Int.floor_add_intCast,Int.ceil_add_intCast,Int.cast_add]
  rcases k with ⟨a,b,j,u⟩ | ⟨a,j,u⟩ | ⟨a,b⟩
  · exact Or.inl ⟨by simpa [adjacent] using a,b,j+t,by push_cast;rw [u]⟩
  · right;left
    refine ⟨a,j+t,?_⟩
    push_cast
    rcases u with ⟨v,w⟩ | ⟨v,w⟩
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  exact Or.inr (Or.inr ⟨a,b⟩)

theorem kind (h : FHG.GraphOkT d J G) (i : Fin G.E) :
    FHG.EdgeKind ((anchorG G).edge i).tl₀ ((anchorG G).edge i).hd₀ := by
  obtain ⟨_,_,⟨k,t⟩,_⟩ := h.ends i
  set e := G.edge i
  have a := kind_translate (h.kind i) ((G.node e.tl).site - e.tl₀.1) (-(k*J))
  have y : (G.node e.tl).time = e.tl₀.2 + ((-(k*J):ℤ):ℝ) := by
    dsimp [e];push_cast;linarith
  have v : e.tl₀.1 + ((G.node e.tl).site - e.tl₀.1) = (G.node e.tl).site := by abel
  have w : e.hd₀.1 + ((G.node e.tl).site - e.tl₀.1) =
      (G.node e.tl).site + (e.hd₀.1 - e.tl₀.1) := by abel
  change FHG.EdgeKind ((G.node e.tl).site,(G.node e.tl).time)
    ((G.node e.tl).site+(e.hd₀.1-e.tl₀.1),(G.node e.tl).time+(e.hd₀.2-e.tl₀.2))
  rw [y,show e.tl₀.2 + ((-(k*J):ℤ):ℝ) + (e.hd₀.2-e.tl₀.2) = e.hd₀.2 + ((-(k*J):ℤ):ℝ) by ring,
    ← w,← v] 
  simpa only [e,add_sub_cancel] using a
#print axioms kind
end FHG.Anchor
