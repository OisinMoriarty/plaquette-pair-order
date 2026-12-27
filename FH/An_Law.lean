/-
FH.An_Law. Canonical representative with no loss of winding. Translating each edge independently does not change the normalized graph.
-/
import FH.G_Torus
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J N : ℕ} {G : Graph} {e : GEdge N} {p q : Site × ℝ} {node : Fin N → Node}

def Rooted (G : Graph) : Prop := ∀ i,
  (G.edge i).tl₀ = ((G.node (G.edge i).tl).site,(G.node (G.edge i).tl).time)

theorem rooted (G : Graph) : Rooted (anchorG G) := fun _ => rfl

theorem normal {e : GEdge N} (h : e.tl₀ = ((node e.tl).site,(node e.tl).time)) :
    anchorEdge node e = e := by
  have k : (node e.tl).site = e.tl₀.1 := (congrArg Prod.fst h).symm
  have t : (node e.tl).time = e.tl₀.2 := (congrArg Prod.snd h).symm
  simp [anchorEdge,k,t,add_sub_cancel]

theorem identity (h : Rooted G) : anchorG G = G := by
  have e : (fun i => anchorEdge G.node (G.edge i)) = G.edge := funext fun i => normal (h i)
  unfold anchorG
  rw [e]

theorem idem (G : Graph) : anchorG (anchorG G) = anchorG G := identity (rooted G)

def shifted (G : Graph) (v : Fin G.E → Site × ℝ) : Graph :=
  { G with edge := fun i => {G.edge i with
    tl₀ := ((G.edge i).tl₀.1 + (v i).1,(G.edge i).tl₀.2 + (v i).2)
    hd₀ := ((G.edge i).hd₀.1 + (v i).1,(G.edge i).hd₀.2 + (v i).2)} }

theorem invariant (G : Graph) (v : Fin G.E → Site × ℝ) :
    anchorG (shifted G v) = anchorG G := by
  simp [anchorG,anchorEdge,shifted]

theorem displacement (G : Graph) (i : Fin G.E) :
    ((anchorG G).edge i).hd₀ - ((anchorG G).edge i).tl₀ =
      (G.edge i).hd₀ - (G.edge i).tl₀ := by
  simp [anchorG,anchorEdge,Prod.mk_sub_mk]
  rfl

theorem same_marks (G : Graph) : (anchorG G).marks = G.marks := rfl

theorem same_edge (G : Graph) (b : Fin 3 → ℝ) : edgeXT (anchorG G) b = edgeXT G b := by
  unfold edgeXT
  apply Finset.sum_congr rfl
  intro i _
  simp [anchorG,anchorEdge]

#print axioms idem
#print axioms invariant
#print axioms displacement
#print axioms same_marks
#print axioms same_edge
end FHG.Anchor
