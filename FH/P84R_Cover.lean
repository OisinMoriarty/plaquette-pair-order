/-
One finite cover graph which is legal in every inner box, with the charge Λ;
and the graphs with sources, which have no weight at rate zero.
-/
import FH.P84R_CutPrice
import FH.P84R_Open
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG.Anchor (Copy Inner shift_int shift_tm)
open P84T (Window Fold relabel)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {q : World} {ℓ : ℕ} {δ t : ℝ}

/-- the copies of an edge with one end in the inner region -/
def allKeys (A : Fold d J G) : Finset (Copy × Fin G.E) :=
  ((Finset.Icc (-1:ℤ) 1 ×ˢ (Finset.Icc (-1:ℤ) 1 ×ˢ Finset.Icc (-1:ℤ) 1)) ×ˢ
    ((Finset.univ : Finset (Fin G.E)) ×ˢ (Finset.univ : Finset Bool))).image
      fun x => (x.1-A.wind x.2.1 x.2.2,x.2.1)

def allWindow (A : Fold d J G) : Window G :=
  ⟨(allKeys A).card,((allKeys A).equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)⟩

theorem all_covers (A : Fold d J G) (h : Inner d J Q) : A.Covers (allWindow A) Q := by
  intro v hv e b _
  have w := h _ hv
  obtain ⟨s,t₀,t₁⟩ := A.dom v.2
  rw [R4.mem_bx] at s
  have site : (P84T.Fold.node (d:=d) (J:=J) (G:=G) v).site = (G.node v.2).site + P84T.space d v.1 :=
    P84T.image_site _ _
  have time : (P84T.Fold.node (d:=d) (J:=J) (G:=G) v).time = (G.node v.2).time + v.1.2.2*(J:ℝ) := by
    unfold P84T.Fold.node
    rw [P84T.image_time]
    simp [P84T.clock]
  rw [site,time] at w
  have a := shift_int s.1 w.1
  have b' := shift_int s.2 w.2.1
  have c := shift_tm ⟨t₀,t₁⟩ w.2.2
  have m : (v.1-A.wind e b,e) ∈ allKeys A := by
    refine Finset.mem_image.mpr ⟨(v.1,e,b),?_,rfl⟩
    simp only [Finset.mem_product,Finset.mem_Icc,Finset.mem_univ,and_true]
    exact ⟨a,b',c⟩
  exact ⟨(allKeys A).equivFin ⟨_,m⟩,by simp [allWindow]⟩

/-- the cover graph of a folded graph, with a common charge -/
def coverGraph (A : Fold d J G) (t : ℝ) : FHG.Graph :=
  relabel t (A.plan (allWindow A)).graph

theorem cover_ok (A : Fold d J G) (t : ℝ) (h : Inner d J Q) :
    FHGR.U.GraphOk Q (coverGraph A t) :=
  relabel_graph (A.graph_ok _ (all_covers A h))

theorem source_mass {P : Params} {Φ : FHG.MPot} {f : FHG.THist → ℝ≥0∞} {v : Fin G.N}
    (h : (G.node v).src ≠ 0) : FHG.ZT P 0 FHG.Fld.zero Φ d J G f = 0 := by
  have n : (Finset.univ.filter fun v => (G.node v).src ≠ 0).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  unfold FHG.ZT
  rw [zero_pow n]
  simp

/-- a source inside a box kills its local weight at rate zero -/
theorem source_cell (w : World) {lam : Record} {Fl : List FHG.Flag} {v : Fin G.N}
    (h : (G.node v).src ≠ 0) (i : (G.node v).In Q) : w.cell Q lam G Fl = 0 := by
  have n : FHG.nSrc Q G ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,h⟩⟩
  unfold World.cell FHG.Zw FHG.ZG
  rw [zero_pow n]
  simp

namespace Stage
variable (a : Stage q)

/-- a terminal state with a source has the trivial cores -/
theorem source_cores (p : Pick q.P q.L q.J ℓ q.ρ a.R) (C : ℝ) {v : Fin a.G.N}
    (h : (a.G.node v).src ≠ 0) : a.Cores p δ C (coverGraph a.A q.Λ) fun _ _ => 0 := by
  refine ⟨fun _ => le_rfl,fun Q i => cover_ok a.A _ i,?_,fun _ _ _ _ _ _ => zero_le _,
    fun _ _ _ _ _ => zero_le _,fun _ _ => zero_le _⟩
  rw [source_mass h,mul_zero]
  exact zero_le _
end Stage

#print axioms cover_ok
#print axioms source_mass
#print axioms source_cell
#print axioms Stage.source_cores
end FH.P84R
