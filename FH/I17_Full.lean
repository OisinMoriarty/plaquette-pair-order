/- Every prescribed action inside the propagation region is an end of a full edge. -/
import FH.I17_Spread
import FH.SH_HDeep
import FH.SH_IWall
import FH.BP_Room
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr

def pinMark (v : Node) : Mark := (v.site,v.time)

def fullMarks (Q : Box) (G : Graph) : Finset Mark :=
  (Finset.univ.filter (Full Q G)).biUnion fun e =>
    {pinMark (G.node (G.edge e).tl),pinMark (G.node (G.edge e).hd)}

theorem marks_card (Q : Box) (G : Graph) : (fullMarks Q G).card ≤ 2 * nFull Q G := by
  rw [mul_comm,nFull]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun e _ => ?_
  exact Finset.card_le_two

theorem fullMark (h : FH.U.GraphOk Q G) {v : Fin G.N}
    (p : Deep Q (G.node v).site (G.node v).time) :
    pinMark (G.node v) ∈ fullMarks Q G := by
  obtain ⟨e,u⟩ := h.noiso v
  have k := edges_short h.toGraphOk e
  refine Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · rcases u with rfl|rfl
    · exact ⟨p.contains,p.admits k⟩
    exact ⟨p.admits (by constructor <;> rw [abs_sub_comm]; exact k.x; exact k.y; exact k.t),p.contains⟩
  rcases u with rfl|rfl <;> simp

theorem depth (h : Q.deep ((x.1:ℝ),x.2,t) 20) : Deep Q x t := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := BP.deep_faces (by norm_num) h
  dsimp only at *
  intro o
  cases o <;> simp only [faceDepth] <;> linarith

theorem prescribed_mark (h : FH.U.WitOk rk W c Cb)
    (a : e ∈ presG W.Q W.wall W.G) {j : Unit1} (b : j ∈ e.us)
    (p : W.Q.deep ((j.x.1:ℝ),j.x.2,e.t) 20) :
    (j.x,e.t) ∈ fullMarks W.Q W.G := by
  obtain a|a := List.mem_append.mp a
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp a
    obtain rfl := List.mem_singleton.mp b
    obtain ⟨f,hf⟩ := (FH.QG.SH.Gauge.strip_wall h q hq).2.2.2.2
    have d := depth (x:=q.u.x) (t:=q.t) p f
    linarith
  obtain ⟨v,_,he,hv⟩ := node_in (G:=W.G) (Q:=W.Q) (I:=List.finRange W.G.N) a
  rw [hv j b,he] at p ⊢
  exact fullMark h.graph (depth p)

#print axioms prescribed_mark
end FH.I17
