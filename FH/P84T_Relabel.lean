/-
Charges are free labels: neither the torus integral nor a test reads them.
The starting arena of the induction, with one constant charge on all edges.
-/
import FH.P84T_NeedScreen
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.P84R (expW)
open FHG (Fld)

def relabel (t : ℝ) (G : FHG.Graph) : FHG.Graph :=
  ⟨G.N,G.node,G.E,fun i => { G.edge i with charge := t }⟩

variable {t : ℝ} {G : FHG.Graph} {d J : ℕ} {P : Params} {H : ℝ≥0∞} {g : ℝ} {y : Fld} {Φ : FHG.MPot}
  {Fl : List FHG.Flag} {r₀ rm : ℝ}

theorem relabel_rank (Q : Box) (e : Fin G.E) :
    actual Q (relabel t G) e = actual Q G e := by
  refine congrFun (K.rkK_loc b₀ Q _ _ ?_) _
  exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem relabel_caps (Q : Box) :
    FHG.capsOf actual Q (relabel t G) = FHG.capsOf actual Q G := by
  have e : FHG.capOf actual Q (relabel t G) = FHG.capOf actual Q G := by
    funext e
    have := relabel_rank (t:=t) (G:=G) Q e
    unfold FHG.capOf
    rw [this]
    rfl
  unfold FHG.capsOf
  rw [e]
  rfl

theorem relabel_ok (h : FHGR.U.GraphOkT d J G) : FHGR.U.GraphOkT d J (relabel t G) :=
  ⟨⟨h.dom,h.lab,h.kind,h.ends,h.src,h.inc,h.dist,h.rule⟩,h.noiso,h.base⟩

theorem relabel_lift : FHG.liftG d J (relabel t G) = relabel t (FHG.liftG d J G) := rfl

/-- the left side of (C25) does not read the charges -/
theorem relabel_value :
    FHG.ZT P g y Φ d J (relabel t G) (fun h => (Fl.map fun F => F.probR P H (h.rec' actual)).prod) =
    FHG.ZT P g y Φ d J G (fun h => (Fl.map fun F => F.probR P H (h.rec' actual)).prod) := by
  have r (w : Word) (l : FreeList) : (FHG.THist.mk d J w (relabel t G) l).rec' actual =
      (FHG.THist.mk d J w G l).rec' actual := by
    funext Q
    unfold FHG.THist.rec'
    dsimp only
    rw [relabel_lift,relabel_caps]
    rfl
  unfold FHG.ZT
  simp only [r]
  rfl

/-- the starting arena -/
theorem start (h : FHGR.U.GraphOkT d J G) (f : FHG.FlagsOkT r₀ rm d J Fl)
    (lo : 1024 ≤ r₀) (hi : 8*rm ≤ d) (b : d ≤ J) (P : Params) (H : ℝ≥0∞) (g : ℝ) (y : Fld)
    (Φ : FHG.MPot) (t cost : ℝ) :
    ∃ c : Arena, c.P = P ∧ c.H = H ∧ c.g = g ∧ c.y = y ∧ c.Φ = Φ ∧ c.d = d ∧ c.J = J ∧
      c.Fl = Fl ∧ c.cost = cost ∧ c.G.E = G.E ∧ (∀ i, (c.G.edge i).charge = t) ∧
      c.total none = expW cost * FHG.ZT P g y Φ d J G
        (fun h => (Fl.map fun F => F.probR P H (h.rec' actual)).prod) := by
  have k := relabel_ok (t:=t) h
  obtain ⟨L,l⟩ := start_names k f lo hi b
  refine ⟨⟨P,H,g,y,Φ,d,J,FHG.anchorG (relabel t G),initial (FHG.Anchor.ok k),L,Fl,cost⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,?_⟩
  unfold Arena.total Arena.val Arena.base
  refine congrArg (expW cost * ·) ?_
  rw [← relabel_value (t:=t)]
  have e (w : Word) (a : FreeList) :
      probes (initial (FHG.Anchor.ok k)) L P H Fl ⟨d,J,w,FHG.anchorG (relabel t G),a⟩ =
      (Fl.map fun F => F.probR P H ((FHG.THist.mk d J w (relabel t G) a).rec' actual)).prod := by
    rw [l]
    exact atlas_list (h:=⟨d,J,w,relabel t G,a⟩) k f (by linarith)
  unfold FHG.ZT
  rw [FHG.Anchor.same_edge]
  simp only [e,Arena.test,mul_one]
  rfl

#print axioms relabel_caps
#print axioms relabel_value
#print axioms start
end P84T
