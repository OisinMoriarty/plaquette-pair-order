/-
The marked graph on the torus. All physical atoms are touched, both conservation laws hold, and every edge is counted against a head marker.
-/
import FH.CY_GLine
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] [NeZero J]
def lifted (p q : MkB d J) : (Site × ℝ) × (Site × ℝ) :=
  if h : Link d J p q then (line h).choose else 0

theorem lifted_good (h : Link d J p q) : ReadsEdge p q (lifted p q) := by
  rw [lifted,dif_pos h]
  exact (line h).choose_spec

def tourEdge (l : List (Leg d J)) (i : Fin l.length) : FHG.GEdge (size l) :=
  let a := l.get i
  let e := lifted a.p a.q
  ⟨start l i,stop l i,a.c.1,a.c.2,e.1,e.2,true,0⟩

def tour (l : List (Leg d J)) : FHG.Graph :=
  ⟨size l,fun v => point (code l v),l.length,tourEdge l⟩

theorem tour_rule (h : Fine G l) (v : Fin (size l)) : FHG.LocalRule (tour l) v := by
  have a := rule (tbox d 1) h v
  unfold FHG.LocalRule at a ⊢
  change _ = (point (code l v)).dn - (point (code l v)).src ∧
    _ = (point (code l v)).dpar
  have e := (point_demand (code l v)).symm.trans (demand_lift (tbox d 1) _)
  rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]
  exact a

theorem tour_ok (hD : Diagram G) (h : Fine G l) : FHGR.U.GraphOkT d J (tour l) := by
  refine ⟨⟨fun v => point_dom (live h (in_nodes l v)),fun e => h.small _ (List.get_mem l e),
    ?_,?_,?_,fun v _ => incident l v,?_,tour_rule h⟩,incident l,?_⟩
  · exact fun i => (lifted_good (h.ok _ (List.get_mem l i)).2.2).1
  · intro i
    change Fin l.length at i
    have e := (lifted_good (h.ok _ (List.get_mem l i)).2.2).2
    dsimp only [tour,tourEdge]
    rw [code_start,code_stop]
    exact ⟨e.1.1,e.2.1,e.1.2,e.2.2⟩
  · intro v a t b b' s j he
    have es := hD.src _ (included h (in_nodes l v))
    rw [← point_src] at es
    change point (code l v) = _ at he
    rw [he] at es
    refine ⟨?_,es⟩
    cases j with
    | none => rfl
    | some j => exact (point_uncut _ _ _ _ _ _ _ he).elim
  · intro v v' hn hv hv' hx ht
    exact hn (code_inj l (point_distinct hD (included h (in_nodes l v))
      (included h (in_nodes l v')) hv hv' hx ht))
  · exact fun _ _ _ _ _ _ _ he => (point_uncut _ _ _ _ _ _ _ he).elim

#print axioms tour_ok
end FH.CY.GT
