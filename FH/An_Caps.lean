/-
FH.An_Caps. Sum the local rules on a test box, without imposing any hypothesis at the boundary of the five-period window.
-/
import FH.An_Inner
import FH.B_Graph
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000
theorem rule_inner (hg : FHG.GraphOkT d J G) (p : Rooted G) (u : Inner d J Q)
    (v : Fin (liftWindow d J G).N) (hv : ((liftWindow d J G).node v).In Q) :
    FHG.LocalRule (liftWindow d J G) v := by
  rcases lift_cases G v with h|⟨c,j,z,h⟩
  · rw [h,last] at hv
    have t := (u _ hv).1.2
    change (100*d:ℤ) < 2*d at t
    omega
  rw [h,at_index,if_pos z] at hv
  rw [h]
  exact copied hg p (inside hg u hv) j

def Lab (G : FHG.Graph) : Prop :=
  ∀ e, (G.edge e).ne = -1 ∨ (G.edge e).ne = 0 ∨ (G.edge e).ne = 1

theorem lab (hg : FHG.GraphOkT d J G) : Lab (liftWindow d J G) := by
  intro v
  obtain ⟨⟨j,i⟩,rfl⟩ := (finProdFinEquiv (m:=keys.length) (n:=G.E)).surjective v
  rw [show finProdFinEquiv (j,i) = label G j i from rfl, (step_pair d J G j i).2.2.2]
  exact hg.lab i

theorem graph_par {R : Box} (hg : ∀ v, (G.node v).In R → FHG.LocalRule G v) :
    (∑ v, if (G.node v).In R then (G.node v).dpar else 0) =
      ∑ i, if FHG.Crossing R G i then (G.edge i).pe else 0 := by
  have e : ∀ v, (if (G.node v).In R then (G.node v).dpar else 0) =
      ∑ i, ((if (G.edge i).hd = v then (if (G.node v).In R then (G.edge i).pe else 0) else 0) +
           (if (G.edge i).tl = v then (if (G.node v).In R then (G.edge i).pe else 0) else 0)) := by
    intro v
    by_cases hv : (G.node v).In R
    · simp only [hv,if_true]
      exact (hg v hv).2.symm
    simp [hv]
  rw [Finset.sum_congr rfl fun v _ => e v,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  have z : ∀ p : ZMod 2, p + p = 0 := by decide
  unfold FHG.Crossing
  by_cases a : (G.node (G.edge i).hd).In R <;> by_cases b : (G.node (G.edge i).tl).In R <;>
    simp [a,b,z]

theorem caps_par (hg : Lab G) (rk : FHG.RankRule) (R : Box) :
    ((FHG.capsOf rk R G).map fun a => a.u.dpar).sum =
      ∑ i, if FHG.Crossing R G i then (G.edge i).pe else 0 := by
  rw [FHG.capsOf,List.map_map]
  have s : ∀ l : List (Fin G.E), ((l.filter fun e => decide (FHG.Crossing R G e)).map
      ((fun a : Action => a.u.dpar) ∘ FHG.capOf rk R G)).sum =
      (l.map fun e => if FHG.Crossing R G e then (G.edge e).pe else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      have key : (FHG.capOf rk R G e).u.dpar = (G.edge e).pe := by
        exact (B.capLetters_spec R.ph.rev (if (G.node (G.edge e).hd).In R then (G.edge e).ne else -(G.edge e).ne) (G.edge e).pe
          (by have := hg e; split <;> omega)).2
      by_cases he : FHG.Crossing R G e
      · rw [List.filter_cons_of_pos (by simpa using he),List.map_cons,List.sum_cons,
          List.map_cons,List.sum_cons,ih,if_pos he,Function.comp,key]
      · rw [List.filter_cons_of_neg (by simpa using he),List.map_cons,List.sum_cons,ih,if_neg he,zero_add]
  rw [s,← List.ofFn_eq_map,List.sum_ofFn]


#print axioms rule_inner
#print axioms lab
#print axioms graph_par
#print axioms caps_par
end FHG.Anchor
