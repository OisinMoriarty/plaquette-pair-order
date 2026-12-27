/-
FH.An_Flux. For the charge, cancellation is signed, with the source term retained.
-/
import FH.An_Caps
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000
def signed (Q : Box) (G : FHG.Graph) (e : Fin G.E) : ℤ :=
  if (G.node (G.edge e).hd).In Q then (G.edge e).ne else -(G.edge e).ne

theorem graph_dn {R : Box} (hg : ∀ v, (G.node v).In R → FHG.LocalRule G v) :
    (∑ v, if (G.node v).In R then (G.node v).dn - (G.node v).src else 0) =
      ∑ i, if FHG.Crossing R G i then signed R G i else 0 := by
  have e : ∀ v, (if (G.node v).In R then (G.node v).dn - (G.node v).src else 0) =
      ∑ i, ((if (G.edge i).hd = v then (if (G.node v).In R then (G.edge i).ne else 0) else 0) -
           (if (G.edge i).tl = v then (if (G.node v).In R then (G.edge i).ne else 0) else 0)) := by
    intro v
    by_cases hv : (G.node v).In R
    · simp only [hv,if_true]
      rw [Finset.sum_sub_distrib]
      exact (hg v hv).1.symm
    simp [hv]
  rw [Finset.sum_congr rfl fun v _ => e v,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  unfold FHG.Crossing
  by_cases a : (G.node (G.edge i).hd).In R <;> by_cases b : (G.node (G.edge i).tl).In R <;>
    simp [a,b,signed]

theorem caps_dn (hg : Lab G) (rk : FHG.RankRule) (R : Box) :
    ((FHG.capsOf rk R G).map fun a => a.u.dn).sum =
      ∑ i, if FHG.Crossing R G i then signed R G i else 0 := by
  rw [FHG.capsOf,List.map_map]
  have s : ∀ l : List (Fin G.E), ((l.filter fun e => decide (FHG.Crossing R G e)).map
      ((fun a : Action => a.u.dn) ∘ FHG.capOf rk R G)).sum =
      (l.map fun e => if FHG.Crossing R G e then signed R G e else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      have key : (FHG.capOf rk R G e).u.dn = signed R G e := by
        exact (B.capLetters_spec R.ph.rev (if (G.node (G.edge e).hd).In R then (G.edge e).ne else -(G.edge e).ne) (G.edge e).pe
          (by have := hg e; split <;> omega)).1
      by_cases he : FHG.Crossing R G e
      · rw [List.filter_cons_of_pos (by simpa using he),List.map_cons,List.sum_cons,
          List.map_cons,List.sum_cons,ih,if_pos he,Function.comp,key]
      · rw [List.filter_cons_of_neg (by simpa using he),List.map_cons,List.sum_cons,ih,if_neg he,zero_add]
  rw [s,← List.ofFn_eq_map,List.sum_ofFn]



#print axioms graph_dn
#print axioms caps_dn
end FHG.Anchor
