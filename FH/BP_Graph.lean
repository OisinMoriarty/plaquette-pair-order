/-
FH.BP_Graph. Parity at all inner graph vertices equals the proposed cap parity by local balance. Edges with two ends inside cancel in ZMod 2.
-/
import FH.BP_Halves
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open Classical
variable {Q R : Box} {G : Graph}

def sub (Q R : Box) := ∀ v : Node, v.In R → v.In Q

theorem graph_par (h : sub Q R) (hg : FH.GraphOk Q G) :
    (∑ v, if (G.node v).In R then (G.node v).dpar else 0) =
      ∑ i, if Crossing R G i then (G.edge i).pe else 0 := by
  have e : ∀ v, (if (G.node v).In R then (G.node v).dpar else 0) =
      ∑ i, ((if (G.edge i).hd = v then (if (G.node v).In R then (G.edge i).pe else 0) else 0) +
           (if (G.edge i).tl = v then (if (G.node v).In R then (G.edge i).pe else 0) else 0)) := by
    intro v
    by_cases hv : (G.node v).In R
    · simp only [hv,if_true]
      exact (hg.rule v (h _ hv)).2.symm
    simp [hv]
  rw [Finset.sum_congr rfl fun v _ => e v,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  have z : ∀ p : ZMod 2, p + p = 0 := by decide
  unfold Crossing
  by_cases a : (G.node (G.edge i).hd).In R <;> by_cases b : (G.node (G.edge i).tl).In R <;>
    simp [a,b,z]

theorem caps_par (hg : FH.GraphOk Q G) (rk : RankRule) (R : Box) :
    ((capsOf rk R G).map fun a => a.u.dpar).sum =
      ∑ i, if Crossing R G i then (G.edge i).pe else 0 := by
  rw [capsOf,List.map_map]
  have s : ∀ l : List (Fin G.E), ((l.filter fun e => decide (Crossing R G e)).map
      ((fun a : Action => a.u.dpar) ∘ capOf rk R G)).sum =
      (l.map fun e => if Crossing R G e then (G.edge e).pe else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      have key : (capOf rk R G e).u.dpar = (G.edge e).pe := by
        exact (B.capLetters_spec R.ph.rev (sneF R G e) (G.edge e).pe
          (by unfold sneF; have := hg.lab e; split <;> omega)).2
      by_cases he : Crossing R G e
      · rw [List.filter_cons_of_pos (by simpa using he),List.map_cons,List.sum_cons,
          List.map_cons,List.sum_cons,ih,if_pos he,Function.comp,key]
      · rw [List.filter_cons_of_neg (by simpa using he),List.map_cons,List.sum_cons,ih,if_neg he,zero_add]
  rw [s,← List.ofFn_eq_map,List.sum_ofFn]

#print axioms graph_par
#print axioms caps_par
end FH.BP
