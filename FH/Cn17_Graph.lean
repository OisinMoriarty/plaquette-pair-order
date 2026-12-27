/-
FH.Cn17_Graph. The signed local rule for a candidate. The full edges cancel over the integers. This identity only removes the source term when there are no sources inside.
-/
import FH.BP_Graph
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph}

theorem graph_dn (h : sub Q R) (hg : FH.GraphOk Q G) (ns : nSrc Q G = 0) :
    (∑ v, if (G.node v).In R then (G.node v).dn else 0) =
      ∑ i, if Crossing R G i then sneF R G i else 0 := by
  have e : ∀ v, (if (G.node v).In R then (G.node v).dn else 0) =
      ∑ i, ((if (G.edge i).hd = v then (if (G.node v).In R then (G.edge i).ne else 0) else 0) -
           (if (G.edge i).tl = v then (if (G.node v).In R then (G.edge i).ne else 0) else 0)) := by
    intro v
    by_cases hv : (G.node v).In R
    · have z : (G.node v).src = 0 := by
        by_contra hv'
        have m : 0 < nSrc Q G := Finset.card_pos.mpr
          ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h _ hv,hv'⟩⟩
        omega
      simp only [hv,if_true,Finset.sum_sub_distrib,(hg.rule v (h _ hv)).1,z,sub_zero]
    simp [hv]
  rw [Finset.sum_congr rfl fun v _ => e v,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  unfold Crossing sneF
  by_cases a : (G.node (G.edge i).hd).In R <;> by_cases b : (G.node (G.edge i).tl).In R <;>
    simp [a,b]

theorem caps_dn (hg : FH.GraphOk Q G) (rk : RankRule) (R : Box) :
    ((capsOf rk R G).map fun a => a.u.dn).sum =
      ∑ i, if Crossing R G i then sneF R G i else 0 := by
  rw [capsOf,List.map_map]
  have s : ∀ l : List (Fin G.E), ((l.filter fun e => decide (Crossing R G e)).map
      ((fun a : Action => a.u.dn) ∘ capOf rk R G)).sum =
      (l.map fun e => if Crossing R G e then sneF R G e else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      have key : (capOf rk R G e).u.dn = sneF R G e := by
        exact (B.capLetters_spec R.ph.rev (sneF R G e) (G.edge e).pe
          (by unfold sneF; have := hg.lab e; split <;> omega)).1
      by_cases he : Crossing R G e
      · rw [List.filter_cons_of_pos (by simpa using he),List.map_cons,List.sum_cons,
          List.map_cons,List.sum_cons,ih,if_pos he,Function.comp,key]
      · rw [List.filter_cons_of_neg (by simpa using he),List.map_cons,List.sum_cons,ih,if_neg he,zero_add]
  rw [s,← List.ofFn_eq_map,List.sum_ofFn]

#print axioms graph_dn
#print axioms caps_dn
end FH.E17
