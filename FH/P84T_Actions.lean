import FH.P84T_Lists
noncomputable section
namespace P84T
open FH Classical Cut P84A
open FHG.Anchor (Copy)
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}

theorem reduce_image {v : FHG.Node} (a : Origin d J v) (hd : 0 < d) (hj : 0 < J) (c : Copy) :
    reduce d J (image d J c v) = v := by
  have z := recover_image (d:=d) (J:=J) (image d J c v)
  have r := (origin_unique (origin hd hj _) a (congrArg FHG.Node.site z) (congrArg FHG.Node.time z)).1
  rw [reduce,r,← image_add,neg_add_cancel,image_zero]

theorem reduced_time (x : FHG.Node) : (reduce d J x).time = reduceTime J x.time := by
  rw [reduce,image_time]
  simp [home,clock,FHG.Anchor.offset,reduceTime,sub_eq_add_neg]

theorem timed_reduce (x : FHG.Node) :
    (reduce d J x).timed? = x.timed?.map (reduceTimed d J) := by
  have tt := reduced_time (d:=d) (J:=J) x
  have s := reduced_site (d:=d) (J:=J) x
  cases x with
  | station => rfl
  | phys x t a b u j =>
    simp only [reduce,image,slide,FHG.Node.site,FHG.Node.time,FHG.Node.timed?,Option.map_some,
      reduceTimed,List.map_cons,List.map_nil,reduceUnit] at *
    rw [s,tt]

def outside (d J : ℕ) (Q : Box) (G : FHG.Graph) : List Timed :=
  (outerIds d J Q G).filterMap fun v => (G.node v).timed?

theorem interior_eq (Q : Box) (M : FHG.Graph) :
    interior Q M = (innerIds Q M).filterMap (fun v => (M.node v).timed?) := by
  simp only [P84A.interior,QG.SH.MF.nodes,T.tG,T.tN_In,T.tN_timed,innerIds]

namespace Cut
variable (C : Cut A W Q)

theorem inner_actions (hd : 0 < d) (hj : 0 < J) :
    ((innerIds Q (localG A W)).map (proj A W)).filterMap (fun v => (G.node v).timed?) =
      (interior Q (localG A W)).map (reduceTimed d J) := by
  rw [interior_eq,List.filterMap_map,List.map_filterMap]
  refine List.filterMap_congr fun i _ => ?_
  rw [← timed_reduce]
  exact congrArg FHG.Node.timed? (reduce_image (A.dom _) hd hj ((A.plan W).point i).1).symm

include C in
theorem before (hd : 0 < d) (hj : 0 < J) :
    (physical G).Perm (outside d J Q G ++ (interior Q (localG A W)).map (reduceTimed d J)) := by
  have l := C.before_ids.filterMap (fun v => (G.node v).timed?)
  rw [List.filterMap_append,inner_actions hd hj] at l
  exact l

theorem cap_action (i : Fin W.size) :
    (cap A W Q i).timed? = some (HX.Cu.toT (FHG.capOf actual Q (localG A W) i)) := by
  rw [← T.capOf_eq Q (localG A W) fixed i]
  rfl

def tagAct (A : Fold d J G) (W : Window G) (Q : Box) : Fin G.N ⊕ Fin W.size → Option Timed
  | .inl v => (G.node v).timed?
  | .inr i => (reduce d J (cap A W Q i)).timed?

theorem after_actions :
    (physical C.after.graph).Perm
      (outside d J Q G ++ (capping actual Q (localG A W)).map (reduceTimed d J)) := by
  have l := C.after_ids.filterMap (tagAct A W Q)
  rw [List.filterMap_append,List.filterMap_map,List.filterMap_map,List.filterMap_map] at l
  have h (i : Fin C.after.graph.N) :
      (tagAct A W Q ∘ (tag A W Q ∘ C.after.point)) i = (C.after.graph.node i).timed? := by
    change tagAct A W Q (tag A W Q (C.after.point i)) = (vertex A W Q (C.after.point i)).timed?
    cases C.after.point i <;> rfl
  have z : (tagAct A W Q ∘ Sum.inr) = some ∘ (reduceTimed d J ∘
      (HX.Cu.toT ∘ (FHG.capOf actual Q (localG A W)))) := by
    funext i
    simp only [Function.comp_apply,tagAct,timed_reduce,cap_action,Option.map_some]
  rw [funext h,z,List.filterMap_eq_map] at l
  unfold capping FHG.capsOf
  rw [List.map_map,List.map_map]
  exact l

#print axioms reduce_image
#print axioms timed_reduce
#print axioms interior_eq
#print axioms before
#print axioms cap_action
#print axioms after_actions
end Cut
end P84T
