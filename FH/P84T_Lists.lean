import FH.P84T_Recut
import FH.P84A_Place
noncomputable section
namespace P84T
open FH Classical Cut
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}

namespace Cut
variable (C : Cut A W Q)

def outerIds (d J : ℕ) (Q : Box) (G : FHG.Graph) :=
  (List.finRange G.N).filter fun v => decide (¬hit d J Q (G.node v))

def innerIds (Q : Box) (M : FHG.Graph) :=
  (List.finRange M.N).filter fun v => decide ((M.node v).In Q)

def capIds (Q : Box) (M : FHG.Graph) :=
  (List.finRange M.E).filter fun i => decide (FHG.Crossing Q M i)

@[simp] theorem outer_mem (v : Fin G.N) : v ∈ outerIds d J Q G ↔ ¬hit d J Q (G.node v) := by
  simp [outerIds]

@[simp] theorem inner_mem (v : Fin G.N) : v ∈ innerIds Q G ↔ (G.node v).In Q := by
  simp [innerIds]

@[simp] theorem cap_mem (i : Fin G.E) : i ∈ capIds Q G ↔ FHG.Crossing Q G i := by
  simp [capIds]

def proj (A : Fold d J G) (W : Window G) (i : Fin (localG A W).N) :=
  ((A.plan W).point i).2

def tag (A : Fold d J G) (W : Window G) (Q : Box) :
    Place A W Q → Fin G.N ⊕ Fin W.size
  | .inl v => .inl v.val
  | .inr i => .inr i.val

theorem tag_inj : Function.Injective (tag A W Q) := by
  rintro (v|v) (u|u) <;> simp [tag,Subtype.ext_iff]

include C
theorem inner_inj (i) (u : i ∈ innerIds Q (localG A W)) (k)
    (v : k ∈ innerIds Q (localG A W)) (r : proj A W i = proj A W k) : i = k := by
  have h : (image d J ((A.plan W).point i).1 (G.node (proj A W i))).In Q :=
    (inner_mem _).mp u
  have p : (image d J ((A.plan W).point k).1 (G.node (proj A W k))).In Q :=
    (inner_mem _).mp v
  rw [r] at h
  exact (A.plan W).injective (Prod.ext (C.small _ _ _ (near_self h) (near_self p)) r)

theorem inner_iff (v : Fin G.N) :
    v ∈ (innerIds Q (localG A W)).map (proj A W) ↔ hit d J Q (G.node v) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨i,m,rfl⟩
    exact ⟨((A.plan W).point i).1,(inner_mem _).mp m⟩
  rintro ⟨c,h⟩
  obtain ⟨e,t⟩ := A.live v
  have m : ∃ b, addr G e b = v := t.elim (fun u => ⟨false,u⟩) (fun u => ⟨true,u⟩)
  obtain ⟨b,p⟩ := m
  obtain ⟨i,s⟩ := C.cover (c,v) h e b p
  have z : (A.plan W).point ((A.plan W).idx i b) = (c,v) := by
    rw [Plan.at_idx]
    simp [Fold.plan,s,p]
  refine ⟨(A.plan W).idx i b,(inner_mem _).mpr ?_,congrArg Prod.snd z⟩
  change ((A.plan W).node ((A.plan W).point ((A.plan W).idx i b))).In Q
  rw [z];exact h

theorem before_ids : (List.finRange G.N).Perm
    (outerIds d J Q G ++ (innerIds Q (localG A W)).map (proj A W)) := by
  have n : ((innerIds Q (localG A W)).map (proj A W)).Nodup :=
    ((List.nodup_finRange _).filter _).map_on C.inner_inj
  have o : (outerIds d J Q G).Nodup := (List.nodup_finRange _).filter _
  have u := o.append n (fun v a b => (outer_mem _).mp a ((C.inner_iff v).mp b))
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) u).mpr fun v => ?_
  rw [List.mem_append,outer_mem,C.inner_iff]
  exact iff_of_true (List.mem_finRange _) ((Classical.em _).symm)

theorem after_ids :
    ((List.finRange C.after.graph.N).map (tag A W Q ∘ C.after.point)).Perm
    ((outerIds d J Q G).map Sum.inl ++ (capIds Q (localG A W)).map Sum.inr) := by
  have a : (outerIds d J Q G).Nodup := (List.nodup_finRange _).filter _
  have b : (capIds Q (localG A W)).Nodup := (List.nodup_finRange _).filter _
  have z : ((outerIds d J Q G).map (Sum.inl (β:=Fin W.size))).Disjoint
      ((capIds Q (localG A W)).map Sum.inr) := by
    rintro (v|v) <;> simp
  refine (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange _).map (tag_inj.comp C.after.injective))
    ((a.map Sum.inl_injective).append (b.map Sum.inr_injective) z)).mpr ?_
  intro x
  rw [List.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    rw [Function.comp_apply]
    cases C.after.point i with
    | inl v => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,(outer_mem _).mpr v.property,rfl⟩)
    | inr v => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,(cap_mem _).mpr v.property,rfl⟩)
  intro h
  obtain ⟨v,t⟩ : ∃ v, tag A W Q v = x := by
    rcases List.mem_append.mp h with l|r
    · obtain ⟨i,m,rfl⟩ := List.mem_map.mp l
      exact ⟨.inl ⟨i,(outer_mem i).mp m⟩,rfl⟩
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp r
    exact ⟨.inr ⟨i,(cap_mem (G:=localG A W) (Q:=Q) i).mp m⟩,rfl⟩
  obtain ⟨i,rfl⟩ := C.vertices.2 v
  exact ⟨i,List.mem_finRange i,t⟩

#print axioms inner_inj
#print axioms inner_iff
#print axioms before_ids
#print axioms after_ids
end Cut
end P84T
