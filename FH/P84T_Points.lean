/-
The markers of the two actual cut graphs match, cell by cell. Inside the
cut they are the old local markers or caps. Outside they are common.
-/
import FH.P84T_Fee
import FH.P84T_Admit
noncomputable section
namespace P84T
open FH FHG FH.HX.Cu FH.BR Classical
open FH.P84A
open FHG.Anchor (Copy)
variable {d J : ℕ} {G B : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}
  {fee : ℝ} {X : Finset Cell} {x : Site} {t : ℝ} {M : FHG.Marks}

def Live (G : FHG.Graph) := ∀ v, ∃ e, (G.edge e).tl = v ∨ (G.edge e).hd = v

theorem marks_nodes (l : Live B) :
    (x,t) ∈ B.marks ↔ ∃ v, (B.node v).site = x ∧ (B.node v).time = t := by
  constructor
  · intro h
    rw [← FH.T.marks_eq] at h
    obtain ⟨v,e⟩ := FH.RiskF.marker_origin h
    refine ⟨v,?_,?_⟩
    · have := congrArg Prod.fst e
      simpa only [FH.T.tG,FH.T.tN_site] using this.symm
    · have := congrArg Prod.snd e
      simpa only [FH.T.tG,FH.T.tN_time] using this.symm
  · rintro ⟨v,rfl,rfl⟩
    obtain ⟨e,h⟩ := l v
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,List.mem_finRange e,?_⟩)
    rcases h with rfl|rfl <;> simp

theorem cover_nodes (b : Based d J B) (l : Live B) (hd : 0 < d) (hJ : 0 < J)
    (hx : winS d x) (ht : covered J t) :
    (x,t) ∈ liftM d J B.marks ↔
      ∃ v c, (image d J c (B.node v)).site = x ∧ (image d J c (B.node v)).time = t := by
  constructor
  · intro h
    obtain ⟨k,_,r⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨u,s⟩,hs,e⟩ := List.mem_map.mp r
    obtain ⟨v,rfl,rfl⟩ := (marks_nodes l).mp hs
    refine ⟨v,k,?_,?_⟩
    · rw [image_site]; exact congrArg Prod.fst e
    · rw [image_time]
      have := congrArg Prod.snd e
      simpa [clock] using this
  · rintro ⟨v,c,e,f⟩
    rw [b.mark_iff hd hJ hx ht,marks_nodes l]
    rw [image_site] at e
    rw [image_time] at f
    have n := b.dom v
    refine ⟨v,?_,?_⟩
    · rw [← e]
      exact ((red_space d c _).trans (FH.R4.bx_red n.1)).symm
    · rw [← f]
      exact ((reduce_clock hJ c _).trans (reduceTime_id n.2)).symm

theorem after_live (C : Cut A W Q) : Live C.after.graph := C.after.live
theorem local_live (A : Fold d J G) (W : Window G) : Live (Cut.localG A W) := (A.plan W).live

theorem local_node (A : Fold d J G) (W : Window G) (i) :
    (Cut.localG A W).node i = image d J ((A.plan W).point i).1 (G.node (Cut.proj A W i)) := rfl

/-- the markers inside the cut are exactly those of the local graph -/
theorem local_marks (C : Cut A W Q) (hd : 0 < d) (hJ : 0 < J) (hx : winS d x) (ht : covered J t)
    (i : FH.RiskF.inside Q x t) :
    (x,t) ∈ liftM d J G.marks ↔ (x,t) ∈ (Cut.localG A W).marks := by
  rw [cover_nodes (based A) A.live hd hJ hx ht,marks_nodes (local_live A W)]
  constructor
  · rintro ⟨v,c,e,f⟩
    have m : (image d J c (G.node v)).In Q := by
      unfold FHG.Node.In; rw [e,f]; exact i
    obtain ⟨k,hk,r⟩ := List.mem_map.mp ((C.inner_iff v).mpr ⟨c,m⟩)
    have n := (Cut.inner_mem k).mp hk
    rw [local_node,r] at n
    have u := C.small _ _ _ (near_self n) (near_self m)
    refine ⟨k,?_,?_⟩ <;> rw [local_node,r,u] <;> assumption
  · rintro ⟨k,e,f⟩
    exact ⟨_,_,e,f⟩

/-- every marker of the cut graph is an old exterior point or a cap -/
theorem after_node (C : Cut A W Q) (w : Fin C.after.graph.N) :
    (∃ v : Cut.Out d J Q G, C.after.graph.node w = G.node v.val) ∨
    ∃ k : Cut.New A W Q, C.after.graph.node w = reduce d J (cap A W Q k.val) := by
  change (∃ v : Cut.Out d J Q G, Cut.vertex A W Q (C.after.point w) = _) ∨
    ∃ k : Cut.New A W Q, Cut.vertex A W Q (C.after.point w) = _
  cases C.after.point w with
  | inl v => exact Or.inl ⟨v,rfl⟩
  | inr k => exact Or.inr ⟨k,rfl⟩

theorem place_node (C : Cut A W Q) (p : Cut.Place A W Q) :
    ∃ w, C.after.graph.node w = Cut.vertex A W Q p := by
  obtain ⟨w,h⟩ := C.vertices.2 p
  exact ⟨w,congrArg (Cut.vertex A W Q) h⟩

theorem image_reduce (n : FHG.Node) (c : Copy) :
    ∃ k, image d J c (reduce d J n) = image d J k n :=
  ⟨c + -home d J n,(image_add _ _ _).symm⟩

theorem shift_in (h : ∀ a b k : ℤ, ¬ FH.RiskF.inside Q (x.1+a*d,x.2+b*d) (t+k*J))
    {n : FHG.Node} {c : Copy} (e : (image d J c n).site = x) (f : (image d J c n).time = t) :
    ¬ hit d J Q n := by
  rintro ⟨k,m⟩
  refine h (k.1-c.1) (k.2.1-c.2.1) (k.2.2-c.2.2) ?_
  unfold FHG.Node.In at m
  rw [image_site] at m e
  simp only [image_time] at m f
  have s : (x.1+(k.1-c.1)*(d:ℤ),x.2+(k.2.1-c.2.1)*(d:ℤ)) = n.site+space d k := by
    rw [← e]
    ext <;> simp only [space,Prod.fst_add,Prod.snd_add] <;> ring
  have u : t+((k.2.2-c.2.2 : ℤ):ℝ)*J = n.time+clock J k := by
    rw [← f]; simp only [clock]; push_cast; ring
  rw [s,u]
  exact m

/-- outside every image of the cut both graphs have the same markers -/
theorem outer_marks (E : P84T.Exit A W Q fee) (hx : winS d x) (ht : covered J t)
    (h : ∀ a b k : ℤ, ¬ FH.RiskF.inside Q (x.1+a*d,x.2+b*d) (t+k*J)) :
    (x,t) ∈ liftM d J E.toCut.after.graph.marks ↔ (x,t) ∈ liftM d J G.marks := by
  rw [cover_nodes (based E.recut) (after_live _) E.hd E.hj hx ht,
    cover_nodes (based A) A.live E.hd E.hj hx ht]
  constructor
  · rintro ⟨w,c,e,f⟩
    rcases after_node E.toCut w with ⟨v,q⟩|⟨k,q⟩
    · exact ⟨v.val,c,q ▸ e,q ▸ f⟩
    · rw [q] at e f
      exact absurd (reduced_hit (E.cap_inside k.property)) (shift_in h e f)
  · rintro ⟨v,c,e,f⟩
    obtain ⟨w,q⟩ := place_node E.toCut (.inl ⟨v,shift_in h e f⟩)
    refine ⟨w,c,?_,?_⟩ <;> rw [q] <;> assumption

def capShell (A : Fold d J G) (W : Window G) (Q : Box) : Finset Cell :=
  ((Cut.capIds Q (Cut.localG A W)).map fun i =>
    ((cap A W Q i).site,⌊(cap A W Q i).time⌋)).toFinset

/-- after the cut the only markers inside it sit in the cap cells -/
theorem inner_marks (E : P84T.Exit A W Q fee) (hx : winS d x) (ht : covered J t)
    (i : FH.RiskF.inside Q x t) (h : (x,t) ∈ liftM d J E.toCut.after.graph.marks) :
    (x,⌊t⌋) ∈ capShell A W Q := by
  obtain ⟨w,c,e,f⟩ := (cover_nodes (based E.recut) (after_live _) E.hd E.hj hx ht).mp h
  have m : (image d J c (E.toCut.after.graph.node w)).In Q := by
    unfold FHG.Node.In; rw [e,f]; exact i
  rcases after_node E.toCut w with ⟨v,q⟩|⟨k,q⟩
  · exact absurd ⟨c,q ▸ m⟩ v.property
  · rw [q] at e f m
    have z := E.cap_inside k.property
    obtain ⟨r,hr⟩ := image_reduce (d:=d) (J:=J) (cap A W Q k.val) c
    rw [hr] at e f m
    have u : r = 0 := E.small (cap A W Q k.val) r 0 (near_self m) (by
      rw [image_zero]; exact near_self z)
    rw [u,image_zero] at e f
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k.val,(Cut.cap_mem _).mpr k.property,by rw [e,f]⟩)

theorem capShell_card (A : Fold d J G) (W : Window G) (Q : Box) :
    (capShell A W Q).card ≤ (FHG.capsOf actual Q (Cut.localG A W)).length := by
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  rw [List.length_map,FHG.capsOf,List.length_map]
  rfl

#print axioms cover_nodes
#print axioms local_marks
#print axioms outer_marks
#print axioms inner_marks
end P84T
