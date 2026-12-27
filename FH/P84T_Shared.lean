import FH.P84T_Actions
noncomputable section
namespace P84T
open FH Classical Cut P84A
open FHG.Anchor (Copy)
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G} {fee : ℝ}

def faces (J : ℕ) (G : FHG.Graph) :=
  Set.range fun p : Fin G.N × ℤ => (G.node p.1).time + p.2*J

theorem faces_countable : (faces J G).Countable := Set.countable_range _

theorem timed_spec {x : FHG.Node} {p : Timed} (e : x.timed? = some p) :
    p.t = x.time ∧ ∀ u ∈ p.us, u.x = x.site := by
  cases x with
  | station => contradiction
  | phys =>
    cases e
    simp [FHG.Node.site,FHG.Node.time]

theorem red_expand (d : ℕ) (x : Site) (k : ℤ) :
    FHG.redT d x + space d (x.1/d,x.2/d,k) = x := by
  ext <;> simp only [FHG.redT,space,Prod.fst_add,Prod.snd_add] <;>
    rw [mul_comm,Int.emod_add_mul_ediv]

theorem apart (a : Q.t1 ∉ faces J G) : Apart d J Q (outside d J Q G) := by
  intro p hp u hu x hx r k h
  obtain ⟨v,vh,e⟩ := List.mem_filterMap.mp hp
  obtain ⟨t,s⟩ := timed_spec e
  rw [t] at h
  have l := lt_of_le_of_ne h.2 (fun f => a ⟨(v,k),f⟩)
  refine (outer_mem _).mp vh ⟨(x.1/d,x.2/d,k),?_⟩
  rw [FHG.Node.In,image_site,image_time,← s u hu,← r,red_expand]
  simpa only [clock,Int.cast_mul,Int.cast_natCast] using
    (show x ∈ Q.sites ∧ Q.t0 < (G.node v).time + k*J ∧ (G.node v).time + k*J < Q.t1 from ⟨hx,h.1,l⟩)

theorem based (B : Fold d J G) : Based d J G := ⟨B.dom,B.dist⟩

namespace Exit
variable (X : Exit A W Q fee)

include X in
theorem internal : Internal Q (capping actual Q (localG A W)) := by
  intro p h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have m := X.cap_inside ((cap_mem (Q:=Q) (G:=localG A W) i).mp hi)
  have r := timed_spec (cap_action (Q:=Q) (A:=A) (W:=W) i)
  rw [r.1]
  exact ⟨m.2,fun u hu => (r.2 u hu).symm ▸ m.1⟩

theorem shared (p : P84A.Place d J Q) (a : Q.t1 ∉ faces J G) :
    LocalCut d J Q actual G (localG A W) X.toCut.after.graph (outside d J Q G) :=
  ⟨p,based A,based X.recut,X.toCut.before X.hd X.hj,X.toCut.after_actions,apart a,X.internal⟩

#print axioms faces_countable
#print axioms timed_spec
#print axioms apart
#print axioms based
#print axioms internal
#print axioms shared
end Exit
end P84T
