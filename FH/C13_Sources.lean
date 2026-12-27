/-
Every interior prescribed unit is visible to the potential because its node has an incident edge.
-/
import FH.C13_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FH.RiskC

variable {P : Params} {U : ℝ≥0∞} {f : Face} {t : ℝ}

def Sources (Q : Box) (pres : List Timed) (marks : FHG.Marks) : Prop :=
  ∀ a ∈ pres, ∃ u, a.us = [u] ∧ u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧
    ((u.x,⌊a.t⌋) ∈ bd Q ∨ (u.x,a.t) ∈ marks)

theorem wall_visible (h : FHG.Adm P U Q lam) (marks : FHG.Marks) (a : Action) (ha : a ∈ lam.acts) :
    a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧
      ((a.u.x,⌊a.t⌋) ∈ bd Q ∨ (a.u.x,a.t) ∈ marks) := by
  obtain ⟨x,t,v,_⟩ := h.1.1 a ha
  exact ⟨x,t,v,.inl (wall_mem h a ha)⟩

theorem node_mark (ok : FHG.GraphOk Q G) {i : Fin G.N} (h : (G.node i).isPhys = true) :
    ((G.node i).site,(G.node i).time) ∈ G.marks := by
  obtain ⟨e,a⟩ := ok.inc i h
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,List.mem_finRange _,?_⟩)
  rcases a with a | a <;> simp [a]

theorem Sources.wall (h : FHG.Adm P U Q lam) : Sources Q lam.timed marks := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact ⟨b.u,rfl,wall_visible h marks b hb⟩

theorem Sources.graph (h : FHG.Adm P U Q lam) (ok : FHG.GraphOk Q G) :
    Sources Q (FHG.presG Q lam G) G.marks := by
  intro a ha
  rcases List.mem_append.mp ha with k|k
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp k
    exact ⟨b.u,rfl,wall_visible h G.marks b (List.mem_of_mem_filter hb)⟩
  obtain ⟨i,hi,hu⟩ := List.mem_filterMap.mp k
  have m : (G.node i).In Q := of_decide_eq_true (List.mem_filter.mp hi).2
  change (G.node i).timed? = some a at hu
  cases r : G.node i with
  | station => simp [r,FHG.Node.timed?] at hu
  | phys x t l l' s b =>
    have v := node_mark (i:=i) ok (by rw [r];rfl)
    rw [r] at m v hu
    cases hu
    exact ⟨⟨x,l,l'⟩,rfl,m.1,m.2.1,m.2.2,.inr v⟩

theorem Sources.single (h : Sources Q pres marks) : Single pres := by
  intro a ha
  obtain ⟨u,p,_⟩ := h a ha
  exact ⟨u,p⟩

theorem Sources.clean (s : Sources Q pres marks) (ht : ts ∈ simplex Q n)
    (he : ∀ i, (ev i).ok Q.sites) (fresh : ∀ i, ∀ a ∈ pres, ts i ≠ a.t)
    (run : FH.run (allActs pres ts ev) w = some v) (off : ¬hits (bd Q ∪ mask pres ts ev) X) :
    Clean X ⟨w,allActs pres ts ev⟩ marks := by
  refine ⟨?_,pres,n,ts,ev,rfl,⟨⟨v,run⟩,⟨Q.sites,he⟩,ht.1,fresh,?_⟩⟩
  · intro p
    obtain ⟨z,hz,hx⟩ := pin_hit s.single p
    exact off ⟨z,Finset.mem_union_right _ hz,hx⟩
  intro a ha u hu hx
  obtain ⟨b,e,_,_,_,g⟩ := s a ha
  rw [e,List.mem_singleton] at hu
  subst u
  exact g.resolve_left (fun hb => off ⟨_,Finset.mem_union_left _ hb,hx⟩)

#print axioms Sources.graph
#print axioms Sources.clean
end FH.C13
