/-
Enumerate only endpoints of used unit-capacity edges. Distinct torus
markers remain distinct vertices even at identical spatial coordinates.
-/
import FH.Charts_Edges
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Charts
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Wire Classical
open FHG (V3)
variable {d J : ℕ} {Q : Box} {V : CbB d J}
variable {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
variable {x y : Pl d} {t : ℝ} {j : Fin J}

def nodes (l : List (Leg d J)) := (l.map Leg.p ++ l.map Leg.q).toFinset
abbrev size (l : List (Leg d J)) := Fintype.card (nodes l)
abbrev number (l : List (Leg d J)) := Fintype.equivFin (nodes l)
def code (l : List (Leg d J)) (i : Fin (size l)) := ((number l).symm i).val

theorem code_inj (l : List (Leg d J)) : Function.Injective (code l) :=
  fun _ _ h => (number l).symm.injective (Subtype.ext h)

theorem in_nodes (l : List (Leg d J)) (i : Fin (size l)) : code l i ∈ nodes l :=
  ((number l).symm i).property

theorem mem_nodes : m ∈ nodes l ↔ ∃ a ∈ l, a.p = m ∨ a.q = m := by
  simp only [nodes,List.mem_toFinset,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨a,ha,he⟩|⟨a,ha,he⟩)
    · exact ⟨a,ha,.inl he⟩
    · exact ⟨a,ha,.inr he⟩
  · rintro ⟨a,ha,he|he⟩
    · exact .inl ⟨a,ha,he⟩
    · exact .inr ⟨a,ha,he⟩

def start (l : List (Leg d J)) (i : Fin l.length) :=
  number l ⟨(l.get i).p,mem_nodes.mpr ⟨_,List.get_mem l i,.inl rfl⟩⟩
def stop (l : List (Leg d J)) (i : Fin l.length) :=
  number l ⟨(l.get i).q,mem_nodes.mpr ⟨_,List.get_mem l i,.inr rfl⟩⟩

@[simp] theorem code_start (l : List (Leg d J)) (i : Fin l.length) :
    code l (start l i) = (l.get i).p := by rw [code,start,Equiv.symm_apply_apply]
@[simp] theorem code_stop (l : List (Leg d J)) (i : Fin l.length) :
    code l (stop l i) = (l.get i).q := by rw [code,stop,Equiv.symm_apply_apply]

theorem incident (l : List (Leg d J)) (v : Fin (size l)) :
    ∃ e, start l e = v ∨ stop l e = v := by
  obtain ⟨a,ha,he⟩ := mem_nodes.mp (in_nodes l v)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  refine ⟨i,?_⟩
  rcases he with h|h
  · exact .inl (code_inj l ((code_start l i).trans h))
  · exact .inr (code_inj l ((code_stop l i).trans h))

def edge (Q : Box) (l : List (Leg d J)) (i : Fin l.length) : FHG.GEdge (size l) :=
  ⟨start l i,stop l i,(l.get i).c.1,(l.get i).c.2,
    endAt Q (l.get i).p,endAt Q (l.get i).q,true,0⟩

def graph (Q : Box) (l : List (Leg d J)) : FHG.Graph :=
  ⟨size l,fun v => lift Q (code l v),l.length,edge Q l⟩

section
variable [NeZero d] [NeZero J]

theorem included (h : Fine G l) : nodes l ⊆ G := by
  intro m hm
  obtain ⟨a,ha,rfl|rfl⟩ := mem_nodes.mp hm
  · exact (h.ok a ha).1
  · exact (h.ok a ha).2.1

theorem live (h : Fine G l) (hm : m ∈ nodes l) : Live m := by
  obtain ⟨a,ha,rfl|rfl⟩ := mem_nodes.mp hm
  · exact (links (h.ok a ha).2.2).1
  · exact (links (h.ok a ha).2.2).2

theorem touched (h : Fine G l) : atoms G ⊆ nodes l :=
  fun m hm => mem_nodes.mpr (h.touch m hm)

end
end FH.RiskH.Charts
#print axioms FH.RiskH.Charts.incident

