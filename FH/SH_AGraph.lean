/-
  The constrained eight-child balance. Put all tangential correction
  edges in the half away from one chosen raw face. In the half
  touching that face there is just one correction edge per child.
  This keeps inherited tangential errors from being amplified along
  any path on which the set of raw faces is unchanged.
-/
import FH.SH_BRim
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin FH.QG.SH.B Finset
variable {v w : V8} {g : Face} {e : E12}

def spoke (v : V8) (i : Fin 3) : E12 :=
  if i = 0 then (0,v.2) else if i = 1 then (1,v.1,v.2.2) else (2,v.1,v.2.1)
def rails (g : Face) : Finset E12 :=
  univ.filter fun e => e.1 = axis g ∨ (¬ tch (es 0 e) g ∧ ¬ tch (es 1 e) g)
def back (g : Face) (v : V8) : V8 :=
  es (if pos g then 0 else 1) (spoke v (axis g))
def shadow (g : Face) (e : E12) := spoke (back g (es 0 e)) e.1
abbrev railPath (g : Face) := Relation.ReflTransGen (Step (rails g) (es 0) (es 1))

theorem spoke_axis (v : V8) (i : Fin 3) : (spoke v i).1 = i := by
  fin_cases i <;> rfl
theorem spoke_mem (g : Face) (v : V8) : spoke v (axis g) ∈ rails g :=
  mem_filter.2 ⟨mem_univ _, Or.inl (spoke_axis v _)⟩
theorem at_spoke (v : V8) (i : Fin 3) :
    (es 0 (spoke v i) = v ∧ es 1 (spoke v i) ≠ v) ∨
    (es 1 (spoke v i) = v ∧ es 0 (spoke v i) ≠ v) := by revert v i; decide
theorem unique_spoke (e : E12) (v : V8)
    (he : es 0 e = v ∨ es 1 e = v) : e = spoke v e.1 := by
  rcases he with rfl | rfl <;> revert e <;> decide

theorem to_back (g : Face) (v : V8) : railPath g v (back g v) := by
  rw [back]
  rcases at_spoke v (axis g) with h | h <;> split
  · rw [h.1]
  · exact .single ⟨_, spoke_mem g v, Or.inl ⟨h.1, rfl⟩⟩
  · exact .single ⟨_, spoke_mem g v, Or.inr ⟨rfl, h.1⟩⟩
  · rw [h.1]

theorem shadow_spec (g : Face) (e : E12) :
    back g (es 0 e) = back g (es 1 e) ∨
      (shadow g e ∈ rails g ∧ es 0 (shadow g e) = back g (es 0 e) ∧
      es 1 (shadow g e) = back g (es 1 e)) := by
  simp only [rails, mem_filter, mem_univ, true_and]
  revert e g
  decide

theorem reverse (h : railPath g v w) : railPath g w v :=
  Relation.ReflTransGen.symmetric (fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩) h

theorem project (g : Face) (h : Relation.ReflTransGen (Step univ (es 0) (es 1)) v w) :
    railPath g (back g v) (back g w) := by
  have hop (e : E12) : railPath g (back g (es 0 e)) (back g (es 1 e)) := by
    rcases shadow_spec g e with h | ⟨hm,h0,h1⟩
    · rw [h]
    · exact .single ⟨_, hm, Or.inl ⟨h0,h1⟩⟩
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    refine ih.trans ?_
    rcases hs with ⟨e, -, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact hop e
    · exact reverse (hop e)

theorem rails_conn (g : Face) : Conn univ (rails g) (es 0) (es 1) :=
  ⟨univ_nonempty, fun _ _ => mem_univ _, fun _ _ => mem_univ _, fun v hv w hw =>
    (to_back g v).trans ((project g (conn8.path v hv w hw)).trans (reverse (to_back g w)))⟩

theorem rails_only (hv : tch v g) (hm : e ∈ rails g)
    (he : es 0 e = v ∨ es 1 e = v) : e = spoke v (axis g) := by
  rw [unique_spoke e v he]
  rcases (mem_filter.1 hm).2 with h | h
  · rw [h]
  · rcases he with rfl | rfl
    · exact (h.1 hv).elim
    · exact (h.2 hv).elim

#print axioms rails_conn
#print axioms rails_only
end FH.QG.SH.A
