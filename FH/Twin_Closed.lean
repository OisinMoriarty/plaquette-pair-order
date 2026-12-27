/-
No malformed input and no failure of the periodic seam condition in this
example. Two distinct legal bonds are updated at each clock.
-/
import FH.Twin_Board
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Twin
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}

variable (B : Patch d) (C : Clock J)
open Patch

omit [NeZero J] in
theorem init (r l) : α B (B.p r l) = .c :=
  if_pos ⟨r,l,rfl⟩

omit [NeZero J] in
theorem span {i : Fin (path B C).1.1} {x} (a : At (path B C) x i) :
    (path B C).2 i = C.t false ∨ (path B C).2 i = C.t true := by
  obtain ⟨_,_,f,_,e,_⟩ := at_time B C i a
  cases f <;> simp [e]

theorem before (r l f) :
    vm (path B C) (B.p r l) (C.t f) = source f l := by
  cases f with
  | false =>
    rw [vm_none]
    · exact init B r l
    · intro i h a
      rcases span B C a with q|q
      · exact h.ne q
      · exact C.order.asymm (q.symm.trans_lt h)
  | true =>
    obtain ⟨i,e,a,v⟩ := known B C r l false
    rw [vm_last (e.trans_lt C.order) a]
    · exact v
    · intro j h b
      rcases span B C b with q|q
      · exact (at_uniq (can B C) (q.trans e.symm) b a).le
      · exact (h.ne q).elim

theorem consistent : Cons (path B C) (fun _ _ => True) := by
  intro i x p ht _
  have a : At (path B C) x i := by unfold FH.R6.At; rw [ht]; rfl
  obtain ⟨r,l,f,rfl,e,u⟩ := at_time B C i a
  rw [e,before]
  rw [u,B.touch] at ht
  exact congrArg Prod.fst (Option.some.inj ht)

theorem periodic : ∀ x, vl (path B C) x J = (path B C).1.2.1 x := by
  intro x
  by_cases h : ∃ r l, B.p r l = x
  · obtain ⟨r,l,rfl⟩ := h
    obtain ⟨i,e,a,v⟩ := known B C r l true
    rw [vl_last (e.trans_le (C.bounds true).2.le) a]
    · exact v.trans (init B r l).symm
    · intro j _ b
      rcases span B C b with q|q
      · exact (can_mono (can B C) (q.trans_lt (C.order.trans_eq e.symm))).le
      · exact (at_uniq (can B C) (q.trans e.symm) b a).le
  · refine vl_none fun i _ a => ?_
    obtain ⟨r,l,_,q,_⟩ := at_time B C i a
    exact h ⟨r,l,q.symm⟩

theorem closed : cls J (path B C) := ⟨consistent B C,periodic B C⟩

end FH.RiskH.Twin
#print axioms FH.RiskH.Twin.closed
