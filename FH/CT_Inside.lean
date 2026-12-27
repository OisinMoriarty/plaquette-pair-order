import FH.CT_Route
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

namespace Route
variable {s t : FHG.Shape} {X : Finset s.V}

lemma nst_in {B : As s} {l : List (At s)} {k : List (At s × At s)} :
    (nst D s B l k).1 ⊆ X ↔ B.1 ⊆ X ∧ (∀ a ∈ l, XA s a ⊆ X) ∧
    ∀ p ∈ k, XA s p.1 ⊆ X ∧ XA s p.2 ⊆ X := by
  unfold nst
  have fold {α : Type} (f : α → As s) (l : List α) (C : As s) :
      (l.foldl (fun A p => br s (f p) A) C).1 ⊆ X ↔
      C.1 ⊆ X ∧ ∀ p ∈ l, (f p).1 ⊆ X := by
    induction l generalizing C with
    | nil => simp
    | cons p l ih =>
      rw [List.foldl_cons,ih]
      simp only [br,Finset.union_subset_iff,List.forall_mem_cons,and_assoc]; exact and_left_comm
  rw [fold, fold]
  simp only [S2h,A2h,br,Finset.union_subset_iff,and_assoc]

lemma ser1_in {a : At s} {l : List (At s)} {k : List (At s × At s)} :
    (ser1 D s a l k).1 ⊆ X ↔ XA s a ⊆ X ∧ (∀ a ∈ l, XA s a ⊆ X) ∧
    ∀ p ∈ k, XA s p.1 ⊆ X ∧ XA s p.2 ⊆ X := nst_in

lemma ser2_in {p : At s × At s} {k : List (At s × At s)} :
    (ser2 D s p k).1 ⊆ X ↔ (XA s p.1 ⊆ X ∧ XA s p.2 ⊆ X) ∧
    ∀ p ∈ k, XA s p.1 ⊆ X ∧ XA s p.2 ⊆ X := by
  simp [ser2,nst_in,A2h,br,Finset.union_subset_iff]

variable {r : Route s t} {r' : Route t s}
lemma link_back (he : r'.fr = r.fr.rev) {b : Bd s} (h : bfs b ∈ r.fr.X) :
    r'.link (r.link b) = b := by
  apply Subtype.ext
  apply Prod.ext
  · change bfs (r'.link (r.link b)) = bfs b
    rw [r'.start,r.start,he]
    exact r.fr.vu _ h
  · rw [r'.axis,r.axis]

lemma at_back (he : r'.fr = r.fr.rev) {a : At s} (h : XA s a ⊆ r.fr.X) :
    r'.atH (r.atH a) = a := Prod.ext (link_back he (h (Finset.mem_insert_self _ _))) rfl

lemma pair_back (he : r'.fr = r.fr.rev) {p : At s × At s}
    (h : XA s p.1 ⊆ r.fr.X ∧ XA s p.2 ⊆ r.fr.X) :
    r'.pair (r.pair p) = p := Prod.ext (at_back he h.1) (at_back he h.2)

end Route

#print axioms Route.nst_in
#print axioms Route.pair_back
end FH.CT
