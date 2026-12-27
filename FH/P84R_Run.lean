/-
Linear sweep of the time circle opened at a slab boundary. Empty gaps
never enter the list of free slab heights. Allowing one extra component
at the seam still fits the exact 4f budget.
-/
import FH.P84R_Mark
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {M : Finset ℕ} {a b j n : ℕ} {es us : List ℕ}

def pushHeight (u : ℕ) (us : List ℕ) := if u = 0 then us else u::us

theorem push_sum (u us) : (pushHeight u us).sum = u + us.sum := by
  by_cases h : u=0 <;> simp [pushHeight,h]

theorem push_len (u us) : (pushHeight u us).length ≤ us.length+1 := by
  unfold pushHeight
  split <;> simp

theorem push_pos (u : ℕ) (h : ∀ j ∈ us, 1 ≤ j) : ∀ j ∈ pushHeight u us, 1 ≤ j := by
  unfold pushHeight
  split
  · exact h
  next ne =>
    intro j m
    rcases List.mem_cons.mp m with rfl|k
    · omega
    exact h j k

def FreeSpan (M : Finset ℕ) (a b : ℕ) := ∀ j, a ≤ j → j < b → j ∉ M

inductive Sweep (M : Finset ℕ) : ℕ → ℕ → List ℕ → List ℕ → Prop where
  | done {a b} : a ≤ b → FreeSpan M a b → Sweep M a b [] (pushHeight (b-a) [])
  | mark {a j b es us} : a ≤ j → j ∈ M → FreeSpan M a j → Sweep M (j+1) b es us →
    Sweep M a b (j::es) (pushHeight (j-a) us)

theorem sweep (M : Finset ℕ) {a b : ℕ} (h : a ≤ b) :
    ∃ es us, Sweep M a b es us := by
  by_cases free : FreeSpan M a b
  · exact ⟨_,_,.done h free⟩
  have e : ∃ j, a ≤ j ∧ j < b ∧ j ∈ M := by
    unfold FreeSpan at free
    push_neg at free
    exact free
  let j := Nat.find e
  obtain ⟨j₀,j₁,m⟩ := Nat.find_spec e
  have t : j+1 ≤ b := j₁
  have gap : FreeSpan M a j := fun i u v w => Nat.find_min e v ⟨u,v.trans j₁,w⟩
  obtain ⟨es,us,s⟩ := sweep M t
  exact ⟨_,_,.mark j₀ m gap s⟩
termination_by b-a
decreasing_by omega

namespace Sweep

theorem total (s : Sweep M a b es us) : a+es.length+us.sum=b := by
  induction s with
  | done h _ =>
    rw [push_sum]
    simp
    omega
  | mark _ _ _ _ ih =>
    rw [push_sum,List.length_cons]
    omega

theorem short (s : Sweep M a b es us) : us.length ≤ es.length+1 := by
  induction s with
  | done _ _ => exact push_len _ _
  | mark _ _ _ _ ih =>
    rw [List.length_cons]
    exact (push_len _ _).trans (Nat.add_le_add_right ih _)

theorem valid (s : Sweep M a b es us) : ∀ u ∈ us, 1 ≤ u := by
  induction s with
  | done _ _ => exact push_pos _ (by simp)
  | mark _ _ _ _ ih => exact push_pos _ ih

theorem mem (s : Sweep M a b es us) (j : ℕ) : j ∈ es ↔ j ∈ M ∧ a ≤ j ∧ j < b := by
  induction s with
  | done _ f =>
    simp only [List.not_mem_nil,false_iff]
    exact fun h => f j h.2.1 h.2.2 h.1
  | @mark a i b es us h m f v ih =>
    have := v.total
    rw [List.mem_cons,ih]
    constructor
    · rintro (rfl|z)
      · exact ⟨m,h,by omega⟩
      exact ⟨z.1,by omega,z.2.2⟩
    rintro ⟨k,l,u⟩
    rcases lt_trichotomy j i with n|n|n
    · exact False.elim (f j l n k)
    · exact .inl n
    exact .inr ⟨k,n,u⟩

theorem distinct (s : Sweep M a b es us) : es.Nodup := by
  induction s with
  | done _ _ => simp
  | @mark a j b es us _ _ _ v ih =>
    exact List.nodup_cons.mpr ⟨fun h => (Nat.not_succ_le_self j) ((v.mem j).mp h).2.1,ih⟩

theorem exact_marks (s : Sweep M 0 n es us) (h : ∀ j ∈ M, j < n) :
    es.toFinset = M := by
  ext j
  rw [List.mem_toFinset,s.mem]
  exact ⟨And.left,fun m => ⟨m,Nat.zero_le _,h j m⟩⟩

theorem card (s : Sweep M 0 n es us) (h : ∀ j ∈ M, j < n) :
    es.length = M.card := by
  rw [← s.exact_marks h,List.toFinset_card_of_nodup s.distinct]

#print axioms sweep
#print axioms total
#print axioms short
#print axioms valid
#print axioms exact_marks
#print axioms card
end Sweep
end FH.P84R
