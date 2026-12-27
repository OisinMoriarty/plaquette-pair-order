/-
FH.W13_Slot. Four labelled insertions in a finite probe basis.
-/
import FH.HY_H13c
import FH.HR_Path
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open FH.HI FH.HR FH.HX FH.HX.Pm FH.HY Classical
/-! A probe label records its physical index and a time bin. Four distinct
slots extract mixed partials, even when some labels coincide. Each slot can
be occupied at most once. The empty code represents the constant term. -/
abbrev Slot (α : Type) := Fin 4 → Option α
namespace Slot
variable {α : Type}

def vacant : Slot α := fun _ => none

def supp (u : Slot α) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => u i ≠ none)

def sep (u v : Slot α) : Prop := ∀ i, u i = none ∨ v i = none

def merge (u v : Slot α) : Slot α := fun i => (u i <|> v i)

@[simp] theorem mem_supp {u : Slot α} {i : Fin 4} : i ∈ supp u ↔ u i ≠ none := by
  simp [supp]

@[simp] theorem supp_vacant : supp (vacant : Slot α) = ∅ := by
  ext i
  simp [vacant]

theorem supp_eq_empty {u : Slot α} : supp u = ∅ ↔ u = vacant := by
  constructor
  · intro h
    funext i
    by_contra hn
    have := mem_supp.mpr hn
    simp [h] at this
  · rintro rfl
    exact supp_vacant

theorem sep_comm (u v : Slot α) : sep u v ↔ sep v u := by
  simp only [sep, or_comm]

theorem sep_disj {u v : Slot α} (h : sep u v) : Disjoint (supp u) (supp v) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  exact (h i).elim (mem_supp.mp hi) (mem_supp.mp hj)

@[simp] theorem sep_vacant (u : Slot α) : sep vacant u := fun _ => Or.inl rfl

@[simp] theorem merge_vacant (u : Slot α) : merge vacant u = u := by
  funext i
  rfl

theorem merged {u v : Slot α} (h : sep u v) : merge u v = merge v u := by
  funext i
  unfold merge
  rcases h i with h|h <;> rw [h]
  · cases v i <;> rfl
  · cases u i <;> rfl

@[simp] theorem merge_none {u v : Slot α} {i : Fin 4} :
    merge u v i = none ↔ u i = none ∧ v i = none := by
  unfold merge
  cases u i <;> cases v i <;> simp

theorem merge_vacant_iff {u v : Slot α} : merge u v = vacant ↔ u = vacant ∧ v = vacant := by
  simp only [funext_iff, vacant, merge_none, forall_and]

theorem merge_assoc (u v w : Slot α) : merge (merge u v) w = merge u (merge v w) := by
  funext i
  unfold merge
  cases u i <;> rfl

theorem sep_left (u v w : Slot α) : sep (merge u v) w ↔ sep u w ∧ sep v w := by
  simp only [sep, merge_none, and_or_right, forall_and]

theorem sep_right (u v w : Slot α) : sep u (merge v w) ↔ sep u v ∧ sep u w := by
  rw [sep_comm, sep_left, sep_comm v u, sep_comm w u]

theorem supp_merge (u v : Slot α) : supp (merge u v) = supp u ∪ supp v := by
  ext i
  simp only [Finset.mem_union, mem_supp, ne_eq, merge_none, not_and_or]

theorem degree {u v : Slot α} (h : sep u v) :
    (supp (merge u v)).card = (supp u).card + (supp v).card := by
  rw [supp_merge, Finset.card_union_of_disjoint (sep_disj h)]
end Slot
end FH.W13
