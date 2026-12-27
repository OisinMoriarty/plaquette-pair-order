/-
Grouping a list into finitely many bins preserves repeated entries. Also
record inequalities for omitting tests without dividing by their values,
which may vanish.
-/
import FH.P84R_Slot
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {α β M : Type}

def bin [DecidableEq β] (f : α → β) (xs : List α) (b : β) :=
  xs.filter fun a => decide (f a = b)

theorem bin_mem [DecidableEq β] {f : α → β} {xs : List α} {b : β} {a : α} :
    a ∈ bin f xs b ↔ a ∈ xs ∧ f a = b := by
  simp [bin]

theorem distributed [DecidableEq β] (f : α → β) (xs : List α) (s : Finset β)
    (t : ∀ x ∈ xs, f x ∈ s) :
    (flatten s (bin f xs)).Perm xs := by
  apply List.perm_iff_count.mpr
  intro x
  by_cases m : x ∈ xs
  · rw [flatten,List.count_flatMap,← List.sum_toFinset _ (Finset.nodup_toList _),
      Finset.toList_toFinset,Finset.sum_eq_single_of_mem (f x) (t x m)]
    · exact List.count_filter (by simp)
    intro y _ h
    apply List.count_eq_zero_of_not_mem
    exact fun r => h (bin_mem.mp r).2.symm
  rw [List.count_eq_zero_of_not_mem m]
  apply List.count_eq_zero_of_not_mem
  intro h
  obtain ⟨b,_,j⟩ := List.mem_flatMap.mp h
  exact m (bin_mem.mp j).1

theorem bin_prod [DecidableEq β] [CommMonoid M] (f : α → β) (xs : List α) (s : Finset β)
    (t : ∀ x ∈ xs, f x ∈ s) (g : α → M) :
    (∏ y ∈ s, ((bin f xs y).map g).prod) = (xs.map g).prod := by
  rw [← flatten_prod]
  exact ((distributed f xs s t).map g).prod_eq

theorem bin_sum [DecidableEq β] [AddCommMonoid M] (f : α → β) (xs : List α) (s : Finset β)
    (t : ∀ x ∈ xs, f x ∈ s) (g : α → M) :
    (∑ y ∈ s, ((bin f xs y).map g).sum) = (xs.map g).sum := by
  rw [← flatten_sum]
  exact ((distributed f xs s t).map g).sum_eq

theorem filter_loss (f : α → ℝ≥0∞) (xs : List α) (h : ∀ a, f a ≤ 1) (p : α → Bool) :
    (xs.map f).prod ≤ ((xs.filter p).map f).prod := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [List.map_cons,List.prod_cons,List.filter_cons]
    split
    · exact mul_le_mul_left' ih _
    exact (mul_le_of_le_one_left' (h a)).trans ih

theorem pick_loss (f : α → ℝ≥0∞) (xs : List α) (h : ∀ a, f a ≤ 1)
    (s : Finset (Fin xs.length)) :
    (xs.map f).prod ≤ ∏ i ∈ s, f (xs.get i) := by
  have v : (xs.map f).prod = ∏ i : Fin xs.length, f (xs.get i) := by
    conv_lhs => rw [← List.ofFn_get xs,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [v]
  refine le_trans (b:=∏ i : Fin xs.length, if i ∈ s then f (xs.get i) else 1)
    (Finset.prod_le_prod' fun i _ => ?_) ?_
  · split <;> [exact le_rfl; exact h _]
  rw [← Finset.prod_filter]
  simp

#print axioms distributed
#print axioms bin_prod
#print axioms bin_sum
#print axioms filter_loss
#print axioms pick_loss
end FH.P84R
