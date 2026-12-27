/-
FH.W13_Order. Filtration by the order of differentiation.
-/
import FH.W13_Mass
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
namespace Jet
open Slot
variable {α : Type} [Fintype α]

/-- All derivatives below the indicated order vanish. -/
def Low (k : ℕ) (A : Jet α) : Prop := ∀ u, (supp u).card < k → A u = 0

omit [Fintype α] in
theorem low_zero (A : Jet α) : Low 0 A := fun _ h => (Nat.not_lt_zero _ h).elim

omit [Fintype α] in
theorem low_one {A : Jet α} : Low 1 A ↔ A vacant = 0 := by
  constructor
  · intro h
    exact h vacant (by simp)
  · intro h u hu
    have eu := supp_eq_empty.mp (Finset.card_eq_zero.mp (by omega : (supp u).card = 0))
    rwa [eu]

theorem Low.mul {k n : ℕ} {A B : Jet α} (a : Low k A) (b : Low n B) : Low (k+n) (A*B) := by
  intro w hw
  rw [prod_cf]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split
  · rename_i h
    rw [← h.2, degree h.1] at hw
    by_cases hu : (supp u).card < k
    · rw [a u hu, zero_mul]
    · rw [b v (by omega), mul_zero]
  · rfl

theorem Low.pow {A : Jet α} (a : Low 1 A) (k : ℕ) : Low k (A^k) := by
  induction k with
  | zero => exact low_zero _
  | succ k ih => rw [pow_succ]; exact ih.mul a

theorem Low.eq_zero {k : ℕ} {A : Jet α} (a : Low k A) (h : 4 < k) : A = 0 := by
  ext u
  have h4 : (supp u).card ≤ 4 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (supp u)
  exact a u (h4.trans_lt h)

theorem pow5 {A : Jet α} (h : A vacant = 0) : A^5 = 0 :=
  ((low_one.mpr h).pow 5).eq_zero (by decide)

/-- Positive order coefficients only. -/
def part (A : Jet α) : Jet α := A - base (A vacant)

@[simp] theorem part_vacant (A : Jet α) : part A vacant = 0 := by simp [part]
@[simp] theorem part_cf {u : Slot α} (hu : u ≠ vacant) (A : Jet α) : part A u = A u := by
  simp [part, hu]

theorem part_add (A B : Jet α) : part (A+B) = part A + part B := by
  ext u
  by_cases h : u = vacant
  · simp [h]
  · simp [part_cf h]

theorem norm_split (A : Jet α) : mass A = ‖A vacant‖ + mass (part A) := by
  rw [← mass_base (α := α), mass, mass, mass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : u = vacant
  · simp [h]
  · simp [h]

theorem mass_part (A : Jet α) : mass (part A) ≤ mass A := by
  rw [norm_split A]
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem part_pow5 (A : Jet α) : part A ^ 5 = 0 := pow5 (part_vacant A)

theorem scalar_cf (z : ℂ) (u : Slot α) :
    (scalar z) u = if u = vacant then z else 0 := rfl

@[simp] theorem unperturbed (A : Jet α) : zeroProbe A = A vacant := rfl
@[simp] theorem scalar_0 (z : ℂ) : (scalar z) (vacant : Slot α) = z := by simp [scalar_cf]

theorem partition (A : Jet α) : (scalar (A vacant) + part A : Jet α) = A :=
  add_sub_cancel _ _

theorem mass_scalar (z : ℂ) (A : Jet α) : mass (scalar z * A : Jet α) = ‖z‖ * mass A :=
  mass_scale z A

theorem erase_const (A : Jet α) : part (part A) = part A := by
  ext u
  by_cases e : u = vacant
  · simp [e]
  · simp [part_cf e]

end Jet
#print axioms Jet.pow5
#print axioms Jet.norm_split
end FH.W13
