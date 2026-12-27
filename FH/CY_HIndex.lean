/-
Permutation of the ordered vertices when the clock is rotated.
-/
import FH.CY_HClock
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.AR
variable {J n : ℕ} {c : Fin (J+1)} {j : Fin (n+1)}
    {s t : ℝ} {u v : Fin n → ℝ} {i k : Fin n}

def advanced (j : Fin (n+1)) (i : Fin n) : Fin n :=
  ⟨if i.val < j.val then i.val + (other j).val else i.val - j.val,by
    have := partition_at j;split <;> omega⟩

theorem advanced_other (j : Fin (n+1)) (i : Fin n) :
    advanced (other j) (advanced j i) = i := by
  apply Fin.ext
  have := partition_at j
  simp only [advanced,other_other]
  split_ifs <;> omega

def advance (j : Fin (n+1)) : Fin n ≃ Fin n :=
  ⟨advanced j,advanced (other j),advanced_other j,
    fun i => by simpa using advanced_other (other j) i⟩

@[simp] theorem advance_other (j : Fin (n+1)) : advance (other j) = (advance j).symm :=
  Equiv.ext fun _ => rfl

theorem advance_val (j : Fin (n+1)) (i : Fin n) :
    (advance j i).val = if i.val < j.val then i.val + (other j).val else i.val - j.val := rfl

theorem advance_iff (j : Fin (n+1)) (i : Fin n) :
    (advance j i).val < (other j).val ↔ j.val ≤ i.val := by
  have := partition_at j
  rw [advance_val];split <;> omega

theorem advance_lt (j : Fin (n+1)) (i k : Fin n) :
    advance j i < advance j k ↔
      (j.val ≤ i.val ∧ k.val < j.val ∨
      (i.val < j.val ↔ k.val < j.val) ∧ i < k) := by
  simp only [Fin.lt_def,advance_val]
  have := partition_at j
  split_ifs <;> omega

def Periodic (J : ℕ) (u : Fin n → ℝ) :=
  u ∈ Simp n J ∧ ∀ i, Between (u i)

structure Slice (c : Fin (J+1)) (j : Fin (n+1)) (u : Fin n → ℝ) : Prop where
  good : Periodic J u
  cut : ∀ i : Fin n, u i < c.val ↔ i.val < j.val

theorem Slice.range (h : Slice c j u) (i : Fin n) : 0 ≤ u i ∧ u i < J :=
  ⟨(h.good.1.1 i).1.le,(h.good.1.1 i).2⟩

theorem Slice.left (h : Slice c j u) (hi : i.val < j.val) :
    turn c (u i) = u i + (other c).val := if_pos ((h.cut i).mpr hi)

theorem Slice.right (h : Slice c j u) (hi : j.val ≤ i.val) :
    turn c (u i) = u i - c.val := if_neg (mt (h.cut i).mp hi.not_gt)

theorem Slice.mono (h : Slice c j u) (hi : advance j i < advance j k) :
    turn c (u i) < turn c (u k) := by
  rcases (advance_lt j i k).mp hi with ⟨hl,hr⟩|⟨a,b⟩
  · rw [h.right hl,h.left hr];linarith [split_time c,h.range i,h.range k]
  have ht := h.good.1.2 b
  by_cases hl : i.val < j.val
  · rw [h.left hl,h.left (a.mp hl)];linarith
  rw [h.right (not_lt.mp hl),h.right (not_lt.mp (mt a.mpr hl))];linarith

#print axioms Slice.mono
end FH.CY.GT
