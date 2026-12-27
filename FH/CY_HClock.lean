/-
Cut the periodic clock at an integral time, using either endpoint for the trivial rotation.
-/
import FH.CY_ZWeight
import FH.HX_WN
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.AR
variable {J n : ℕ} {c : Fin (J+1)} {j : Fin (n+1)}
    {s t : ℝ} {u v : Fin n → ℝ} {i k : Fin n}

def other (c : Fin (J+1)) : Fin (J+1) := ⟨J-c.val,by omega⟩

@[simp] theorem other_other (c : Fin (J+1)) : other (other c) = c := by
  apply Fin.ext
  dsimp [other]
  omega

theorem partition_at (c : Fin (J+1)) : c.val + (other c).val = J := by
  dsimp [other];omega

theorem split_time (c : Fin (J+1)) : (c.val:ℝ) + (other c).val = J := by
  exact_mod_cast partition_at c

def turn (c : Fin (J+1)) (t : ℝ) := if t < c.val then t + (other c).val else t - c.val

theorem turn_mem (c : Fin (J+1)) (h : 0 ≤ t ∧ t < J) :
    0 ≤ turn c t ∧ turn c t < J := by
  unfold turn
  split <;> constructor <;> linarith [split_time c,Nat.cast_nonneg (α:=ℝ) c.val]

theorem turn_left (c : Fin (J+1)) (h : 0 ≤ t ∧ t < J) :
    turn c t < (other c).val ↔ c.val ≤ t := by
  unfold turn;split <;> constructor <;> intro <;> linarith [split_time c]

theorem turn_back (c : Fin (J+1)) (h : 0 ≤ t ∧ t < J) :
    turn (other c) (turn c t) = t := by
  by_cases hl : t < c.val
  · rw [turn,if_neg (mt (turn_left c h).mp hl.not_ge),turn,if_pos hl,
      add_sub_cancel_right]
  rw [turn,if_pos ((turn_left c h).mpr (not_lt.mp hl)),turn,if_neg hl,
    other_other,sub_add_cancel]

theorem turn_inj (c : Fin (J+1)) (hs : 0 ≤ s ∧ s < J) (ht : 0 ≤ t ∧ t < J)
    (h : turn c s = turn c t) : s = t := by
  exact (turn_back c hs).symm.trans
    ((congrArg (turn (other c)) h).trans (turn_back c ht))

theorem turn_meas (c : Fin (J+1)) : Measurable (turn c) :=
  Measurable.ite measurableSet_Iio (measurable_id.add_const _) (measurable_id.sub_const _)

def Between (t : ℝ) : Prop := ∀ z : ℤ, t ≠ z

theorem Between.turn (h : Between t) (c : Fin (J+1)) : Between (turn c t) := by
  intro z he
  unfold GT.turn at he
  split at he
  · apply h (z - ((other c).val : ℤ))
    push_cast;linarith
  apply h (z + (c.val : ℤ))
  push_cast;linarith

theorem Between.neq (h : Between t) (n : ℕ) : t ≠ (n:ℝ) :=
  by simpa only [Int.cast_natCast] using h (n:ℤ)

theorem Between.pos (h : Between t) (ht : 0 ≤ t) : 0 < t :=
  lt_of_le_of_ne ht (by simpa using (h.neq 0).symm)

#print axioms turn_back
#print axioms Between.turn
end FH.CY.GT
