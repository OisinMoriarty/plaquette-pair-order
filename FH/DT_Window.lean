/-
Counting samples in a shifted periodic window by its lifted real intervals. Time and both lattice directions use one convention with half-open intervals.
-/
import FH.DT_WrapCount
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

structure Frame (m M i : ℕ) (t f : ℝ) : Prop where
  size : 2^i ≤ M
  one : 1 ≤ f
  two : f ≤ 2
  shift : t ∈ Set.Ico 0 f
  period : (M:ℝ)*f = m

theorem Frame.pos (u : Frame m M i t f) : 0 < f := lt_of_lt_of_le zero_lt_one u.one

theorem Frame.length (u : Frame m M i t f) : M ≤ m := by
  have h := le_mul_of_one_le_right (Nat.cast_nonneg M) u.one
  rw [u.period] at h
  exact_mod_cast h

theorem spatial_frame [NeZero m] (hi : i ≤ Nat.log 2 m) : Frame m m i 0 1 :=
  ⟨size_le hi,le_rfl,by norm_num,⟨le_rfl,zero_lt_one⟩,mul_one _⟩

theorem temporal_frame [NeZero m] (hi : i ≤ Nat.log 2 m)
    (a : t ∈ Set.Ico 0 (dt m (binsT m))) : Frame m (binsT m) i t (dt m (binsT m)) := by
  have h : 0 < (binsT m:ℝ) := by unfold binsT; positivity
  refine ⟨Nat.pow_le_pow_right (by decide) hi,?_,?_,a,period _ _⟩
  · rw [dt,le_div_iff₀ h,one_mul]
    exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne m)
  · rw [dt,div_le_iff₀ h,mul_comm]
    unfold binsT
    push_cast
    rw [← pow_succ]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le

def indexA (M : ℕ) (t f s : ℝ) : ZMod M := (⌊(s-t)/f⌋:ℤ)
def edge (m : ℕ) (t f : ℝ) (k a : ℕ) := t + (a:ℝ)*f - m*k
def rowWin (m : ℕ) (t f : ℝ) (x : ZMod M) (r : ℕ) (s : ℝ) :=
  (Finset.range 6).filter fun k : ℕ =>
    edge m t f k x.val ≤ s ∧ s < edge m t f k (x.val+r)

theorem index_const (m n : ℕ) : indexA m 0 1 n = n := by simp [indexA]
theorem index_slot (m M : ℕ) (t s : ℝ) : indexA M t (dt m M) s = slot m M t s := rfl

theorem band_level (u : Frame m M i t f) (a : ℕ) (k : ℕ) (s : ℝ) :
    (a:ℤ) ≤ ⌊(s-t)/f⌋ + (M:ℤ)*k ↔ edge m t f k a ≤ s := by
  rw [← sub_le_iff_le_add,Int.le_floor,le_div_iff₀ u.pos]
  push_cast
  rw [sub_mul,mul_right_comm (M:ℝ),u.period]
  unfold edge
  constructor <;> intro h <;> linarith

theorem win_eq (u : Frame m M i t f) (h : s ∈ Set.Ico 0 (m:ℝ))
    (hr : r ≤ 4*2^i) (x : ZMod M) :
    (rowWin m t f x r s).card = hits x (indexA M t f s) r := by
  have lo : -1 ≤ ⌊(s-t)/f⌋ := by
    rw [Int.le_floor,le_div_iff₀ u.pos]
    push_cast
    linarith [h.1,u.shift.2]
  have hi : ⌊(s-t)/f⌋ < (M:ℤ) := by
    rw [Int.floor_lt,div_lt_iff₀ u.pos,Int.cast_natCast,u.period]
    linarith [h.2,u.shift.1]
  refine Eq.trans ?_ (copy_eq lo hi (hr.trans (Nat.mul_le_mul_left 4 u.size)) x)
  unfold rowWin copies
  congr 1
  refine Finset.filter_congr fun k _ => ?_
  have hlt := not_congr (band_level u (x.val+r) k s)
  rw [Int.natCast_add,not_le,not_le] at hlt
  exact and_congr (band_level u x.val k s).symm hlt.symm

theorem win_pos (u : Frame m M i t f) (h : s ∈ Set.Ico 0 (m:ℝ)) (hr : r ≤ 4*2^i)
    (a : hits x (indexA M t f s) r ≠ 0) :
    ∃ k < 6, edge m t f k x.val ≤ s ∧ s < edge m t f k (x.val+r) := by
  rw [← win_eq u h hr x] at a
  obtain ⟨k,hk⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero a)
  exact ⟨k,Finset.mem_range.1 (Finset.mem_filter.1 hk).1,(Finset.mem_filter.1 hk).2⟩

end Oct
end FH.DT
#print axioms FH.DT.Oct.win_eq
#print axioms FH.DT.Oct.temporal_frame

