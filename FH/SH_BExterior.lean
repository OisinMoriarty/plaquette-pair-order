/-
  Operation B. A raw move uses the original ordered letters exactly
  once. Its left and right sites differ by one lattice step, and
  the two halves land on opposite sides of the block-shell interface.
-/
import FH.SH_BIndex
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset
variable {Q : Box} {m b : ℕ} {r : CellRec} {S : Rid b r → ℝ} {a : Action}

/-- The prescribed event, with the two endpoints unfolded onto distinct
cells, at their actual positions in the filled cube. -/
def rawE (Q : Box) (m : ℕ) (j : Rid b r) : CutEv :=
  { cut j with
    xhi := R3.eAdd (offset Q m r.y (lower j)) (cut j).xhi
    xlo := R3.eAdd (offset Q m r.y (upper j)) (cut j).xlo }

def shellAct (Q : Box) (m : ℕ) (S : Rid b r → ℝ) (j : Rid b r) :=
  half (rawE Q m j) (!sign j) (S j)
def blockAct (Q : Box) (m : ℕ) (S : Rid b r → ℝ) (j : Rid b r) :=
  half (rawE Q m j) (sign j) (S j)

theorem shell_f (j : Rid b r) : (shellAct Q m S j).f = shellFace j := by
  rw [shellAct, half_face]; rfl
theorem shell_t (j : Rid b r) : (shellAct Q m S j).t = S j := by
  unfold shellAct half; split <;> rfl

theorem translated_shell (j : Rid b r) :
    shellAct Q m S j = moveBy (offset Q m r.y (shell j)) (delta Q m j)
      (half (cut j) (!sign j) (localTime Q m S j)) := by
  cases h : sign j
  · simp only [shellAct, h, Bool.not_false, half, if_true, rawE, (upper_eq j h).1,
      moveBy, Action.shiftBy, localTime, sub_add_cancel, CutEv.actHi, CutEv.fhi]
    rfl
  · simp only [shellAct, h, Bool.not_true, half, Bool.false_eq_true, if_false, rawE,
      (lower_eq j h).2, moveBy, Action.shiftBy, localTime, sub_add_cancel, CutEv.actLo, CutEv.flo]
    rfl

theorem translated_block (j : Rid b r) :
    blockAct Q m S j = moveBy (offset Q m r.y (blockLoc j)) (delta Q m j)
      (half (cut j) (sign j) (localTime Q m S j)) := by
  cases h : sign j
  · simp only [blockAct, h, half, Bool.false_eq_true, if_false, rawE, (upper_eq j h).2,
      moveBy, Action.shiftBy, localTime, sub_add_cancel, CutEv.actLo, CutEv.flo]
    rfl
  · simp only [blockAct, h, half, if_true, rawE, (lower_eq j h).1, moveBy,
      Action.shiftBy, localTime, sub_add_cancel, CutEv.actHi, CutEv.fhi]
    rfl

namespace Frame
variable (d : Frame Q m b r) (j : Rid b r)
include d
theorem nbr_raw : nbr (rawE Q m j).xhi (rawE Q m j).hor = (rawE Q m j).xlo := by
  have hd := (KG.co d.geo j.2).1
  have he : (if sign j then b else 0) + 1 = (if sign j then b + 1 else 1) := by split <;> rfl
  change nbr (R3.eAdd _ (r.ev j.2).xhi) (r.ev j.2).hor = R3.eAdd _ (r.ev j.2).xlo
  cases h : (r.ev j.2).hor
  · simp only [h, Bool.false_eq_true, if_false] at hd
    simp [nbr, R3.eAdd, offset, lower, upper, atRod, rod, cut, h, hd.1, hd.2.1, hd.2.2, ← he]
    split_ifs <;> ring
  · simp only [h, if_true] at hd
    simp [nbr, R3.eAdd, offset, lower, upper, atRod, rod, cut, h, hd.1, hd.2.1, hd.2.2, ← he]
    split_ifs <;> ring

theorem its_time (hs : FitsRaw Q m S) :
    Q.t0 + ((j.1.2.1 : ℕ) + 1 : ℕ) * (m : ℝ) < S j ∧
      S j < Q.t0 + ((j.1.2.1 : ℕ) + 1 : ℕ) * (m : ℝ) + m := by
  have h := mid_in d.geo (j := j.2) (hs j)
  unfold localTime delta at h
  constructor <;> linarith

theorem left_here (hs : FitsRaw Q m S) :
    (rawE Q m j).xhi ∈ (d.V (leftPiece j)).sites ∧
      (d.V (leftPiece j)).t0 < S j ∧ S j < (d.V (leftPiece j)).t1 := by
  have hx : (rawE Q m j).xhi ∈ (cell Q m d.hm r.y (lower j)).sites :=
    ((d.shift (lower j)).mem _).2 (d.geo.geo j.2).1
  have ht : (cell Q m d.hm r.y (lower j)).t0 < S j ∧ S j < (cell Q m d.hm r.y (lower j)).t1 := by
    simp only [cell, Box.t1, lower, t_rod]
    exact d.its_time j hs
  cases h : sign j
  · rw [leftPiece, if_neg (by simp [h]), d.some_sk, ← (upper_eq j h).1]
    exact ⟨hx, ht⟩
  · rw [leftPiece, if_pos h]
    exact d.inside (by rw [(lower_eq j h).1]; exact block_inner j) hx ht

theorem right_here (hs : FitsRaw Q m S) :
    (rawE Q m j).xlo ∈ (d.V (rightPiece j)).sites ∧
      (d.V (rightPiece j)).t0 < S j ∧ S j < (d.V (rightPiece j)).t1 := by
  have hx : (rawE Q m j).xlo ∈ (cell Q m d.hm r.y (upper j)).sites :=
    ((d.shift (upper j)).mem _).2 (d.geo.geo j.2).2.1
  have ht : (cell Q m d.hm r.y (upper j)).t0 < S j ∧ S j < (cell Q m d.hm r.y (upper j)).t1 := by
    simp only [cell, Box.t1, upper, t_rod]
    exact d.its_time j hs
  cases h : sign j
  · rw [rightPiece, if_neg (by simp [h])]
    exact d.inside (by rw [(upper_eq j h).2]; exact block_inner j) hx ht
  · rw [rightPiece, if_pos h, d.some_sk, ← (lower_eq j h).2]
    exact ⟨hx, ht⟩

theorem through_raw (hs : FitsRaw Q m S) :
    Through d.V (leftPiece j) (rightPiece j) (rawE Q m j) (S j) := by
  have hl := d.left_here j hs
  have hr := d.right_here j hs
  exact ⟨not_equal j, d.nbr_raw j, (d.geo.geo j.2).2.2.2.2.2.1, hl.1, hr.1, hl.2, hr.2⟩

theorem raw_block (hs : FitsRaw Q m S) :
    a ∈ hv1 (d.V none) (S j, event (rawE Q m j)) ↔ a = blockAct Q m S j := by
  rw [(d.through_raw j hs).hv_mem d.D]
  cases h : sign j <;> simp [leftPiece, rightPiece, blockAct, half, h]

theorem raw_shell (hs : FitsRaw Q m S) (i : Index (b + 2)) :
    a ∈ hv1 (d.V (some i)) (S j, event (rawE Q m j)) ↔
      ix (b + 2) i = shell j ∧ a = shellAct Q m S j := by
  rw [(d.through_raw j hs).hv_mem d.D]
  cases h : sign j <;> simp [leftPiece, rightPiece, shellAct, half, h, ix_eq]

end Frame
#print axioms Frame.through_raw
#print axioms Frame.raw_shell
#print axioms Frame.raw_block
end FH.QG.SH.B
