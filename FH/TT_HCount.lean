/-
TT: copy of FH.CY_HCount with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Counting vertices before any time, on both sides of the clock cut.
-/
import FH.TT_HIntegrate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.AR
variable {J n : ℕ} {c : Fin (J+1)} {j : Fin (n+1)}
    {s t : ℝ} {u v : Fin n → ℝ} {i k : Fin n}

theorem Nt_bound (u : Fin n → ℝ) (t : ℝ) : Nt u t ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem Slice.low (h : Slice c j u) (h₁ : t < c.val) : Nt u t ≤ j.val := by
  rw [← h.eq]
  exact Nt_mono u h₁.le

theorem Slice.high (h : Slice c j u) (h₁ : c.val ≤ t) : j.val ≤ Nt u t := by
  rw [← h.eq]
  exact Nt_mono u h₁

def position (c : Fin (J+1)) (j : Fin (n+1)) (u : Fin n → ℝ) (t : ℝ) : ℕ :=
  if t < c.val then Nt u t + (other j).val else Nt u t - j.val

theorem Slice.counts (h : Slice c j u) (ht : 0 ≤ t ∧ t < J) (i : Fin n) :
    (advance j i).val < position c j u t ↔ turn c (u i) ≤ turn c t := by
  have a := lt_Nt h.good.1.2 t i
  have hb := Nt_bound u t
  have hc := h.range i
  have hd := partition_at j
  rw [advance_val,position]
  by_cases hl : t < c.val
  · have ho := h.low hl
    rw [if_pos hl,show turn c t = t + (other c).val from if_pos hl]
    by_cases hi : i.val < j.val
    · rw [if_pos hi,h.left hi,add_le_add_iff_right,← a]
      omega
    rw [if_neg hi,h.right (not_lt.mp hi)]
    exact iff_of_true (by omega) (by linarith [split_time c])
  have ho := h.high (not_lt.mp hl)
  rw [if_neg hl,show turn c t = t - c.val from if_neg hl]
  by_cases hi : i.val < j.val
  · rw [if_pos hi,h.left hi]
    exact iff_of_false (by omega) (by linarith [split_time c])
  rw [if_neg hi,h.right (not_lt.mp hi),sub_le_sub_iff_right,← a]
  omega

theorem Slice.nt (h : Slice c j u) (ht : 0 ≤ t ∧ t < J) :
    Nt (GT.spin c j u) (turn c t) = position c j u t := by
  have z (i : Fin n) :
      i.val < Nt (GT.spin c j u) (turn c t) ↔ i.val < position c j u t := by
    obtain ⟨i,rfl⟩ := (advance j).surjective i
    rw [lt_Nt h.spin.good.1.2,h.clock,h.counts ht]
  have hb := Nt_bound (GT.spin c j u) (turn c t)
  have hp : position c j u t ≤ n := by
    have hd := partition_at j
    have hh := Nt_bound u t
    unfold position
    split
    · rename_i a;have := h.low a;omega
    omega
  by_contra he
  rcases lt_or_gt_of_ne he with hl|hl
  · exact lt_irrefl _ ((z ⟨Nt (GT.spin c j u) (turn c t),by omega⟩).mpr hl)
  exact lt_irrefl _ ((z ⟨position c j u t,by omega⟩).mp hl)

#print axioms Slice.nt
end FH.CY.GT
