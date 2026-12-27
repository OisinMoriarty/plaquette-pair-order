/- Grid geometry for H.11 at the frequency seam. We only use the periodic
triangle inequality, so a translated representative may wrap around. -/
import FH.Q84S_Stencil
import FH.Q84D_Count

open FH.HI FH.HR FH.HX.Pm
noncomputable section
namespace FH.Q84.S
variable {L : ℕ} [NeZero L] {n : ℕ} {s t : ℝ} {top b j : Bool} {d : Option Bool}
  {q : HI.Site L}

def grid (L : ℕ) : ℝ := 2 * Real.pi / L

lemma grid_pos (L : ℕ) [NeZero L] : 0 < grid L := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  unfold grid
  positivity

lemma step_pinf (j : Bool) : pinf (e1 L j) ≤ grid L := by
  have h := FH.HX.Pm.rep_min (1 : ZMod L) 1 (by simp)
  norm_num only [Int.cast_one, abs_one] at h
  have hm : |mom L 1| ≤ grid L := by
    rw [show mom L 1 = grid L * (rep L 1 : ℝ) by unfold mom grid; ring,
      abs_mul, abs_of_pos (grid_pos L)]
    exact mul_le_of_le_one_right (grid_pos L).le h
  have hz : |mom L 0| ≤ grid L := by
    simpa [mom, rep] using (grid_pos L).le
  cases j
  · exact max_le hm hz
  · exact max_le hz hm

lemma step_smul (j : Bool) (i : ℕ) :
    pinf (i • e1 L j) ≤ (i:ℝ) * grid L := by
  induction i with
  | zero => rw [zero_smul, (pinf_eq_zero _).mpr rfl, Nat.cast_zero, zero_mul]
  | succ i ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (pinf_tri _ _).trans (add_le_add ih (step_pinf j))

lemma stencil_upper (q : HI.Site L) (j : Bool) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    pinf (q + i • e1 L j) ≤ pinf (q + k • e1 L j) + 2 * ((n:ℝ) * grid L) := by
  have h : ∀ m : ℕ, m ≤ n → pinf (m • e1 L j) ≤ (n:ℝ) * grid L :=
    fun m hm => (step_smul j m).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (grid_pos _).le)
  have c := pinf_tri (q + k • e1 L j) (-(k • e1 L j))
  rw [add_neg_cancel_right, pinf_ng] at c
  have u := pinf_tri q (i • e1 L j)
  linarith [h i hi, h k hk]

/-- If the n-th difference is nonzero and the stencil is short in scaled
units, every point used by this difference stays away from zero. -/
theorem stencil_region (H : Band top s t) (hsmall : (n:ℝ) * grid L ≤ s / 16)
    (hf : fd (e1 L j) n (piece top s t b d) q ≠ 0) :
    ∀ i : ℕ, i ≤ n → s / 8 ≤ pinf (q + i • e1 L j) ∧ pinf (q + i • e1 L j) ≤ 5 * s := by
  obtain ⟨k, hk, hk'⟩ := fd_support hf
  obtain ⟨hl, hu⟩ := piece_support H hk'
  intro i hi
  constructor
  · linarith [stencil_upper q j hk hi]
  · linarith [stencil_upper q j hi hk, H.1]

end FH.Q84.S
#print axioms FH.Q84.S.stencil_region
