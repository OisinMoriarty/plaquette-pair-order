/- H.11. Support and lattice count for the dyadic multipliers, including the periodic top band. -/
import FH.Q84K_Bands

open FH.HI
noncomputable section
namespace FH.Q84
variable {L : ℕ} {s t : ℝ} {top b : Bool} {d : Option Bool} {q : HI.Site L}

lemma cut_one (hs : 0 < s) (h : pinf q ≤ s / 2) : cut s q = 1 := by
  apply HY.prof_ok.one
  dsimp only
  rw [abs_div, abs_div, abs_of_pos hs, max_div_div_right hs.le, div_le_iff₀ hs]
  unfold pinf at h
  linarith

lemma cut_zero (hs : 0 < s) (h : s ≤ pinf q) : cut s q = 0 := by
  apply HY.prof_ok.zero
  dsimp only
  rw [abs_div, abs_div, abs_of_pos hs, max_div_div_right hs.le, one_le_div hs]
  exact h

variable [NeZero L]

/-- The core of the inner cutoff disappears. The top band uses the full Brillouin zone. -/
lemma piece_support (H : Band top s t) (h : piece top s t b d q ≠ 0) :
    s / 4 < pinf q ∧ pinf q ≤ 4 * s := by
  obtain ⟨hs, _, hst, hts, htop⟩ := H
  have ht : 0 < t := by linarith
  have hw : window top s t q ≠ 0 := by
    intro h0
    apply h
    rw [piece, h0, Complex.ofReal_zero, zero_mul]
  constructor
  · by_contra! hq
    apply hw
    rw [window, cut_one ht (by linarith : pinf q ≤ t / 2),
      cut_one hs (by linarith : pinf q ≤ s / 2), ite_self, sub_self]
  · cases top with
    | true =>
      rw [htop rfl, mul_one]
      exact HX.Pm.pinf_4 q
    | false =>
      by_contra! hq
      apply hw
      change cut s q - cut t q = 0
      rw [cut_zero hs (by linarith : s ≤ pinf q), cut_zero ht (by linarith : t ≤ pinf q), sub_self]

/-- Uniform grid count, for both versions of the multiplier. -/
theorem countBands : CountBands := by
  intro L _ top s t H b d
  have hs := H.1
  have hc := HX.Pm.card_disk (L := L) (u := 4 * s) (by positivity)
  rw [show 2 * (4 * s)^2 = 32 * s^2 by ring] at hc
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hc
  intro q hq
  obtain ⟨hp, hu⟩ := piece_support H (Finset.mem_filter.mp hq).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, hu⟩

end FH.Q84
#print axioms FH.Q84.piece_support
#print axioms FH.Q84.countBands
