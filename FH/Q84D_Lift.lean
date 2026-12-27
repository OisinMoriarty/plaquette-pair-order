/- H.11. Lifting short forward stencils across the seam of the periodic momentum grid. -/
import FH.Q84K_Bands

open FH.HI
noncomputable section
namespace FH.Q84

/-- The momentum obtained by a grid translation differs from the real-line
translation by an integral multiple of the full period. -/
lemma pj_step_mod {L : ℕ} [NeZero L] (j : Bool) (q : HI.Site L) (i : ℕ) :
    ∃ k : ℤ, pj (q + i • e1 L j) j - (pj q j + (i : ℝ) * (2 * Real.pi / L)) =
      (k : ℝ) * (2 * Real.pi) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hco : co (q + i • e1 L j) j = co q j + (i : ZMod L) := by
    cases j <;> simp [co, e1]
  have hd : (L : ℤ) ∣ rep L (co (q + i • e1 L j) j) - (rep L (co q j) + (i : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [rep_cast, rep_cast, hco, sub_self]
  obtain ⟨k, hk⟩ := hd
  have hk' : (rep L (co (q + i • e1 L j) j) : ℝ) - ((rep L (co q j) : ℝ) + i) =
      (L : ℝ) * k := by exact_mod_cast hk
  refine ⟨k, ?_⟩
  calc
    _ = (2 * Real.pi / L) *
        ((rep L (co (q + i • e1 L j) j) : ℝ) - ((rep L (co q j) : ℝ) + i)) := by
      unfold pj mom
      ring
    _ = _ := by rw [hk']; field_simp

private lemma cut1_period {x y s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi + 1)
    (h : ∃ k : ℤ, x - y = (k : ℝ) * (2 * Real.pi)) :
    HY.cut1 (x / s) = HY.cut1 (y / s) := by
  obtain ⟨k, hk⟩ := h
  by_cases hz : k = 0
  · rw [hz, Int.cast_zero, zero_mul] at hk
    rw [sub_eq_zero.mp hk]
  have hdist : 2 * Real.pi ≤ |x - y| := by
    have hp : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
    rw [hk, abs_mul, abs_of_pos hp]
    exact le_mul_of_one_le_left hp.le (by exact_mod_cast Int.one_le_abs hz)
  have hxy := abs_sub x y
  have x0 : 1 ≤ |x / s| := by
    rw [abs_div, abs_of_pos hs, one_le_div hs]
    linarith [Real.two_le_pi]
  have y0 : 1 ≤ |y / s| := by
    rw [abs_div, abs_of_pos hs, one_le_div hs]
    linarith [Real.two_le_pi]
  rw [HY.cut1_zero x0, HY.cut1_zero y0]

/-- For shifts of angular length at most one, the raw cutoff on the torus
agrees with its one-variable real-line lift. If the representative changes
period, both the wrapped and unwrapped arguments lie outside the support. -/
theorem cut_lift {L : ℕ} [NeZero L] (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (j : Bool) (q : HI.Site L) (i : ℕ) (hi : (i : ℝ) * (2 * Real.pi / L) ≤ 1) :
    cut s (q + i • e1 L j) =
      HY.cut1 (pj q (!j) / s) * HY.cut1 (pj q j / s + (i : ℝ) * (2 * Real.pi / L / s)) := by
  have haxis (p : HI.Site L) : cut s p =
      HY.cut1 (pj p (!j) / s) * HY.cut1 (pj p j / s) := by
    cases j
    · exact mul_comm _ _
    · rfl
  have hother : pj (q + i • e1 L j) (!j) = pj q (!j) := by
    cases j <;> simp [pj, co, e1]
  have hy : |pj q j + (i : ℝ) * (2 * Real.pi / L)| ≤ Real.pi + 1 := by
    refine (abs_add_le _ _).trans (add_le_add (pj_bd q j) ?_)
    rw [abs_of_nonneg (by have := Real.pi_pos; positivity)]
    exact hi
  rw [haxis, hother, cut1_period hs hs1 (pj_bd _ j) hy (pj_step_mod j q i), add_div,
    mul_div_assoc (i : ℝ) (2 * Real.pi / L) s]

end FH.Q84
#print axioms FH.Q84.pj_step_mod
#print axioms FH.Q84.cut_lift
