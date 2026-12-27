import FH.D84G_Bins

/-! Finite, almost-sure variation tests suffice. The intersection is over
the bins, before choosing arbitrary endpoints. No continuity assumption
on either of the two primitives is made. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {k d : ℕ} {w : Link L → ℝ}
    {F : Link L → ℕ → ℝ → Q.Ω → ℝ} {v : ℝ}

/-- One scalar test at each pair of consecutive grid times. -/
def WeightedVariation (Q : Path L) (k : ℕ) (w : Link L → ℝ) (d : ℕ) (v : ℝ) : Prop :=
  ∀ m < 2^d, ∀ᵐ ω ∂Q.ℙ, Q.X Q.Dl (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ≤
    v * ∑ i, |w i|

theorem WeightedVariation.together (h : WeightedVariation Q k w d v) :
    ∀ᵐ ω ∂Q.ℙ, ∀ m < 2^d, Q.X Q.Dl (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ≤
      v * ∑ i, |w i| :=
  ae_all_iff.mpr fun m => ae_all_iff.mpr fun hm => h m hm

/-- A linkwise estimate at these finitely many times gives the scalar
test, even if the exceptional set depends on the link and bin. -/
theorem weighted_of_bins (w : Link L → ℝ)
    (h : ∀ i m, m < 2^d → ∀ᵐ ω ∂Q.ℙ, Q.inc Q.Dl i k (tick d m) (tick d (m+1)) ω ≤ v) :
    WeightedVariation Q k w d v := by
  intro m hm
  filter_upwards [ae_all_iff.mpr fun i => h i m hm] with ω hω
  rw [mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hω i) (abs_nonneg _)

/-- Keep the weighted variation rather than bounding each term separately. -/
theorem current_weighted (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C) (w : Link L → ℝ)
    (k : ℕ) (ω : Q.Ω) {a s t b : ℝ}
    (ha : 0 ≤ a) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hb : b ≤ 1) :
    |Q.X F w k s t ω| ≤ 2 * Q.X Q.K (fun i => |w i|) k a b ω +
      Q.X Q.Dl (fun i => |w i|) k a b ω := by
  unfold Path.X
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := hQ.bare i k ω s t (ha.trans has) hst (htb.trans hb)
  have hf : |Q.inc F i k s t ω| ≤ 2 * Q.inc Q.K i k s t ω + Q.inc Q.Dl i k s t ω := by
    rcases hF with rfl | rfl
    · exact h.1
    · exact h.2
  have hi := D84F.subinc hQ i k ω ha has hst htb hb
  have hu := hf.trans (add_le_add (mul_le_mul_of_nonneg_left hi.1 (by norm_num)) hi.2)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq (by ring)

/-- The same explicit envelope as in D84G_03 works under weighted
almost-everywhere variation tests. -/
theorem WeightedVariation.intervals (h : WeightedVariation Q k w d v)
    (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C) :
    ∀ᵐ ω ∂Q.ℙ, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      |Q.X F w k s t ω| ≤ envelope Q F w k d v ω := by
  filter_upwards [h.together] with ω hω
  have hp (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      |Q.X F w k 0 t ω| ≤ grid Q F w k d ω + D84F.remainder Q w k d v ω := by
    obtain ⟨m, hm, hmt, htm⟩ := D84F.tick_bin d ht ht'
    rw [D84F.current_add Q F w k 0 (tick d m) t ω]
    refine (abs_add_le _ _).trans (add_le_add (grid_prefix Q F w k d ω m hm.le) ?_)
    refine (current_weighted hQ hF w k ω (tick_nonneg d m) le_rfl hmt htm (tick_le_one hm)).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hω m hm)
    refine (le_abs_self _).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun j => Q.X Q.K (fun i => |w i|) k (tick d j) (tick d (j+1)) ω ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hm))
  intro s t hs hst ht
  have he : Q.X F w k s t ω = Q.X F w k 0 t ω - Q.X F w k 0 s ω := by
    rw [D84F.current_add Q F w k 0 s t ω, add_sub_cancel_left]
  rw [he, envelope, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hp t (hs.trans hst) ht) (hp s hs (hst.trans ht)))

#print axioms WeightedVariation.together
#print axioms weighted_of_bins
#print axioms current_weighted
#print axioms WeightedVariation.intervals

end FH.HR.D84G
