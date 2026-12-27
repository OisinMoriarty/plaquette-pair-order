/-
H.10, local estimates for the remainder. Only one cell and one path law.
The L² assumption is on the full-cell count, never a bound on totalized
integrals. In the weighted versions it suffices to test |w| once.
-/
import FH.HR_Path

open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84F

variable {L : ℕ} [NeZero L] {Q : Path L} {k : ℕ}
  {F : Link L → ℕ → ℝ → Q.Ω → ℝ} {v a s t b : ℝ}

omit [NeZero L] in
/-- Restricting an interval decreases both counts and total variation.
This uses the convention (s,t] even at a jump or a repeated endpoint. -/
theorem subinc (hQ : Q.Wf) (i : Link L) (k : ℕ) (ω : Q.Ω)
    (ha : 0 ≤ a) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hb : b ≤ 1) :
    Q.inc Q.K i k s t ω ≤ Q.inc Q.K i k a b ω ∧
    Q.inc Q.Dl i k s t ω ≤ Q.inc Q.Dl i k a b ω := by
  have hl := hQ.mono i k ω a s ha has (hst.trans (htb.trans hb))
  have hr := hQ.mono i k ω t b ((ha.trans has).trans hst) htb hb
  unfold Path.inc at *
  constructor <;> linarith [hl.1, hl.2, hr.1, hr.2]

/-- Pointwise domination of an arbitrary subinterval by a single enclosing count.
The variation bound is needed at the endpoints of the enclosing bin only. -/
theorem current_on (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C) (w : Link L → ℝ)
    (ω : Q.Ω) (ha : 0 ≤ a) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hb : b ≤ 1)
    (hDl : ∀ i, Q.inc Q.Dl i k a b ω ≤ v) :
    |Q.X F w k s t ω| ≤ 2 * Q.X Q.K (fun i => |w i|) k a b ω + v * ∑ i, |w i| := by
  unfold Path.X
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hQ.bare i k ω s t (ha.trans has) hst (htb.trans hb)
  have hf : |Q.inc F i k s t ω| ≤ 2 * Q.inc Q.K i k s t ω + Q.inc Q.Dl i k s t ω := by
    rcases hF with rfl | rfl
    · exact h.1
    · exact h.2
  have hi := subinc hQ i k ω ha has hst htb hb
  have hu : |Q.inc F i k s t ω| ≤ 2 * Q.inc Q.K i k a b ω + v :=
    hf.trans (add_le_add (mul_le_mul_of_nonneg_left hi.1 (by norm_num)) (hi.2.trans (hDl i)))
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq (by ring)

/-- A count increment is measurable for every fixed pair of endpoints. -/
theorem count_meas (hQ : Q.Wf) (w : Link L → ℝ) (k : ℕ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : Measurable (Q.X Q.K w k s t) := by
  unfold Path.X Path.inc
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (((hQ.meas i k t (hs.trans hst) ht).1).sub
      (hQ.meas i k s hs (hst.trans ht)).1)

/-- A signed increment is measurable for every fixed pair of endpoints. -/
theorem current_meas (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C) (w : Link L → ℝ) (k : ℕ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : Measurable (Q.X F w k s t) := by
  have hm (i : Link L) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : Measurable (F i k r) := by
    rcases hF with rfl | rfl
    · exact (hQ.meas i k r hr hr').2.1
    · exact (hQ.meas i k r hr hr').2.2.1
  unfold Path.X Path.inc
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((hm i t (hs.trans hst) ht).sub (hm i s hs (hst.trans ht)))

/-- Full-cell integrability at |w| suffices for all subinterval counts with weights w. -/
theorem count_sq_weighted (hQ : Q.Wf) (w : Link L → ℝ)
    (hK : Integrable (fun ω => Q.X Q.K (fun i => |w i|) k 0 1 ω ^ 2) Q.ℙ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Integrable (fun ω => Q.X Q.K w k s t ω ^ 2) Q.ℙ := by
  refine hK.mono' ((count_meas hQ w k hs hst ht).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply sq_le_sq.mpr
  refine le_trans ?_ (le_abs_self _)
  unfold Path.X
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hQ.mono i k ω s t hs hst ht).1]
  exact mul_le_mul_of_nonneg_left (subinc hQ i k ω le_rfl hs hst ht le_rfl).1 (abs_nonneg _)

/-- Full-cell integrability at |w| and a bound on full-cell variation suffice
for every subinterval signed current. No path continuity is needed. -/
theorem current_sq_weighted (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C) (w : Link L → ℝ)
    (hK : Integrable (fun ω => Q.X Q.K (fun i => |w i|) k 0 1 ω ^ 2) Q.ℙ)
    (hDl : ∀ i ω, Q.inc Q.Dl i k 0 1 ω ≤ v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Integrable (fun ω => Q.X F w k s t ω ^ 2) Q.ℙ := by
  letI := hQ.prob
  have hi := (hK.const_mul 8).add (integrable_const (2 * (v * ∑ i, |w i|) ^ 2))
  refine hi.mono' ((current_meas hQ hF w k hs hst ht).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hu := current_on hQ hF w ω le_rfl hs hst ht le_rfl (fun i => hDl i ω)
  refine (sq_le_sq.mpr (hu.trans (le_abs_self _))).trans ?_
  exact add_sq_le.trans_eq (by rw [Pi.add_apply]; ring)

/-- Finite linkwise second moments imply the weighted full-cell moment,
for arbitrary real weights. -/
theorem full_count_sq (hQ : Q.Wf)
    (hK : ∀ i, Integrable (fun ω => Q.inc Q.K i k 0 1 ω ^ 2) Q.ℙ) (w : Link L → ℝ) :
    Integrable (fun ω => Q.X Q.K w k 0 1 ω ^ 2) Q.ℙ := by
  have hsum : Integrable (fun ω => ∑ i, Q.inc Q.K i k 0 1 ω ^ 2) Q.ℙ :=
    integrable_finset_sum _ (fun i _ => hK i)
  refine (hsum.const_mul (∑ i, w i ^ 2)).mono'
    ((count_meas hQ w k le_rfl zero_le_one le_rfl).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => Q.inc Q.K i k 0 1 ω)

/-- H.10(b) integrability input obtained from the linkwise full-cell moments. -/
theorem count_sq (hQ : Q.Wf)
    (hK : ∀ i, Integrable (fun ω => Q.inc Q.K i k 0 1 ω ^ 2) Q.ℙ) (w : Link L → ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Integrable (fun ω => Q.X Q.K w k s t ω ^ 2) Q.ℙ :=
  count_sq_weighted hQ w (full_count_sq hQ hK _) hs hst ht

/-- H.10(c) integrability input obtained from the linkwise full-cell moments
and a uniform full-cell variation bound. -/
theorem current_sq (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C)
    (hK : ∀ i, Integrable (fun ω => Q.inc Q.K i k 0 1 ω ^ 2) Q.ℙ)
    (hDl : ∀ i ω, Q.inc Q.Dl i k 0 1 ω ≤ v) (w : Link L → ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Integrable (fun ω => Q.X F w k s t ω ^ 2) Q.ℙ :=
  current_sq_weighted hQ hF w (full_count_sq hQ hK _) hDl hs hst ht

#print axioms subinc
#print axioms current_on
#print axioms count_meas
#print axioms current_meas
#print axioms count_sq_weighted
#print axioms current_sq_weighted
#print axioms full_count_sq
#print axioms count_sq
#print axioms current_sq

end FH.HR.D84F
