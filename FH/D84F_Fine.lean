/-
H.10(d). A single measurable remainder controls all endpoints at once.
Use H.9 only on complete finest bins and on the two halves of the cell.
In particular no monotonicity of varpi across its cutoff is used.
-/
import FH.D84F_Integrable
import FH.D84G_Base

open MeasureTheory FH.HI FH.HR.D84G
noncomputable section
namespace FH.HR.D84F

variable {L : ℕ} [NeZero L] {Q : Path L} {k d : ℕ}
  {F : Link L → ℕ → ℝ → Q.Ω → ℝ} {w : Link L → ℝ}
  {Cs cs νt δ₀ R₀ v B : ℝ} {g : Q.Ω → ℝ}

omit [NeZero L] in
/-- The two half-cell increments give a deterministic full-cell bound. -/
theorem full_dl (h : Modulus Q k Cs cs νt δ₀ R₀) :
    ∀ i ω, Q.inc Q.Dl i k 0 1 ω ≤ 2 * varpi Cs cs νt δ₀ R₀ (1/2) := by
  intro i ω
  have hl := h i ω 0 (1/2) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hr := h i ω (1/2) 1 (by norm_num) (by norm_num) le_rfl (by norm_num)
  rw [sub_zero] at hl
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at hr
  unfold Path.inc at *
  linarith

omit [NeZero L] in
/-- On the equal-length finest bins the H.9 bound is evaluated at exactly
the mesh, even if the indicator of varpi changes on a smaller subinterval. -/
theorem fine_dl (h : Modulus Q k Cs cs νt δ₀ R₀) (hd : ((2:ℝ)^d)⁻¹ ≤ 1/2) :
    ∀ i ω m, m < 2^d →
      Q.inc Q.Dl i k (tick d m) (tick d (m+1)) ω ≤ varpi Cs cs νt δ₀ R₀ ((2:ℝ)^d)⁻¹ := by
  intro i ω m hm
  have ht : tick d m < tick d (m+1) := sub_pos.mp ((tick_step d m).symm ▸ by positivity)
  have hv := h i ω _ _ (tick_nonneg d m) ht (tick_le_one hm) ((tick_step d m).le.trans hd)
  rw [tick_step] at hv
  exact hv

/-- Every point belongs to a closed bin. Choosing the first eligible
right endpoint treats 0 and 1 explicitly and makes no continuity assumption. -/
theorem tick_bin (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ m, m < 2^d ∧ tick d m ≤ t ∧ t ≤ tick d (m+1) := by
  have hn : 0 < (2:ℕ)^d := by positivity
  have hlast : t ≤ tick d (2^d - 1 + 1) := by
    rw [Nat.sub_add_cancel hn, tick_last]
    exact ht'
  have h : ∃ m, t ≤ tick d (m+1) := ⟨_, hlast⟩
  refine ⟨Nat.find h, lt_of_le_of_lt (Nat.find_min' h hlast) (by omega), ?_, Nat.find_spec h⟩
  by_cases hz : Nat.find h = 0
  · rw [hz, tick_zero]
    exact ht
  · have hm := Nat.find_min h (m := Nat.find h - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)] at hm
    exact (not_le.mp hm).le

/-- Additivity of (a,b] increments as a pure finite identity. -/
theorem current_add (Q : Path L) (F : Link L → ℕ → ℝ → Q.Ω → ℝ)
    (w : Link L → ℝ) (k : ℕ) (a b c : ℝ) (ω : Q.Ω) :
    Q.X F w k a c ω = Q.X F w k a b ω + Q.X F w k b c ω := by
  unfold Path.X Path.inc
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An explicit finite expression. The correction is paid only once. -/
def remainder (Q : Path L) (w : Link L → ℝ) (k d : ℕ) (v : ℝ) (ω : Q.Ω) : ℝ :=
  2 * Real.sqrt (∑ m ∈ Finset.range (2^d),
    Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2) + v * ∑ i, |w i|

/-- A bound at grid points becomes a bound at every prefix, on the very
same history. There is no exceptional set indexed by real time. -/
theorem prefix_le (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C) (w : Link L → ℝ)
    (ω : Q.Ω) (hDl : ∀ i m, m < 2^d → Q.inc Q.Dl i k (tick d m) (tick d (m+1)) ω ≤ v)
    {b : ℝ} (hg : ∀ m, m ≤ 2^d → |Q.X F w k 0 (tick d m) ω| ≤ b)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |Q.X F w k 0 t ω| ≤ b + remainder Q w k d v ω := by
  obtain ⟨m, hm, hmt, htm⟩ := tick_bin d ht ht'
  rw [current_add Q F w k 0 (tick d m) t ω]
  refine (abs_add_le _ _).trans (add_le_add (hg m hm.le) ?_)
  refine (current_on hQ hF w ω (tick_nonneg d m) le_rfl hmt htm (tick_le_one hm)
    (fun i => hDl i m hm)).trans ?_
  unfold remainder
  apply add_le_add_right
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (le_abs_self _).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => Q.X Q.K (fun i => |w i|) k (tick d j) (tick d (j+1)) ω ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hm))

/-- Difference of two prefixes, including both endpoints and the empty interval. -/
theorem intervals_le (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C) (w : Link L → ℝ)
    (ω : Q.Ω) (hDl : ∀ i m, m < 2^d → Q.inc Q.Dl i k (tick d m) (tick d (m+1)) ω ≤ v)
    {b : ℝ} (hg : ∀ m, m ≤ 2^d → |Q.X F w k 0 (tick d m) ω| ≤ b)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |Q.X F w k s t ω| ≤ 2 * (b + remainder Q w k d v ω) := by
  have he : Q.X F w k s t ω = Q.X F w k 0 t ω - Q.X F w k 0 s ω := by
    rw [current_add Q F w k 0 s t ω, add_sub_cancel_left]
  rw [he, two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (prefix_le hQ hF w ω hDl hg (hs.trans hst) ht)
    (prefix_le hQ hF w ω hDl hg hs (hst.trans ht)))

/-- The displayed remainder is measurable. The sum bound B only charges
second moments over the finest bins, with actual integrability on each bin. -/
theorem remainder_moment (hQ : Q.Wf)
    (hK : ∀ m, m < 2^d → Integrable
      (fun ω => Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2) Q.ℙ)
    (hB : ∑ m ∈ Finset.range (2^d), ∫ ω,
      Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2 ∂Q.ℙ ≤ B) (v : ℝ) :
    Measurable (remainder Q w k d v) ∧
    Integrable (fun ω => remainder Q w k d v ω ^ 2) Q.ℙ ∧
    ∫ ω, remainder Q w k d v ω ^ 2 ∂Q.ℙ ≤ 8 * B + 2 * (v * ∑ i, |w i|)^2 := by
  letI := hQ.prob
  let S : Q.Ω → ℝ := fun ω => ∑ m ∈ Finset.range (2^d),
    Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2
  let a := v * ∑ i, |w i|
  have hn : ∀ ω, 0 ≤ S ω := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : Measurable S := Finset.measurable_sum _ fun m hm =>
    (count_meas hQ _ k (tick_nonneg d m) (tick_mono d (Nat.le_succ m))
      (tick_le_one (Finset.mem_range.mp hm))).pow_const 2
  have hi : Integrable S Q.ℙ :=
    integrable_finset_sum _ (fun m hm => hK m (Finset.mem_range.mp hm))
  have hb : ∫ ω, S ω ∂Q.ℙ ≤ B := by
    unfold S
    rw [integral_finset_sum _ (fun m hm => hK m (Finset.mem_range.mp hm))]
    exact hB
  have hr : Measurable (remainder Q w k d v) :=
    (measurable_const.mul hm.sqrt).add measurable_const
  have hu (ω : Q.Ω) : remainder Q w k d v ω ^ 2 ≤ 8 * S ω + 2 * a^2 := by
    change (2 * Real.sqrt (S ω) + a)^2 ≤ _
    refine add_sq_le.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (hn ω)]
    ring
  have hi' : Integrable (fun ω => 8 * S ω + 2 * a^2) Q.ℙ :=
    (hi.const_mul 8).add (integrable_const _)
  have hr' : Integrable (fun ω => remainder Q w k d v ω ^ 2) Q.ℙ := by
    refine hi'.mono' (hr.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hu ω
  refine ⟨hr, hr', (integral_mono hr' hi' hu).trans ?_⟩
  rw [integral_add (hi.const_mul 8) (integrable_const _), integral_const_mul, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) le_rfl

/-- H.10(d), the finest-bin step with an arbitrary grid bound. The resulting
function works simultaneously for all real subintervals. -/
theorem fine (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C)
    (hDl : ∀ i ω m, m < 2^d → Q.inc Q.Dl i k (tick d m) (tick d (m+1)) ω ≤ v)
    (hK : ∀ m, m < 2^d → Integrable
      (fun ω => Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2) Q.ℙ)
    (hB : ∑ m ∈ Finset.range (2^d), ∫ ω,
      Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2 ∂Q.ℙ ≤ B)
    (hg : ∀ ω m, m ≤ 2^d → |Q.X F w k 0 (tick d m) ω| ≤ g ω) :
    ∃ r : Q.Ω → ℝ, Measurable r ∧ Integrable (fun ω => r ω ^ 2) Q.ℙ ∧
      (∀ ω, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → |Q.X F w k s t ω| ≤ 2 * (g ω + r ω)) ∧
      ∫ ω, r ω ^ 2 ∂Q.ℙ ≤ 8 * B + 2 * (v * ∑ i, |w i|)^2 := by
  obtain ⟨hm, hi, hb⟩ := remainder_moment hQ hK hB v
  exact ⟨remainder Q w k d v, hm, hi,
    fun ω => intervals_le hQ hF w ω (fun i => hDl i ω) (hg ω), hb⟩

#print axioms full_dl
#print axioms fine_dl
#print axioms tick_bin
#print axioms current_add
#print axioms prefix_le
#print axioms intervals_le
#print axioms remainder_moment
#print axioms fine

end FH.HR.D84F
