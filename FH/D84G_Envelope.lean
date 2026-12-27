import FH.D84G_Level
import FH.D84F_Fine

/-! The grid and the finest-bin remainder at one fixed weight. All majorants
here control every interval on every history. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {F : Link L → ℕ → ℝ → Q.Ω → ℝ}
  {w : Link L → ℝ} {k d : ℕ} {A B v Cs cs νt δ₀ R₀ : ℝ}

/-- The two prefixes use the same finite-grid and fine-bin bounds. -/
def envelope (Q : Path L) (F : Link L → ℕ → ℝ → Q.Ω → ℝ)
    (w : Link L → ℝ) (k d : ℕ) (v : ℝ) (ω : Q.Ω) : ℝ :=
  2 * (grid Q F w k d ω + D84F.remainder Q w k d v ω)

private theorem combine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun ω => f ω ^ 2) μ) (hj : Integrable (fun ω => g ω ^ 2) μ)
    (ha : ∫ ω, f ω ^ 2 ∂μ ≤ A) (hb : ∫ ω, g ω ^ 2 ∂μ ≤ B) :
    Measurable (fun ω => 2 * (f ω + g ω)) ∧
    Integrable (fun ω => (2 * (f ω + g ω)) ^ 2) μ ∧
    ∫ ω, (2 * (f ω + g ω)) ^ 2 ∂μ ≤ 8 * (A + B) := by
  have hm : Measurable (fun ω => 2 * (f ω + g ω)) := measurable_const.mul (hf.add hg)
  have hu (ω : Ω) : (2 * (f ω + g ω)) ^ 2 ≤ 8 * (f ω ^ 2 + g ω ^ 2) := by
    nlinarith [sq_nonneg (f ω - g ω)]
  have hs : Integrable (fun ω => 8 * (f ω ^ 2 + g ω ^ 2)) μ := (hi.add hj).const_mul _
  have ht : Integrable (fun ω => (2 * (f ω + g ω)) ^ 2) μ := by
    refine hs.mono' (hm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hu ω
  refine ⟨hm, ht, (integral_mono ht hs hu).trans ?_⟩
  rw [integral_const_mul, integral_add hi hj]
  exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num)

/-- The only moments needed at a given mesh are a signed bound A at each
dyadic level and a count bound B at the finest level. The variation test
requires only the complete finest intervals. -/
theorem envelope_bins (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C)
    (hDl : ∀ i ω m, m < 2^d → Q.inc Q.Dl i k (tick d m) (tick d (m+1)) ω ≤ v)
    (hi : ∀ j ≤ d, ∀ i < 2^j, Integrable
      (fun ω => (Q.X F w k (tick j i) (tick j (i+1)) ω)^2) Q.ℙ)
    (hK : ∀ m < 2^d, Integrable
      (fun ω => Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2) Q.ℙ)
    (hA : ∀ j ≤ d, ∑ i ∈ Finset.range (2^j),
      ∫ ω, (Q.X F w k (tick j i) (tick j (i+1)) ω)^2 ∂Q.ℙ ≤ A)
    (hB : ∑ m ∈ Finset.range (2^d), ∫ ω,
      Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2 ∂Q.ℙ ≤ B) :
    Measurable (envelope Q F w k d v) ∧
    Integrable (fun ω => envelope Q F w k d v ω ^ 2) Q.ℙ ∧
    (∀ ω s t, 0 ≤ s → s ≤ t → t ≤ 1 → |Q.X F w k s t ω| ≤ envelope Q F w k d v ω) ∧
    ∫ ω, envelope Q F w k d v ω ^ 2 ∂Q.ℙ ≤
      8 * (((d:ℝ)+1)^2 * A + (8 * B + 2 * (v * ∑ i, |w i|)^2)) := by
  have hm : Measurable (grid Q F w k d) := grid_meas fun j _ i hi' =>
    D84F.current_meas hQ hF w k (tick_nonneg j i) (tick_mono j (Nat.le_succ i)) (tick_le_one hi')
  obtain ⟨hgi, hga⟩ := grid_L2 hi hA
  obtain ⟨hrm, hri, hrb⟩ := D84F.remainder_moment hQ hK hB v
  obtain ⟨hem, hei, heb⟩ := combine hm hrm hgi hri hga hrb
  exact ⟨hem, hei, fun ω => D84F.intervals_le hQ hF w ω (fun i => hDl i ω)
    (grid_prefix Q F w k d ω), heb⟩

#print axioms envelope_bins

end FH.HR.D84G
