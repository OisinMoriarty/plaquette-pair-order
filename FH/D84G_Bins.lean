import FH.D84G_Envelope
import FH.D84P_Part

/-! No separate square-integrability of signed fields is required. One may
check the nonnegative weighted counts just on the finest partition. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {F : Link L → ℕ → ℝ → Q.Ω → ℝ}
  {w : Link L → ℝ} {k d n : ℕ} {τ : ℕ → ℝ} {A B v δ : ℝ}

/-- Recover integrability on a whole cell from a finite partition. The
factor n in the proof is used for finiteness alone. -/
theorem full_sq_of_part (hQ : Q.Wf) (p : Path.Part n τ δ)
    (hi : ∀ m < n, Integrable (fun ω => Q.X Q.K w k (τ m) (τ (m+1)) ω ^ 2) Q.ℙ) :
    Integrable (fun ω => Q.X Q.K w k 0 1 ω ^ 2) Q.ℙ := by
  have hsum : Integrable (fun ω => ∑ m ∈ Finset.range n,
      Q.X Q.K w k (τ m) (τ (m+1)) ω ^ 2) Q.ℙ :=
    integrable_finset_sum _ fun m hm => hi m (Finset.mem_range.mp hm)
  refine (hsum.const_mul (n:ℝ)).mono'
    ((D84F.count_meas hQ w k le_rfl zero_le_one le_rfl).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ))
    (fun m => Q.X Q.K w k (τ m) (τ (m+1)) ω)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, D84P.sum_X_part p] using h

omit [NeZero L] in
/-- A coarse bound on total variation also suffices for integrability. -/
theorem full_dl_of_part (p : Path.Part n τ δ)
    (hDl : ∀ i ω m, m < n → Q.inc Q.Dl i k (τ m) (τ (m+1)) ω ≤ v) :
    ∀ i ω, Q.inc Q.Dl i k 0 1 ω ≤ n * v := by
  intro i ω
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun m hm => hDl i ω m (Finset.mem_range.mp hm))
  unfold Path.inc at *
  rw [Finset.sum_range_sub (fun j => Q.Dl i k (τ j) ω) n, p.o, p.z,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h

/-- A stripped local estimate. It uses only the chosen weight, the count
moments on the finest partition, and signed second moments on the dyadic
partitions. All variation bounds are on complete bins. -/
theorem envelope_of_counts (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C)
    (hDl : ∀ i ω m, m < 2^d → Q.inc Q.Dl i k (tick d m) (tick d (m+1)) ω ≤ v)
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
  have hc := full_sq_of_part hQ (tick_part d) hK
  have hv := full_dl_of_part (tick_part d) hDl
  refine envelope_bins hQ hF hDl ?_ hK hA hB
  exact fun j _ i hi => D84F.current_sq_weighted hQ hF w hc hv
    (tick_nonneg j i) (tick_mono j (Nat.le_succ i)) (tick_le_one hi)

#print axioms full_sq_of_part
#print axioms full_dl_of_part
#print axioms envelope_of_counts

end FH.HR.D84G
