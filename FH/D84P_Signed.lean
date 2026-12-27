/-
H.10(c).  A local signed response test on every partition, using exactly
the sign of the Hermitian heat trace.  H.9 is not needed here.
-/
import FH.D84P_Expectation

open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84P

variable {L : ℕ} [NeZero L] {Q : Path L} {k : ℕ} {M η δ₀ : ℝ}
variable {n : ℕ} {τ : ℕ → ℝ} {δ : ℝ}

/-- The diagonal contribution of squared marks telescopes against the
full-cell weighted count. -/
theorem bare_diag (p : Path.Part n τ δ) (w : Link L → ℝ) (ω : Q.Ω)
    (j : ℕ → Link L → Q.Ω → ℝ)
    (hj : ∀ m < n, ∀ i, j m i ω ≤ 4 * Q.inc Q.K i k (τ m) (τ (m+1)) ω) :
    ∑ m ∈ Finset.range n, ∑ i, w i ^ 2 * j m i ω ≤
      4 * Q.X Q.K (fun i => w i ^ 2) k 0 1 ω := by
  rw [← sum_X_part p Q Q.K, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  unfold Path.X
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (hj m (Finset.mem_range.mp hm) i) (sq_nonneg _)

/-- One Hermitian current test.  It suffices that the exact response on the
union be nonnegative, and that the signed primitive be measurable at fixed
endpoints.  The test also proves integrability of every signed square. -/
theorem signed_test (hQ : Q.Wf) (hM : 0 ≤ M) (hd : δ₀ ≤ 1)
    (p : Path.Part n τ δ) (w : Link L → ℝ)
    (F : Link L → ℕ → ℝ → Q.Ω → ℝ)
    (hF : ∀ i s, 0 ≤ s → s ≤ 1 → Measurable (F i k s))
    (hi : Integrable (Q.X Q.K (fun i => w i ^ 2) k 0 1) Q.ℙ)
    (hm : (∫ ω, Q.X Q.K (fun i => w i ^ 2) k 0 1 ω ∂Q.ℙ) ≤ 3*M * ∑ i, w i ^ 2)
    (j : ℕ → Link L → Q.Ω → ℝ)
    (hb : ∀ᵐ ω ∂Q.ℙ, ∀ m < n, ∀ i, j m i ω ≤ 4 * Q.inc Q.K i k (τ m) (τ (m+1)) ω)
    (e : ℕ → ℝ) (he : 0 ≤ ∑ m ∈ Finset.range n, e m)
    (hj : SecondJet Q M η δ₀ n w e
      (fun m ω => -(Q.X F w k (τ m) (τ (m+1)) ω)^2 + ∑ i, w i ^ 2 * j m i ω)) :
    (∀ m < n, Integrable (fun ω => Q.X F w k (τ m) (τ (m+1)) ω ^ 2) Q.ℙ) ∧
    ∑ m ∈ Finset.range n, ∫ ω, Q.X F w k (τ m) (τ (m+1)) ω ^ 2 ∂Q.ℙ ≤
      13*M * ∑ i, w i ^ 2 + M * η * (∑ i, |w i|)^2 := by
  letI := hQ.prob
  obtain ⟨Y, hY, hcorr, hres⟩ := hj.project
  let X := fun m => Q.X F w k (τ m) (τ (m+1))
  let D := Q.X Q.K (fun i => w i ^ 2) k 0 1
  let T := M * δ₀ * ∑ i, w i ^ 2
  have hx : ∀ m < n, Measurable (X m) := by
    intro m h
    obtain ⟨h₁,h₂,h₃⟩ := part_in p h
    exact X_meas hF w h₁ h₂ h₃
  have hu : ∀ᵐ ω ∂Q.ℙ, ∑ m ∈ Finset.range n, X m ω ^ 2 ≤
      -1 * Y ω + 4 * D ω + T := by
    filter_upwards [hcorr, hb] with ω hc hbω
    have h₁ := (abs_le.mp hc).2
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h₁
    have h₂ := bare_diag p w ω j hbω
    dsimp [X,D,T]
    linarith only [h₁, h₂]
  obtain ⟨hg, hg'⟩ := affine_expectation (-1) 4 T hY hi
  obtain ⟨hint, hsum⟩ := square_integrals X _ hx hg hu
  refine ⟨hint, hsum.trans ?_⟩
  rw [hg']
  have hd' := mul_le_mul_of_nonneg_right
    (show M * δ₀ ≤ M by simpa using mul_le_mul_of_nonneg_left hd hM)
    (show 0 ≤ ∑ i, w i ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  dsimp [T]
  linarith only [he, (abs_le.mp hres).2, hm, hd']

theorem signed_partition (hQ : Q.Wf) (hM : 0 ≤ M) (hη : η ≤ 1) (hd : δ₀ ≤ 1)
    (hp : Probes Q k M η δ₀) (p : Path.Part n τ δ)
    (F : Link L → ℕ → ℝ → Q.Ω → ℝ) (hF : F = Q.A ∨ F = Q.C) (w : Link L → ℝ) :
    (∀ m < n, Integrable (fun ω => Q.X F w k (τ m) (τ (m+1)) ω ^ 2) Q.ℙ) ∧
    ∑ m ∈ Finset.range n, ∫ ω, Q.X F w k (τ m) (τ (m+1)) ω ^ 2 ∂Q.ℙ ≤
      13*M * ∑ i, w i ^ 2 + M * η * (∑ i, |w i|)^2 := by
  obtain ⟨hk, hmean⟩ := first_mean hQ hM hη hd hp
  obtain ⟨hi, hm⟩ := diag_mean w hk hmean
  obtain ⟨E, hI, hE⟩ := hp
  have hf : ∀ i s, 0 ≤ s → s ≤ 1 → Measurable (F i k s) := by
    intro i s hs ht
    rcases hF with h | h
    · rw [h]; exact (hQ.meas i k s hs ht).2.1
    · rw [h]; exact (hQ.meas i k s hs ht).2.2.1
  obtain ⟨b, hb⟩ : ∃ b, F = field Q b := by
    rcases hF with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨j, hdv, hj⟩ := hI.signed b w n τ δ p
  rw [← hb] at hj
  refine signed_test hQ hM hd p w F hf hi hm j hdv _ ?_ hj
  refine Finset.sum_nonneg fun m h => ?_
  obtain ⟨h₁,h₂,h₃⟩ := part_in p (Finset.mem_range.mp h)
  exact hE.signed b w _ _ h₁ h₂ h₃

#print axioms bare_diag
#print axioms signed_test
#print axioms signed_partition

end FH.HR.D84P
