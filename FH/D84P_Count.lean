/-
H.10(b).  Sum the corrected rate squares before taking expectations.
Use the two half-cell tests to recover integrability of the full square.
-/
import FH.D84P_Expectation

open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84P

variable {L : ℕ} [NeZero L] {Q : Path L} {k : ℕ} {M η δ₀ Cs cs νt R₀ : ℝ}
variable {n : ℕ} {τ : ℕ → ℝ} {δ : ℝ}

/-- The exact count response is quadratic in each width, so the partition
costs just one mesh size. -/
theorem exact_sum (hM : 0 ≤ M) (p : Path.Part n τ δ) (w : Link L → ℝ)
    (e : ℕ → ℝ) (he : ∀ m < n, e m ≤ M * (τ (m+1) - τ m)^2 * (∑ i, |w i|)^2) :
    ∑ m ∈ Finset.range n, e m ≤ M * δ * (∑ i, |w i|)^2 := by
  calc
    _ ≤ ∑ m ∈ Finset.range n, M * (τ (m+1) - τ m)^2 * (∑ i, |w i|)^2 :=
      Finset.sum_le_sum fun m hm => he m (Finset.mem_range.mp hm)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (widths_sq p) hM)
        (sq_nonneg _)

/-- One rate test.  Besides the full variation and H.9, it needs only a
weighted diagonal first moment, the second jet in this direction on this
partition, and the corresponding exact trace estimate. -/
theorem count_test (hQ : Q.Wf) (hM : 0 ≤ M) (hd : δ₀ ≤ 1)
    (hmod : D84G.Modulus Q k Cs cs νt δ₀ R₀)
    (p : Path.Part n τ δ) (hδ : δ ≤ 1/2) (w : Link L → ℝ)
    (hf : ∀ᵐ ω ∂Q.ℙ, ∀ i, Q.inc Q.Dl i k 0 1 ω ≤ M)
    (hi : Integrable (Q.X Q.K (fun i => w i ^ 2) k 0 1) Q.ℙ)
    (hm : (∫ ω, Q.X Q.K (fun i => w i ^ 2) k 0 1 ω ∂Q.ℙ) ≤ 3*M * ∑ i, w i ^ 2)
    (d : ℕ → Q.Ω → ℝ) (hdv : ∀ᵐ ω ∂Q.ℙ, ∀ m < n,
      |d m ω| ≤ Q.X Q.Dl (fun i => |w i|) k (τ m) (τ (m+1)) ω)
    (e : ℕ → ℝ) (he : ∀ m < n, e m ≤ M * (τ (m+1) - τ m)^2 * (∑ i, |w i|)^2)
    (hj : SecondJet Q M η δ₀ n w e
      (fun m ω => (Q.X Q.K w k (τ m) (τ (m+1)) ω + d m ω)^2 -
        Q.X Q.K (fun i => w i ^ 2) k (τ m) (τ (m+1)) ω)) :
    (∀ m < n, Integrable (fun ω => Q.X Q.K w k (τ m) (τ (m+1)) ω ^ 2) Q.ℙ) ∧
    ∑ m ∈ Finset.range n, ∫ ω, Q.X Q.K w k (τ m) (τ (m+1)) ω ^ 2 ∂Q.ℙ ≤
      8*M * ∑ i, w i ^ 2 + 2*M * (δ + varpi Cs cs νt δ₀ R₀ δ + η) * (∑ i, |w i|)^2 := by
  letI := hQ.prob
  obtain ⟨Y, hY, hcorr, hres⟩ := hj.project
  let X := fun m => Q.X Q.K w k (τ m) (τ (m+1))
  let D := Q.X Q.K (fun i => w i ^ 2) k 0 1
  let v := varpi Cs cs νt δ₀ R₀ δ
  let T := 2 * (M * δ₀ * (∑ i, w i ^ 2) + M * v * (∑ i, |w i|)^2)
  have hx : ∀ m < n, Measurable (X m) := by
    intro m h
    obtain ⟨h₁,h₂,h₃⟩ := part_in p h
    exact X_meas (fun i s a b => (hQ.meas i k s a b).1) w h₁ h₂ h₃
  have hu : ∀ᵐ ω ∂Q.ℙ, ∑ m ∈ Finset.range n, X m ω ^ 2 ≤
      2 * Y ω + 2 * D ω + T := by
    filter_upwards [hcorr, hdv, hf] with ω hc hdω hfω
    have hv := correction_sq hQ hmod p hδ w ω hfω (fun m => d m ω) hdω
    have h₁ := (abs_le.mp hc).1
    rw [Finset.sum_sub_distrib, sum_X_part p] at h₁
    have h₂ : ∑ m ∈ Finset.range n, X m ω ^ 2 ≤
        ∑ m ∈ Finset.range n, 2 * ((X m ω + d m ω)^2 + d m ω ^ 2) :=
      Finset.sum_le_sum fun m _ => by nlinarith only [sq_nonneg (X m ω + 2*d m ω)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h₂
    dsimp [X,D,T,v] at h₂ ⊢
    linarith only [h₁, h₂, hv]
  obtain ⟨hg, hg'⟩ := affine_expectation 2 2 T hY hi
  obtain ⟨hint, hsum⟩ := square_integrals X _ hx hg hu
  refine ⟨hint, hsum.trans ?_⟩
  rw [hg']
  have hs := exact_sum hM p w e he
  have hd' := mul_le_mul_of_nonneg_right
    (show M * δ₀ ≤ M by simpa using mul_le_mul_of_nonneg_left hd hM)
    (show 0 ≤ ∑ i, w i ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  dsimp [T,v]
  linarith only [hs, (abs_le.mp hres).1, hm, hd']

theorem count_partition (hQ : Q.Wf) (hM : 0 ≤ M) (hη : η ≤ 1) (hd : δ₀ ≤ 1)
    (hmod : D84G.Modulus Q k Cs cs νt δ₀ R₀) (hp : Probes Q k M η δ₀)
    (p : Path.Part n τ δ) (hδ : δ ≤ 1/2) (w : Link L → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∀ m < n, Integrable (fun ω => Q.X Q.K w k (τ m) (τ (m+1)) ω ^ 2) Q.ℙ) ∧
    ∑ m ∈ Finset.range n, ∫ ω, Q.X Q.K w k (τ m) (τ (m+1)) ω ^ 2 ∂Q.ℙ ≤
      8*M * ∑ i, w i ^ 2 + 2*M * (δ + varpi Cs cs νt δ₀ R₀ δ + η) * (∑ i, |w i|)^2 := by
  obtain ⟨hk, hmean⟩ := first_mean hQ hM hη hd hp
  obtain ⟨hi, hm⟩ := diag_mean w hk hmean
  obtain ⟨E, hI, hE⟩ := hp
  obtain ⟨d, hdv, hj⟩ := hI.count w n τ δ hw hδ p
  refine count_test hQ hM hd hmod p hδ w ?_ hi hm d hdv _ ?_ hj
  · filter_upwards [hI.full] with ω hω
    intro i
    exact (hω i).trans (by simpa using mul_le_mul_of_nonneg_left hd hM)
  · intro m hm
    obtain ⟨h₁,h₂,h₃⟩ := part_in p hm
    exact hE.count w _ _ h₁ h₂ h₃ ((p.mesh m hm).trans hδ)

/-- Full count square integrability.  The rate tests are used only on a
two-piece partition, even though the conclusion concerns the whole cell. -/
theorem full_square (hQ : Q.Wf) (hM : 0 ≤ M) (hη : η ≤ 1) (hd : δ₀ ≤ 1)
    (hmod : D84G.Modulus Q k Cs cs νt δ₀ R₀) (hp : Probes Q k M η δ₀) (i : Link L) :
    Integrable (fun ω => Q.inc Q.K i k 0 1 ω ^ 2) Q.ℙ := by
  let w : Link L → ℝ := fun j => if j = i then 1 else 0
  have hw : ∀ j, 0 ≤ w j := fun j => by unfold w; split <;> norm_num
  have h := (count_partition hQ hM hη hd hmod hp (D84G.tick_part 1)
    (by norm_num) w hw).1
  let a := Q.inc Q.K i k 0 (1/2)
  let b := Q.inc Q.K i k (1/2) 1
  have ha : Integrable (fun ω => a ω ^ 2) Q.ℙ := by
    simpa [a, Path.X, w, D84G.tick, ite_mul] using h 0 (by norm_num)
  have hb : Integrable (fun ω => b ω ^ 2) Q.ℙ := by
    simpa [b, Path.X, w, D84G.tick, ite_mul] using h 1 (by norm_num)
  have hf : Measurable (Q.inc Q.K i k 0 1) :=
    (hQ.meas i k 1 zero_le_one le_rfl).1.sub (hQ.meas i k 0 le_rfl zero_le_one).1
  refine ((ha.add hb).const_mul (2:ℝ)).mono' (hf.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ω
  have he : Q.inc Q.K i k 0 1 ω = a ω + b ω := by unfold a b Path.inc; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), he, Pi.add_apply]
  nlinarith only [sq_nonneg (a ω - b ω)]

#print axioms exact_sum
#print axioms count_test
#print axioms count_partition
#print axioms full_square

end FH.HR.D84P
