import FH.D84G_RowTests

/-! Local rate and signed estimates for a single direction. The H.9 input
need only hold on the selected bins. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {k d j : ℕ} {w : Link L → ℝ}
    {F : Link L → ℕ → ℝ → Q.Ω → ℝ} {M η δ₀ v : ℝ}

/-- Pay the maximum first-correction cost once, using its total variation
in the same weighted direction. -/
theorem fine_variation (hv : 0 ≤ v) (ω : Q.Ω)
    (hfull : Q.X Q.Dl (fun i => |w i|) k 0 1 ω ≤ M * ∑ i, |w i|)
    (hDl : ∀ m < 2^d, Q.X Q.Dl (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ≤
      v * ∑ i, |w i|) (a : ℕ → ℝ)
    (ha : ∀ m < 2^d, |a m| ≤ Q.X Q.Dl (fun i => |w i|) k (tick d m) (tick d (m+1)) ω) :
    ∑ m ∈ Finset.range (2^d), a m ^ 2 ≤ M * v * (∑ i, |w i|)^2 := by
  calc
    _ ≤ ∑ m ∈ Finset.range (2^d),
        Q.X Q.Dl (fun i => |w i|) k (tick d m) (tick d (m+1)) ω * (v * ∑ i, |w i|) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have ht := ha m (Finset.mem_range.mp hm)
      rw [← sq_abs, pow_two]
      exact mul_le_mul ht (ht.trans (hDl m (Finset.mem_range.mp hm))) (abs_nonneg _)
        ((abs_nonneg _).trans ht)
    _ ≤ (M * ∑ i, |w i|) * (v * ∑ i, |w i|) := by
      rw [← Finset.sum_mul, D84P.sum_X_part (tick_part d)]
      exact mul_le_mul_of_nonneg_right hfull (by positivity)
    _ = _ := by ring

/-- H.10(b) for the sole finest count test. The correction and residual
are each contracted over the partition once. -/
theorem FineTest.moment (h : FineTest Q k w d M η δ₀)
    (hQ : Q.Wf) (hM : 0 ≤ M) (hd : δ₀ ≤ 1) (hv : 0 ≤ v)
    (hi : Integrable (Q.X Q.K (fun i => w i ^ 2) k 0 1) Q.ℙ)
    (hm : (∫ ω, Q.X Q.K (fun i => w i ^ 2) k 0 1 ω ∂Q.ℙ) ≤ 3*M * ∑ i, w i ^ 2)
    (hfull : ∀ᵐ ω ∂Q.ℙ, Q.X Q.Dl (fun i => |w i|) k 0 1 ω ≤ M * ∑ i, |w i|)
    (hDl : ∀ᵐ ω ∂Q.ℙ, ∀ m < 2^d, Q.X Q.Dl (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ≤
      v * ∑ i, |w i|) :
    (∀ m < 2^d, Integrable
      (fun ω => Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2) Q.ℙ) ∧
    ∑ m ∈ Finset.range (2^d), ∫ ω,
      Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2 ∂Q.ℙ ≤
      8*M * ∑ i, w i ^ 2 + 2*M * (((2:ℝ)^d)⁻¹ + v + η) * (∑ i, |w i|)^2 := by
  letI := hQ.prob
  obtain ⟨a, e, ha, he, hj⟩ := h
  obtain ⟨Y, hY, hcorr, hres⟩ := hj.project
  simp only [sq_abs] at hcorr
  simp only [abs_abs] at hres
  let X := fun m => Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1))
  let D := Q.X Q.K (fun i => w i ^ 2) k 0 1
  let T := 2 * (M * δ₀ * (∑ i, w i ^ 2) + M * v * (∑ i, |w i|)^2)
  have hx (m : ℕ) (h : m < 2^d) : Measurable (X m) :=
    D84P.X_meas (fun i s l u => (hQ.meas i k s l u).1) _ (tick_nonneg d m)
      (tick_mono d (Nat.le_succ m)) (tick_le_one h)
  have hu : ∀ᵐ ω ∂Q.ℙ, ∑ m ∈ Finset.range (2^d), X m ω ^ 2 ≤
      2 * Y ω + 2 * D ω + T := by
    filter_upwards [hcorr, ha, hfull, hDl] with ω hc haω hf hbin
    have hv' := fine_variation hv ω hf hbin (fun m => a m ω) haω
    have h₁ := (abs_le.mp hc).1
    rw [Finset.sum_sub_distrib, D84P.sum_X_part (tick_part d)] at h₁
    have h₂ : ∑ m ∈ Finset.range (2^d), X m ω ^ 2 ≤
        ∑ m ∈ Finset.range (2^d), 2 * ((X m ω + a m ω)^2 + a m ω ^ 2) :=
      Finset.sum_le_sum fun m _ => by nlinarith only [sq_nonneg (X m ω + 2*a m ω)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h₂
    dsimp [X,D,T] at h₂ ⊢
    linarith only [h₁, h₂, hv']
  obtain ⟨hg, hg'⟩ := D84P.affine_expectation 2 2 T hY hi
  obtain ⟨hint, hsum⟩ := D84P.square_integrals X _ hx hg hu
  refine ⟨hint, hsum.trans ?_⟩
  rw [hg']
  have hd' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM hd)
    (show 0 ≤ ∑ i, w i ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  dsimp [T]
  linarith only [he, (abs_le.mp hres).1, hm, hd']

#print axioms fine_variation
#print axioms FineTest.moment

end FH.HR.D84G
