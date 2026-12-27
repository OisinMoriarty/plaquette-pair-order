/-
Local H.10(a), the diagonal weighted mean, and a domination lemma for
finite sums of second moments.  Every use of linearity or monotonicity of
the Bochner integral below is justified by explicit integrability.
-/
import FH.D84P_Probe

open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84P

section Measure
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Dominate the sum once, then recover genuine integrability for every
summand.  The right side need only be an integrable random variable. -/
theorem square_integrals {n : ℕ} (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ m < n, Measurable (f m)) (hg : Integrable g P)
    (hb : ∀ᵐ ω ∂P, ∑ m ∈ Finset.range n, f m ω ^ 2 ≤ g ω) :
    (∀ m < n, Integrable (fun ω => f m ω ^ 2) P) ∧
      ∑ m ∈ Finset.range n, ∫ ω, f m ω ^ 2 ∂P ≤ ∫ ω, g ω ∂P := by
  have hi : ∀ m < n, Integrable (fun ω => f m ω ^ 2) P := by
    intro m hm
    refine hg.mono' ((hf m hm).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun m => f m ω ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr hm)).trans hω
  have hs := fun m (hm : m ∈ Finset.range n) => hi m (Finset.mem_range.mp hm)
  refine ⟨hi, ?_⟩
  rw [← integral_finset_sum _ hs]
  exact integral_mono_ae (integrable_finset_sum _ hs) hg hb

/-- One integrated bound for an affine upper envelope. -/
theorem affine_expectation [IsProbabilityMeasure P] {f g : Ω → ℝ} (a b c : ℝ)
    (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω => a * f ω + b * g ω + c) P ∧
    (∫ ω, a * f ω + b * g ω + c ∂P) =
      a * (∫ ω, f ω ∂P) + b * (∫ ω, g ω ∂P) + c := by
  have hi : Integrable (fun ω => a * f ω + b * g ω) P :=
    (hf.const_mul a).add (hg.const_mul b)
  refine ⟨hi.add (integrable_const c), ?_⟩
  rw [integral_add hi (integrable_const c), integral_add (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

end Measure

variable {L : ℕ} [NeZero L] {Q : Path L} {k : ℕ} {M η δ₀ : ℝ}

omit [NeZero L] in
/-- H.10(a) and first moment integrability directly from the corrected
first probe and the two errors. -/
theorem first_mean_of (hQ : Q.Wf) (hM : 0 ≤ M) (hη : η ≤ 1) (hd : δ₀ ≤ 1)
    (full : ∀ᵐ ω ∂Q.ℙ, ∀ i, Q.inc Q.Dl i k 0 1 ω ≤ M * δ₀)
    (first : ∀ i, ∃ e ≤ M, FirstJet Q k M η i e) :
    (∀ i, Integrable (Q.inc Q.K i k 0 1) Q.ℙ) ∧ D84G.Mean Q k (3*M) := by
  letI := hQ.prob
  have hm : ∀ i, Integrable (Q.inc Q.K i k 0 1) Q.ℙ ∧
      ∫ ω, Q.inc Q.K i k 0 1 ω ∂Q.ℙ ≤ 3*M := by
    intro i
    obtain ⟨e, hE, d, r, hdv, hr, hi, he⟩ := first i
    let f := Q.inc Q.K i k 0 1
    have hf : Measurable f :=
      (hQ.meas i k 1 zero_le_one le_rfl).1.sub (hQ.meas i k 0 le_rfl zero_le_one).1
    have ha : ∀ᵐ ω ∂Q.ℙ, f ω ≤ (f ω + d ω) + M := by
      filter_upwards [hdv,full] with ω hω hfull
      have h₁ := (abs_le.mp (hω.trans (hfull i))).1
      have h₂ := mul_le_mul_of_nonneg_left hd hM
      dsimp [f]
      linarith
    have hi' : Integrable f Q.ℙ := by
      refine (hi.add (integrable_const M)).mono' hf.aestronglyMeasurable ?_
      filter_upwards [ha] with ω hω
      have h₀ : 0 ≤ f ω := (hQ.mono i k ω 0 1 le_rfl zero_le_one le_rfl).1
      rw [Real.norm_eq_abs, abs_of_nonneg h₀]
      exact hω
    have h' : (∫ ω, f ω ∂Q.ℙ) ≤ ∫ ω, (f ω + d ω) + M ∂Q.ℙ :=
      integral_mono_ae hi' (hi.add (integrable_const M)) ha
    rw [integral_add hi (integrable_const M), integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h'
    refine ⟨hi', h'.trans ?_⟩
    dsimp [f]
    linarith [(abs_le.mp hr).1, hE, mul_le_mul_of_nonneg_left hη hM]
  exact ⟨fun i => (hm i).1, fun i => (hm i).2⟩

theorem first_mean (hQ : Q.Wf) (hM : 0 ≤ M) (hη : η ≤ 1) (hd : δ₀ ≤ 1)
    (hp : Probes Q k M η δ₀) :
    (∀ i, Integrable (Q.inc Q.K i k 0 1) Q.ℙ) ∧ D84G.Mean Q k (3*M) := by
  obtain ⟨E, hI, hE⟩ := hp
  exact first_mean_of hQ hM hη hd hI.full fun i => ⟨E.one i, hE.one i, hI.first i⟩

theorem diag_mean (w : Link L → ℝ) (hi : ∀ i, Integrable (Q.inc Q.K i k 0 1) Q.ℙ)
    (hm : D84G.Mean Q k M) :
    Integrable (Q.X Q.K (fun i => w i ^ 2) k 0 1) Q.ℙ ∧
    (∫ ω, Q.X Q.K (fun i => w i ^ 2) k 0 1 ω ∂Q.ℙ) ≤ M * ∑ i, w i ^ 2 := by
  have h := fun i (_ : i ∈ Finset.univ) => (hi i).const_mul (w i ^ 2)
  refine ⟨integrable_finset_sum _ h, ?_⟩
  unfold Path.X
  rw [integral_finset_sum _ h, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hm i) (sq_nonneg _)

/-- Measurability at individual endpoints is enough for finite partitions. -/
theorem X_meas {F : Link L → ℕ → ℝ → Q.Ω → ℝ}
    (hF : ∀ i s, 0 ≤ s → s ≤ 1 → Measurable (F i k s)) (w : Link L → ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Measurable (Q.X F w k s t) := by
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul
    ((hF i t (hs.trans hst) ht).sub (hF i s hs (hst.trans ht)))

#print axioms square_integrals
#print axioms affine_expectation
#print axioms first_mean_of
#print axioms first_mean
#print axioms diag_mean
#print axioms X_meas

end FH.HR.D84P
