import FH.D84P_ABC

/-! A single first rate test for H.10(d). Only w² enters, through the
diagonal count in both second derivatives. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {k : ℕ} {w : Link L → ℝ}
    {M η δ₀ : ℝ}

/-- A first derivative in the nonnegative direction w². The correction
need only be bounded almost surely. -/
def DiagonalTest (Q : Path L) (k : ℕ) (w : Link L → ℝ) (M η : ℝ) : Prop :=
  ∃ (e r : ℝ) (a : Q.Ω → ℝ), e ≤ M * ∑ i, w i ^ 2 ∧
    |r| ≤ M * η * ∑ i, w i ^ 2 ∧
    (∀ᵐ ω ∂Q.ℙ, |a ω| ≤ Q.X Q.Dl (fun i => w i ^ 2) k 0 1 ω) ∧
    Integrable (fun ω => Q.X Q.K (fun i => w i ^ 2) k 0 1 ω + a ω) Q.ℙ ∧
    e = (∫ ω, Q.X Q.K (fun i => w i ^ 2) k 0 1 ω + a ω ∂Q.ℙ) + r

/-- The single weighted test follows by summing the original first tests.
Only a finite intersection of almost-sure events is involved. -/
theorem diagonal_of_first (w : Link L → ℝ)
    (hf : ∀ i, ∃ e ≤ M, D84P.FirstJet Q k M η i e) : DiagonalTest Q k w M η := by
  choose e he h using hf
  unfold D84P.FirstJet at h
  choose a r ha hr hi hid using h
  let f : Link L → Q.Ω → ℝ := fun i ω => w i ^ 2 * (Q.inc Q.K i k 0 1 ω + a i ω)
  have hfi : ∀ i ∈ Finset.univ, Integrable (f i) Q.ℙ := fun i _ => (hi i).const_mul _
  have hsum : (fun ω => Q.X Q.K (fun i => w i ^ 2) k 0 1 ω + ∑ i, w i ^ 2 * a i ω) =
      (fun ω => ∑ i, f i ω) := by
    funext ω
    simp only [f, Path.X, mul_add, Finset.sum_add_distrib]
  refine ⟨∑ i, w i ^ 2 * e i, ∑ i, w i ^ 2 * r i, fun ω => ∑ i, w i ^ 2 * a i ω,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_comm M, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (sq_nonneg _)
  · rw [mul_comm (M*η), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  · filter_upwards [ae_all_iff.mpr ha] with ω hω
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hω i) (sq_nonneg _)
  · rw [hsum]
    exact integrable_finset_sum _ hfi
  · rw [hsum, integral_finset_sum _ hfi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hid i, mul_add, show (∫ ω, f i ω ∂Q.ℙ) = _ from
      integral_const_mul (w i ^ 2) (fun ω => Q.inc Q.K i k 0 1 ω + a i ω)]

/-- Recover the needed integral and bound without any separate
integrability hypothesis for the diagonal count. -/
theorem DiagonalTest.moment (h : DiagonalTest Q k w M η) (hQ : Q.Wf)
    (hM : 0 ≤ M) (hη : η ≤ 1)
    (hfull : ∀ᵐ ω ∂Q.ℙ, Q.X Q.Dl (fun i => w i ^ 2) k 0 1 ω ≤ M * ∑ i, w i ^ 2) :
    Integrable (Q.X Q.K (fun i => w i ^ 2) k 0 1) Q.ℙ ∧
    (∫ ω, Q.X Q.K (fun i => w i ^ 2) k 0 1 ω ∂Q.ℙ) ≤ 3*M * ∑ i, w i ^ 2 := by
  letI := hQ.prob
  obtain ⟨e, r, a, he, hr, ha, hi, hid⟩ := h
  let f := Q.X Q.K (fun i => w i ^ 2) k 0 1
  let b := M * ∑ i, w i ^ 2
  have hu : ∀ᵐ ω ∂Q.ℙ, f ω ≤ f ω + a ω + b := by
    filter_upwards [hfull, ha] with ω hω hω'
    have : |a ω| ≤ b := hω'.trans hω
    linarith [(abs_le.mp this).1]
  have hn (ω : Q.Ω) : 0 ≤ f ω := Finset.sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (hQ.mono i k ω 0 1 le_rfl zero_le_one le_rfl).1
  have hm : Measurable f := D84P.X_meas (fun i s l u => (hQ.meas i k s l u).1)
    _ le_rfl zero_le_one le_rfl
  have hf : Integrable f Q.ℙ := by
    refine (hi.add (integrable_const b)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hu] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hn ω)]
    exact hω
  have ht : (∫ ω, f ω ∂Q.ℙ) ≤ ∫ ω, f ω + a ω + b ∂Q.ℙ :=
    integral_mono_ae hf (hi.add (integrable_const b)) hu
  rw [integral_add hi (integrable_const b), integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul] at ht
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM hη)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine ⟨hf, ht.trans ?_⟩
  unfold b
  linarith only [he, hid, (abs_le.mp hr').1]

#print axioms diagonal_of_first
#print axioms DiagonalTest.moment

end FH.HR.D84G
