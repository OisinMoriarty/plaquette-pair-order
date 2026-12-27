/-
Expectations on the actual HR.Path. The bare diagonal and H19(iii)
both use a mean per link and never an expected maximum count.
-/
import FH.J86E_Windows

open FH.HI MeasureTheory
noncomputable section
namespace FH.J86.E

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup V]

/-- A first-moment bound with the integrability statement included. -/
structure Estimate (P : Measure Ω) (F : Ω → V) (b : ℝ) : Prop where
  int : Integrable F P
  mean : (∫ ω, ‖F ω‖ ∂P) ≤ b

variable {F G : Ω → V} {b c : ℝ}

theorem Estimate.mono (h : Estimate P F b) (hb : b ≤ c) : Estimate P F c :=
  ⟨h.int, h.mean.trans hb⟩

theorem Estimate.congr (h : Estimate P F b) (he : F =ᵐ[P] G) : Estimate P G b := by
  refine ⟨h.int.congr he, ?_⟩
  exact (integral_congr_ae (he.symm.mono fun _ hω => congrArg norm hω)).le.trans h.mean

theorem Estimate.dom {g : Ω → ℝ} (hm : AEStronglyMeasurable F P)
    (hg : Integrable g P) (he : ∀ᵐ ω ∂P, ‖F ω‖ ≤ g ω) (h : (∫ ω, g ω ∂P) ≤ b) :
    Estimate P F b := by
  have hi := hg.mono' hm he
  exact ⟨hi, (integral_mono_ae hi.norm hg he).trans h⟩

theorem Estimate.const [IsProbabilityMeasure P] (hm : AEStronglyMeasurable F P)
    (he : ∀ᵐ ω ∂P, ‖F ω‖ ≤ b) : Estimate P F b :=
  Estimate.dom hm (integrable_const b) he (by simp)

theorem Estimate.add (hf : Estimate P F b) (hg : Estimate P G c) :
    Estimate P (fun ω => F ω + G ω) (b + c) := by
  refine Estimate.dom (hf.int.add hg.int).aestronglyMeasurable
    (hf.int.norm.add hg.int.norm) (Filter.Eventually.of_forall fun _ => norm_add_le _ _) ?_
  simp only [Pi.add_apply]
  rw [integral_add hf.int.norm hg.int.norm]
  exact add_le_add hf.mean hg.mean

theorem Estimate.sum {ι : Type*} (s : Finset ι) {F : ι → Ω → V} {b : ι → ℝ}
    (h : ∀ a ∈ s, Estimate P (F a) (b a)) :
    Estimate P (fun ω => ∑ a ∈ s, F a ω) (∑ a ∈ s, b a) := by
  refine Estimate.dom (integrable_finset_sum s (fun a ha => (h a ha).int)).aestronglyMeasurable
    (integrable_finset_sum s (fun a ha => (h a ha).int.norm))
    (Filter.Eventually.of_forall fun _ => norm_sum_le _ _) ?_
  rw [integral_finset_sum s (fun a ha => (h a ha).int.norm)]
  exact Finset.sum_le_sum fun a ha => (h a ha).mean

theorem Estimate.norm_integral [NormedSpace ℝ V] (h : Estimate P F b) :
    ‖∫ ω, F ω ∂P‖ ≤ b :=
  (norm_integral_le_integral_norm _).trans h.mean

theorem Estimate.abs_integral {F : Ω → ℝ} (h : Estimate P F b) :
    |∫ ω, F ω ∂P| ≤ b := h.norm_integral

theorem Estimate.re_integral {F : Ω → ℂ} (h : Estimate P F b) :
    |(∫ ω, F ω ∂P).re| ≤ b :=
  (Complex.abs_re_le_norm _).trans h.norm_integral

theorem Estimate.real_part {F : Ω → ℂ} (h : Estimate P F b) :
    Estimate P (fun ω => (F ω).re) b :=
  Estimate.dom h.int.re.aestronglyMeasurable h.int.norm
    (Filter.Eventually.of_forall fun _ => Complex.abs_re_le_norm _) h.mean

variable {L : ℕ} {Q : HR.Path L} {K : ℝ}

/-- Count in the entire cell (0,1] in HR.Path coordinates. -/
def count (Q : HR.Path L) (i : Link L) (k : Fin Q.J) : Q.Ω → ℝ :=
  Q.inc Q.K i k.val 0 1

/-- A true finite first moment is required in addition to H.10's real
integral bound. A Bochner integral alone does not assert integrability. -/
structure Counts (Q : HR.Path L) (K : ℝ) : Prop where
  prob : IsProbabilityMeasure Q.ℙ
  pos : 0 ≤ K
  nonneg : ∀ i k ω, 0 ≤ count Q i k ω
  int : ∀ i k, Integrable (count Q i k) Q.ℙ
  mean : ∀ i k, (∫ ω, count Q i k ω ∂Q.ℙ) ≤ K

theorem Counts.of_path (hw : Q.Wf) (hK : 0 ≤ K)
    (hi : ∀ i k, k < Q.J → Integrable (Q.inc Q.K i k 0 1) Q.ℙ)
    (hm : ∀ k, k < Q.J → ∀ i, (∫ ω, Q.inc Q.K i k 0 1 ω ∂Q.ℙ) ≤ K) : Counts Q K :=
  ⟨hw.prob, hK, fun i k ω => (hw.mono i k.val ω 0 1 le_rfl zero_le_one le_rfl).1,
    fun i k => hi i k.val k.isLt, fun i k => hm k.val k.isLt i⟩

theorem Counts.mean_nonneg (h : Counts Q K) (i : Link L) (k : Fin Q.J) :
    0 ≤ ∫ ω, count Q i k ω ∂Q.ℙ :=
  integral_nonneg (h.nonneg i k)

/-- The first mean-count clause of the supplied H.10 and integrability
of individual counts furnish precisely the data needed here. -/
theorem counts_of_H10 {D : Local} {R : HR.Fam} {δ₀ : ℝ → ℝ} {η : HR.Pt → ℝ}
    {νt μs c Cβ Cs cs : ℝ} (h : HR.H_10 D R δ₀ η νt μs c Cβ K Cs cs) :
    ∃ (Rm : ℝ) (e1 : ℝ → ℝ) (L1 : ℝ → ℕ),
      (∀ r, 0 < e1 r) ∧ ∀ p, HR.Dom D μs c Cβ Rm e1 L1 p → δ₀ p.R₀ ≤ 1 →
      (R p).Wf → (∀ i k, k < (R p).J → Integrable ((R p).inc (R p).K i k 0 1) (R p).ℙ) →
      Counts (R p) K := by
  obtain ⟨hK, _, Rm, e1, L1, he, hm⟩ := h
  refine ⟨Rm, e1, L1, he, ?_⟩
  intro p hp hd hw hi
  exact Counts.of_path hw hK.le hi (fun k hk => (hm p hp hd k hk).1)


variable [NeZero L] {q : Grid L Q.J} {W : ℝ} {U : Shifts Q.J}

/-- Item 5 diagonal events. The expression averaged over histories may
depend arbitrarily on those same event times. -/
theorem Counts.bare (h : Counts Q K) (hq : Slice q W)
    {F : Fin Q.J → Link L → Q.Ω → V}
    (hm : ∀ k i, AEStronglyMeasurable (F k i) Q.ℙ)
    (hb : ∀ k i, ∀ᵐ ω ∂Q.ℙ, ‖F k i ω‖ ≤ halo U q (i,k) * (4 * count Q i k ω)) :
    Estimate Q.ℙ (fun ω => ∑ k, ∑ i, F k i ω) (U.card * W * (4 * K) * Q.J) := by
  let d (k : Fin Q.J) (i : Link L) : ℝ := 4 * ∫ ω, count Q i k ω ∂Q.ℙ
  have step : ∀ k i, Estimate Q.ℙ (F k i) (halo U q (i,k) * d k i) := by
    intro k i
    refine Estimate.dom (hm k i)
      (((h.int i k).const_mul 4).const_mul (halo U q (i,k))) (hb k i) ?_
    rw [integral_const_mul, integral_const_mul]
  have line : ∀ k, Estimate Q.ℙ (fun ω => ∑ i, F k i ω) (U.card * W * (4 * K)) := by
    intro k
    have ht : TestBound (diagonal (d k)) (4 * K) :=
      bare_test _ h.pos (fun i => ⟨h.mean_nonneg i k, h.mean i k⟩)
    exact (Estimate.sum Finset.univ (fun i _ => step k i)).mono <|
      hq.halo_test U (mul_nonneg (by norm_num) h.pos) (d k) ht k
  refine (Estimate.sum Finset.univ (fun k _ => line k)).mono ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- H19(iii). A correction of total variation d can accompany the count. -/
theorem Counts.third (h : Counts Q K) (hq : Slice q W) {d : ℝ} (hd : 0 ≤ d)
    {F : Fin Q.J → Link L → Q.Ω → V}
    (hm : ∀ k i, AEStronglyMeasurable (F k i) Q.ℙ)
    (hb : ∀ k i, ∀ᵐ ω ∂Q.ℙ, ‖F k i ω‖ ≤ halo U q (i,k) * (count Q i k ω + d)) :
    Estimate Q.ℙ (fun ω => ∑ k, ∑ i, F k i ω) (U.card * W * (K + d) * Q.J) := by
  letI := h.prob
  have step : ∀ k i, Estimate Q.ℙ (F k i) (halo U q (i,k) * (K + d)) := by
    intro k i
    refine Estimate.dom (hm k i)
      (((h.int i k).add (integrable_const d)).const_mul (halo U q (i,k))) (hb k i) ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (h.int i k) (integrable_const d)]
    exact mul_le_mul_of_nonneg_left (add_le_add (h.mean i k) (by simp))
      (hq.halo_nonneg U _)
  have line : ∀ k, Estimate Q.ℙ (fun ω => ∑ i, F k i ω) (U.card * W * (K + d)) := by
    intro k
    refine (Estimate.sum Finset.univ (fun i _ => step k i)).mono ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hq.halo_sum U k) (add_nonneg h.pos hd)
  refine (Estimate.sum Finset.univ (fun k _ => line k)).mono ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_comm]

end FH.J86.E

#print axioms FH.J86.E.Estimate.mono
#print axioms FH.J86.E.Estimate.congr
#print axioms FH.J86.E.Estimate.dom
#print axioms FH.J86.E.Estimate.const
#print axioms FH.J86.E.Estimate.add
#print axioms FH.J86.E.Estimate.sum
#print axioms FH.J86.E.Estimate.norm_integral
#print axioms FH.J86.E.Estimate.abs_integral
#print axioms FH.J86.E.Estimate.re_integral
#print axioms FH.J86.E.Estimate.real_part
#print axioms FH.J86.E.Counts.of_path
#print axioms FH.J86.E.Counts.mean_nonneg
#print axioms FH.J86.E.counts_of_H10
#print axioms FH.J86.E.Counts.bare
#print axioms FH.J86.E.Counts.third
