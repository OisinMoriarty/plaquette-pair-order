/-
H.8(b): integrals and infinite sums.  Sample coordinates are integrated
separately, so no measurability assumption on an uncountable supremum is
used.  Integrability and summability are required on the whole closed cell.
-/
import FH.C86P_Boundary

open MeasureTheory Filter
noncomputable section
namespace FH.C86P
variable {V E ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → First V E} {U : ι → First V E}

/-- Coordinates required in a fixed cell. No conditions outside it. -/
structure First.IntegrableAt (μ : Measure Ω) (A : Ω → First V E) : Prop where
  base : Integrable (fun w => (A w).base) μ
  density : ∀ x t, 0 ≤ t → t ≤ 1 → Integrable (fun w => (A w).dir.1 x t) μ
  current : ∀ e t, 0 ≤ t → t ≤ 1 → Integrable (fun w => (A w).dir.2 e t) μ

def First.mean (μ : Measure Ω) (A : Ω → First V E) : First V E :=
  (∫ w, (A w).base ∂μ, (fun x t => ∫ w, (A w).dir.1 x t ∂μ),
    fun e t => ∫ w, (A w).dir.2 e t ∂μ)

@[simp] theorem First.base_mean (μ : Measure Ω) (A : Ω → First V E) :
    (mean μ A).base = ∫ w, (A w).base ∂μ := rfl

structure First.SummableAt (U : ι → First V E) : Prop where
  base : Summable (fun i => (U i).base)
  density : ∀ x t, 0 ≤ t → t ≤ 1 → Summable (fun i => (U i).dir.1 x t)
  current : ∀ e t, 0 ≤ t → t ≤ 1 → Summable (fun i => (U i).dir.2 e t)

def First.total (U : ι → First V E) : First V E :=
  (∑' i, (U i).base, (fun x t => ∑' i, (U i).dir.1 x t),
    fun e t => ∑' i, (U i).dir.2 e t)

@[simp] theorem First.base_total (U : ι → First V E) :
    (total U).base = ∑' i, (U i).base := rfl

variable [Fintype V] [Fintype E] {src dst : E → V} {c : Boundary V}

theorem integral_defect (src dst : E → V) (h : First.IntegrableAt μ A)
    (g : V → ℝ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ∫ w, defect src dst (A w).dir g s t ∂μ =
    defect src dst (First.mean μ A).dir g s t := by
  have b (x : V) (_ : x ∈ Finset.univ) :
      Integrable (fun w => g x * ((A w).dir.1 x t - (A w).dir.1 x s)) μ :=
    ((h.density x t (hs.trans hst) ht).sub
      (h.density x s hs (hst.trans ht))).const_mul (g x)
  have j (e : E) (_ : e ∈ Finset.univ) :
      Integrable (fun w => (g (dst e) - g (src e)) *
        ((A w).dir.2 e t - (A w).dir.2 e s)) μ :=
    ((h.current e t (hs.trans hst) ht).sub
      (h.current e s hs (hst.trans ht))).const_mul (g (dst e) - g (src e))
  unfold defect
  rw [integral_sub (integrable_finset_sum _ b) (integrable_finset_sum _ j),
    integral_finset_sum _ b, integral_finset_sum _ j]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, integral_sub (h.density x t (hs.trans hst) ht)
      (h.density x s hs (hst.trans ht))]
    rfl
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_const_mul, integral_sub (h.current e t (hs.trans hst) ht)
      (h.current e s hs (hst.trans ht))]
    rfl

/-- The null set in the inner law may depend on the row and time pair,
since the output is a deterministic integral at this fixed exterior. -/
theorem covariant_mean_pair (h : First.IntegrableAt μ A)
    (ha : ∀ g s t, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ᵐ w ∂μ,
      defect src dst (A w).dir g s t = c g s t * (A w).base) :
    Covariant src dst c (First.mean μ A) := by
  intro g s t hs hst ht
  rw [← integral_defect src dst h g s t hs hst ht, First.base_mean, ← integral_const_mul]
  exact integral_congr_ae (ha g s t hs hst ht)

theorem covariant_mean (h : First.IntegrableAt μ A)
    (ha : ∀ᵐ w ∂μ, Covariant src dst c (A w)) :
    Covariant src dst c (First.mean μ A) := by
  refine covariant_mean_pair h ?_
  intro g s t hs hst ht
  filter_upwards [ha] with w hw
  exact hw g s t hs hst ht

theorem neutral_mean (h : First.IntegrableAt μ A) (ha : ∀ᵐ w ∂μ, Neutral src dst (A w)) :
    Neutral src dst (First.mean μ A) := covariant_mean h ha

theorem hasSum_defect (src dst : E → V) (h : First.SummableAt U)
    (g : V → ℝ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    HasSum (fun i => defect src dst (U i).dir g s t)
      (defect src dst (First.total U).dir g s t) := by
  have b (x : V) (_ : x ∈ Finset.univ) :=
    ((h.density x t (hs.trans hst) ht).hasSum.sub
      (h.density x s hs (hst.trans ht)).hasSum).mul_left (g x)
  have j (e : E) (_ : e ∈ Finset.univ) :=
    ((h.current e t (hs.trans hst) ht).hasSum.sub
      (h.current e s hs (hst.trans ht)).hasSum).mul_left (g (dst e) - g (src e))
  exact (hasSum_sum b).sub (hasSum_sum j)

theorem covariant_total (h : First.SummableAt U) (ha : ∀ i, Covariant src dst c (U i)) :
    Covariant src dst c (First.total U) := by
  intro g s t hs hst ht
  have hx := hasSum_defect src dst h g s t hs hst ht
  refine hx.unique ?_
  have e : (fun i => defect src dst (U i).dir g s t) =
      fun i => c g s t * (U i).base := funext fun i => ha i g s t hs hst ht
  rw [e]
  exact h.base.hasSum.mul_left _

theorem neutral_total (h : First.SummableAt U) (ha : ∀ i, Neutral src dst (U i)) :
    Neutral src dst (First.total U) := covariant_total h ha

#print axioms First.base_mean
#print axioms First.base_total
#print axioms integral_defect
#print axioms covariant_mean_pair
#print axioms covariant_mean
#print axioms neutral_mean
#print axioms hasSum_defect
#print axioms covariant_total
#print axioms neutral_total
end FH.C86P
