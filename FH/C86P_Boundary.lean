/-
Boundary covariance of first probe coefficients. At fixed exterior the
same boundary c must hold for the whole integrand in the two laws.
A zero zeroth coefficient of a sum is handled by the same identity.
-/
import FH.C86P_First

noncomputable section
namespace FH.C86P

abbrev Boundary (V : Type*) := (V → ℝ) → ℝ → ℝ → ℝ

variable {V E ι : Type*} [Fintype V] [Fintype E]
    {src dst : E → V} {A B D N : First V E} {c d : Boundary V}

def Covariant (src dst : E → V) (c : Boundary V) (A : First V E) : Prop :=
  ∀ g s t, 0 ≤ s → s ≤ t → t ≤ 1 →
    defect src dst A.dir g s t = c g s t * A.base

def Neutral (src dst : E → V) (A : First V E) : Prop := Covariant src dst 0 A

theorem neutral_iff : Neutral src dst A ↔ Conserves src dst A.dir := by
  simp only [Neutral, Covariant, Conserves, Pi.zero_apply, zero_mul]

theorem covariant_zero (src dst : E → V) (c : Boundary V) :
    Covariant src dst c 0 := by
  intro g s t _ _ _
  simp

theorem neutral_fixed (src dst : E → V) (r : ℝ) :
    Neutral src dst (First.fixed r) :=
  neutral_iff.mpr (conserves_zero src dst)

theorem covariant_weight (src dst : E → V) (w : ℝ) (K : Kernels V E) :
    Covariant src dst (defect src dst K) (First.weight w K) := by
  intro g s t _ _ _
  rw [First.dir_weight, First.base_weight, defect_smul, mul_comm]

/-- A zero elementary entry is identically zero under its multiplicative
probe. There is no such assumption on an integrated numerator. -/
theorem covariant_entry (src dst : E → V) (w : ℝ) (K : Kernels V E)
    (h : w ≠ 0 → ∀ g s t, 0 ≤ s → s ≤ t → t ≤ 1 → defect src dst K g s t = c g s t) :
    Covariant src dst c (First.weight w K) := by
  by_cases hw : w = 0
  · rw [hw, First.weight_zero]
    exact covariant_zero _ _ _
  intro g s t hs hst ht
  rw [covariant_weight src dst w K g s t hs hst ht, h hw g s t hs hst ht]

theorem Covariant.congr (h : Covariant src dst c A)
    (he : ∀ g s t, 0 ≤ s → s ≤ t → t ≤ 1 → c g s t = d g s t) :
    Covariant src dst d A := by
  intro g s t hs hst ht
  rw [h g s t hs hst ht, he g s t hs hst ht]

theorem Covariant.add (h : Covariant src dst c A) (k : Covariant src dst c B) :
    Covariant src dst c (A+B) := by
  intro g s t hs hst ht
  rw [First.base_add, First.dir_add, defect_add, h g s t hs hst ht, k g s t hs hst ht,
    mul_add]

theorem Covariant.neg (h : Covariant src dst c A) : Covariant src dst c (-A) := by
  intro g s t hs hst ht
  rw [First.base_neg, First.dir_neg, mul_neg, ← h g s t hs hst ht]
  exact map_neg (defectL src dst g s t) _

theorem Covariant.sub (h : Covariant src dst c A) (k : Covariant src dst c B) :
    Covariant src dst c (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Covariant.mul (h : Covariant src dst c A) (k : Covariant src dst d B) :
    Covariant src dst (c+d) (A*B) := by
  intro g s t hs hst ht
  rw [First.base_mul, First.dir_mul, defect_add, defect_smul, defect_smul,
    h g s t hs hst ht, k g s t hs hst ht]
  simp only [Pi.add_apply]
  ring

theorem Covariant.mul_neutral (h : Covariant src dst c A) (k : Neutral src dst B) :
    Covariant src dst c (A*B) := by
  simpa only [add_zero] using h.mul (show Covariant src dst 0 B from k)

theorem Neutral.mul_covariant (h : Neutral src dst A) (k : Covariant src dst c B) :
    Covariant src dst c (A*B) := by rw [mul_comm]; exact k.mul_neutral h

theorem Neutral.mul (h : Neutral src dst A) (k : Neutral src dst B) :
    Neutral src dst (A*B) :=
  Covariant.mul_neutral h k

theorem Neutral.neg (h : Neutral src dst A) : Neutral src dst (-A) :=
  Covariant.neg h

theorem Neutral.exp (h : Neutral src dst A) : Neutral src dst A.exp :=
  neutral_iff.mpr ((neutral_iff.mp h).smul _)

theorem Neutral.residual (h : Neutral src dst A) : Neutral src dst (1 - (-A).exp) :=
  Covariant.sub (neutral_fixed src dst 1) h.neg.exp

theorem covariant_sum (I : Finset ι) (F : ι → First V E)
    (h : ∀ i ∈ I, Covariant src dst c (F i)) :
    Covariant src dst c (∑ i ∈ I, F i) := by
  intro g s t hs hst ht
  rw [First.dir_sum, First.base_sum, Finset.mul_sum]
  change defectL src dst g s t _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi g s t hs hst ht

theorem neutral_sum (I : Finset ι) (F : ι → First V E)
    (h : ∀ i ∈ I, Neutral src dst (F i)) :
    Neutral src dst (∑ i ∈ I, F i) :=
  covariant_sum I F h

theorem covariant_prod (I : Finset ι) (F : ι → First V E) (c : ι → Boundary V)
    (h : ∀ i ∈ I, Covariant src dst (c i) (F i)) :
    Covariant src dst (∑ i ∈ I, c i) (∏ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact neutral_fixed _ _ 1
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The cancellation is at the level of the product N = Q D. In particular,
no division by N or differentiation of log N is needed. -/
theorem neutral_of_mul_eq (hN : Covariant src dst c N) (hD : Covariant src dst c D)
    (hd : D.base ≠ 0) (he : A * D = N) : Neutral src dst A := by
  subst N
  apply neutral_iff.mpr
  intro g s t hs hst ht
  have hh := hN g s t hs hst ht
  rw [First.base_mul, First.dir_mul, defect_add, defect_smul, defect_smul,
    hD g s t hs hst ht] at hh
  exact (mul_eq_zero.mp (show D.base * defect src dst A.dir g s t = 0 by linarith)).resolve_left hd

theorem neutral_ratio (hN : Covariant src dst c N) (hD : Covariant src dst c D)
    (hd : D.base ≠ 0) : Neutral src dst (First.ratio N D) :=
  neutral_of_mul_eq hN hD hd (First.ratio_mul N D hd)

theorem neutral_guarded (admit : Prop)
    (h : admit → ∃ c, Covariant src dst c N ∧ Covariant src dst c D ∧ D.base ≠ 0) :
    Neutral src dst (First.guarded admit N D) := by
  by_cases ha : admit
  · obtain ⟨_, hN, hD, hd⟩ := h ha
    rw [First.guarded_accept ha]
    exact neutral_ratio hN hD hd
  rw [First.guarded_reject ha]
  exact covariant_zero _ _ _

/-- Independent scalar derivative check. This also applies when f 0 = 0. -/
theorem scalar_ratio {f h : ℝ → ℝ} {b : ℝ}
    (hf : HasDerivAt f (b * f 0) 0) (hh : HasDerivAt h (b * h 0) 0) (h0 : h 0 ≠ 0) :
    HasDerivAt (fun r => f r / h r) 0 0 := by
  apply (hf.div hh h0).congr_deriv
  rw [show b * f 0 * h 0 - f 0 * (b * h 0) = 0 by ring, zero_div]

omit [Fintype V] [Fintype E] in
theorem ratio_zero_numerator_dir (h : N.base = 0) (D : First V E) :
    (First.ratio N D).dir = D.base⁻¹ • N.dir := by
  rw [First.ratio, First.dir_mul, h, zero_smul, zero_add, First.base_recip]

#print axioms neutral_iff
#print axioms covariant_zero
#print axioms neutral_fixed
#print axioms covariant_weight
#print axioms covariant_entry
#print axioms Covariant.congr
#print axioms Covariant.add
#print axioms Covariant.neg
#print axioms Covariant.sub
#print axioms Covariant.mul
#print axioms Covariant.mul_neutral
#print axioms Neutral.mul_covariant
#print axioms Neutral.mul
#print axioms Neutral.neg
#print axioms Neutral.exp
#print axioms Neutral.residual
#print axioms covariant_sum
#print axioms neutral_sum
#print axioms covariant_prod
#print axioms neutral_of_mul_eq
#print axioms neutral_ratio
#print axioms neutral_guarded
#print axioms scalar_ratio
#print axioms ratio_zero_numerator_dir
end FH.C86P
