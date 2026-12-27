/-
H.8(a). Guarded division, common exterior factors and the distinction
between an admitted trial and a rejected one. All conditions on the
denominator, numerator and their charge are local to the admitted branch.
-/
import FH.C86Z_Exp

noncomputable section
namespace FH.C86Z
open Classical FH.W13 FH.W13.Slot MeasureTheory

variable {α X : Type} [Fintype α] {ad : Prop} {N D N' D' : Jet α}

/-- Trial ratio. On the rejected branch the quotient is not used. -/
def ratioJ (ad : Prop) (N D : Jet α) : Jet α := if ad then N * invJ D else 0

theorem ratioJ_reject (h : ¬ ad) (N D : Jet α) : ratioJ ad N D = 0 := by
  simp [ratioJ, h]

@[simp] theorem zero_ratioJ (ad : Prop) (N D : Jet α) :
    Jet.zeroProbe (ratioJ ad N D) =
      if ad then Jet.zeroProbe N / Jet.zeroProbe D else 0 := by
  by_cases h : ad <;> simp [ratioJ, h, div_eq_mul_inv]

theorem ratioJ_spec (hD : ad → Jet.zeroProbe D ≠ 0) (N : Jet α) :
    D * ratioJ ad N D = if ad then N else 0 := by
  by_cases h : ad
  · rw [ratioJ, if_pos h, if_pos h, mul_left_comm, mul_invJ (hD h), mul_one]
  · simp [ratioJ, h]

/-- A common exterior factor may itself carry probe dependence. No
condition on N or N' being nonzero. -/
theorem ratioJ_common (hD : ad → Jet.zeroProbe D ≠ 0)
    (h : ad → ∃ E : Jet α, Jet.zeroProbe E ≠ 0 ∧ N' = E * N ∧ D' = E * D) :
    ratioJ ad N' D' = ratioJ ad N D := by
  by_cases ha : ad
  · obtain ⟨E, he, hn, hd⟩ := h ha
    have hd' : Jet.zeroProbe D' ≠ 0 := by
      rw [hd, map_mul]; exact mul_ne_zero he (hD ha)
    apply left_cancel hd'
    rw [ratioJ_spec (fun _ => hd'), if_pos ha, hn, hd, mul_assoc, ratioJ_spec hD, if_pos ha]
  · rw [ratioJ_reject ha, ratioJ_reject ha]

/-- In particular the exterior exponential has a unit constant for every
finite complex shift, independently of the number of sampling times. -/
theorem ratioJ_exp (hD : ad → Jet.zeroProbe D ≠ 0)
    (h : ad → ∃ F : Jet α, N' = expJ F * N ∧ D' = expJ F * D) :
    ratioJ ad N' D' = ratioJ ad N D := by
  refine ratioJ_common hD fun ha => ?_
  obtain ⟨F, hF⟩ := h ha
  exact ⟨expJ F, by rw [zero_expJ]; exact Complex.exp_ne_zero _, hF⟩

theorem mass_ratioJ (N D : Jet α) {M : ℝ} (hM : ‖(Jet.zeroProbe D)⁻¹‖ * Jet.mass D ≤ M) :
    Jet.mass (ratioJ ad N D) ≤ Jet.mass N *
      (‖(Jet.zeroProbe D)⁻¹‖ * ∑ n ∈ Finset.range 5, M ^ n) := by
  refine le_trans (b := Jet.mass N * Jet.mass (invJ D)) ?_
    (mul_le_mul_of_nonneg_left (mass_invJ D hM) (Jet.mass_nn N))
  by_cases h : ad
  · rw [ratioJ, if_pos h]; exact Jet.mass_mul _ _
  · rw [ratioJ_reject h, Jet.mass_zero]
    exact mul_nonneg (Jet.mass_nn _) (Jet.mass_nn _)

variable [Fintype X] {v : X → α}

/-- The charge may depend on the trial and the fixed exterior record.
This implication also covers an identically zero marked integral. -/
theorem zeroSum_ratioJ (h : ad → Jet.zeroProbe D ≠ 0 ∧
    ∃ q : ℂ, Cov v q N ∧ Cov v q D) : ZeroSum v (ratioJ ad N D) := by
  by_cases ha : ad
  · obtain ⟨hD, q, hn, hd⟩ := h ha
    rw [ratioJ, if_pos ha]
    simpa only [add_neg_cancel] using hn.mul (hd.inv hD)
  · rw [ratioJ_reject ha]; exact Cov.zero v 0

section common
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → Jet α}

omit [Fintype α] in
theorem intJ_congr (h : ∀ᵐ ω ∂μ, f ω = g ω) : intJ μ f = intJ μ g := by
  ext u
  exact integral_congr_ae (h.mono fun _ e => congrArg (fun A : Jet α => A u) e)

theorem intJ_base (z : ℂ) (μ : Measure Ω) (f : Ω → Jet α) :
    intJ μ (fun ω => Jet.base z * f ω) = Jet.base z * intJ μ f := by
  ext u
  simp [intJ, integral_const_mul]

/-- Pull a common jet out of a conditional integral. Integrability of each
input coefficient suffices even when the factor has mixed derivatives. -/
theorem intJ_mul (E : Jet α) (hi : IntJ μ f) :
    intJ μ (fun ω => E * f ω) = E * intJ μ f := by
  ext u
  simp only [intJ, mul_splits]
  rw [integral_finset_sum _
    (f := fun S ω => E (keep u S) * f ω (rest u S))
    (fun S _ => (hi (rest u S)).const_mul _)]
  simp only [integral_const_mul]

theorem intJ_factor {E : Jet α} (hi : IntJ μ f) (h : ∀ᵐ ω ∂μ, g ω = E * f ω) :
    intJ μ g = E * intJ μ f :=
  (intJ_congr h).trans (intJ_mul E hi)

end common

#print axioms ratioJ_reject
#print axioms zero_ratioJ
#print axioms ratioJ_spec
#print axioms ratioJ_common
#print axioms ratioJ_exp
#print axioms mass_ratioJ
#print axioms zeroSum_ratioJ
#print axioms intJ_congr
#print axioms intJ_base
#print axioms intJ_mul
#print axioms intJ_factor
end FH.C86Z
