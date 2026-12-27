/-
H.8(a). Inversion of a jet with nonzero constant. The nilpotency degree
comes from the four actual slots. No coefficient of the numerator is
assumed nonzero. There is no dependence on the number of labels.
-/
import FH.C86Z_Deriv

noncomputable section
namespace FH.C86Z
open Classical Function FH.W13 FH.W13.Slot

variable {α X : Type} [Fintype α] {A B : Jet α}

theorem degree_vanish (h : Jet.zeroProbe A = 0) (n : ℕ)
    (u : Slot α) (hu : (supp u).card < n) : (A ^ n) u = 0 := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, Jet.prod_cf]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split
    · next hab =>
        by_cases hb : b = vacant
        · subst b
          change A vacant = 0 at h
          rw [h, mul_zero]
        · have hpos : 0 < (supp b).card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mt supp_eq_empty.mp hb))
          have de := degree hab.1
          rw [hab.2] at de
          rw [ih a (by omega), zero_mul]
    · rfl

theorem pow_five (h : Jet.zeroProbe A = 0) : A ^ 5 = 0 := by
  ext u
  apply degree_vanish h
  have hc := Finset.card_le_univ (supp u)
  rw [Fintype.card_fin] at hc
  omega

theorem blank_pow_four (h : Jet.zeroProbe A = 0) (i : Fin 4) : blank i A ^ 4 = 0 := by
  rw [← map_pow]
  ext u
  rw [blank_apply, Jet.zero_cf]
  split
  · next hi =>
      apply degree_vanish h
      have hs : supp u ⊂ Finset.univ := by
        refine ⟨Finset.subset_univ _, fun hs => ?_⟩
        exact mem_supp.mp (hs (Finset.mem_univ i)) hi
      simpa using Finset.card_lt_card hs
  · rfl

/-- Remove only the constant coefficient. -/
def tailJ (A : Jet α) : Jet α := A - Jet.base (Jet.zeroProbe A)

@[simp] theorem zero_tailJ (A : Jet α) : Jet.zeroProbe (tailJ A) = 0 := by
  simp [tailJ]

theorem mass_tailJ (A : Jet α) : Jet.mass (tailJ A) ≤ Jet.mass A := by
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : u = vacant
  · subst u
    change ‖A vacant - (Jet.base (A vacant) : Jet α) vacant‖ ≤ ‖A vacant‖
    simp
  · simp [tailJ, hu]

/-- The ratio for the finite geometric series. -/
def defect (D : Jet α) : Jet α := -(Jet.base (Jet.zeroProbe D)⁻¹ * tailJ D)

@[simp] theorem zero_defect (D : Jet α) : Jet.zeroProbe (defect D) = 0 := by
  simp [defect]

theorem defect_eq (hD : Jet.zeroProbe A ≠ 0) :
    1 - defect A = Jet.base (Jet.zeroProbe A)⁻¹ * A := by
  have h1 : (Jet.base (Jet.zeroProbe A)⁻¹ * Jet.base (Jet.zeroProbe A) : Jet α) = 1 := by
    rw [← Jet.base_product, inv_mul_cancel₀ hD]
    rfl
  rw [defect, tailJ, mul_sub, h1]
  ring

/-- Reciprocal through all four slots. Its specification requires a
nonzero constant. Outside that domain the formula is only a totalization. -/
def invJ (D : Jet α) : Jet α :=
  Jet.base (Jet.zeroProbe D)⁻¹ * ∑ n ∈ Finset.range 5, defect D ^ n

theorem invJ_mul (hD : Jet.zeroProbe A ≠ 0) : invJ A * A = 1 := by
  unfold invJ
  rw [mul_comm (Jet.base _), mul_assoc, ← defect_eq hD, geom_sum_mul_neg,
    pow_five (zero_defect A), sub_zero]

theorem mul_invJ (hD : Jet.zeroProbe A ≠ 0) : A * invJ A = 1 := by
  rw [mul_comm, invJ_mul hD]

@[simp] theorem zero_invJ (D : Jet α) : Jet.zeroProbe (invJ D) = (Jet.zeroProbe D)⁻¹ := by
  rw [invJ, map_mul, Jet.zeroProbe_base, map_sum]
  simp only [map_pow, zero_defect]
  rw [Finset.sum_range_succ']
  simp

theorem left_cancel (hA : Jet.zeroProbe A ≠ 0) {B C : Jet α} (h : A * B = A * C) : B = C := by
  have e := congrArg (fun z => invJ A * z) h
  simpa only [← mul_assoc, invJ_mul hA, one_mul] using e

theorem mass_defect (D : Jet α) :
    Jet.mass (defect D) ≤ ‖(Jet.zeroProbe D)⁻¹‖ * Jet.mass D := by
  have hn (C : Jet α) : Jet.mass (-C) = Jet.mass C := by simp [Jet.mass]
  rw [defect, hn, Jet.mass_scale]
  exact mul_le_mul_of_nonneg_left (mass_tailJ D) (norm_nonneg _)

/-- In particular, if the relative mass is at most M then the reciprocal
costs at most (1 + M + M² + M³ + M⁴) / ‖D₀‖. -/
theorem mass_invJ (D : Jet α) {M : ℝ} (hM : ‖(Jet.zeroProbe D)⁻¹‖ * Jet.mass D ≤ M) :
    Jet.mass (invJ D) ≤ ‖(Jet.zeroProbe D)⁻¹‖ * ∑ n ∈ Finset.range 5, M ^ n := by
  rw [invJ, Jet.mass_scale]
  refine mul_le_mul_of_nonneg_left ((Jet.mass_sum _ _).trans ?_) (norm_nonneg _)
  refine Finset.sum_le_sum fun n _ => (Jet.mass_pow _ n).trans ?_
  exact pow_le_pow_left₀ (Jet.mass_nn _) ((mass_defect D).trans hM) n

variable [Fintype X] {v : X → α} {q r : ℂ}

/-- Cancel a common charge, leaving any additional charge r explicit. -/
theorem Cov.cancel (ha : Cov v q A) (hA : Jet.zeroProbe A ≠ 0)
    (hab : Cov v (q + r) (A * B)) : Cov v r B := by
  rw [cov_iff] at ha hab ⊢
  intro i
  have h := hab i
  rw [hit_mul, ha i, map_mul,
    show (Jet.base (q + r) : Jet α) = Jet.base q + Jet.base r from map_add Jet.scalar q r] at h
  have h0 : Jet.zeroProbe (blank i A) ≠ 0 := by
    change blank i A vacant ≠ 0
    simpa only [blank_apply, show (vacant : Slot α) i = none from rfl, if_true] using hA
  apply left_cancel h0
  linear_combination h

theorem Cov.inv (ha : Cov v q A) (hA : Jet.zeroProbe A ≠ 0) : Cov v (-q) (invJ A) := by
  apply ha.cancel hA
  rw [mul_invJ hA, add_neg_cancel]
  exact ZeroSum.one v

theorem ZeroSum.inv (ha : ZeroSum v A) (hA : Jet.zeroProbe A ≠ 0) : ZeroSum v (invJ A) := by
  simpa only [neg_zero] using Cov.inv ha hA

#print axioms degree_vanish
#print axioms pow_five
#print axioms blank_pow_four
#print axioms zero_tailJ
#print axioms mass_tailJ
#print axioms zero_defect
#print axioms defect_eq
#print axioms invJ_mul
#print axioms mul_invJ
#print axioms zero_invJ
#print axioms left_cancel
#print axioms mass_defect
#print axioms mass_invJ
#print axioms Cov.cancel
#print axioms Cov.inv
#print axioms ZeroSum.inv
end FH.C86Z
