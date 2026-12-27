/-
H.8(a). Exact exponential and its slot derivative for square-free jets.
An exponent whose response to the constant spatial direction is a scalar
produces a weight of that charge. This includes invariant exponents.
-/
import FH.C86Z_Inv

noncomputable section
namespace FH.C86Z
open Classical FH.W13 FH.W13.Slot

variable {α X : Type} [Fintype α] {A B : Jet α}

/-- Exponential series on the ideal of positive-degree jets. -/
def e4 (T : Jet α) : Jet α :=
  ∑ n ∈ Finset.range 5, Jet.base (n.factorial : ℂ)⁻¹ * T ^ n

/-- The full exponential, allowing an arbitrary complex constant. -/
def expJ (A : Jet α) : Jet α :=
  Jet.base (Complex.exp (Jet.zeroProbe A)) * e4 (tailJ A)

@[simp] theorem zero_expJ (A : Jet α) :
    Jet.zeroProbe (expJ A) = Complex.exp (Jet.zeroProbe A) := by
  rw [expJ, map_mul, Jet.zeroProbe_base, e4, map_sum]
  simp only [map_mul, map_pow, zero_tailJ, Jet.zeroProbe_base]
  rw [Finset.sum_range_succ']
  simp

theorem mass_expJ (A : Jet α) :
    Jet.mass (expJ A) ≤ ‖Complex.exp (Jet.zeroProbe A)‖ *
      ∑ n ∈ Finset.range 5, ‖(n.factorial : ℂ)⁻¹‖ * Jet.mass A ^ n := by
  rw [expJ, Jet.mass_scale, e4]
  refine mul_le_mul_of_nonneg_left ((Jet.mass_sum _ _).trans ?_) (norm_nonneg _)
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Jet.mass_scale]
  exact mul_le_mul_of_nonneg_left ((Jet.mass_pow _ _).trans
    (pow_le_pow_left₀ (Jet.mass_nn _) (mass_tailJ A) n)) (norm_nonneg _)

private theorem coeff_step (n : ℕ) :
    (Jet.base ((n + 1).factorial : ℂ)⁻¹ : Jet α) * (n + 1 : Jet α) =
      Jet.base (n.factorial : ℂ)⁻¹ := by
  have hn : (n + 1 : Jet α) = Jet.base ((n : ℂ) + 1) := by
    change _ = (Jet.scalar : ℂ →+* Jet α) ((n : ℂ) + 1)
    simp
  have hpos : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [hn, ← Jet.base_product, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hpos, mul_one]

variable [Fintype X] {v : X → α} {q r : ℂ}

theorem hit_e4 (v : X → α) (i : Fin 4) (hA : Jet.zeroProbe A = 0) :
    hit v i (e4 A) = blank i (e4 A) * hit v i A := by
  unfold e4
  rw [map_sum, map_sum, Finset.sum_range_succ', Finset.sum_range_succ
    (f := fun n => blank i (Jet.base (n.factorial : ℂ)⁻¹ * A ^ n))]
  simp only [pow_zero, mul_one, hit_base, add_zero, map_mul, blank_base, map_pow,
    blank_pow_four hA, mul_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hit_mul, hit_base, zero_mul, add_zero, blank_base, hit_pow,
    ← mul_assoc, ← mul_assoc, coeff_step]

/-- Exact slot chain rule with all the other labels intact. -/
theorem hit_expJ (v : X → α) (i : Fin 4) (A : Jet α) :
    hit v i (expJ A) = blank i (expJ A) * hit v i A := by
  have ht : hit v i (tailJ A) = hit v i A := by simp [tailJ]
  rw [expJ, hit_mul, hit_base, zero_mul, add_zero, hit_e4 v i (zero_tailJ A), ht,
    map_mul, mul_assoc]

/-- The log weight has charge q, independent of all other probes. -/
def LogCov (v : X → α) (q : ℂ) (A : Jet α) : Prop :=
  ∀ i : Fin 4, hit v i A = Jet.base q

theorem LogCov.add (ha : LogCov v q A) (hb : LogCov v r B) : LogCov v (q + r) (A + B) := by
  intro i
  rw [map_add, ha, hb]
  exact (map_add Jet.scalar q r).symm

theorem LogCov.sub (ha : LogCov v q A) (hb : LogCov v r B) : LogCov v (q - r) (A - B) := by
  intro i
  rw [map_sub, ha, hb]
  exact (map_sub Jet.scalar q r).symm

theorem LogCov.exp (ha : LogCov v q A) : Cov v q (expJ A) := by
  rw [cov_iff]
  intro i
  rw [hit_expJ, ha i, mul_comm]

theorem ZeroSum.exp (ha : ZeroSum v A) : ZeroSum v (expJ A) := by
  rw [zeroSum_iff] at ha ⊢
  intro i
  rw [hit_expJ, ha i, mul_zero]

theorem ZeroSum.residual (ha : ZeroSum v A) : ZeroSum v (1 - expJ (-A)) :=
  Cov.sub (ZeroSum.one v) (ZeroSum.exp (Cov.neg ha))

#print axioms zero_expJ
#print axioms mass_expJ
#print axioms hit_e4
#print axioms hit_expJ
#print axioms LogCov.add
#print axioms LogCov.sub
#print axioms LogCov.exp
#print axioms ZeroSum.exp
#print axioms ZeroSum.residual
end FH.C86Z
