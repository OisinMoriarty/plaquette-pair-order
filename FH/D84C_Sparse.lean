/-
H.10(d) at a fixed radius. All bounds are uniform in the clock modulus parameters.
The coefficient controlling the spatial scale may be prescribed independently.
-/
import FH.HR_Path
noncomputable section
namespace FH.HR.D84C
open FH.HI

/-- Cauchy–Schwarz on the actual support, including the empty support. -/
theorem sparse_sq {ι : Type*} [Fintype ι] (w : ι → ℝ) {S ρ : ℝ}
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2) :
    (∑ i, |w i|)^2 ≤ S * ρ^2 * ∑ i, w i^2 := by
  let s := Finset.univ.filter fun i => w i ≠ 0
  have e₁ : ∑ i ∈ s, |w i| = ∑ i, |w i| :=
    Finset.sum_filter_of_ne (fun i _ hi hz => hi (by rw [hz, abs_zero]))
  have e₂ : ∑ i ∈ s, w i ^ 2 = ∑ i, w i ^ 2 :=
    Finset.sum_filter_of_ne (fun i _ hi hz => hi (by rw [hz]; norm_num))
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => |w i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs, e₁, e₂] at h
  exact h.trans (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- H.7 suffices at every size above the fixed radius coefficient. -/
theorem residual {L : ℕ} {S ρ η : ℝ} (hL : 1 ≤ L) (hS : S ≤ (L:ℝ))
    (hρ : 1 ≤ ρ) (hρL : ρ ≤ S * L) (hη : η ≤ (Nn L ^ 40)⁻¹) :
    η * ρ^2 ≤ 1 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hρ' : ρ ≤ Nn L := by
    unfold Nn
    rw [pow_two]
    exact hρL.trans (mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _))
  have hN : 1 ≤ Nn L := one_le_pow₀ hL'
  refine (mul_le_mul_of_nonneg_right hη (sq_nonneg ρ)).trans ?_
  rw [inv_mul_le_iff₀ (by have := zero_lt_one.trans_le hN; positivity), mul_one]
  exact (pow_le_pow_left₀ (zero_le_one.trans hρ) hρ' 2).trans
    (pow_le_pow_right₀ hN (by norm_num))

/-- An alternative residual estimate, uniform even at L = 1. The number of links
is exactly 2 N, so the residual already has a square-summable weight bound. -/
theorem link_residual {L : ℕ} [NeZero L] {η : ℝ} (w : Link L → ℝ)
    (hη : η ≤ (Nn L ^ 40)⁻¹) : η * (∑ i, |w i|)^2 ≤ 2 * ∑ i, w i^2 := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
  have hN : 1 ≤ Nn L := one_le_pow₀ hL
  have hN' : 0 < Nn L := zero_lt_one.trans_le hN
  have hn : Nn L ≤ Nn L ^ 40 :=
    (pow_one (Nn L)).symm.le.trans (pow_le_pow_right₀ hN (by norm_num))
  have hcard : (Fintype.card (Link L) : ℝ) = 2 * Nn L := by
    have e : Fintype.card (Site L) = L^2 := by rw [Fintype.card_prod, ZMod.card]; ring
    rw [Fintype.card_prod, e, Fintype.card_bool]
    unfold Nn
    push_cast
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |w i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs, hcard] at h
  refine (mul_le_mul_of_nonneg_right hη (sq_nonneg _)).trans ?_
  rw [inv_mul_le_iff₀ (pow_pos hN' _)]
  refine h.trans ?_
  rw [mul_comm (2:ℝ) (Nn L), mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- The radius threshold in `residual` matters. At L = 1 the residual can equal 1. -/
theorem small_size :
    ∃ S ρ η : ℝ, 100 ≤ S ∧ 1 ≤ ρ ∧ ρ ≤ S * ((1:ℕ):ℝ) ∧ 0 ≤ η ∧
      η ≤ (Nn 1 ^ 40)⁻¹ ∧ 1 < η * ρ^2 := by
  refine ⟨100, 2, 1, ?_⟩
  norm_num [Nn]

/-- The threshold term can be present at equality. Either branch is nonnegative. -/
theorem varpi_nonneg {Cs cs νt δ₀ R₀ δ : ℝ} (hC : 0 ≤ Cs)
    (h₀ : 0 ≤ δ₀) (hδ : 0 ≤ δ) : 0 ≤ varpi Cs cs νt δ₀ R₀ δ := by
  unfold varpi
  exact add_nonneg (ite_nonneg (mul_nonneg hδ (Real.exp_pos _).le) le_rfl)
    (le_min h₀ (mul_nonneg hC (Real.exp_pos _).le))

/-- The lower cutoff on ρ absorbs constant terms without a second logarithm. -/
theorem one_le_log {ρ : ℝ} (hρ : 1 ≤ ρ) : 1 ≤ Real.log (2 + ρ) := by
  have h : Real.exp 1 ≤ 3 := by
    have he : (7/8 : ℝ) ≤ Real.exp (-1/8) := by
      linarith [Real.add_one_le_exp (-1/8)]
    have hp := pow_le_pow_left₀ (by norm_num) he 8
    rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (-1/8) = -1 by norm_num, Real.exp_neg] at hp
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hp
    exact hp.trans (by norm_num)
  apply Real.exp_le_exp.mp
  rw [Real.exp_log (by linarith : 0 < 2 + ρ)]
  linarith

#print axioms sparse_sq
#print axioms residual
#print axioms link_residual
#print axioms small_size
#print axioms varpi_nonneg
#print axioms one_le_log
end FH.HR.D84C
