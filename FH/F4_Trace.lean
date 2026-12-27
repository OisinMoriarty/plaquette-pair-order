/-
Lower bound for the bare torus pressure. At zero tilt, the exact trace
of FH.PA_Pure is the square of the one-layer partition function.
-/
import FH.F4_Tile
import FH.PA_Pure
import FH.HX_XK
open Matrix
open scoped ENNReal ComplexConjugate Kronecker
noncomputable section
namespace FH.F4
open FH.HI FH.HR FH.HX FH.HX.Pm
variable {L : ℕ} [NeZero L]

/-- At zero tilt the Hamiltonian is the untilted exchange Hamiltonian. -/
theorem hpt_zero : PA.Hpt L (FHG.Fld.of 0) = HX L := by
  unfold PA.Hpt HX Exch
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  have : PA.tlt L (FHG.Fld.of 0) e = 0 := by simp [PA.tlt, FHG.Fld.of]
  rw [this, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul, one_smul, conjTranspose_mul, conjTranspose_conjTranspose, add_comm]

theorem kpp_zero (τ μ : ℝ) : PA.KPp L τ μ (FHG.Fld.of 0) 0 = -HX.Hm L μ := by
  unfold PA.KPp HX.Hm
  rw [hpt_zero, show (FHG.Fld.of 0).v = 0 by rfl, zero_div, add_zero, Complex.ofReal_zero, zero_smul, add_zero, nS_nx]
  abel

theorem pure_pf (P : Params) :
    PA.Zpure L P.τ P.μ P.ν L (FHG.Fld.of 0) 0 = pf (P.τ * L) (HX.Hm L P.μ) ^ 2 := by
  have h := Hm_h (L := L) P.μ
  have h2 := two_herm h
  set β := P.τ * (L : ℝ)
  have e : two (-HX.Hm L P.μ) = -two (HX.Hm L P.μ) := by
    unfold two l1 l2; ext a b
    simp only [Matrix.add_apply, Matrix.neg_apply, kroneckerMap_apply, neg_mul, mul_neg, neg_add]
  unfold PA.Zpure
  rw [show (FHG.Fld.of 0).v = 0 by rfl, show (FHG.Fld.of 0).s = 0 by rfl,
      zero_mul, zero_mul, neg_zero, Real.exp_zero, one_mul, Complex.ofReal_zero, zero_smul, add_zero,
      kpp_zero, e, ← FH.HX.Pe.pf_two h]
  have r : (β:ℂ) • -two (HX.Hm L P.μ) = (-β) • two (HX.Hm L P.μ) := by ext i j; simp
  rw [r, ← gexp_exp h2]
  rfl

theorem tor_exp (P : Params) (evL : Even L) (h4 : 4 ≤ L) :
    ENNReal.ofReal (Real.exp (-(2 * (P.τ * L) * (EX L - P.μ / 2 * Nn L)))) ≤
      FHG.Zper P 0 (FHG.Fld.of 0) (fun _ _ _ => 0) L L := by
  rw [PA.Zper_pure (by omega) (by omega) P le_rfl _ (by change |(0:ℝ)| ≤ 1 / 2; norm_num), pure_pf]
  have h := Hm_h (L := L) P.μ
  have Lp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have β := mul_pos P.hτ Lp
  have t := (pf_bd h β).1
  have m : gs (HX.Hm L P.μ) ≤ EX L - P.μ / 2 * Nn L := eX_half evL h4 P.μ
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos (pf_pos h _) _), Real.log_exp, Real.log_pow, Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left m β.le]
end FH.F4
#print axioms FH.F4.tor_exp
