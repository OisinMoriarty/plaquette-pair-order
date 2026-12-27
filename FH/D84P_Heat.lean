/-
Finite matrix estimates for H.10.  Convex interpolation of two Gibbs
weights in the energy basis gives the sharp two-insertion upper bound.
No Hölder inequality for Schatten norms is required.
-/
import FH.HY_H13a

open Matrix FH.HI
open scoped ComplexConjugate
noncomputable section
namespace FH.HR.D84P

variable {n : Type} [Fintype n] [DecidableEq n] {Y F : Matrix n n ℂ}

/-- Real, normalized two-insertion heat trace at separation u. -/
def heat (β : ℝ) (Y F : Matrix n n ℂ) (u : ℝ) : ℝ :=
  (gexp (β-u) Y * F * gexp u Y * F).trace.re / pf β Y

/-- In an energy basis, the scalar interpolation factor is the exponential
of the energy difference times the separation. -/
theorem heat_spectral (hY : Herm Y) (hF : Herm F) (β u : ℝ) :
    heat β Y F u = ∑ i, ∑ j,
      (gw β Y hY i * Real.exp (-(u * (eE Y hY j - eE Y hY i)))) *
        ‖rot Y hY F j i‖^2 := by
  have hA : gexp β Y * gexp (-u) Y = gexp (β-u) Y := by
    unfold gexp
    rw [fcal_mul hY]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hB : heat β Y F u = (HI.gib β Y (gexp (-u) Y * F * gexp u Y * F)).re := by
    unfold heat HI.gib
    rw [Complex.div_ofReal_re, ← hA]
    simp only [Matrix.mul_assoc]
  have hstar : ∀ i j, rot Y hY F i j = conj (rot Y hY F j i) := by
    intro i j
    have he : rot Y hY F = (rot Y hY F)ᴴ := by rw [← rot_star, show Fᴴ = F from hF]
    conv_lhs => rw [he]
    rfl
  rw [hB, gib_eq hY, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rot_mul, rot_mul, rot_mul, gexp, gexp, rot_fcal, rot_fcal, mul_apply,
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, diagonal_mul, hstar i j]
  have h := Complex.mul_conj (rot Y hY F j i)
  rw [Complex.normSq_eq_norm_sq] at h
  have e : (Real.exp (- -u * eE Y hY i) : ℂ) * conj (rot Y hY F j i) *
      (Real.exp (-u * eE Y hY j) : ℂ) * rot Y hY F j i =
      ((Real.exp (-(u * (eE Y hY j - eE Y hY i))) * ‖rot Y hY F j i‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← h,
      show -(u * (eE Y hY j - eE Y hY i)) = - -u * eE Y hY i + -u * eE Y hY j by ring,
      Real.exp_add]
    push_cast
    ring
  rw [e, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]

theorem heat_continuous (hY : Herm Y) (hF : Herm F) (β : ℝ) :
    Continuous (heat β Y F) := by
  rw [show heat β Y F = _ from funext (heat_spectral hY hF β)]
  fun_prop

variable [Nonempty n] {β u : ℝ}

/-- H.10(c), including the endpoint values of the insertion kernel. -/
theorem heat_nonneg (hY : Herm Y) (hF : Herm F) (β u : ℝ) : 0 ≤ heat β Y F u :=
  div_nonneg (FH.HY.tr_pos hY hF _ _) (pf_pos hY β).le

theorem gib_abs (hY : Herm Y) (β : ℝ) (O : Matrix n n ℂ) :
    |(HI.gib β Y O).re| ≤ opN O := by
  rw [HX.gib_rG]
  exact (Complex.abs_re_le_norm _).trans (HX.ex_norm_le (HX.rG_state hY β) O)

theorem gw_interp (hY : Herm Y) (hβ : 0 < β) (hu : 0 ≤ u) (hub : u ≤ β)
    (i j : n) : gw β Y hY i * Real.exp (-(u * (eE Y hY j - eE Y hY i))) ≤
      (1 - u/β) * gw β Y hY i + (u/β) * gw β Y hY j := by
  have hr : 0 ≤ u/β := div_nonneg hu hβ.le
  have ht : 0 ≤ 1-u/β := sub_nonneg.mpr ((div_le_one hβ).mpr hub)
  have h := convexOn_exp.2 (Set.mem_univ 0)
    (Set.mem_univ (β * (eE Y hY i - eE Y hY j))) ht hr (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show u / β * (β * (eE Y hY i - eE Y hY j)) =
    -(u * (eE Y hY j - eE Y hY i)) by field_simp; ring] at h
  refine (mul_le_mul_of_nonneg_left h (gw_pos hY β i).le).trans_eq ?_
  rw [gw_rel hY β j i]
  ring

/-- At every separation in [0,β], the repeated Hermitian heat insertion is
bounded by its Gibbs second moment. -/
theorem heat_le_dG (hY : Herm Y) (hF : Herm F) (hβ : 0 < β)
    (hu : 0 ≤ u) (hub : u ≤ β) : heat β Y F u ≤ dG β Y F := by
  let x := fun j i => ‖rot Y hY F j i‖^2
  calc
    _ ≤ ∑ i, ∑ j,
        ((1-u/β) * (gw β Y hY i * x j i) + (u/β) * (gw β Y hY j * x j i)) := by
      rw [heat_spectral hY hF]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact (mul_le_mul_of_nonneg_right (gw_interp hY hβ hu hub i j)
        (sq_nonneg _)).trans_eq (by unfold x; ring)
    _ = (1-u/β) * dG β Y F + (u/β) * dG β Y Fᴴ := by
      rw [dG_eq hY, dG_star_eq hY]
      simp only [x, Finset.sum_add_distrib, Finset.mul_sum]
    _ = dG β Y F := by rw [show Fᴴ = F from hF]; ring

theorem heat_le (hY : Herm Y) (hF : Herm F) (hβ : 0 < β)
    (hu : 0 ≤ u) (hub : u ≤ β) : heat β Y F u ≤ opN F ^ 2 := by
  refine (heat_le_dG hY hF hβ hu hub).trans ?_
  unfold dG
  rw [HX.gib_rG]
  exact HX.ex_le (HX.rG_state hY β) F

section Weights
variable {ι : Type*} [Fintype ι] (O : ι → Matrix n n ℂ) (w : ι → ℝ)

/-- One real direction in the space of probe strengths. -/
def weighted : Matrix n n ℂ := ∑ i, (w i : ℂ) • O i

omit [Nonempty n] in
theorem weighted_herm (hO : ∀ i, Herm (O i)) : Herm (weighted O w) :=
  Herm.sum _ fun i => (hO i).rsmul _

omit [Nonempty n] in
theorem weighted_le {A : ℝ} (hA : ∀ i, opN (O i) ≤ A) :
    opN (weighted O w) ≤ A * ∑ i, |w i| := by
  unfold weighted
  refine (HX.opN_sum _ _).trans ?_
  rw [mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (HX.opN_smul' _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hA i) (abs_nonneg _)

end Weights

#print axioms heat_spectral
#print axioms heat_continuous
#print axioms heat_nonneg
#print axioms gib_abs
#print axioms gw_interp
#print axioms heat_le_dG
#print axioms heat_le
#print axioms weighted_herm
#print axioms weighted_le

end FH.HR.D84P
