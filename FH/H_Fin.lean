/-
FH.H_Fin: finite-dimensional facts of Part H of the working text.md, proved outright for all Hermitian matrices.
(H2) and (H3) of Lemma H.2; factorisation of the exponential for commuting matrices; the Gibbs weights of a diagonal
conserved charge; Jensen/tangent inequality for `Π(μ)`; Chernoff step of H.14; ladder step of H.18; closing step of H.16;
the scaling remark on H.4/H.5.
-/
import FH.I_Modes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HI

section Gen
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- matrix of `A` in the eigenbasis of `H` -/
def rot (H : Matrix n n ℂ) (hH : Herm H) (A : Matrix n n ℂ) : Matrix n n ℂ := (eU H hH)ᴴ * A * eU H hH
lemma rot_mul {H : Matrix n n ℂ} (hH : Herm H) (A B : Matrix n n ℂ) : rot H hH (A * B) = rot H hH A * rot H hH B := by
  unfold rot
  calc _ = (eU H hH)ᴴ * A * 1 * B * eU H hH := by rw [mul_one]; simp only [mul_assoc]
    _ = _ := by rw [← eU_mul H hH]; simp only [mul_assoc]
lemma rot_star {H : Matrix n n ℂ} (hH : Herm H) (A : Matrix n n ℂ) : rot H hH Aᴴ = (rot H hH A)ᴴ := by
  unfold rot; simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
lemma rot_sub {H : Matrix n n ℂ} (hH : Herm H) (A B : Matrix n n ℂ) : rot H hH (A - B) = rot H hH A - rot H hH B := by
  unfold rot; rw [mul_sub, sub_mul]
lemma rot_fcal {H : Matrix n n ℂ} (hH : Herm H) (f : ℝ → ℂ) : rot H hH (fcal H f) = diagonal fun i => f (eE H hH i) := by
  unfold rot; rw [fcal_def hH]
  calc _ = ((eU H hH)ᴴ * eU H hH) * (diagonal fun i => f (eE H hH i)) * ((eU H hH)ᴴ * eU H hH) := by simp only [mul_assoc]
    _ = _ := by rw [eU_mul', one_mul, mul_one]
lemma rot_H {H : Matrix n n ℂ} (hH : Herm H) : rot H hH H = diagonal fun i => (eE H hH i : ℂ) := by
  have := rot_fcal hH (fun x => (x:ℂ)); rwa [fcal_id hH] at this
lemma trace_rot {H : Matrix n n ℂ} (hH : Herm H) (A : Matrix n n ℂ) : (rot H hH A).trace = A.trace := by
  unfold rot; rw [trace_mul_cycle, eU_mul, one_mul]
/-- Gibbs weights -/
def gw (β : ℝ) (H : Matrix n n ℂ) (hH : Herm H) (i : n) : ℝ := Real.exp (-β * eE H hH i) / pf β H
lemma gib_eq {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (O : Matrix n n ℂ) :
    gib β H O = ∑ i, (gw β H hH i : ℂ) * rot H hH O i i := by
  unfold gib; rw [← trace_rot hH, rot_mul, gexp, rot_fcal, trace, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, diagonal_mul]; unfold gw; push_cast; ring

variable [Nonempty n]
lemma gw_pos {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (i : n) : 0 < gw β H hH i := div_pos (Real.exp_pos _) (pf_pos hH β)

lemma gib_star_mul {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (U F : Matrix n n ℂ) :
    gib β H (Uᴴ * F) = ∑ i, ∑ m, (gw β H hH i : ℂ) * (conj (rot H hH U m i) * rot H hH F m i) := by
  rw [gib_eq hH]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rot_mul, rot_star, mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [conjTranspose_apply]; rfl

lemma dG_eq {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (U : Matrix n n ℂ) :
    dG β H U = ∑ i, ∑ m, gw β H hH i * ‖rot H hH U m i‖^2 := by
  unfold dG; rw [gib_star_mul hH, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- relation `p_i = p_m e^{β(E_m - E_i)}` -/
lemma gw_rel {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (i m : n) :
    gw β H hH i = gw β H hH m * Real.exp (β * (eE H hH m - eE H hH i)) := by
  unfold gw; rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring

lemma dG_star_eq {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (U : Matrix n n ℂ) :
    dG β H Uᴴ = ∑ i, ∑ m, gw β H hH m * ‖rot H hH U m i‖^2 := by
  rw [dG_eq hH, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  rw [rot_star, conjTranspose_apply, norm_star]

lemma EG_eq {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (U : Matrix n n ℂ) :
    EG β H U = ∑ i, ∑ m, gw β H hH i * ((eE H hH m - eE H hH i) * ‖rot H hH U m i‖^2) := by
  unfold EG; rw [gib_star_mul hH, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [rot_sub, rot_mul, rot_mul, rot_H, sub_apply, diagonal_mul, mul_diagonal]
  have : conj (rot H hH U m i) * ((eE H hH m : ℂ) * rot H hH U m i - rot H hH U m i * (eE H hH i : ℂ))
      = (((eE H hH m - eE H hH i) * ‖rot H hH U m i‖^2 : ℝ) : ℂ) := by
    have h := Complex.mul_conj (rot H hH U m i)
    rw [Complex.normSq_eq_norm_sq] at h
    push_cast; push_cast at h; rw [← h]; ring
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- (H2) -/
theorem H_2_2_proof : H_2_2 := by
  intro n _ _ _ H U β hH hβ
  constructor
  · rw [dG_star_eq hH, EG_eq hH, ← sub_nonneg, sub_neg_eq_add, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun m _ => ?_
    set z := eE H hH m - eE H hH i
    have hm := gw_pos hH β m
    rw [gw_rel hH β i m]
    -- `p_m e^{βz} z + p_m/(eβ) ≥ 0`
    have key : 0 ≤ Real.exp (β * z) * z + 1 / (Real.exp 1 * β) := by
      have h1 := Real.add_one_le_exp (-(β*z) - 1)
      have h2 : -(β * z) ≤ Real.exp (-(β*z) - 1) := by linarith
      have h3 : -(β * z) * Real.exp (β * z) ≤ Real.exp (-1) := by
        calc _ ≤ Real.exp (-(β*z) - 1) * Real.exp (β * z) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (β * z) * z + 1 / (Real.exp 1 * β) = (Real.exp (-1) - -(β * z) * Real.exp (β * z)) / β := by
        rw [Real.exp_neg]; have := (Real.exp_pos 1).ne'; field_simp; ring
      rw [h4]; exact div_nonneg (by linarith) hβ.le
    have : gw β H hH m * Real.exp (β * z) * (z * ‖rot H hH U m i‖^2) + gw β H hH m * ‖rot H hH U m i‖^2 / (Real.exp 1 * β)
        = gw β H hH m * ‖rot H hH U m i‖^2 * (Real.exp (β * z) * z + 1 / (Real.exp 1 * β)) := by ring
    rw [this]; positivity
  · -- expand; `⟨[H', UU†]⟩ = 0`
    have r1 : ∀ A : Matrix n n ℂ, gib β H (H * A) = gib β H (A * H) := by
      intro A; unfold gib; congr 1
      have hc : gexp β H * H = H * gexp β H := fcal_comm hH _ rfl
      rw [← mul_assoc, hc, mul_assoc, trace_mul_comm, mul_assoc]
    have lin : ∀ A B : Matrix n n ℂ, gib β H (A - B) = gib β H A - gib β H B := by
      intro A B; unfold gib; rw [mul_sub, trace_sub, sub_div]
    have im0 : ∀ V : Matrix n n ℂ, ((EG β H V : ℝ) : ℂ) = gib β H (Vᴴ * (H * V - V * H)) := by
      intro V
      have hz : (gib β H (Vᴴ * (H * V - V * H))).im = 0 := by
        rw [gib_star_mul hH, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [rot_sub, rot_mul, rot_mul, rot_H, sub_apply, diagonal_mul, mul_diagonal]
        have : conj (rot H hH V m i) * ((eE H hH m : ℂ) * rot H hH V m i - rot H hH V m i * (eE H hH i : ℂ))
            = (((eE H hH m - eE H hH i) * ‖rot H hH V m i‖^2 : ℝ) : ℂ) := by
          have h := Complex.mul_conj (rot H hH V m i)
          rw [Complex.normSq_eq_norm_sq] at h
          push_cast; push_cast at h; rw [← h]; ring
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_im]
      unfold EG; exact Complex.ext rfl (by simp [hz])
    push_cast
    rw [im0, im0, conjTranspose_conjTranspose]
    unfold brk
    simp only [mul_sub, sub_mul, lin]
    have e1 := r1 (U * Uᴴ)
    simp only [mul_assoc] at e1 ⊢
    rw [e1]; ring

/-- `∫₀^β e^{-sz} ds` times the multiplier of (H3) is at least 1 -/
lemma mult_bound {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    1 ≤ (∫ s in (0:ℝ)..β, Real.exp (-(s * z))) * (z + (1 + Real.exp (-(β * z))) / β) := by
  by_cases hz : z = 0
  · subst hz; simp; field_simp; norm_num
  have hint : ∫ s in (0:ℝ)..β, Real.exp (-(s * z)) = (1 - Real.exp (-(β * z))) / z := by
    have hd : ∀ s ∈ Set.uIcc (0:ℝ) β, HasDerivAt (fun s => -(Real.exp (-(s*z)) / z)) (Real.exp (-(s * z))) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => -(s * z)) (-z) s := by simpa using ((hasDerivAt_id s).mul_const z).neg
      have h2 := (h1.exp.div_const z).neg
      convert h2 using 1; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(s * z))).intervalIntegrable _ _)]
    simp; ring
  rw [hint]
  set x := β * z with hx
  have hz' : z = x / β := by rw [hx]; field_simp
  have hx0 : x ≠ 0 := mul_ne_zero hβ.ne' hz
  have : (1 - Real.exp (-x)) / z * (z + (1 + Real.exp (-x)) / β) = (1 - Real.exp (-x)) * (x + 1 + Real.exp (-x)) / x := by
    rw [hz']; field_simp; ring
  rw [this]
  -- g(x) = (1-e^{-x})(x+1+e^{-x}) - x has the sign of x
  have hE : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have num : (1 - Real.exp (-x)) * (x + 1 + Real.exp (-x)) - x = Real.exp (-x) * (Real.exp x - Real.exp (-x) - x) := by
    have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    ring_nf; ring_nf at this; linear_combination -this
  rcases lt_or_gt_of_ne hx0 with h | h
  · rw [le_div_iff_of_neg h, one_mul]
    have h1 : Real.exp x - Real.exp (-x) - x ≤ 0 := by
      have := Real.add_one_le_exp (-x)
      have h2 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h.le
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-x)).le h1
    linarith
  · rw [le_div_iff₀ h, one_mul]
    have h1 : 0 ≤ Real.exp x - Real.exp (-x) - x := by
      have := Real.add_one_le_exp x
      have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have := mul_nonneg (Real.exp_pos (-x)).le h1
    linarith

/-- the Duhamel form in the eigenbasis -/
lemma chiF_eq {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) {F : Matrix n n ℂ} (hF : Herm F) :
    chiF β H F = ∑ i, ∑ m, gw β H hH i * ((∫ s in (0:ℝ)..β, Real.exp (-(s * (eE H hH m - eE H hH i)))) * ‖rot H hH F m i‖^2) := by
  have hrF : ∀ i m, rot H hH F i m = conj (rot H hH F m i) := by
    intro i m
    have : rot H hH F = (rot H hH F)ᴴ := by rw [← rot_star, show Fᴴ = F from hF]
    conv_lhs => rw [this]
    rfl
  have integrand : ∀ s : ℝ, (gib β H (gexp (-s) H * F * gexp s H * F)).re
      = ∑ i, ∑ m, gw β H hH i * (Real.exp (-(s * (eE H hH m - eE H hH i))) * ‖rot H hH F m i‖^2) := by
    intro s
    rw [gib_eq hH, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rot_mul, rot_mul, rot_mul, gexp, gexp, rot_fcal, rot_fcal, mul_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_diagonal, diagonal_mul, hrF i m]
    have h := Complex.mul_conj (rot H hH F m i)
    rw [Complex.normSq_eq_norm_sq] at h
    have e : (Real.exp (- -s * eE H hH i) : ℂ) * conj (rot H hH F m i) * (Real.exp (-s * eE H hH m) : ℂ) * rot H hH F m i
        = ((Real.exp (-(s * (eE H hH m - eE H hH i))) * ‖rot H hH F m i‖^2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← h, show -(s * (eE H hH m - eE H hH i)) = - -s * eE H hH i + -s * eE H hH m by ring,
        Real.exp_add]; push_cast; ring
    rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold chiF
  simp only [integrand]
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    · intro m _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · intro i _; exact (by fun_prop : Continuous _).intervalIntegrable _ _

/-- (H3) -/
theorem H_2_3_proof : H_2_3 := by
  intro n _ _ _ H U F β hH hF hβ
  rw [gib_star_mul hH, chiF_eq hH β hF, EG_eq hH, dG_eq hH, dG_star_eq hH]
  simp only [← Finset.sum_product']
  set S := (Finset.univ : Finset n) ×ˢ (Finset.univ : Finset n)
  let k : n × n → ℝ := fun x => ∫ s in (0:ℝ)..β, Real.exp (-(s * (eE H hH x.2 - eE H hH x.1)))
  have kpos : ∀ x, 0 < k x := fun x => intervalIntegral.intervalIntegral_pos_of_pos
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(s * (eE H hH x.2 - eE H hH x.1)))).intervalIntegrable _ _) (fun _ => Real.exp_pos _) hβ
  let p : n × n → ℝ := fun x => gw β H hH x.1
  have ppos : ∀ x, 0 < p x := fun x => gw_pos hH β _
  let a : n × n → ℝ := fun x => Real.sqrt (p x * k x) * ‖rot H hH F x.2 x.1‖
  let b : n × n → ℝ := fun x => Real.sqrt (p x / k x) * ‖rot H hH U x.2 x.1‖
  have step1 : ‖∑ x ∈ S, (gw β H hH x.1 : ℂ) * (conj (rot H hH U x.2 x.1) * rot H hH F x.2 x.1)‖ ≤ ∑ x ∈ S, a x * b x := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => le_of_eq ?_)
    have h1 : Real.sqrt (p x * k x) * Real.sqrt (p x / k x) = p x := by
      rw [← Real.sqrt_mul (mul_pos (ppos x) (kpos x)).le]
      rw [show p x * k x * (p x / k x) = p x ^ 2 by have := (kpos x).ne'; field_simp]
      exact Real.sqrt_sq (ppos x).le
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ppos x), RCLike.norm_conj]
    simp only [a, b]
    calc _ = p x * (‖rot H hH F x.2 x.1‖ * ‖rot H hH U x.2 x.1‖) := by ring
      _ = (Real.sqrt (p x * k x) * Real.sqrt (p x / k x)) * (‖rot H hH F x.2 x.1‖ * ‖rot H hH U x.2 x.1‖) := by rw [h1]
      _ = _ := by ring
  have step2 := Finset.sum_mul_sq_le_sq_mul_sq S a b
  have ha : ∑ x ∈ S, a x ^ 2 = ∑ x ∈ S, gw β H hH x.1 * (k x * ‖rot H hH F x.2 x.1‖^2) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [a]; rw [mul_pow, Real.sq_sqrt (mul_pos (ppos x) (kpos x)).le]; ring
  have hb : ∑ x ∈ S, b x ^ 2 ≤ ∑ x ∈ S, gw β H hH x.1 * ((eE H hH x.2 - eE H hH x.1) * ‖rot H hH U x.2 x.1‖^2)
      + (∑ x ∈ S, gw β H hH x.1 * ‖rot H hH U x.2 x.1‖^2 + ∑ x ∈ S, gw β H hH x.2 * ‖rot H hH U x.2 x.1‖^2) / β := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [b]; rw [mul_pow, Real.sq_sqrt (div_pos (ppos x) (kpos x)).le]
    set z := eE H hH x.2 - eE H hH x.1
    have hm := mult_bound hβ z
    have hk : 1 / k x ≤ z + (1 + Real.exp (-(β * z))) / β := by
      rw [div_le_iff₀ (kpos x), mul_comm]; exact hm
    have hp2 : gw β H hH x.2 = p x * Real.exp (-(β * z)) := by
      simp only [p]; rw [gw_rel hH β x.2 x.1]; congr 2; simp only [z]; ring
    rw [hp2]
    have := mul_le_mul_of_nonneg_left hk (mul_nonneg (ppos x).le (sq_nonneg ‖rot H hH U x.2 x.1‖))
    calc _ = p x * ‖rot H hH U x.2 x.1‖^2 * (1 / k x) := by ring
      _ ≤ _ := this
      _ = _ := by simp only [p]; ring
  calc _ ≤ (∑ x ∈ S, a x * b x)^2 := pow_le_pow_left₀ (norm_nonneg _) step1 2
    _ ≤ (∑ x ∈ S, a x ^ 2) * ∑ x ∈ S, b x ^ 2 := step2
    _ ≤ _ := by rw [ha]; exact mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg fun x _ => by have := ppos x; have := kpos x; positivity)
end Gen
#print axioms H_2_2_proof
#print axioms H_2_3_proof
end FH.HI
