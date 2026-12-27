/-
FH.HX_Tay: Taylor formula with remainder for conjugation by `e^S`, `S` anti-Hermitian:
`‖e^S B e^{-S} - ∑_{n<N} ad_S^n(B)/n!‖ ≤ ‖ad_S^N(B)‖/N!`.
-/
import FH.HR_Brk
import FH.HR_Rho

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
variable {n : Type*} [Fintype n] [DecidableEq n]
lemma fcal_scale {K : Matrix n n ℂ} (hK : Herm K) (t : ℝ) (f : ℝ → ℂ) : fcal ((t:ℂ) • K) f = eU K hK * diagonal (fun i => f (t * eE K hK i)) * (eU K hK)ᴴ := by
  have hB : Herm ((t:ℂ) • K) := hK.rsmul t
  have e0 : K * eU K hK = eU K hK * diagonal fun i => (eE K hK i : ℂ) := by
    nth_rewrite 1 [eU_spec K hK]; rw [mul_assoc, eU_mul', mul_one]
  have key : fcal ((t:ℂ) • K) f * eU K hK = eU K hK * diagonal fun i => f (t * eE K hK i) := by
    ext i j
    have e1 := fcal_eig hB f (eU K hK * diagonal (Pi.single j 1)) (t * eE K hK j) (by
      rw [smul_mul_assoc, ← mul_assoc, e0]; ext a b
      rw [Matrix.smul_apply, mul_diagonal, mul_diagonal, Matrix.smul_apply, mul_diagonal, smul_eq_mul, smul_eq_mul]
      by_cases hb : b = j
      · subst hb; simp; ring
      · simp [Pi.single_eq_of_ne hb])
    have := congrFun (congrFun e1 i) j
    rw [← mul_assoc, mul_diagonal, Matrix.smul_apply, mul_diagonal] at this
    simp only [Pi.single_eq_same, mul_one, smul_eq_mul] at this
    rw [this, mul_diagonal, mul_comm]
  rw [← key, mul_assoc, eU_mul, mul_one]
/-- entrywise derivative -/
def HD (F : ℝ → Matrix n n ℂ) (F' : Matrix n n ℂ) (t : ℝ) : Prop := ∀ i j, HasDerivAt (fun t => F t i j) (F' i j) t
lemma HD.mul {F G : ℝ → Matrix n n ℂ} {F' G' : Matrix n n ℂ} {t : ℝ} (h : HD F F' t) (h' : HD G G' t) : HD (fun t => F t * G t) (F' * G t + F t * G') t := fun i j => by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (h i k).mul (h' k j)
  simp only [mul_apply, Matrix.add_apply]; rw [← Finset.sum_add_distrib]; exact this
lemma HD.const (A : Matrix n n ℂ) (t : ℝ) : HD (fun _ => A) 0 t := fun i j => hasDerivAt_const _ _
variable {S : Matrix n n ℂ}
def Et (S : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := uexp ((t:ℂ) • S)
lemma Kh (h : Skew S) : Herm (-Complex.I • S) := by
  unfold Herm; rw [conjTranspose_smul, show Sᴴ = -S from h]; simp
lemma Et_eq (h : Skew S) (t : ℝ) : Et S t = eU _ (Kh h) * diagonal (fun i => Complex.exp (Complex.I * ((t * eE _ (Kh h) i : ℝ) : ℂ))) * (eU _ (Kh h))ᴴ := by
  rw [← fcal_scale (Kh h) t fun x => Complex.exp (Complex.I * x)]; unfold Et uexp; rw [smul_comm]
lemma Et_star (h : Skew S) (t : ℝ) : (Et S t)ᴴ = Et S (-t) := by
  rw [Et_eq h, Et_eq h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, mul_assoc]; congr 3
  funext i; simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
lemma Et_unit (h : Skew S) (t : ℝ) : Et S t * (Et S t)ᴴ = 1 ∧ (Et S t)ᴴ * Et S t = 1 := by
  have a := uexp_unit (h.rsmul t); exact ⟨a, mul_eq_one_comm.mp a⟩
lemma Et_zero (h : Skew S) : Et S 0 = 1 := by rw [Et_eq h]; simp [eU_mul]
lemma Et_der (h : Skew S) (t : ℝ) : HD (Et S) (S * Et S t) t ∧ HD (fun t => (Et S t)ᴴ) (-((Et S t)ᴴ * S)) t := by
  set U := eU _ (Kh h) with hU; set l := eE _ (Kh h) with hl
  have hS : S = U * diagonal (fun i => Complex.I * (l i : ℂ)) * Uᴴ := by
    have := eU_spec _ (Kh h)
    calc S = Complex.I • (-Complex.I • S) := by rw [smul_smul]; simp
      _ = Complex.I • (U * diagonal (fun i => (l i : ℂ)) * Uᴴ) := by rw [← this]
      _ = _ := by rw [← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hUU : Uᴴ * U = 1 := eU_mul' _ _
  have d : ∀ c : ℝ, HD (fun t => U * diagonal (fun i => Complex.exp (Complex.I * ((c * t * l i : ℝ) : ℂ))) * Uᴴ)
      (U * diagonal (fun i => (c:ℂ) * (Complex.I * (l i : ℂ)) * Complex.exp (Complex.I * ((c * t * l i : ℝ) : ℂ))) * Uᴴ) t := by
    intro c i j
    simp only [mul_apply (N := Uᴴ), mul_diagonal]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((c * t * l k : ℝ) : ℂ)) ((c:ℂ) * (Complex.I * (l k : ℂ))) t := by
      have : HasDerivAt (fun t : ℝ => ((c * t * l k : ℝ) : ℂ)) ((c * l k : ℝ) : ℂ) t := by
        apply HasDerivAt.ofReal_comp; have := ((hasDerivAt_id t).const_mul c).mul_const (l k); simpa using this
      have := this.const_mul Complex.I; convert this using 1; push_cast; ring
    have h2 := ((h1.cexp).const_mul (U i k)).mul_const (Uᴴ k j)
    convert h2 using 1; ring
  constructor
  · have := d 1
    have e : (fun t => U * diagonal (fun i => Complex.exp (Complex.I * ((1 * t * l i : ℝ) : ℂ))) * Uᴴ) = Et S := by funext t; rw [Et_eq h]; simp only [one_mul]; rfl
    rw [e] at this; convert this using 1
    have e2 : Et S t = U * diagonal (fun i => Complex.exp (Complex.I * ((t * l i : ℝ) : ℂ))) * Uᴴ := Et_eq h t
    calc _ = (U * diagonal (fun i => Complex.I * (l i : ℂ)) * Uᴴ) * (U * diagonal (fun i => Complex.exp (Complex.I * ((t * l i : ℝ) : ℂ))) * Uᴴ) := by rw [← hS, ← e2]
      _ = U * diagonal (fun i => Complex.I * (l i : ℂ)) * (Uᴴ * U) * diagonal (fun i => Complex.exp (Complex.I * ((t * l i : ℝ) : ℂ))) * Uᴴ := by simp only [mul_assoc]
      _ = _ := by rw [hUU, mul_one, mul_assoc U, diagonal_mul_diagonal]; simp
  · have := d (-1)
    have e : (fun t => U * diagonal (fun i => Complex.exp (Complex.I * ((-1 * t * l i : ℝ) : ℂ))) * Uᴴ) = fun t => (Et S t)ᴴ := by
      funext t; rw [Et_star h, Et_eq h]; congr 3; funext i; congr 3; push_cast; ring
    rw [e] at this; convert this using 1
    have e2 : (Et S t)ᴴ = U * diagonal (fun i => Complex.exp (Complex.I * ((-t * l i : ℝ) : ℂ))) * Uᴴ := by rw [Et_star h]; exact Et_eq h (-t)
    calc _ = -((U * diagonal (fun i => Complex.exp (Complex.I * ((-t * l i : ℝ) : ℂ))) * Uᴴ) * (U * diagonal (fun i => Complex.I * (l i : ℂ)) * Uᴴ)) := by rw [← hS, ← e2]
      _ = -(U * diagonal (fun i => Complex.exp (Complex.I * ((-t * l i : ℝ) : ℂ))) * (Uᴴ * U) * diagonal (fun i => Complex.I * (l i : ℂ)) * Uᴴ) := by simp only [mul_assoc]
      _ = _ := by
        rw [hUU, mul_one, mul_assoc U, diagonal_mul_diagonal, ← neg_mul, ← mul_neg]; congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
/-- iterated commutator -/
def adn (S : Matrix n n ℂ) : ℕ → Matrix n n ℂ → Matrix n n ℂ
  | 0, B => B
  | k+1, B => adn S k (brk S B)
lemma cj_der (h : Skew S) (B : Matrix n n ℂ) (t : ℝ) : HD (fun t => cj (Et S t) B) (cj (Et S t) (brk S B)) t := by
  have a := ((Et_der h t).1.mul (HD.const B t)).mul (Et_der h t).2
  have c : S * Et S t = Et S t * S := by
    exact (fcal_comm (Kh (h.rsmul t)) (fun t => Complex.exp (Complex.I * t)) (B := S) (by rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc])).symm
  convert a using 1
  unfold cj brk; rw [c, mul_zero, add_zero, mul_neg, ← sub_eq_add_neg, mul_sub, sub_mul]
  have c' : (Et S t)ᴴ * S = S * (Et S t)ᴴ := by
    have := congrArg conjTranspose c; rw [conjTranspose_mul, conjTranspose_mul, show Sᴴ = -S from h, mul_neg, neg_mul] at this; exact neg_injective this
  rw [c']; simp only [mul_assoc]
/-- operator norm from the form -/
lemma opN_form {A : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ v w : Vec n, (inner ℂ v (act A w) : ℂ).re ≤ c * (‖v‖ * ‖w‖)) : opN A ≤ c := by
  refine opN_le hc fun w => ?_
  have := h (act A w) w
  rw [inner_self_eq_norm_sq_to_K] at this
  have e : (((‖act A w‖ : ℝ) : ℂ)^2).re = ‖act A w‖^2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have this : ‖act A w‖^2 ≤ c * (‖act A w‖ * ‖w‖) := by rw [← e]; exact this
  rcases eq_or_lt_of_le (norm_nonneg (act A w)) with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left (by nlinarith) h0
lemma form_der {F : ℝ → Matrix n n ℂ} {F' : Matrix n n ℂ} {t : ℝ} (h : HD F F' t) (v w : Vec n) :
    HasDerivAt (fun t => (inner ℂ v (act (F t) w) : ℂ).re) (inner ℂ v (act F' w) : ℂ).re t := by
  have e : ∀ A : Matrix n n ℂ, (inner ℂ v (act A w) : ℂ) = ∑ i, ∑ j, A i j * (w j * conj (v i)) := fun A => by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_apply, RCLike.inner_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h i j).mul_const (w j * conj (v i))
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t this)
lemma opN_unit {U : Matrix n n ℂ} (h : U * Uᴴ = 1) (h' : Uᴴ * U = 1) (B : Matrix n n ℂ) : opN (cj U B) ≤ opN B := by
  have iso : ∀ V : Matrix n n ℂ, Vᴴ * V = 1 → ∀ v, ‖act V v‖ = ‖v‖ := fun V hV v => by
    have : (inner ℂ (act V v) (act V v) : ℂ) = inner ℂ v v := by rw [inner_act_left, ← act_mul, hV, act_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have : ‖act V v‖^2 = ‖v‖^2 := by exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp this
  refine opN_le (opN_nonneg _) fun v => ?_
  unfold cj; rw [act_mul, act_mul, iso U h']
  refine (norm_act_le _ _).trans ?_; rw [iso Uᴴ (by rw [conjTranspose_conjTranspose]; exact h)]
def tay (S B : Matrix n n ℂ) (N : ℕ) (t : ℝ) : Matrix n n ℂ := ∑ k ∈ Finset.range N, ((t^k / k.factorial : ℝ) : ℂ) • adn S k B
lemma tay_der (S B : Matrix n n ℂ) (N : ℕ) (t : ℝ) : HD (tay S B (N+1)) (tay S (brk S B) N t) t := by
  have e : tay S B (N+1) = fun t => (∑ k ∈ Finset.range N, ((t^(k+1) / (k+1).factorial : ℝ) : ℂ) • adn S k (brk S B)) + B := by
    funext t; unfold tay; rw [Finset.sum_range_succ']; congr 1; simp [adn]
  rw [e]; intro i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, tay, smul_eq_mul]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun k _ => ?_)
  refine HasDerivAt.mul_const ?_ _
  apply HasDerivAt.ofReal_comp
  have := (hasDerivAt_pow (k+1) t).div_const ((k+1).factorial : ℝ)
  convert this using 1
  rw [Nat.factorial_succ]; push_cast
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  have : (k:ℝ) + 1 ≠ 0 := by positivity
  field_simp
theorem taylor (h : Skew S) (N : ℕ) : ∀ (B : Matrix n n ℂ) (t : ℝ), 0 ≤ t → opN (cj (Et S t) B - tay S B N t) ≤ t^N / N.factorial * opN (adn S N B) := by
  induction N with
  | zero => intro B t ht; simp only [tay, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
            exact opN_unit (Et_unit h t).1 (Et_unit h t).2 B
  | succ N ih =>
    intro B t ht
    set c := opN (adn S (N+1) B) with hc
    have c0 : 0 ≤ c := opN_nonneg _
    refine opN_form (by positivity) fun v w => ?_
    set F : ℝ → Matrix n n ℂ := fun t => cj (Et S t) B - tay S B (N+1) t with hF
    have hd : ∀ t, HD F (cj (Et S t) (brk S B) - tay S (brk S B) N t) t := fun t i j => (cj_der h B t i j).sub (tay_der S B N t i j)
    let f : ℝ → ℝ := fun t => (inner ℂ v (act (F t) w) : ℂ).re - t^(N+1) / (N+1).factorial * (c * (‖v‖ * ‖w‖))
    have fd : ∀ t, HasDerivAt f ((inner ℂ v (act (cj (Et S t) (brk S B) - tay S (brk S B) N t) w) : ℂ).re - t^N / N.factorial * (c * (‖v‖ * ‖w‖))) t := fun t => by
      refine (form_der (hd t) v w).sub (HasDerivAt.mul_const ?_ _)
      have := (hasDerivAt_pow (N+1) t).div_const ((N+1).factorial : ℝ)
      convert this using 1
      rw [Nat.factorial_succ]; push_cast
      have : (N.factorial : ℝ) ≠ 0 := by positivity
      have : (N:ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have key := Convex.image_sub_le_mul_sub_of_deriv_le (D := Set.Icc 0 t) (convex_Icc 0 t) (f := f) (C := 0)
      (fun x _ => (fd x).continuousAt.continuousWithinAt) (fun x _ => (fd x).differentiableAt.differentiableWithinAt) (fun x hx => by
        rw [interior_Icc] at hx; rw [(fd x).deriv]
        have a := ih (brk S B) x hx.1.le
        have b : (inner ℂ v (act (cj (Et S x) (brk S B) - tay S (brk S B) N x) w) : ℂ).re ≤ ‖v‖ * ((x^N / N.factorial * c) * ‖w‖) :=
          (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((norm_act_le _ _).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))) (norm_nonneg _)))
        nlinarith)
      0 (Set.left_mem_Icc.mpr ht) t (Set.right_mem_Icc.mpr ht) ht
    have f0 : f 0 = 0 := by
      have : F 0 = 0 := by
        rw [hF]; simp only; unfold cj tay; rw [Et_zero h, one_mul, conjTranspose_one, mul_one, Finset.sum_range_succ']; simp [adn]
      simp only [f, this]; have : act (0 : Matrix n n ℂ) w = 0 := by have := act_smul (0:ℂ) (0 : Matrix n n ℂ) w; simpa using this
      rw [this]; simp
    rw [f0] at key; simp only [f, sub_zero, zero_mul] at key; linarith
#print axioms taylor
end FH.HX
