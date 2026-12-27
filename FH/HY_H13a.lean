/-
FH.HY_H13a: the algebraic and combinatorial steps of Section H.4 to H.6 (Lemmas H.8(b), H.10(c),(d), H.12, Theorem H.13), each as a finite statement.  PROVED, no named hypothesis.
 `mixed4`, `mixed4_split`: the fourth mixed derivative of `e^W` is the sum over the 15 set partitions; the four that do not join `{a_i,v_x}` with `{a_j,v_y}` are a product, the other 11 are items 1 to 11.
 `sq_im`: the square of an imaginary number is `≤ 0`.  `tr_pos`: positivity of the exact second derivative in (c).
 `conserve`: summation by parts on a closed history (proof of (H11)).  `prefix_dyadic`: the chaining step of (d).
 `dbl`: the outer terms in the third derivative of H.12.  `item5_bare`, `schur`, `item6`: the Cauchy and Schur steps of items 5, 6.
No axioms, no `sorry`.
-/
import FH.HX_TL
open MeasureTheory Matrix FH.HI
set_option linter.all false
noncomputable section
namespace FH.HY
/-! ## The 15 partitions -/
section part
/-- first mixed derivatives: `W` is represented by its values `w_S`, `S ⊆ {1,2,3,4}`, that is by the multi-affine part, which is all that a mixed derivative sees.  Derivatives are taken one variable at a time. -/
def mW (w : Finset (Fin 4) → ℂ) (x : Fin 4 → ℂ) : ℂ := ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, x i
/-- sum over the 15 set partitions of `{0,1,2,3}` (`0 = a_i`, `1 = v_x`, `2 = a_j`, `3 = v_y`) -/
def p15 (w : Finset (Fin 4) → ℂ) : ℂ :=
  w {0} * w {1} * w {2} * w {3} + w {0,1} * w {2} * w {3} + w {0} * w {1} * w {2,3} + w {0,1} * w {2,3} +
  (w {0,2} * w {1} * w {3} + w {1,3} * w {0} * w {2} + w {0,3} * w {1} * w {2} + w {1,2} * w {0} * w {3} + w {0,2} * w {1,3} + w {0,3} * w {1,2} +
    w {0,1,2} * w {3} + w {0,2,3} * w {1} + w {0,1,3} * w {2} + w {1,2,3} * w {0} + w {0,1,2,3})
/-- the four partitions that do not join the pairs form a product; eleven remain -/
theorem mixed4_split (w : Finset (Fin 4) → ℂ) : p15 w = (w {0} * w {1} + w {0,1}) * (w {2} * w {3} + w {2,3}) +
    (w {0,2} * w {1} * w {3} + w {1,3} * w {0} * w {2} + w {0,3} * w {1} * w {2} + w {1,2} * w {0} * w {3} + w {0,2} * w {1,3} + w {0,3} * w {1,2} +
    w {0,1,2} * w {3} + w {0,2,3} * w {1} + w {0,1,3} * w {2} + w {1,2,3} * w {0} + w {0,1,2,3}) := by unfold p15; ring
/-- derivative of `e^{a + x b}` times an affine function -/
lemma dexp (a b p q : ℂ) : deriv (fun x : ℂ => (p + x * q) * Complex.exp (a + x * b)) 0 = (q + p * b) * Complex.exp a := by
  have h : HasDerivAt (fun x : ℂ => (p + x * q) * Complex.exp (a + x * b)) ((q + p * b) * Complex.exp a) 0 := by
    have h1 : HasDerivAt (fun x : ℂ => p + x * q) q 0 := by simpa using ((hasDerivAt_id (0:ℂ)).mul_const q).const_add p
    have h2 : HasDerivAt (fun x : ℂ => Complex.exp (a + x * b)) (Complex.exp a * b) 0 := by
      have : HasDerivAt (fun x : ℂ => a + x * b) b 0 := by simpa using ((hasDerivAt_id (0:ℂ)).mul_const b).const_add a
      simpa using this.cexp
    refine (h1.mul h2).congr_deriv ?_
    simp only [zero_mul, add_zero]; ring
  exact h.deriv
/-- quadratic prefactor -/
lemma dexp' (f : ℂ → ℂ) {p q : ℂ} (hf : HasDerivAt f q 0) (hp : f 0 = p) (a b : ℂ) : deriv (fun x : ℂ => f x * Complex.exp (a + x * b)) 0 = (q + p * b) * Complex.exp a := by
  have h2 : HasDerivAt (fun x : ℂ => Complex.exp (a + x * b)) (Complex.exp a * b) 0 := by
    have : HasDerivAt (fun x : ℂ => a + x * b) b 0 := by simpa using ((hasDerivAt_id (0:ℂ)).mul_const b).const_add a
    simpa using this.cexp
  refine ((hf.mul h2).congr_deriv ?_).deriv
  simp only [zero_mul, add_zero]; rw [hp]; ring
lemma mW_eq (w : Finset (Fin 4) → ℂ) (x0 x1 x2 x3 : ℂ) : mW w ![x0,x1,x2,x3] =
    w ∅ + w {0} * x0 + w {1} * x1 + w {2} * x2 + w {3} * x3 + w {0,1} * (x0*x1) + w {0,2} * (x0*x2) + w {0,3} * (x0*x3) + w {1,2} * (x1*x2) + w {1,3} * (x1*x3) + w {2,3} * (x2*x3)
    + w {0,1,2} * (x0*x1*x2) + w {0,1,3} * (x0*x1*x3) + w {0,2,3} * (x0*x2*x3) + w {1,2,3} * (x1*x2*x3) + w {0,1,2,3} * (x0*x1*x2*x3) := by
  have u : (Finset.univ : Finset (Finset (Fin 4))) = {∅, {0}, {1}, {2}, {3}, {0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}, {0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}, {0,1,2,3}} := by decide
  unfold mW; rw [u]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have p2 : ∀ i j : Fin 4, i ≠ j → ∏ k ∈ ({i,j} : Finset (Fin 4)), ![x0,x1,x2,x3] k = ![x0,x1,x2,x3] i * ![x0,x1,x2,x3] j := fun i j h => Finset.prod_pair h
  have p3 : ∀ i j l : Fin 4, i ∉ ({j,l} : Finset (Fin 4)) → j ≠ l → ∏ k ∈ ({i,j,l} : Finset (Fin 4)), ![x0,x1,x2,x3] k = ![x0,x1,x2,x3] i * (![x0,x1,x2,x3] j * ![x0,x1,x2,x3] l) := fun i j l h h' => by rw [Finset.prod_insert h, Finset.prod_pair h']
  have p4 : ∏ k ∈ ({0,1,2,3} : Finset (Fin 4)), ![x0,x1,x2,x3] k = x0 * (x1 * (x2 * x3)) := by rw [Finset.prod_insert (by decide), p3 1 2 3 (by decide) (by decide)]; rfl
  rw [p4, p2 0 1 (by decide), p2 0 2 (by decide), p2 0 3 (by decide), p2 1 2 (by decide), p2 1 3 (by decide), p2 2 3 (by decide), p3 0 1 2 (by decide) (by decide), p3 0 1 3 (by decide) (by decide), p3 0 2 3 (by decide) (by decide), p3 1 2 3 (by decide) (by decide)]
  simp only [Finset.prod_empty, Finset.prod_singleton]
  have v0 : ![x0,x1,x2,x3] 0 = x0 := rfl
  have v1 : ![x0,x1,x2,x3] 1 = x1 := rfl
  have v2 : ![x0,x1,x2,x3] 2 = x2 := rfl
  have v3 : ![x0,x1,x2,x3] 3 = x3 := rfl
  rw [v0, v1, v2, v3]
  ring
/-- **the fourth mixed derivative of `e^W` at 0** -/
theorem mixed4 (w : Finset (Fin 4) → ℂ) :
    deriv (fun x3 => deriv (fun x2 => deriv (fun x1 => deriv (fun x0 => Complex.exp (mW w ![x0,x1,x2,x3])) 0) 0) 0) 0 = p15 w * Complex.exp (w ∅) := by
  have d0 : ∀ x1 x2 x3 : ℂ, deriv (fun x0 => Complex.exp (mW w ![x0,x1,x2,x3])) 0 =
      (w {0} + w {0,1}*x1 + w {0,2}*x2 + w {0,3}*x3 + w {0,1,2}*(x1*x2) + w {0,1,3}*(x1*x3) + w {0,2,3}*(x2*x3) + w {0,1,2,3}*(x1*x2*x3)) *
        Complex.exp (w ∅ + w {1}*x1 + w {2}*x2 + w {3}*x3 + w {1,2}*(x1*x2) + w {1,3}*(x1*x3) + w {2,3}*(x2*x3) + w {1,2,3}*(x1*x2*x3)) := fun x1 x2 x3 => by
    have := dexp (w ∅ + w {1}*x1 + w {2}*x2 + w {3}*x3 + w {1,2}*(x1*x2) + w {1,3}*(x1*x3) + w {2,3}*(x2*x3) + w {1,2,3}*(x1*x2*x3)) (w {0} + w {0,1}*x1 + w {0,2}*x2 + w {0,3}*x3 + w {0,1,2}*(x1*x2) + w {0,1,3}*(x1*x3) + w {0,2,3}*(x2*x3) + w {0,1,2,3}*(x1*x2*x3)) 1 0
    rw [show (fun x0 => Complex.exp (mW w ![x0,x1,x2,x3])) = _ from funext fun x0 => ?_, this]
    · ring
    · rw [mW_eq]; rw [mul_zero, add_zero, one_mul]; congr 1; ring
  simp only [d0]
  have d1 : ∀ x2 x3 : ℂ, deriv (fun x1 => (w {0} + w {0,1}*x1 + w {0,2}*x2 + w {0,3}*x3 + w {0,1,2}*(x1*x2) + w {0,1,3}*(x1*x3) + w {0,2,3}*(x2*x3) + w {0,1,2,3}*(x1*x2*x3)) *
        Complex.exp (w ∅ + w {1}*x1 + w {2}*x2 + w {3}*x3 + w {1,2}*(x1*x2) + w {1,3}*(x1*x3) + w {2,3}*(x2*x3) + w {1,2,3}*(x1*x2*x3))) 0 =
      ((w {0,1} + w {0,1,2}*x2 + w {0,1,3}*x3 + w {0,1,2,3}*(x2*x3)) + (w {0} + w {0,2}*x2 + w {0,3}*x3 + w {0,2,3}*(x2*x3)) * (w {1} + w {1,2}*x2 + w {1,3}*x3 + w {1,2,3}*(x2*x3))) *
        Complex.exp (w ∅ + w {2}*x2 + w {3}*x3 + w {2,3}*(x2*x3)) := fun x2 x3 => by
    rw [← dexp]; congr 1; funext x1; congr 1
    · ring
    · congr 1; ring
  simp only [d1]
  have d2 : ∀ x3 : ℂ, deriv (fun x2 => ((w {0,1} + w {0,1,2}*x2 + w {0,1,3}*x3 + w {0,1,2,3}*(x2*x3)) + (w {0} + w {0,2}*x2 + w {0,3}*x3 + w {0,2,3}*(x2*x3)) * (w {1} + w {1,2}*x2 + w {1,3}*x3 + w {1,2,3}*(x2*x3))) *
        Complex.exp (w ∅ + w {2}*x2 + w {3}*x3 + w {2,3}*(x2*x3))) 0 =
      ((w {0,1,2} + w {0,1,2,3}*x3 + (w {0,2} + w {0,2,3}*x3) * (w {1} + w {1,3}*x3) + (w {0} + w {0,3}*x3) * (w {1,2} + w {1,2,3}*x3)) + (w {0,1} + w {0,1,3}*x3 + (w {0} + w {0,3}*x3) * (w {1} + w {1,3}*x3)) * (w {2} + w {2,3}*x3)) *
        Complex.exp (w ∅ + x3 * w {3}) := fun x3 => by
    have aff : ∀ a b : ℂ, HasDerivAt (fun x : ℂ => a + x * b) b 0 := fun a b => by simpa using ((hasDerivAt_id (0:ℂ)).mul_const b).const_add a
    have h := ((aff (w {0,1} + w {0,1,3}*x3) (w {0,1,2} + w {0,1,2,3}*x3)).add ((aff (w {0} + w {0,3}*x3) (w {0,2} + w {0,2,3}*x3)).mul (aff (w {1} + w {1,3}*x3) (w {1,2} + w {1,2,3}*x3))))
    have := dexp' _ h rfl (w ∅ + x3 * w {3}) (w {2} + w {2,3}*x3)
    rw [show (fun x2 => ((w {0,1} + w {0,1,2}*x2 + w {0,1,3}*x3 + w {0,1,2,3}*(x2*x3)) + (w {0} + w {0,2}*x2 + w {0,3}*x3 + w {0,2,3}*(x2*x3)) * (w {1} + w {1,2}*x2 + w {1,3}*x3 + w {1,2,3}*(x2*x3))) *
        Complex.exp (w ∅ + w {2}*x2 + w {3}*x3 + w {2,3}*(x2*x3))) = _ from funext fun x2 => ?_, this]
    · simp only [Pi.add_apply, Pi.mul_apply, zero_mul, add_zero]; ring
    · simp only [Pi.add_apply, Pi.mul_apply]; congr 1
      · ring
      · congr 1; ring
  simp only [d2]
  have aff : ∀ a b : ℂ, HasDerivAt (fun x : ℂ => a + b * x) b 0 := fun a b => by simpa using ((hasDerivAt_id (0:ℂ)).const_mul b).const_add a
  have h := (((aff (w {0,1,2}) (w {0,1,2,3})).add ((aff (w {0,2}) (w {0,2,3})).mul (aff (w {1}) (w {1,3})))).add ((aff (w {0}) (w {0,3})).mul (aff (w {1,2}) (w {1,2,3})))).add
    (((aff (w {0,1}) (w {0,1,3})).add ((aff (w {0}) (w {0,3})).mul (aff (w {1}) (w {1,3})))).mul (aff (w {2}) (w {2,3})))
  have := dexp' _ h rfl (w ∅) (w {3})
  refine this.trans ?_
  simp only [Pi.add_apply, Pi.mul_apply, mul_zero, add_zero]; unfold p15; ring
/-- a purely imaginary number has a square `≤ 0`; so has its integral -/
theorem sq_im {z : ℂ} (h : z.re = 0) : (z * z).re ≤ 0 := by rw [Complex.mul_re, h]; nlinarith [mul_self_nonneg z.im]
theorem sq_im_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (z : Ω → ℂ) (h : ∀ ω, (z ω).re = 0) : ∫ ω, (z ω * z ω).re ∂P ≤ 0 := integral_nonpos fun ω => sq_im (h ω)
end part
/-! ## Positivity, (c) -/
section pos
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- `Tr(e^{-aY} J e^{-bY} J) ≥ 0` for Hermitian `J` -/
theorem tr_pos {Y J : Matrix n n ℂ} (hY : Herm Y) (hJ : Herm J) (a b : ℝ) : 0 ≤ (gexp a Y * J * gexp b Y * J).trace.re := by
  have sq : ∀ c : ℝ, gexp c Y = gexp (c/2) Y * gexp (c/2) Y := fun c => by
    unfold gexp; rw [fcal_mul hY]; congr 1; funext x; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hg : ∀ c : ℝ, (gexp c Y)ᴴ = gexp c Y := fun c => by unfold gexp; rw [fcal_star hY]; congr 1; funext x; exact Complex.conj_ofReal _
  have e : (gexp a Y * J * gexp b Y * J).trace = ((gexp (b/2) Y * J * gexp (a/2) Y)ᴴ * (gexp (b/2) Y * J * gexp (a/2) Y)).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, hg, hg, show Jᴴ = J from hJ, sq a, sq b]
    rw [show gexp (a/2) Y * gexp (a/2) Y * J * (gexp (b/2) Y * gexp (b/2) Y) * J = gexp (a/2) Y * (gexp (a/2) Y * J * gexp (b/2) Y * (gexp (b/2) Y * J)) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]
  set M := gexp (b/2) Y * J * gexp (a/2) Y
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [diag_apply, mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]; exact Complex.normSq_nonneg _
/-- the outer terms of the third derivative in H.12: `W²O + 2WOW + OW² = 4WOW + [W,[W,O]]` -/
theorem dbl (W O : Matrix n n ℂ) : W * W * O + (2:ℂ) • (W * O * W) + O * W * W = (4:ℂ) • (W * O * W) + brk W (brk W O) := by
  unfold brk; rw [show (4:ℂ) = 2 + 2 by norm_num, add_smul, two_smul ℂ (W * O * W)]; noncomm_ring
end pos
/-! ## Conservation, the finite identity behind (H11) -/
/-- on a history with `m` events, occupation `n_k` before event `k`, and event `k` moving charge along the edge flow `j_k` (divergence `n_{k+1} - n_k`), the change of `∑ g_x n_x` is the inflow -/
theorem conserve {V E : Type*} [Fintype V] [Fintype E] (s t : E → V) [DecidableEq V] (g : V → ℝ) (n : ℕ → V → ℝ) (j : ℕ → E → ℝ)
    (h : ∀ k x, n (k+1) x - n k x = ∑ e, j k e * ((if t e = x then 1 else 0) - if s e = x then 1 else 0)) (m : ℕ) :
    ∑ x, g x * (n m x - n 0 x) = ∑ e, (g (t e) - g (s e)) * ∑ k ∈ Finset.range m, j k e := by
  have one : ∀ k, ∑ x, g x * (n (k+1) x - n k x) = ∑ e, (g (t e) - g (s e)) * j k e := fun k => by
    simp only [h, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have : ∀ x, g x * (j k e * ((if t e = x then 1 else 0) - if s e = x then 1 else 0)) = (if t e = x then g x * j k e else 0) - if s e = x then g x * j k e else 0 := fun x => by split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
  have tel : ∀ x, n m x - n 0 x = ∑ k ∈ Finset.range m, (n (k+1) x - n k x) := fun x => (Finset.sum_range_sub (fun k => n k x) m).symm
  simp only [tel, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [one]
  rw [Finset.sum_comm]
/-! ## Chaining, (d) -/
/-- sum over the dyadic interval `I = [i 2^k, (i+1) 2^k)` -/
def dy (x : ℕ → ℝ) (k i : ℕ) : ℝ := ∑ l ∈ Finset.Ico (i * 2^k) ((i+1) * 2^k), x l
/-- **a prefix uses at most one dyadic interval of each depth**: every prefix sum is at most the sum over the depths of the `ℓ²` norms -/
theorem prefix_dyadic (x : ℕ → ℝ) : ∀ (K m : ℕ), m ≤ 2^K → |∑ l ∈ Finset.range m, x l| ≤ ∑ k ∈ Finset.range (K+1), Real.sqrt (∑ i ∈ Finset.range (2^(K-k)), (dy x k i)^2) := by
  have one : ∀ k i M, i < 2^(M-k) → |dy x k i| ≤ Real.sqrt (∑ i ∈ Finset.range (2^(M-k)), (dy x k i)^2) := fun k i M h => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => (dy x k i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_range.2 h))
  have gen : ∀ K q m : ℕ, m < 2^K → ∀ M, q < 2^(M-K) → K ≤ M → |∑ l ∈ Finset.Ico (q * 2^K) (q * 2^K + m), x l| ≤ ∑ k ∈ Finset.range K, Real.sqrt (∑ i ∈ Finset.range (2^(M-k)), (dy x k i)^2) := by
    intro K
    induction K with
    | zero =>
      intro q m hm M hq hK
      have : m = 0 := by rw [pow_zero] at hm; omega
      subst this; simp
    | succ K ih =>
      intro q m hm M hq hK
      have e2 : 2^(M-K) = 2 * 2^(M-(K+1)) := by rw [← pow_succ']; congr 1; omega
      have e3 : 2^(K+1) = 2 * 2^K := pow_succ' 2 K
      have p : q * 2^(K+1) = 2*q * 2^K := by rw [pow_succ]; ring
      rw [Finset.sum_range_succ, p]
      by_cases h : m < 2^K
      · exact (ih (2*q) m h M (by rw [e2]; omega) (by omega)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      · push_neg at h
        have a := ih (2*q+1) (m - 2^K) (by omega) M (by rw [e2]; omega) (by omega)
        have b := one K (2*q) M (by rw [e2]; omega)
        have c : (2*q+1) * 2^K = 2*q*2^K + 2^K := by ring
        have s : ∑ l ∈ Finset.Ico (2*q*2^K) (2*q*2^K + m), x l = dy x K (2*q) + ∑ l ∈ Finset.Ico ((2*q+1)*2^K) ((2*q+1)*2^K + (m - 2^K)), x l := by
          unfold dy
          rw [Finset.sum_Ico_consecutive _ (by rw [c]; omega) (by omega)]
          congr 2; rw [c]; omega
        rw [s]; exact (abs_add_le _ _).trans (by linarith)
  intro K m hm
  rw [Finset.sum_range_succ]
  rcases hm.lt_or_eq with h | h
  · have := gen K 0 m h K (by simp) le_rfl
    rw [zero_mul, zero_add, Nat.Ico_zero_eq_range] at this
    exact this.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · have := one K 0 K (by simp)
    have e : dy x K 0 = ∑ l ∈ Finset.range m, x l := by unfold dy; rw [zero_mul, zero_add, one_mul, Nat.Ico_zero_eq_range, h]
    rw [e] at this
    exact this.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
/-! ## Items 5 and 6 of the proof of Theorem H.13 -/
section items
variable {ι : Type*} [Fintype ι]
/-- item 5, bare part: the first kernel is diagonal -/
theorem item5_bare (g g' k : ι → ℝ) {C G : ℝ} (hC : 0 ≤ C) (hk : ∀ i, 0 ≤ k i ∧ k i ≤ C) (hg : ∑ i, (g i)^2 ≤ G) (hg' : ∑ i, (g' i)^2 ≤ G) : |∑ i, g i * g' i * (4 * k i)| ≤ 4 * C * G := by
  have : ∀ i, |g i * g' i * (4 * k i)| ≤ 2 * C * ((g i)^2 + (g' i)^2) := fun i => by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [(hk i).1] : 0 ≤ 4 * k i)]
    have h : |g i| * |g' i| ≤ ((g i)^2 + (g' i)^2) / 2 := by nlinarith [sq_nonneg (|g i| - |g' i|), sq_abs (g i), sq_abs (g' i)]
    calc |g i| * |g' i| * (4 * k i) ≤ ((g i)^2 + (g' i)^2) / 2 * (4 * C) := mul_le_mul h (by linarith [(hk i).2]) (by linarith [(hk i).1]) (by positivity)
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => this i).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  nlinarith
/-- item 5, correction part, and items 1, 3, 4: Schur's test with row and column sums at most `δ` -/
theorem schur (k : ι → ι → ℝ) (g g' : ι → ℝ) {δ : ℝ} (r : ∀ i, ∑ j, |k i j| ≤ δ) (c : ∀ j, ∑ i, |k i j| ≤ δ) : |∑ i, ∑ j, g i * k i j * g' j| ≤ δ / 2 * (∑ i, (g i)^2 + ∑ j, (g' j)^2) := by
  have t : ∀ i j, |g i * k i j * g' j| ≤ (g i)^2 / 2 * |k i j| + (g' j)^2 / 2 * |k i j| := fun i j => by
    rw [abs_mul, abs_mul]
    have h : |g i| * |g' j| ≤ (g i)^2/2 + (g' j)^2/2 := by nlinarith [sq_nonneg (|g i| - |g' j|), sq_abs (g i), sq_abs (g' j)]
    have := mul_le_mul_of_nonneg_right h (abs_nonneg (k i j)); nlinarith
  calc |∑ i, ∑ j, g i * k i j * g' j| ≤ ∑ i, ∑ j, ((g i)^2 / 2 * |k i j| + (g' j)^2 / 2 * |k i j|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => t i j))
    _ = ∑ i, (g i)^2 / 2 * ∑ j, |k i j| + ∑ j, (g' j)^2 / 2 * ∑ i, |k i j| := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_comm
    _ ≤ ∑ i, (g i)^2 / 2 * δ + ∑ j, (g' j)^2 / 2 * δ := add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (r i) (by positivity)) (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (c j) (by positivity))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div]; ring
/-- item 6: Cauchy in `(i,j)`, from the column bound of Lemma H.11 -/
theorem item6 (a b : ι → ι → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ i, ∑ j, (a i j)^2 ≤ A^2) (hb : ∀ j, ∑ i, (b i j)^2 ≤ B^2) : ∑ i, ∑ j, |a i j| * |b i j| ≤ Fintype.card ι * (A * B) := by
  have s : ∀ f h : ι × ι → ℝ, ∑ p, |f p| * |h p| ≤ Real.sqrt (∑ p, (f p)^2) * Real.sqrt (∑ p, (h p)^2) := fun f h => by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => |f p|) (fun p => |h p|)
    simpa only [sq_abs] using this
  have h := s (fun p => a p.1 p.2) (fun p => b p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type_right] at h
  refine h.trans ?_
  have n0 : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have e1 : ∑ i, ∑ j, (a i j)^2 ≤ Fintype.card ι * A^2 := (Finset.sum_le_sum fun i _ => ha i).trans (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have e2 : ∑ j, ∑ i, (b i j)^2 ≤ Fintype.card ι * B^2 := (Finset.sum_le_sum fun i _ => hb i).trans (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  calc _ ≤ Real.sqrt (Fintype.card ι * A^2) * Real.sqrt (Fintype.card ι * B^2) := mul_le_mul (Real.sqrt_le_sqrt e1) (Real.sqrt_le_sqrt e2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul n0, Real.sqrt_mul n0, Real.sqrt_sq hA, Real.sqrt_sq hB, mul_mul_mul_comm, Real.mul_self_sqrt n0]
end items
end FH.HY
#print axioms FH.HY.mixed4
#print axioms FH.HY.tr_pos
#print axioms FH.HY.conserve
#print axioms FH.HY.prefix_dyadic
#print axioms FH.HY.schur
#print axioms FH.HY.item6
