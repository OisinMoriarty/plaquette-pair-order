/-
FH.P_Exp: the exponential `E` of complex matrices (FH.HX_TL): products, adjoints, unitary conjugation, tensor products, reality, derivatives of its trace, smoothness;
`uexp S = E S` for skew `S`; `cx` of the real exponential. Used for the model of Part G as a definite object (FH.P_Model). No axioms, no `sorry`.
-/
import FH.HX_SD
import FH.HX_TL
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH.HI FH.HR FH.HX
export FH.HX.Pm (E)
variable {n : Type} [Fintype n] [DecidableEq n]

section N
open FH.AR
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] nrg nal nalR cpl
lemma E_add {A B : Matrix n n ℂ} (h : A * B = B * A) : E (A + B) = E A * E B := NormedSpace.exp_add_of_commute (𝕂 := ℝ) h
lemma E_zero : E (0 : Matrix n n ℂ) = 1 := NormedSpace.exp_zero
lemma E_unit (u : (Matrix n n ℂ)ˣ) (A : Matrix n n ℂ) : E ((u : Matrix n n ℂ) * A * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) = (u : Matrix n n ℂ) * E A * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := NormedSpace.exp_units_conj ℝ u A
/-- entrywise differentiable families of matrices -/
def Dm (f : ℝ → Matrix n n ℂ) : Prop := ∀ i j, Differentiable ℝ fun x => f x i j
lemma Dm.norm {f : ℝ → Matrix n n ℂ} (hf : Dm f) : Differentiable ℝ f := by
  have e : f = fun x => ∑ i, ∑ j, f x i j • (Matrix.single i j (1:ℂ)) := by
    funext x; nth_rewrite 1 [Matrix.matrix_eq_sum_single (f x)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ?_
  exact (hf i j).smul_const _
lemma Dm.exp {f : ℝ → Matrix n n ℂ} (hf : Dm f) : Dm fun x => E (f x) := fun i j => by
  have h : Differentiable ℝ fun x => NormedSpace.exp ℝ (f x) := fun x =>
    ((NormedSpace.exp_analytic (𝕂 := ℝ) (f x)).differentiableAt).comp x (hf.norm x)
  exact (ent i j).differentiable.comp h
end N
lemma E_neg_mul (A : Matrix n n ℂ) : E (-A) * E A = 1 := by rw [← E_add (by simp), neg_add_cancel, E_zero]
lemma E_mul_neg (A : Matrix n n ℂ) : E A * E (-A) = 1 := by rw [← E_add (by simp), add_neg_cancel, E_zero]
lemma E_cj {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) (A : Matrix n n ℂ) : cj U (E A) = E (cj U A) := (E_unit ⟨U, Uᴴ, h1, h2⟩ A).symm
lemma E_star (A : Matrix n n ℂ) : (E A)ᴴ = E Aᴴ := by
  ext i j
  refine HasSum.unique ?_ (Pm.E_sum Aᴴ i j)
  have := (Pm.E_sum A j i).star
  convert this using 2 with k
  rw [← conjTranspose_pow, conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
lemma RM.pow {A : Matrix n n ℂ} (h : RM A) (k : ℕ) : RM (A ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact RM.one
  | succ k ih => rw [pow_succ]; exact ih.mul h
lemma RM.expE {A : Matrix n n ℂ} (h : RM A) : RM (E A) := fun i j => by
  refine HasSum.unique ?_ (Pm.E_sum A i j)
  have := (Pm.E_sum A i j).star
  convert this using 2 with k
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, RM.pow h k i j]
lemma E_cx (A : Matrix n n ℝ) : cx (NormedSpace.exp ℝ A) = E (cx A) := by
  have cp : ∀ k : ℕ, cx A ^ k = cx (A ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, cx_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, cx_mul]
  have a : ∀ i j, HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹ * (A ^ k) i j : ℝ) : ℂ)) (E (cx A) i j) := fun i j => by
    convert Pm.E_sum (cx A) i j using 2 with k
    rw [cp, cx_ap]; push_cast; ring
  have m : NormedSpace.exp ℝ A = Matrix.of fun i j => (E (cx A) i j).re := by
    rw [NormedSpace.exp_eq_tsum]
    refine HasSum.tsum_eq (Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => ?_)
    have := ((Complex.hasSum_iff _ _).mp (a i j)).1; simpa only [Complex.ofReal_re] using this
  rw [m]; ext i j
  have := ((Complex.hasSum_iff _ _).mp (a i j)).1
  exact ((a i j).unique (Complex.hasSum_ofReal.mpr (by simpa only [Complex.ofReal_re] using this))).symm
/-- `exp` through the functional calculus agrees with `E` for skew matrices -/
lemma E_uexp {S : Matrix n n ℂ} (h : Sᴴ = -S) : uexp S = E S := by
  have hB : Herm (-Complex.I • S) := by show (_)ᴴ = _; rw [conjTranspose_smul, h]; simp
  have e : S = Complex.I • (-Complex.I • S) := by rw [smul_smul]; simp
  set B := -Complex.I • S with hBd
  ext i j
  refine HasSum.unique ?_ (Pm.E_sum S i j)
  have ap : ∀ f : ℝ → ℂ, HI.fcal B f i j = ∑ l, eU B hB i l * f (eE B hB l) * star (eU B hB j l) := fun f => by
    rw [fcal_def hB, Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => by rw [mul_diagonal, conjTranspose_apply]
  have t : ∀ l, HasSum (fun k : ℕ => eU B hB i l * ((k.factorial : ℂ)⁻¹ * (Complex.I * (eE B hB l : ℂ)) ^ k) * star (eU B hB j l)) (eU B hB i l * Complex.exp (Complex.I * (eE B hB l : ℂ)) * star (eU B hB j l)) := fun l => by
    refine HasSum.mul_right _ (HasSum.mul_left _ ?_)
    have := NormedSpace.expSeries_div_hasSum_exp ℂ (Complex.I * (eE B hB l : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at this
    convert this using 2 with k; rw [div_eq_inv_mul]
  have := hasSum_sum (s := Finset.univ) fun l _ => t l
  unfold uexp; rw [← hBd, ap]; convert this using 2 with k
  rw [e, smul_pow, Matrix.smul_apply, fcal_pow hB, ap, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_pow]; push_cast; ring
lemma l1_pow (A : Matrix n n ℂ) (k : ℕ) : (l1 A) ^ k = l1 (A ^ k) := by
  unfold l1
  induction k with
  | zero => rw [pow_zero, pow_zero, one_kronecker_one]
  | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, one_mul, ← pow_succ]
lemma l2_pow (A : Matrix n n ℂ) (k : ℕ) : (l2 A) ^ k = l2 (A ^ k) := by
  unfold l2
  induction k with
  | zero => rw [pow_zero, pow_zero, one_kronecker_one]
  | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, one_mul, ← pow_succ]
lemma E_l1 (A : Matrix n n ℂ) : E (l1 A) = l1 (E A) := by
  ext i j; refine (Pm.E_sum (l1 A) i j).unique ?_
  convert (Pm.E_sum A i.1 j.1).mul_right ((1 : Matrix n n ℂ) i.2 j.2) using 2 with k
  rw [l1_pow]; unfold l1; rw [kroneckerMap_apply]; ring
lemma E_l2 (A : Matrix n n ℂ) : E (l2 A) = l2 (E A) := by
  ext i j; refine (Pm.E_sum (l2 A) i j).unique ?_
  convert (Pm.E_sum A i.2 j.2).mul_left ((1 : Matrix n n ℂ) i.1 j.1) using 2 with k
  rw [l2_pow]; unfold l2; rw [kroneckerMap_apply]; ring
lemma l1_l2 (A B : Matrix n n ℂ) : l1 A * l2 B = A ⊗ₖ B := by unfold l1 l2; rw [← mul_kronecker_mul, mul_one, one_mul]
lemma l2_l1 (A B : Matrix n n ℂ) : l2 B * l1 A = A ⊗ₖ B := by unfold l1 l2; rw [← mul_kronecker_mul, mul_one, one_mul]
/-- two independent layers -/
lemma E_two (A : Matrix n n ℂ) : E (two A) = E A ⊗ₖ E A := by unfold two; rw [E_add (by rw [l1_l2, l2_l1]), E_l1, E_l2, l1_l2]
/-- **derivative of the trace** -/
theorem tr_der (A D : Matrix n n ℂ) : HasDerivAt (fun x : ℝ => (E (A + x • D)).trace) ((E A * D).trace) 0 := by
  let J : ℝ → ℝ → ℂ := fun x s => (E ((1 - s) • A) * D * E (s • (A + x • D))).trace
  have key : ∀ x : ℝ, (E (A + x • D)).trace - (E A).trace = x • ∫ s in (0:ℝ)..1, J x s := fun x => by
    have h := Pm.duh (A := -A) (B := -(A + x • D)) 1 1
    simp only [one_mul, trace_sub] at h
    rw [show (-1:ℝ) • -(A + x • D) = A + x • D by rw [neg_one_smul, neg_neg], show (-1:ℝ) • -A = A by rw [neg_one_smul, neg_neg]] at h
    rw [← h, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show (E (-(1 - s) • -A) * (-A - -(A + x • D)) * E (-s • -(A + x • D))).trace = x • J x s
    rw [show -(1 - s) • -A = (1 - s) • A by rw [smul_neg, neg_smul, neg_neg], show -s • -(A + x • D) = s • (A + x • D) by simp only [smul_neg, neg_smul, neg_neg],
      show -A - -(A + x • D) = x • D by abel, mul_smul_comm, smul_mul_assoc, trace_smul]
  have jc : Continuous (Function.uncurry J) := by
    have c1 : Continuous fun p : ℝ × ℝ => E ((1 - p.2) • A) := Pm.E_c (by fun_prop)
    have c2 : Continuous fun p : ℝ × ℝ => E (p.2 • (A + p.1 • D)) := Pm.E_c (by fun_prop)
    exact Continuous.matrix_trace ((c1.matrix_mul continuous_const).matrix_mul c2)
  have ic : Continuous fun x => ∫ s in (0:ℝ)..1, J x s := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' jc 0 1
  have i0 : ∫ s in (0:ℝ)..1, J 0 s = (E A * D).trace := by
    have : ∀ s : ℝ, J 0 s = (E A * D).trace := fun s => by
      show (E ((1 - s) • A) * D * E (s • (A + (0:ℝ) • D))).trace = _
      rw [zero_smul, add_zero, trace_mul_comm, ← mul_assoc, ← E_add (by rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]), ← add_smul, add_sub_cancel, one_smul]
    simp only [this]; simp
  rw [hasDerivAt_iff_tendsto_slope]
  have lim := (ic.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); rw [i0] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_module, sub_zero]
  have := key x
  rw [zero_smul, add_zero, this, smul_smul, inv_mul_cancel₀ hx, one_smul]

/-! ## closure of `Dm` -/
section Dm
variable {f g : ℝ → Matrix n n ℂ}
lemma Dm.const (A : Matrix n n ℂ) : Dm fun _ => A := fun i j => differentiable_const _
lemma Dm.add (hf : Dm f) (hg : Dm g) : Dm fun x => f x + g x := fun i j => (hf i j).add (hg i j)
lemma Dm.sub (hf : Dm f) (hg : Dm g) : Dm fun x => f x - g x := fun i j => (hf i j).sub (hg i j)
lemma Dm.neg (hf : Dm f) : Dm fun x => -f x := fun i j => (hf i j).neg
lemma Dm.mul (hf : Dm f) (hg : Dm g) : Dm fun x => f x * g x := fun i j => by
  simp only [Matrix.mul_apply]; exact Differentiable.fun_sum fun k _ => (hf i k).mul (hg k j)
lemma Dm.smul {c : ℝ → ℂ} (hc : Differentiable ℝ c) (hf : Dm f) : Dm fun x => c x • f x := fun i j => hc.mul (hf i j)
lemma Dm.csmul (c : ℂ) (hf : Dm f) : Dm fun x => c • f x := Dm.smul (differentiable_const c) hf
lemma Dm.sum {ι : Type} (s : Finset ι) {f : ι → ℝ → Matrix n n ℂ} (hf : ∀ i ∈ s, Dm (f i)) : Dm fun x => ∑ i ∈ s, f i x := fun i j => by
  simp only [Matrix.sum_apply]; exact Differentiable.fun_sum fun k hk => hf k hk i j
lemma Dm.tr (hf : Dm f) : Differentiable ℝ fun x => (f x).trace := Differentiable.fun_sum fun k _ => hf k k
end Dm
end FH.P
#print axioms FH.P.tr_der
#print axioms FH.P.E_uexp
