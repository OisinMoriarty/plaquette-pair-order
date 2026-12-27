/-
FH.PF_Exp: `exp(∑ v) = ∑ over ordered lists of (1/n!) ∏ v` with absolute convergence, and sums over lists of products. No axioms, no `sorry`.
-/
import FH.PF_Cmb
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.Tuple.Basic
open scoped ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.PF
variable {B : Type*}
theorem tsum_pow (a : B → ℝ≥0∞) : ∀ N : ℕ, ∑' p : Fin N → B, ∏ i, a (p i) = (∑' b, a b) ^ N
  | 0 => by rw [tsum_eq_single (fun i => i.elim0) fun p h => absurd (funext fun i => i.elim0) h]; simp
  | N + 1 => by
    rw [← (Fin.insertNthEquiv (fun _ => B) 0).tsum_eq, ENNReal.tsum_prod', pow_succ', ← tsum_pow a N, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun b => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => by simp [Fin.prod_univ_succ]
theorem hasSum_pow {v : B → ℂ} (h : Summable fun b => ‖v b‖) (N : ℕ) : HasSum (fun p : Fin N → B => ∏ i, v (p i)) ((∑' b, v b) ^ N) ∧ Summable fun p : Fin N → B => ‖∏ i, v (p i)‖ := by
  induction N with
  | zero =>
    haveI : Unique (Fin 0 → B) := Pi.uniqueOfIsEmpty _
    refine ⟨?_, (hasSum_fintype _).summable⟩
    have := hasSum_unique (fun p : Fin 0 → B => ∏ i, v (p i))
    simpa using this
  | succ N ih =>
    obtain ⟨h1, h2⟩ := ih
    let e := Fin.insertNthEquiv (fun _ : Fin (N + 1) => B) 0
    let f : (Fin (N + 1) → B) → ℂ := fun p => ∏ i, v (p i)
    let w : B × (Fin N → B) → ℂ := fun q => v q.1 * ∏ i, v (q.2 i)
    have k : ∀ q, f (e q) = w q := fun q => by simp [f, e, w, Fin.prod_univ_succ]
    have s : Summable fun q => ‖w q‖ := Summable.mul_norm (f := v) (g := fun p : Fin N → B => ∏ i, v (p i)) h h2
    have t : ∑' q, w q = (∑' b, v b) ^ (N + 1) := by
      rw [pow_succ', ← h1.tsum_eq]; exact (tsum_mul_tsum_of_summable_norm (f := v) (g := fun p : Fin N → B => ∏ i, v (p i)) h h2).symm
    have a1 : HasSum (fun q => f (e q)) ((∑' b, v b) ^ (N + 1)) := by simp only [k]; rw [← t]; exact (Summable.of_norm s).hasSum
    have a2 : Summable (fun q => ‖f (e q)‖) := by simp only [k]; exact s
    exact ⟨(e.hasSum_iff (f := f)).1 a1, (e.summable_iff (f := fun p => ‖f p‖)).1 a2⟩
/-- total weight of the lists -/
theorem ls_exp (a : B → ℝ≥0∞) : ∑' x : Ls B, (wf x.1 : ℝ≥0∞) * ∏ i, a (x.2 i) = ∑' N : ℕ, (wf N : ℝ≥0∞) * (∑' b, a b) ^ N := by
  rw [ENNReal.tsum_sigma']
  exact tsum_congr fun N => by dsimp only; rw [ENNReal.tsum_mul_left, tsum_pow]
theorem ls_fin {a : B → ℝ≥0∞} (h : ∑' b, a b ≠ ⊤) : ∑' x : Ls B, (wf x.1 : ℝ≥0∞) * ∏ i, a (x.2 i) ≠ ⊤ := by
  rw [ls_exp]; lift (∑' b, a b) to ℝ≥0 using h with t
  have : ∀ N : ℕ, (wf N : ℝ≥0∞) * (t : ℝ≥0∞) ^ N = ((wf N * t ^ N : ℝ≥0) : ℝ≥0∞) := fun N => by push_cast; rfl
  simp only [this]
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  refine (Real.summable_pow_div_factorial (t : ℝ)).congr fun N => ?_
  unfold wf; push_cast; rw [div_eq_inv_mul]
theorem ls_sum {v : B → ℂ} (h : Summable fun b => ‖v b‖) : Summable fun x : Ls B => ((wf x.1 : ℝ) : ℂ) * ∏ i, v (x.2 i) := by
  have f := ls_fin (a := fun b => ((‖v b‖₊ : ℝ≥0) : ℝ≥0∞)) (ENNReal.tsum_coe_ne_top_iff_summable.2 (by rw [← NNReal.summable_coe]; exact h))
  have k : ∀ x : Ls B, ((‖((wf x.1 : ℝ) : ℂ) * ∏ i, v (x.2 i)‖₊ : ℝ≥0) : ℝ≥0∞) = (wf x.1 : ℝ≥0∞) * ∏ i, ((‖v (x.2 i)‖₊ : ℝ≥0) : ℝ≥0∞) := fun x => by
    rw [nnnorm_mul, nnnorm_prod, ENNReal.coe_mul, ENNReal.coe_finset_prod, show ‖((wf x.1 : ℝ) : ℂ)‖₊ = wf x.1 from NNReal.eq ((Complex.norm_real _).trans (Real.norm_of_nonneg (wf x.1).2))]
  refine Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
  rw [tsum_congr k]; exact f
theorem exp_ls {v : B → ℂ} (h : Summable fun b => ‖v b‖) : HasSum (fun x : Ls B => ((wf x.1 : ℝ) : ℂ) * ∏ i, v (x.2 i)) (Complex.exp (∑' b, v b)) := by
  have w : ∀ N, ((wf N : ℝ) : ℂ) = ((N.factorial : ℂ))⁻¹ := fun N => by unfold wf; push_cast; rfl
  have s := ls_sum h
  have s2 : ∀ N : ℕ, Summable fun p : Fin N → B => ∏ i, v (p i) := fun N => (hasSum_pow h N).1.summable
  have e : ∑' x : Ls B, ((wf x.1 : ℝ) : ℂ) * ∏ i, v (x.2 i) = Complex.exp (∑' b, v b) := by
    let F : (N : ℕ) → (Fin N → B) → ℂ := fun N p => ((wf N : ℝ) : ℂ) * ∏ i, v (p i)
    have s1 : ∀ N, Summable (F N) := fun N => Summable.mul_left (f := fun p : Fin N → B => ∏ i, v (p i)) ((wf N : ℝ) : ℂ) (s2 N)
    have s3 : ∑' x : Ls B, F x.1 x.2 = ∑' N, ∑' p, F N p := Summable.tsum_sigma' (f := fun x : Ls B => F x.1 x.2) s1 s
    have s4 : ∀ N, ∑' p, F N p = (∑' b, v b) ^ N / N.factorial := fun N => by
      simp only [F]
      rw [tsum_mul_left, (hasSum_pow h N).1.tsum_eq, w, div_eq_inv_mul]
    refine s3.trans ((tsum_congr s4).trans ?_)
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [← e]; exact s.hasSum
end FH.PF
#print axioms FH.PF.exp_ls
#print axioms FH.PF.ls_fin
