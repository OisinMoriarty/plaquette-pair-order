/-
FH.AR_Dyson: "The Duhamel series of e^{-βH} about e^{-βA} converges absolutely in norm" (the working text.md l. 353), proved in any
Banach algebra, with the bound (‖B‖t)^n/n!. 
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.AR
open MeasureTheory Filter Topology NormedSpace intervalIntegral

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- `e^{tA}` -/
def U (A : 𝔸) (t : ℝ) : 𝔸 := exp ℝ (t • A)

theorem U_zero (A : 𝔸) : U A 0 = 1 := by simp [U]
theorem U_deriv (A : 𝔸) (t : ℝ) : HasDerivAt (U A) (U A t * A) t := hasDerivAt_exp_smul_const A t
theorem U_deriv' (A : 𝔸) (t : ℝ) : HasDerivAt (U A) (A * U A t) t := hasDerivAt_exp_smul_const' A t
theorem U_cont (A : 𝔸) : Continuous (U A) := continuous_iff_continuousAt.2 fun t => (U_deriv A t).continuousAt

/-- one Picard step: insert one more event `B`, the last one, at time `s` -/
def ins (A B : 𝔸) (F : ℝ → 𝔸) (t : ℝ) : 𝔸 := ∫ s in (0:ℝ)..t, U A (t - s) * B * F s

/-- the term with exactly `n` events -/
def dy (A B : 𝔸) : ℕ → ℝ → 𝔸
  | 0 => U A
  | n+1 => ins A B (dy A B n)

/-- Duhamel's formula -/
theorem duhamel (A B : 𝔸) (t : ℝ) : U (A + B) t = U A t + ins A B (U (A + B)) t := by
  have h : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s => U A (t - s) * U (A+B) s) (U A (t - s) * B * U (A+B) s) s := fun s _ => by
    have h1 : HasDerivAt (fun s => U A (t - s)) (-(U A (t - s) * A)) s := by
      have := (U_deriv A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
      simpa [Function.comp_def] using this
    have h2 := h1.mul (U_deriv' (A+B) s)
    convert h2 using 1
    noncomm_ring
  have hi : IntervalIntegrable (fun s => U A (t - s) * B * U (A+B) s) volume 0 t :=
    ((((U_cont A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (U_cont _)).intervalIntegrable _ _
  have := integral_eq_sub_of_hasDerivAt h hi
  unfold ins; rw [this]; simp [U_zero]

theorem ins_cont (A B : 𝔸) {F : ℝ → 𝔸} (hF : Continuous F) : Continuous (ins A B F) := by
  unfold ins
  refine continuous_parametric_intervalIntegral_of_continuous (f := fun t s => U A (t - s) * B * F s) ?_ continuous_id
  exact (((U_cont A).comp (continuous_fst.sub continuous_snd)).mul continuous_const).mul (hF.comp continuous_snd)

theorem dy_cont (A B : 𝔸) (n : ℕ) : Continuous (dy A B n) := by
  induction n with
  | zero => exact U_cont A
  | succ n ih => exact ins_cont A B ih

theorem ins_add (A B : 𝔸) {F G : ℝ → 𝔸} (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
    ins A B (fun s => F s + G s) t = ins A B F t + ins A B G t := by
  unfold ins; simp_rw [mul_add]
  have hc : Continuous fun s => U A (t - s) * B := ((U_cont A).comp (continuous_const.sub continuous_id)).mul continuous_const
  exact integral_add ((hc.mul hF).intervalIntegrable _ _) ((hc.mul hG).intervalIntegrable _ _)

/-- remainder after `n` events -/
def rm (A B : 𝔸) : ℕ → ℝ → 𝔸
  | 0 => U (A + B)
  | n+1 => ins A B (rm A B n)
theorem rm_cont (A B : 𝔸) (n : ℕ) : Continuous (rm A B n) := by
  induction n with
  | zero => exact U_cont _
  | succ n ih => exact ins_cont A B ih

theorem rm_step (A B : 𝔸) (n : ℕ) (t : ℝ) : rm A B n t = dy A B n t + rm A B (n+1) t := by
  induction n generalizing t with
  | zero => exact duhamel A B t
  | succ n ih =>
    show ins A B (rm A B n) t = ins A B (dy A B n) t + ins A B (rm A B (n+1)) t
    rw [← ins_add A B (dy_cont A B n) (rm_cont A B (n+1))]
    congr 1; funext s; exact ih s

theorem partial_sum (A B : 𝔸) (n : ℕ) (t : ℝ) : U (A+B) t = ∑ k ∈ Finset.range n, dy A B k t + rm A B n t := by
  induction n with
  | zero => simp [rm]
  | succ n ih => rw [Finset.sum_range_succ, ih, rm_step A B n t]; abel

theorem integral_pow0 (n : ℕ) (t : ℝ) : ∫ s in (0:ℝ)..t, s^n = t^(n+1) / (n+1) := by
  have h : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun x : ℝ => x^(n+1) / (n+1)) (x^n) x := fun x _ => by
    have := (hasDerivAt_pow (n+1) x).div_const ((n:ℝ)+1)
    convert this using 1
    have : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp; simp; ring
  rw [integral_eq_sub_of_hasDerivAt h ((continuous_pow n).intervalIntegrable _ _)]; simp

/-- the bound of one step -/
theorem ins_bound (A B : 𝔸) {F : ℝ → 𝔸} {T C K b : ℝ} {n : ℕ} (hF : Continuous F) (hC : 0 ≤ C) (hb : ‖B‖ ≤ b)
    (hU : ∀ s ∈ Set.Icc 0 T, ‖U A s‖ ≤ C) (h : ∀ s ∈ Set.Icc 0 T, ‖F s‖ ≤ K * (s^n / n.factorial)) :
    ∀ t ∈ Set.Icc 0 T, ‖ins A B F t‖ ≤ (C * b * K) * (t^(n+1) / (n+1).factorial) := by
  intro t ht
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have h1 : ∀ s ∈ Set.Ioc 0 t, ‖U A (t - s) * B * F s‖ ≤ (C * b * K / n.factorial) * s^n := fun s hs => by
    calc _ ≤ ‖U A (t - s)‖ * ‖B‖ * ‖F s‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ C * b * (K * (s^n / n.factorial)) := by
        gcongr
        · exact hU _ ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
        · exact h s ⟨hs.1.le, hs.2.trans ht.2⟩
      _ = _ := by ring
  have h2 := intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall h1)
    ((continuous_const.mul (continuous_pow n)).intervalIntegrable (μ := volume) 0 t)
  refine h2.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow0, Nat.factorial_succ]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

theorem iter_bound (A B : 𝔸) {G : ℕ → ℝ → 𝔸} (hs : ∀ n, G (n+1) = ins A B (G n)) (hc : ∀ n, Continuous (G n)) {T C b : ℝ}
    (hC : 0 ≤ C) (hb : ‖B‖ ≤ b) (hU : ∀ s ∈ Set.Icc 0 T, ‖U A s‖ ≤ C) (h0 : ∀ s ∈ Set.Icc 0 T, ‖G 0 s‖ ≤ C) (n : ℕ) :
    ∀ t ∈ Set.Icc 0 T, ‖G n t‖ ≤ C * ((C*b*t)^n / n.factorial) := by
  have : ∀ t ∈ Set.Icc 0 T, ‖G n t‖ ≤ (C * (C*b)^n) * (t^n / n.factorial) := by
    induction n with
    | zero => simpa using h0
    | succ n ih => intro t ht; rw [hs]; refine (ins_bound A B (hc n) hC hb hU ih t ht).trans (le_of_eq ?_); ring
  intro t ht; refine (this t ht).trans (le_of_eq ?_); rw [mul_pow]; ring

theorem exists_bound {G : ℝ → 𝔸} (hG : Continuous G) (T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ s ∈ Set.Icc 0 T, ‖G s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hG.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => (hC s hs).trans (le_max_left _ _)⟩

/-- **Event expansion**: `e^{t(A+B)}` is the sum over the number of events, and the series of norms converges. -/
theorem dyson (A B : 𝔸) {t : ℝ} (ht : 0 ≤ t) : HasSum (fun n => dy A B n t) (exp ℝ (t • (A + B))) ∧ Summable fun n => ‖dy A B n t‖ := by
  obtain ⟨C₁, h1, hC₁⟩ := exists_bound (U_cont A) t
  obtain ⟨C₂, h2, hC₂⟩ := exists_bound (U_cont (A+B)) t
  set C := max C₁ C₂
  have hC : 0 ≤ C := h1.trans (le_max_left _ _)
  have hT : t ∈ Set.Icc 0 t := ⟨ht, le_rfl⟩
  have b1 := fun n => iter_bound A B (G := dy A B) (fun _ => rfl) (dy_cont A B) hC le_rfl
    (fun s hs => (hC₁ s hs).trans (le_max_left _ _)) (fun s hs => (hC₁ s hs).trans (le_max_left _ _)) n t hT
  have b2 := fun n => iter_bound A B (G := rm A B) (fun _ => rfl) (rm_cont A B) hC le_rfl
    (fun s hs => (hC₁ s hs).trans (le_max_left _ _)) (fun s hs => (hC₂ s hs).trans (le_max_right _ _)) n t hT
  have hs := (Real.summable_pow_div_factorial (C*‖B‖*t)).mul_left C
  have sn : Summable fun n => ‖dy A B n t‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b1 hs
  refine ⟨?_, sn⟩
  rw [sn.of_norm.hasSum_iff_tendsto_nat]
  have h0 : Tendsto (fun n => rm A B n t) atTop (𝓝 0) := squeeze_zero_norm b2 hs.tendsto_atTop_zero
  have : (fun n => ∑ k ∈ Finset.range n, dy A B k t) = fun n => U (A+B) t - rm A B n t := by
    funext n; rw [partial_sum A B n t]; abel
  rw [this]; simpa [U] using h0.const_sub (U (A+B) t)

#print axioms dyson
end FH.AR
