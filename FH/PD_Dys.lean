/-
FH.PD_Dys: **(a), abstract part: Duhamel series of `e^{t(A+B)}` about `e^{tA}` with infinitely many letters**, `B = Σ_i M_i`, `Σ ‖M_i‖ < ∞`.
`dys_letters`: entries of the exponential = sum over the number `n` of letters and all words `l : Fin n → ι` of the integral over ordered times of the ordered product `ch`; the sum of the integrals of the absolute values converges ("converges absolutely in norm at finite volume"). No axioms, no `sorry`.
-/
import FH.AR_Mass
open MeasureTheory Filter Topology NormedSpace FH.AR
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
section gen
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem simp_intF {n : ℕ} {t : ℝ} {f : (Fin n → ℝ) → F} (hf : Continuous f) : IntegrableOn f (Simp n t) := by
  have : IntegrableOn f (Set.pi Set.univ fun _ : Fin n => Set.Icc 0 t) :=
    hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  exact this.mono_set fun u hu i _ => ⟨(hu.1 i).1.le, (hu.1 i).2.le⟩
/-- integral over the simplex, last time first (as `AR.simp_succ`, values in a normed space) -/
theorem simp_succF [CompleteSpace F] {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {f : (Fin (n+1) → ℝ) → F} (hf : Continuous f) :
    ∫ u in Simp (n+1) t, f u = ∫ s in (0:ℝ)..t, ∫ u in Simp n s, f (Fin.snoc u s) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have hsy : ∀ p : ℝ × (Fin n → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm p = Fin.snoc p.2 p.1 := by
    intro p
    exact Fin.insertNth_last' p.1 p.2
  have hi : Integrable (fun u => (Simp (n+1) t).indicator f u) := (integrable_indicator_iff (simp_meas _ _)).2 (simp_intF hf)
  have hi2 : Integrable (fun p : ℝ × (Fin n → ℝ) => (Simp (n+1) t).indicator f (Fin.snoc p.2 p.1)) := by
    have := (hmp.symm _).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.2 hi
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_def, hsy]
  rw [← integral_indicator (simp_meas _ _), ← (hmp.symm _).integral_comp (MeasurableEquiv.measurableEmbedding _)]
  simp only [hsy]
  erw [integral_prod _ hi2]
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Ioo 0 t
  · simp only [Set.indicator_of_mem hs]
    rw [← integral_indicator (simp_meas _ _)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Simp n s
    · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem (snoc_simp.2 ⟨hs, hu⟩)]
    · simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem fun h => hu (snoc_simp.1 h).2]
  · simp only [Set.indicator_of_notMem hs, Set.indicator_of_notMem fun h => hs (snoc_simp.1 h).1]
    simp
/-- volume of the simplex -/
theorem simp_vol (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∫ u in Simp n t, (1:ℝ) = t ^ n / n.factorial := by
  induction n generalizing t with
  | zero =>
    have hS : Simp 0 t = Set.univ := by ext u; simp [Simp, StrictMono]
    rw [hS, Measure.restrict_univ]; simp [Measure.real, volume_pi]
  | succ n ih =>
    rw [simp_succF ht continuous_const, intervalIntegral.integral_congr (g := fun s => s ^ n / n.factorial) fun s hs => by rw [Set.uIcc_of_le ht] at hs; exact ih hs.1]
    rw [intervalIntegral.integral_div, integral_pow0, Nat.factorial_succ]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
end gen

section dys
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {ι : Type*} [Countable ι]
/-- ordered product of a word `l` with times `u`, first letter on the right, evolution `V` between the letters -/
def ch {R : Type*} [Mul R] (V : ℝ → R) (M : ι → R) : (n : ℕ) → (Fin n → ι) → (Fin n → ℝ) → ℝ → R
  | 0, _, _, t => V t
  | n+1, l, u, t => V (t - u (Fin.last n)) * M (l (Fin.last n)) * ch V M n (Fin.init l) (Fin.init u) (u (Fin.last n))
/-- the integral of `ch`, recursively -/
def dl (A : 𝔸) (M : ι → 𝔸) : (n : ℕ) → (Fin n → ι) → ℝ → 𝔸
  | 0, _ => U A
  | n+1, l => ins A (M (l (Fin.last n))) (dl A M n (Fin.init l))
variable (A : 𝔸) (M : ι → 𝔸)
lemma dl_cont (n : ℕ) (l : Fin n → ι) : Continuous (dl A M n l) := by
  induction n with
  | zero => exact U_cont A
  | succ n ih => exact ins_cont A _ (ih _)
lemma ch_cont {V : ℝ → 𝔸} (hV : Continuous V) (n : ℕ) (l : Fin n → ι) : Continuous fun p : (Fin n → ℝ) × ℝ => ch V M n l p.1 p.2 := by
  induction n with
  | zero => exact hV.comp continuous_snd
  | succ n ih =>
    have h := (ih (Fin.init l)).comp (f := fun p : (Fin (n+1) → ℝ) × ℝ => ((Fin.init p.1 : Fin n → ℝ), p.1 (Fin.last n)))
      (by refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
          · exact (continuous_apply i.castSucc).comp continuous_fst
          · exact (continuous_apply _).comp continuous_fst)
    have h2 : Continuous fun p : (Fin (n+1) → ℝ) × ℝ => V (p.2 - p.1 (Fin.last n)) := hV.comp (continuous_snd.sub ((continuous_apply _).comp continuous_fst))
    exact (h2.mul continuous_const).mul h
lemma ch_c {V : ℝ → 𝔸} (hV : Continuous V) (n : ℕ) (l : Fin n → ι) (t : ℝ) : Continuous fun u : Fin n → ℝ => ch V M n l u t :=
  (ch_cont M hV n l).comp (f := fun u : Fin n → ℝ => (u, t)) (by fun_prop)
/-- `dl` is the simplex integral of `ch` -/
theorem dl_simplex (n : ℕ) (l : Fin n → ι) {t : ℝ} (ht : 0 ≤ t) : dl A M n l t = ∫ u in Simp n t, ch (U A) M n l u t := by
  induction n generalizing t with
  | zero =>
    have hS : Simp 0 t = Set.univ := by ext u; simp [Simp, StrictMono]
    rw [hS, Measure.restrict_univ]
    show U A t = ∫ u : Fin 0 → ℝ, U A t
    simp [Measure.real, volume_pi]
  | succ n ih =>
    rw [simp_succF ht (ch_c M (U_cont A) (n+1) l t)]
    show ∫ s in (0:ℝ)..t, _ = _
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    show U A (t - s) * M (l (Fin.last n)) * dl A M n (Fin.init l) s = ∫ u in Simp n s, U A (t - (Fin.snoc u s : Fin (n+1) → ℝ) (Fin.last n)) * M (l (Fin.last n)) * ch (U A) M n (Fin.init l) (Fin.init (Fin.snoc u s : Fin (n+1) → ℝ)) ((Fin.snoc u s : Fin (n+1) → ℝ) (Fin.last n))
    simp only [Fin.snoc_last, Fin.init_snoc]
    rw [ih _ hs.1]
    exact (ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.mul ℝ 𝔸 (U A (t - s) * M (l (Fin.last n)))) (simp_intF (ch_c M (U_cont A) n _ s))).symm
/-- pointwise bound -/
lemma ch_norm {T C : ℝ} (hC : 0 ≤ C) (hU : ∀ s ∈ Set.Icc 0 T, ‖U A s‖ ≤ C) (n : ℕ) (l : Fin n → ι) : ∀ t ≤ T, 0 ≤ t → ∀ u ∈ Simp n t, ‖ch (U A) M n l u t‖ ≤ C * ∏ i, (C * ‖M (l i)‖) := by
  induction n with
  | zero => intro t h h0 u _; simpa using hU t ⟨h0, h⟩
  | succ n ih =>
    intro t h h0 u hu
    have hl := hu.1 (Fin.last n)
    have hi : (Fin.init u : Fin n → ℝ) ∈ Simp n (u (Fin.last n)) := ⟨fun i => ⟨(hu.1 i.castSucc).1, hu.2 (Fin.castSucc_lt_last i)⟩, fun i j hij => hu.2 (Fin.castSucc_lt_castSucc_iff.2 hij)⟩
    have k := ih (Fin.init l) (u (Fin.last n)) (hl.2.le.trans h) hl.1.le _ hi
    rw [Fin.prod_univ_castSucc]
    calc _ ≤ ‖U A (t - u (Fin.last n))‖ * ‖M (l (Fin.last n))‖ * ‖ch (U A) M n (Fin.init l) (Fin.init u) (u (Fin.last n))‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ C * ‖M (l (Fin.last n))‖ * (C * ∏ i, (C * ‖M (Fin.init l i)‖)) := by gcongr; exact hU _ ⟨by linarith, by linarith⟩
      _ = _ := by simp only [Fin.init]; ring
set_option maxHeartbeats 1000000
/-- summable words -/
lemma words_sum {m : ι → ℝ} (h0 : ∀ i, 0 ≤ m i) (hs : Summable m) : ∀ n : ℕ, HasSum (fun l : Fin n → ι => ∏ i, m (l i)) ((∑' i, m i) ^ n) := by
  intro n; induction n with
  | zero => simpa using hasSum_unique (fun l : Fin 0 → ι => ∏ i, m (l i))
  | succ n ih =>
    have h1 : Summable fun p : ι × (Fin n → ι) => m p.1 * ∏ i, m (p.2 i) := Summable.mul_of_nonneg (f := m) (g := fun l : Fin n → ι => ∏ i, m (l i)) hs ih.summable h0 fun l => Finset.prod_nonneg fun i _ => h0 _
    have h : HasSum (fun p : ι × (Fin n → ι) => m p.1 * ∏ i, m (p.2 i)) ((∑' i, m i) * (∑' i, m i) ^ n) := HasSum.mul (f := m) (g := fun l : Fin n → ι => ∏ i, m (l i)) hs.hasSum ih h1
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => ι)).hasSum_iff, pow_succ']
    have e : ((fun l : Fin (n+1) → ι => ∏ i, m (l i)) ∘ (Fin.snocEquiv (fun _ : Fin (n+1) => ι))) = fun p : ι × (Fin n → ι) => m p.1 * ∏ i, m (p.2 i) := by
      funext p; show ∏ i, m ((Fin.snoc p.2 p.1 : Fin (n+1) → ι) i) = _
      rw [Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]
      congr 1; exact Finset.prod_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
    rw [e]; exact h
lemma words_fact {m : ι → ℝ} (h0 : ∀ i, 0 ≤ m i) (hs : Summable m) {t : ℝ} (ht : 0 ≤ t) : Summable fun σ : (Σ n : ℕ, Fin n → ι) => (∏ i, m (σ.2 i)) * (t ^ σ.1 / σ.1.factorial) := by
  have ws := words_sum h0 hs
  refine (summable_sigma_of_nonneg (f := fun σ : (Σ n : ℕ, Fin n → ι) => (∏ i, m (σ.2 i)) * (t ^ σ.1 / σ.1.factorial)) fun σ => mul_nonneg (Finset.prod_nonneg fun i _ => h0 _) (by positivity)).2 ⟨fun n => (ws n).summable.mul_right (t ^ n / n.factorial), ?_⟩
  have : ∀ n : ℕ, ∑' l : Fin n → ι, (∏ i, m (l i)) * (t ^ n / n.factorial) = ((∑' i, m i) * t) ^ n / n.factorial := fun n => by
    rw [tsum_mul_right, (ws n).tsum_eq, mul_pow]; ring
  exact (Real.summable_pow_div_factorial ((∑' i, m i) * t)).congr fun n => (this n).symm
variable {M}
/-- the `n`-letter term is the sum over the words -/
theorem dy_words (hs : Summable fun i => ‖M i‖) (n : ℕ) {T : ℝ} : ∀ t ∈ Set.Icc 0 T, HasSum (fun l : Fin n → ι => dl A M n l t) (dy A (∑' i, M i) n t) := by
  obtain ⟨C, hC, hU⟩ := exists_bound (U_cont A) T
  have bd : ∀ (n : ℕ) (l : Fin n → ι), ∀ t ∈ Set.Icc 0 T, ‖dl A M n l t‖ ≤ (C * ∏ i, (C * ‖M (l i)‖)) * (t ^ n / n.factorial) := fun n l t ht => by
    rw [dl_simplex A M n l ht.1, ← simp_vol n ht.1, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (simp_intF (continuous_const (y := (_:ℝ) * 1))) ?_
    rw [ae_restrict_iff' (simp_meas _ _)]
    exact Eventually.of_forall fun u hu => by rw [mul_one]; exact ch_norm A M hC hU n l t ht.2 ht.1 u hu
  induction n with
  | zero => intro t _; exact hasSum_unique (fun l : Fin 0 → ι => dl A M 0 l t)
  | succ n ih =>
    intro t ht
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => ι)).hasSum_iff]
    have e : ((fun l : Fin (n+1) → ι => dl A M (n+1) l t) ∘ (Fin.snocEquiv (fun _ : Fin (n+1) => ι))) = fun p : ι × (Fin n → ι) => ∫ s in (0:ℝ)..t, U A (t - s) * M p.1 * dl A M n p.2 s := by
      funext p; show ins A (M ((Fin.snoc p.2 p.1 : Fin (n+1) → ι) (Fin.last n))) (dl A M n (Fin.init (Fin.snoc p.2 p.1 : Fin (n+1) → ι))) t = _
      rw [Fin.snoc_last, Fin.init_snoc]; rfl
    rw [e]
    have ws := (words_sum (m := fun i => C * ‖M i‖) (fun i => by positivity) (hs.mul_left C) n).summable
    have sm : Summable fun p : ι × (Fin n → ι) => (C * ‖M p.1‖) * ∏ i, (C * ‖M (p.2 i)‖) := Summable.mul_of_nonneg (f := fun i => C * ‖M i‖) (g := fun l : Fin n → ι => ∏ i, (C * ‖M (l i)‖)) (hs.mul_left C) ws (fun i => by positivity) fun l => Finset.prod_nonneg fun i _ => by positivity
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun p s => (C * ‖M p.1‖ * ∏ i, (C * ‖M (p.2 i)‖)) * (C * (T ^ n / n.factorial))) (fun p => ?_) (fun p => ?_) ?_ ?_ ?_
    · exact ((((U_cont A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (dl_cont A M n p.2)).aestronglyMeasurable
    · refine Eventually.of_forall fun s hs' => ?_
      rw [Set.uIoc_of_le ht.1] at hs'
      have hsT : s ∈ Set.Icc 0 T := ⟨hs'.1.le, hs'.2.trans ht.2⟩
      calc _ ≤ ‖U A (t - s)‖ * ‖M p.1‖ * ‖dl A M n p.2 s‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ C * ‖M p.1‖ * ((C * ∏ i, (C * ‖M (p.2 i)‖)) * (T ^ n / n.factorial)) := by
          have h1 := hU (t - s) ⟨by linarith [hs'.2], by linarith [hs'.1, ht.2]⟩
          have h2 := (bd n p.2 s hsT).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hsT.1 hsT.2 n) (by positivity)) (by positivity))
          gcongr
        _ = _ := by ring
    · exact Eventually.of_forall fun s _ => sm.mul_right _
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun s hs' => ?_
      rw [Set.uIoc_of_le ht.1] at hs'
      have hsT : s ∈ Set.Icc 0 T := ⟨hs'.1.le, hs'.2.trans ht.2⟩
      have h1 := hs.of_norm.hasSum.mul_left (U A (t - s))
      have n2 : Summable fun l : Fin n → ι => ‖dl A M n l s‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => bd n l s hsT) ((ws.mul_left C).mul_right _)
      have n1 : Summable fun i => ‖U A (t - s) * M i‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_mul_le _ _) (hs.mul_left _)
      exact HasSum.mul (f := fun i => U A (t - s) * M i) (g := fun l : Fin n → ι => dl A M n l s) h1 (ih s hsT) (summable_mul_of_summable_norm (f := fun i => U A (t - s) * M i) (g := fun l : Fin n → ι => dl A M n l s) n1 n2)
/-- **absolute convergence** over numbers and words, and the sum -/
theorem dys_gen (hs : Summable fun i => ‖M i‖) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun σ : (Σ n : ℕ, Fin n → ι) => ∫ u in Simp σ.1 t, ch (U A) M σ.1 σ.2 u t) (exp ℝ (t • (A + ∑' i, M i))) ∧
    Summable fun σ : (Σ n : ℕ, Fin n → ι) => ∫ u in Simp σ.1 t, ‖ch (U A) M σ.1 σ.2 u t‖ := by
  obtain ⟨C, hC, hU⟩ := exists_bound (U_cont A) t
  have b1 : ∀ σ : (Σ n : ℕ, Fin n → ι), ∫ u in Simp σ.1 t, ‖ch (U A) M σ.1 σ.2 u t‖ ≤ C * ((∏ i, (C * ‖M (σ.2 i)‖)) * (t ^ σ.1 / σ.1.factorial)) := fun σ => by
    rw [← mul_assoc, ← simp_vol σ.1 ht, ← integral_const_mul]
    refine setIntegral_mono_on (simp_intF (ch_c M (U_cont A) _ _ t).norm) (simp_intF (continuous_const (y := (_:ℝ) * 1))) (simp_meas _ _) fun u hu => ?_
    rw [mul_one]; exact ch_norm A M hC hU _ _ t le_rfl ht u hu
  have s2 := words_fact (m := fun i => C * ‖M i‖) (fun i => by positivity) (hs.mul_left C) ht
  have s3 : Summable fun σ : (Σ n : ℕ, Fin n → ι) => ∫ u in Simp σ.1 t, ‖ch (U A) M σ.1 σ.2 u t‖ :=
    Summable.of_nonneg_of_le (fun σ => integral_nonneg fun _ => norm_nonneg _) b1 (s2.mul_left C)
  refine ⟨?_, s3⟩
  have s4 : Summable fun σ : (Σ n : ℕ, Fin n → ι) => ∫ u in Simp σ.1 t, ch (U A) M σ.1 σ.2 u t := Summable.of_norm_bounded s3 fun σ => norm_integral_le_integral_norm _
  have h1 := s4.hasSum.sigma fun n => by
    have := dy_words A hs n t ⟨ht, le_rfl⟩
    simpa only [dl_simplex A M n _ ht] using this
  rw [← h1.unique (dyson A (∑' i, M i) ht).1]; exact s4.hasSum
end dys
/-! ## matrices -/
section mat
open Matrix
variable {K : Type} [Fintype K] [DecidableEq K] {ι : Type*} [Countable ι]
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] nrg nal nalR cpl
/-- **(a), abstract**: `X = e^{t(A+B)}`, `V s = e^{sA}`, `B = Σ_i M_i` entrywise absolutely -/
theorem dys_letters {A B : Matrix K K ℂ} {M : ι → Matrix K K ℂ} {V : ℝ → Matrix K K ℂ} (hV : ∀ s : ℝ, FH.A.IsExp ((s:ℂ) • A) (V s))
    (hs : ∀ β α, Summable fun i => ‖M i β α‖) (hB : ∀ β α, HasSum (fun i => M i β α) (B β α)) {t : ℝ} (ht : 0 ≤ t) {X : Matrix K K ℂ} (hX : FH.A.IsExp ((t:ℂ) • (A + B)) X) (β α : K) :
    HasSum (fun σ : (Σ n : ℕ, Fin n → ι) => ∫ u in Simp σ.1 t, ch V M σ.1 σ.2 u t β α) (X β α) ∧
    (Summable fun σ : (Σ n : ℕ, Fin n → ι) => ∫ u in Simp σ.1 t, ‖ch V M σ.1 σ.2 u t β α‖) ∧
    ∀ (n : ℕ) (l : Fin n → ι), Continuous fun u : Fin n → ℝ => ch V M n l u t β α := by
  classical
  have eV : V = U A := by funext s; ext i j; exact isExp_eq (hV s) i j
  -- norms of the letters
  have nb : ∀ N : Matrix K K ℂ, ‖N‖ ≤ ∑ i, ∑ j, ‖N i j‖ * ‖(Matrix.single i j (1:ℂ) : Matrix K K ℂ)‖ := fun N => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single N]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    have : Matrix.single i j (N i j) = (N i j) • (Matrix.single i j (1:ℂ) : Matrix K K ℂ) := by rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this]; exact norm_smul_le _ _
  have sM : Summable fun i => ‖M i‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => nb (M i)) (summable_sum fun i _ => summable_sum fun j _ => (hs i j).mul_right _)
  have eB : ∑' i, M i = B := by
    ext i j; exact (sM.of_norm.hasSum.mapL (ent i j)).unique (hB i j)
  obtain ⟨h1, h2⟩ := dys_gen A sM ht
  rw [eB] at h1
  have c0 := fun n l => ch_c M (U_cont A) n l t
  have cc : ∀ (n : ℕ) (l : Fin n → ι), Continuous fun u : Fin n → ℝ => ch V M n l u t β α := fun n l => by rw [eV]; exact (ent β α).continuous.comp (c0 n l)
  refine ⟨?_, ?_, cc⟩
  · have h3 := h1.mapL (ent β α)
    rw [ent_apply, ← isExp_eq hX β α] at h3
    refine h3.congr_fun fun σ => ?_
    rw [eV]; exact (ent β α).integral_comp_comm (simp_intF (c0 σ.1 σ.2))
  · refine Summable.of_nonneg_of_le (fun σ => integral_nonneg fun _ => norm_nonneg _) (fun σ => ?_) (h2.mul_left ‖ent β α‖)
    rw [← integral_const_mul]
    refine setIntegral_mono_on (simp_intF (cc _ _).norm) (simp_intF (continuous_const.mul (c0 _ _).norm)) (simp_meas _ _) fun u _ => ?_
    rw [eV]; exact (ent β α).le_opNorm _
end mat
end FH.PD
#print axioms FH.PD.dys_gen
#print axioms FH.PD.dys_letters
