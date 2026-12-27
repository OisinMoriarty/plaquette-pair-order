/-
FH.QF_Field: **the mesh fluxes of the field `U`** (Theorem D.14, Construction: "assign to every face of the fine mesh the integral of `aU`"). `U` is only bounded and measurable, so the flux through a mesh face is taken with a smooth
cutoff of width `ε`: `∫ U_d ρ(x_d) φ(x_i) φ(x_k)`. These numbers balance EXACTLY in every mesh cell, have the exact given values on the boundary, are at most `Hb` times the area, and on the faces of a pure cube they are the fluxes of
its constant value up to `O(Hb ε)`. No axioms, no `sorry`.
-/
import FH.K_DE
import FH.DX_D14a
import FH.HX_WM.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.QF
open FH FH.K
/-- Fubini for products (as in Mathlib's `integral_fin_nat_prod_eq_prod`, whose file is not in the local build) -/
theorem fub : ∀ {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)] (f : Fin n → ℝ → ℝ), ∫ x : Fin n → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫ x, f i x ∂(μ i)
  | 0, μ, _, f => by simp [measureReal_def]
  | n + 1, μ, _, f => by
    calc
      _ = ∫ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i) ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫ x, f (Fin.succ i) x ∂(μ i.succ) := by
        rw [← fub (fun i => μ i.succ) (fun i => f i.succ), ← integral_prod_mul]
      _ = ∏ i, ∫ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]
abbrev Sm (u : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) u
abbrev I1 : Set ℝ := Set.Ioo 0 1
/-- product test function -/
def chi (f : Fin 3 → ℝ → ℝ) (x : V3_D) : ℝ := ∏ i, f i (x i)
def Ifl (U : V3_D → V3_D) (d : Fin 3) (f : Fin 3 → ℝ → ℝ) : ℝ := ∫ x in cube, U x d * chi f x
theorem chi_e (f : Fin 3 → ℝ → ℝ) : chi f = fun y => f 0 (y 0) * f 1 (y 1) * f 2 (y 2) := by funext y; simp [chi, Fin.prod_univ_three]
theorem chi_cd {f : Fin 3 → ℝ → ℝ} (h : ∀ i, Sm (f i)) : ContDiff ℝ (⊤ : ℕ∞) (chi f) := by
  have q : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y : V3_D => f i (y i)) := fun i => (h i).comp (contDiff_apply ℝ ℝ i)
  rw [chi_e]; have := ((q 0).mul (q 1)).mul (q 2); exact this
theorem chi_c {f : Fin 3 → ℝ → ℝ} (h : ∀ i, Continuous (f i)) : Continuous (chi f) := by
  unfold chi; exact continuous_finset_prod _ fun i _ => (h i).comp (continuous_apply i)
theorem chi_d {f : Fin 3 → ℝ → ℝ} (h : ∀ i, Sm (f i)) (x : V3_D) (d : Fin 3) : fderiv ℝ (chi f) x (Pi.single d 1) = chi (Function.update f d (deriv (f d))) x := by
  have p : ∀ i : Fin 3, HasFDerivAt (fun y : V3_D => y i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  have dd : ∀ i t, HasDerivAt (f i) (deriv (f i) t) t := fun i t => ((h i).differentiable (by simp) t).hasDerivAt
  have e : chi f = fun y => f 0 (y 0) * f 1 (y 1) * f 2 (y 2) := by funext y; simp [chi, Fin.prod_univ_three]
  have a : ∀ i : Fin 3, HasFDerivAt (fun y : V3_D => f i (y i)) _ x := fun i => (dd i (x i)).comp_hasFDerivAt x (p i)
  have h3 := ((a 0).mul (a 1)).mul (a 2)
  have h' : fderiv ℝ (chi f) x = _ := (congrArg (fun q => fderiv ℝ q x) e).trans h3.fderiv
  rw [h']
  fin_cases d <;> simp [chi, Fin.prod_univ_three] <;> ring
theorem int_prod (f : Fin 3 → ℝ → ℝ) : ∫ x in cube, ∏ i, f i (x i) = ∏ i, ∫ t in I1, f i t := by
  unfold cube
  rw [volume_pi, Measure.restrict_pi_pi]
  exact fub _ f
section fld
variable {g : Face → ℝ} {n : ℕ} {w : Fin n → V3_D} {Hb : ℝ} {jmax : ℕ} {U : V3_D → V3_D} {pure exc : Finset (ℕ × ℕ × ℕ × ℕ)} {κ : ℕ × ℕ × ℕ × ℕ → Fin n}
theorem comp_le (v : V3_D) (i : Fin 3) : |v i| ≤ Real.sqrt (V3_D.sq v) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
theorem U_int (hF : FieldOk g w Hb jmax U pure exc κ) (d : Fin 3) {f : V3_D → ℝ} (hf : Continuous f) : IntegrableOn (fun x => U x d * f x) cube := by
  have b : IntegrableOn f cube := (hf.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : V3_D)) (b := 1))).mono_set fun x hx => ⟨fun i => (hx i (Set.mem_univ _)).1.le, fun i => (hx i (Set.mem_univ _)).2.le⟩
  exact b.bdd_mul (((measurable_pi_apply d).comp hF.l2.1).aestronglyMeasurable) ⟨Hb, fun x => (comp_le _ d).trans (hF.bd x)⟩
theorem Hb0 (hF : FieldOk g w Hb jmax U pure exc κ) : 0 ≤ Hb := (Real.sqrt_nonneg _).trans (hF.bd 0)
/-- the weak equation for product functions -/
theorem weak (hF : FieldOk g w Hb jmax U pure exc κ) {f : Fin 3 → ℝ → ℝ} (h : ∀ i, Sm (f i)) :
    ∑ d, Ifl U d (Function.update f d (deriv (f d))) = ∑ F, g F * K.Fc (chi f) (axis F).1 (axis F).2 := by
  have h1 := hF.normal (chi f) (chi_cd h)
  have h2 : pairJ (fun T => g T.f / 4 ^ T.j) (chi f) = fun _ => ∑ F, g F * K.Fc (chi f) (axis F).1 (axis F).2 := by funext j; exact pairJ_const g (chi_cd h).continuous j
  rw [h2] at h1
  rw [tendsto_nhds_unique tendsto_const_nhds h1]
  unfold workOf Ifl
  rw [← integral_finset_sum]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [chi_d h]
  · intro d _
    refine U_int hF d (chi_c fun i => ?_)
    by_cases hi : i = d
    · subst hi; rw [Function.update_self]; exact (h i).continuous_deriv (by simp)
    · rw [Function.update_of_ne hi]; exact (h i).continuous
/-- bound with a set outside which the integrand is small -/
theorem Ifl_bd (hF : FieldOk g w Hb jmax U pure exc κ) (d : Fin 3) {f : Fin 3 → ℝ → ℝ} (h : ∀ i, Continuous (f i)) : |Ifl U d f| ≤ Hb * ∏ i, ∫ t in I1, |f i t| := by
  unfold Ifl
  rw [← int_prod, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) ?_ (Eventually.of_forall fun x => ?_))
  · have := (chi_c (f := fun i t => |f i t|) fun i => (h i).abs)
    refine Integrable.const_mul ?_ _
    exact (this.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : V3_D)) (b := 1))).mono_set fun x hx => ⟨fun i => (hx i (Set.mem_univ _)).1.le, fun i => (hx i (Set.mem_univ _)).2.le⟩
  · simp only [abs_mul, chi, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right ((comp_le _ d).trans (hF.bd x)) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
theorem Fc_chi (f : Fin 3 → ℝ → ℝ) (i : Fin 3) (c : ℝ) : K.Fc (chi f) i c = f i c * ∏ j, ∫ t in I1, f (i.succAbove j) t := by
  unfold K.Fc K.Sq chi
  simp only [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [integral_const_mul, volume_pi, Measure.restrict_pi_pi, fub _ (fun j t => f (i.succAbove j) t)]
end fld

/-! ### one-dimensional cutoffs -/
/-- smooth step at `p`: 0 left of `p - cε`, 1 right of `p + (1-c)ε` -/
def Sg (ε c p t : ℝ) : ℝ := Real.smoothTransition ((t - p) / ε + c)
section one
variable {ε c p : ℝ}
theorem Sg_s : Sm (Sg ε c p) := Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).div_const _).add contDiff_const)
theorem Sg_0 (t : ℝ) : 0 ≤ Sg ε c p t := Real.smoothTransition.nonneg _
theorem Sg_1 (t : ℝ) : Sg ε c p t ≤ 1 := Real.smoothTransition.le_one _
theorem Sg_z (he : 0 < ε) {t : ℝ} (h : t ≤ p - c * ε) : Sg ε c p t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : (t - p) / ε ≤ -c := by rw [div_le_iff₀ he]; linarith
  linarith
theorem Sg_o (he : 0 < ε) {t : ℝ} (h : p + (1 - c) * ε ≤ t) : Sg ε c p t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 1 - c ≤ (t - p) / ε := by rw [le_div_iff₀ he]; linarith
  linarith
theorem Sg_m (he : 0 < ε) : Monotone (Sg ε c p) := fun a b h => Real.smoothTransition.monotone (by
  have : (a - p) / ε ≤ (b - p) / ε := div_le_div_of_nonneg_right (by linarith) he.le
  linarith)
theorem Sg_d0 (he : 0 < ε) (t : ℝ) : 0 ≤ deriv (Sg ε c p) t := (Sg_m he).deriv_nonneg
theorem I1i {f : ℝ → ℝ} (h : Continuous f) : IntegrableOn f I1 := (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
theorem I1v : (volume : Measure ℝ).real I1 = 1 := by simp [measureReal_def, I1]
theorem ftc {f : ℝ → ℝ} (h : Sm f) : ∫ t in I1, deriv f t = f 1 - f 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => h.differentiable (by simp) x) ((h.continuous_deriv (by simp)).intervalIntegrable _ _)
theorem Sg_i (he : 0 < ε) : ∫ t in I1, |deriv (Sg ε c p) t| ≤ 1 := by
  simp only [abs_of_nonneg (Sg_d0 he _)]
  rw [ftc Sg_s]; linarith [Sg_1 (ε := ε) (c := c) (p := p) 1, Sg_0 (ε := ε) (c := c) (p := p) 0]
theorem le1 {f : ℝ → ℝ} (h : ∀ t, |f t| ≤ 1) : ∫ t in I1, |f t| ≤ 1 := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := I1) (f := fun t => |f t|) (C := 1) (by simp [I1]) (fun x _ => by simpa using h x)
  rw [I1v, mul_one] at this; exact (le_abs_self _).trans this
/-- a function at most 1 supported near `p` -/
theorem small (he : 0 < ε) {f : ℝ → ℝ} (h1 : ∀ t, |f t| ≤ 1) (h0 : ∀ t ∈ I1, t < p - ε ∨ p + ε < t → f t = 0) : ∫ t in I1, |f t| ≤ 2 * ε := by
  have e : ∀ t ∈ I1, |f t| = (Set.Icc (p - ε) (p + ε)).indicator (fun t => |f t|) t := fun t hI => by
    by_cases ht : t ∈ Set.Icc (p - ε) (p + ε)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, h0 t hI, abs_zero]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht; exact ht
  rw [setIntegral_congr_fun measurableSet_Ioo e, setIntegral_indicator measurableSet_Icc]
  have hs : volume (I1 ∩ Set.Icc (p - ε) (p + ε)) ≤ ENNReal.ofReal (2 * ε) := (measure_mono Set.inter_subset_right).trans (by rw [Real.volume_Icc]; apply le_of_eq; congr 1; ring)
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun t => |f t|) (C := 1) (lt_of_le_of_lt hs ENNReal.ofReal_lt_top) (fun x _ => by simpa using h1 x)
  refine (le_abs_self _).trans (this.trans ?_)
  rw [one_mul, measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by linarith) hs
theorem Sg_int (he : 0 < ε) (hc : 0 ≤ c ∧ c ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) : |(∫ t in I1, Sg ε c p t) - (1 - p)| ≤ 2 * ε := by
  have h1 : ∫ t in I1, (Set.Ioi p).indicator (fun _ => (1 : ℝ)) t = 1 - p := by
    rw [setIntegral_indicator measurableSet_Ioi]
    have : I1 ∩ Set.Ioi p = Set.Ioo p 1 := by ext t; simp only [I1, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]; constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> first | linarith [h.1.2] | linarith [h.2] | exact ⟨by linarith [h.1], h.2⟩
    rw [this]; simp [measureReal_def, hp.2]
  have ii : IntegrableOn ((Set.Ioi p).indicator fun _ => (1 : ℝ)) I1 := IntegrableOn.indicator (integrableOn_const (by simp [I1])) measurableSet_Ioi
  rw [← h1, ← integral_sub (I1i Sg_s.continuous) ii]
  refine abs_integral_le_integral_abs.trans (small he (p := p) (fun t => ?_) fun t _ ht => ?_)
  · have a := Sg_0 (ε := ε) (c := c) (p := p) t; have b := Sg_1 (ε := ε) (c := c) (p := p) t
    by_cases h : t ∈ Set.Ioi p
    · rw [Set.indicator_of_mem h, abs_le]; constructor <;> linarith
    · rw [Set.indicator_of_notMem h, abs_le]; constructor <;> linarith
  · rcases ht with h | h
    · rw [Sg_z he (by nlinarith), Set.indicator_of_notMem (by simp; linarith), sub_zero]
    · rw [Sg_o he (by nlinarith), Set.indicator_of_mem (by simp; linarith), sub_self]
end one
/-! ### several slots -/
section fld2
variable {g : Face → ℝ} {n : ℕ} {w : Fin n → V3_D} {Hb : ℝ} {jmax : ℕ} {U : V3_D → V3_D} {pure exc : Finset (ℕ × ℕ × ℕ × ℕ)} {κ : ℕ × ℕ × ℕ × ℕ → Fin n}
theorem cont_upd {f : Fin 3 → ℝ → ℝ} (h : ∀ i, Continuous (f i)) {i : Fin 3} {u : ℝ → ℝ} (hu : Continuous u) : ∀ k, Continuous (Function.update f i u k) := fun k => by
  by_cases hk : k = i
  · subst hk; rwa [Function.update_self]
  · rw [Function.update_of_ne hk]; exact h k
theorem Ifl_upd (hF : FieldOk g w Hb jmax U pure exc κ) (d : Fin 3) {f : Fin 3 → ℝ → ℝ} (h : ∀ i, Continuous (f i)) (i : Fin 3) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Ifl U d (Function.update f i u) - Ifl U d (Function.update f i v) = Ifl U d (Function.update f i (u - v)) := by
  unfold Ifl
  rw [← integral_sub (U_int hF d (chi_c (cont_upd h hu))) (U_int hF d (chi_c (cont_upd h hv)))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : ∀ q : ℝ → ℝ, chi (Function.update f i q) x = q (x i) * ∏ k ∈ Finset.univ.erase i, f k (x k) := fun q => by
    unfold chi; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [e, Pi.sub_apply]; ring
/-- bound with one slot marked -/
theorem Ifl_bd1 (hF : FieldOk g w Hb jmax U pure exc κ) (d : Fin 3) {f : Fin 3 → ℝ → ℝ} (h : ∀ i, Continuous (f i)) (i : Fin 3) {A B : ℝ} (hA : ∫ t in I1, |f i t| ≤ A) (B1 : 1 ≤ B) (hB : ∀ k ≠ i, ∫ t in I1, |f k t| ≤ B) :
    |Ifl U d f| ≤ Hb * (A * B ^ 2) := by
  refine (Ifl_bd hF d h).trans (mul_le_mul_of_nonneg_left ?_ (Hb0 hF))
  have nn : ∀ k, 0 ≤ ∫ t in I1, |f k t| := fun k => integral_nonneg fun _ => abs_nonneg _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun k _ => nn k) ((nn i).trans hA)
  calc _ ≤ ∏ k ∈ Finset.univ.erase i, B := Finset.prod_le_prod (fun k _ => nn k) fun k hk => hB k (Finset.ne_of_mem_erase hk)
    _ = B ^ 2 := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
/-- **the flux does not depend on the position of the cutoff**: the weak equation with a small function `η` in slot `d` -/
theorem swap (hF : FieldOk g w Hb jmax U pure exc κ) (d : Fin 3) {f : Fin 3 → ℝ → ℝ} (h : ∀ i, Sm (f i)) (hd : ∀ i ≠ d, (∫ t in I1, |f i t| ≤ 2) ∧ ∫ t in I1, |deriv (f i) t| ≤ 2) {η : ℝ} (hη : ∫ t in I1, |f d t| ≤ η) :
    |Ifl U d (Function.update f d (deriv (f d))) - ∑ F, g F * K.Fc (chi f) (axis F).1 (axis F).2| ≤ 8 * Hb * η := by
  rw [← weak hF h, ← Finset.add_sum_erase _ _ (Finset.mem_univ d), sub_add_cancel_left, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Finset.univ.erase d, |Ifl U i (Function.update f i (deriv (f i)))| ≤ Hb * (η * 2 ^ 2) := fun i hi => by
    have hi := Finset.ne_of_mem_erase hi
    refine Ifl_bd1 hF i (cont_upd (fun i => (h i).continuous) ((h i).continuous_deriv (by simp))) d ?_ one_le_two fun k hk => ?_
    · rwa [Function.update_of_ne hi.symm]
    · by_cases hk' : k = i
      · subst hk'; rw [Function.update_self]; exact (hd k hk).2
      · rw [Function.update_of_ne hk']; exact (hd k hk).1
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d)]; simp; ring
end fld2
end FH.QF
