/-
FH.HX_Abs: the Hilbert-space part of the proof of Lemma I.15 (steps 2, 3 and 5), without spectral measures: `orbit_zero`.
Deviation: in place of the Friedrichs extension and polynomial density, the orbit `b t = e^{itD}B` is smeared with explicit kernels.
`v_s = ∫ (t+i)⁻⁴ b(st) dt` has only negative frequencies, and `‖v_s‖² s⁻⁶` is nondecreasing and tends to 0, so `v_s = 0`.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX

/-! ## the weight -/
def j1 (t : ℝ) : ℝ := (1 + t^2)⁻¹
lemma j1_pos (t : ℝ) : 0 < j1 t := by unfold j1; positivity
lemma j1_le (t : ℝ) : j1 t ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
lemma j1_cont : Continuous j1 := by unfold j1; exact Continuous.inv₀ (by fun_prop) fun t => by positivity
lemma j1_sq (t : ℝ) : t^2 * j1 t ≤ 1 := by unfold j1; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
lemma j1_int : Integrable j1 := by
  have pos : IntegrableOn j1 (Set.Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ => 2 * ((1 + t)^2)⁻¹) (Set.Ioi 0) := by
      refine Integrable.const_mul ?_ 2
      have := integrableOn_Ioi_deriv_of_nonneg (g := fun t : ℝ => -(1 + t)⁻¹) (g' := fun t => ((1 + t)^2)⁻¹) (a := 0) (l := 0) ?_ ?_ ?_ ?_
      · exact this
      · have : ContinuousAt (fun t : ℝ => -(1 + t)⁻¹) 0 := by
          refine ContinuousAt.neg (ContinuousAt.inv₀ (by fun_prop) (by norm_num))
        exact this.continuousWithinAt
      · intro x hx
        have h1 : (1:ℝ) + x ≠ 0 := by have : (0:ℝ) < x := hx; positivity
        have := (((hasDerivAt_id x).const_add 1).inv h1).neg
        convert this using 1; simp only [id]; rw [neg_div, neg_neg, one_div]
      · intro x _; positivity
      · have : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
        simpa using this.neg
    refine h.mono' j1_cont.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht : (0:ℝ) < t := ht
    rw [Real.norm_of_nonneg (j1_pos t).le]; unfold j1
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (t-1)]
  have neg : IntegrableOn j1 (Set.Iio 0) := by
    have e : j1 = fun t => j1 (-t) := by funext t; unfold j1; rw [neg_sq]
    rw [e]
    have := (integrableOn_map_equiv (Homeomorph.neg ℝ).toMeasurableEquiv (f := j1) (s := Set.Ioi 0) (μ := volume)).mp ?_
    · have s : (Homeomorph.neg ℝ).toMeasurableEquiv ⁻¹' Set.Ioi 0 = Set.Iio (0:ℝ) := by ext t; simp
      rw [s] at this; exact this
    · have : Measure.map (Homeomorph.neg ℝ).toMeasurableEquiv volume = (volume : Measure ℝ) := Measure.map_neg_eq_self volume
      rw [this]; exact pos
  have : IntegrableOn j1 (Set.Iic 0) := by rw [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]; exact neg
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]; exact this.union pos
lemma j1_top : Tendsto j1 atTop (𝓝 0) := by
  unfold j1; exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num)))
lemma j1_bot : Tendsto j1 atBot (𝓝 0) := by
  have : Tendsto (fun t => j1 (-t)) atBot (𝓝 0) := j1_top.comp tendsto_neg_atBot_atTop
  refine this.congr fun t => ?_; unfold j1; rw [neg_sq]

section V
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma deriv_of_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {s K : ℝ} (h : ∀ x, ‖f x - f s - (x - s) • f'‖ ≤ K * (x - s)^2) : HasDerivAt f f' s := by
  rw [hasDerivAt_iff_isLittleO]
  have : (fun x => f x - f s - (x - s) • f') =O[𝓝 s] fun x => (x - s)^2 := Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h x)
  refine this.trans_isLittleO ?_
  have h2 : (fun x : ℝ => (x - s) * (x - s)) =o[𝓝 s] fun x => 1 * (x - s) := by
    refine Asymptotics.IsLittleO.mul_isBigO ?_ (Asymptotics.isBigO_refl _ _)
    rw [Asymptotics.isLittleO_one_iff]
    have : Tendsto (fun x : ℝ => x - s) (𝓝 s) (𝓝 (s - s)) := (continuous_id.sub continuous_const).tendsto s
    rwa [sub_self] at this
  simpa [sq] using h2
/-- data of an orbit -/
structure Orb (b d : ℝ → H) (M : ℝ) : Prop where
  M0 : 0 ≤ M
  bb : ∀ t, ‖b t‖ ≤ M
  dd : ∀ t, ‖d t‖ ≤ M
  sec : ∀ t t', ‖b t' - b t - (t' - t) • (Complex.I • d t)‖ ≤ M * (t' - t)^2
  dl : ∀ t t', ‖d t' - d t‖ ≤ M * |t' - t|
variable {b d : ℝ → H} {M : ℝ} (O : Orb b d M)
include O
lemma Orb.db (t : ℝ) : HasDerivAt b (Complex.I • d t) t := deriv_of_sq fun x => O.sec t x
lemma Orb.cb : Continuous b := continuous_iff_continuousAt.mpr fun t => (O.db t).continuousAt
lemma Orb.cd : Continuous d := by
  have : LipschitzWith (Real.toNNReal M) d := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ O.M0]; exact O.dl y x
  exact this.continuous
omit O in
/-- the integrals that occur -/
lemma intg {φ : ℝ → ℂ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ t, ‖φ t‖ ≤ C * j1 t) {e : ℝ → H} (he : Continuous e) (hM : ∀ t, ‖e t‖ ≤ M) (hM0 : 0 ≤ M) (s : ℝ) :
    Integrable fun t => φ t • e (s * t) := by
  refine (j1_int.const_mul (C * M)).mono' (hφ.smul (he.comp (by fun_prop))).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_smul]; calc _ ≤ (C * j1 t) * M := mul_le_mul (hC t) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hC t))
    _ = _ := by ring
omit O in
lemma intg_le {φ : ℝ → ℂ} {C : ℝ} (hC : ∀ t, ‖φ t‖ ≤ C * j1 t) {e : ℝ → H} (hM : ∀ t, ‖e t‖ ≤ M) (hM0 : 0 ≤ M) (s : ℝ) :
    ‖∫ t, φ t • e (s * t)‖ ≤ C * M * ∫ t, j1 t := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (j1_int.const_mul _) (Eventually.of_forall fun t => ?_)
  rw [norm_smul]; calc _ ≤ (C * j1 t) * M := mul_le_mul (hC t) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hC t))
    _ = _ := by ring
/-- by parts -/
lemma Orb.parts {ψ ψ' : ℝ → ℂ} (h : ∀ t, HasDerivAt ψ (ψ' t) t) (c' : Continuous ψ') {C : ℝ} (hC : ∀ t, ‖ψ t‖ ≤ C * j1 t) (hC' : ∀ t, ‖ψ' t‖ ≤ C * j1 t) (s : ℝ) :
    ∫ t, ψ' t • b (s * t) = -(((s:ℂ) * Complex.I) • ∫ t, ψ t • d (s * t)) := by
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have i1 := intg c' hC' O.cb O.bb O.M0 s
  have i2 : Integrable fun t => ((s:ℂ) * Complex.I) • ψ t • d (s * t) := (intg cψ hC O.cd O.dd O.M0 s).smul ((s:ℂ) * Complex.I)
  have der : ∀ t, HasDerivAt (fun t => ψ t • b (s * t)) (ψ' t • b (s * t) + ((s:ℂ) * Complex.I) • ψ t • d (s * t)) t := fun t => by
    have a : HasDerivAt (fun t => b (s * t)) (s • (Complex.I • d (s * t))) t := by
      have := (O.db (s * t)).scomp t ((hasDerivAt_id t).const_mul s); simpa using this
    have := (h t).smul a
    convert this using 1
    rw [add_comm]; congr 1
    rw [← Complex.coe_smul s, smul_smul, smul_smul, smul_smul]; congr 1; ring
  have lim : ∀ l : Filter ℝ, Tendsto j1 l (𝓝 0) → Tendsto (fun t => ψ t • b (s * t)) l (𝓝 0) := fun l hl => by
    refine squeeze_zero_norm (fun t => ?_) (by simpa using hl.const_mul (C * M))
    rw [norm_smul]; calc _ ≤ (C * j1 t) * M := mul_le_mul (hC t) (O.bb _) (norm_nonneg _) ((norm_nonneg _).trans (hC t))
      _ = _ := by ring
  have := integral_of_hasDerivAt_of_tendsto der (i1.add i2) (lim _ j1_bot) (lim _ j1_top)
  rw [integral_add i1 i2, integral_smul, sub_zero] at this
  exact eq_neg_of_add_eq_zero_left this
/-- derivative in the scale -/
lemma Orb.scale {φ ψ' : ℝ → ℂ} (hφ : Continuous φ) (h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t:ℂ) * φ t) (ψ' t) t) (c' : Continuous ψ') {C : ℝ}
    (hC : ∀ t, ‖φ t‖ ≤ C * (j1 t)^2) (hC' : ∀ t, ‖ψ' t‖ ≤ C * j1 t) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s => ∫ t, φ t • b (s * t)) (-((s:ℂ)⁻¹ • ∫ t, ψ' t • b (s * t))) s := by
  have C0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC' 0); have := j1_pos 0; by_contra hc; push_neg at hc; nlinarith
  have hC1 : ∀ t, ‖φ t‖ ≤ C * j1 t := fun t => (hC t).trans (mul_le_mul_of_nonneg_left (by have := j1_pos t; have := j1_le t; nlinarith) C0)
  have hC2 : ∀ t : ℝ, ‖(t:ℂ) * φ t‖ ≤ C * j1 t := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |t| * j1 t ≤ 1 := by
      have := j1_sq t; have := j1_pos t; have := j1_le t
      have h2 : (|t| * j1 t)^2 ≤ 1 := by rw [mul_pow, sq_abs]; nlinarith
      nlinarith [mul_nonneg (abs_nonneg t) (j1_pos t).le]
    calc _ ≤ |t| * (C * (j1 t)^2) := mul_le_mul_of_nonneg_left (hC t) (abs_nonneg _)
      _ = (|t| * j1 t) * (C * j1 t) := by ring
      _ ≤ 1 * (C * j1 t) := mul_le_mul_of_nonneg_right h1 (mul_nonneg C0 (j1_pos t).le)
      _ = _ := one_mul _
  have e : -((s:ℂ)⁻¹ • ∫ t, ψ' t • b (s * t)) = ∫ t : ℝ, Complex.I • ((t:ℂ) * φ t) • d (s * t) := by
    rw [O.parts h c' hC2 hC' s, smul_neg, neg_neg, smul_smul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hs), one_mul, integral_smul]
  rw [e]
  have cc : Continuous fun t : ℝ => (t:ℂ) * φ t := by fun_prop
  have i3 : Integrable fun t : ℝ => Complex.I • ((t:ℂ) * φ t) • d (s * t) := (intg cc hC2 O.cd O.dd O.M0 s).smul Complex.I
  refine deriv_of_sq (K := C * M * ∫ t, j1 t) fun x => ?_
  have j2 : Integrable fun t => φ t • b (x * t) - φ t • b (s * t) := (intg hφ hC1 O.cb O.bb O.M0 x).sub (intg hφ hC1 O.cb O.bb O.M0 s)
  have j3 : Integrable fun t : ℝ => (x - s) • (Complex.I • ((t:ℂ) * φ t) • d (s * t)) := i3.smul (x - s)
  rw [← integral_sub (intg hφ hC1 O.cb O.bb O.M0 x) (intg hφ hC1 O.cb O.bb O.M0 s), ← integral_smul, ← integral_sub j2 j3,
    mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (j1_int.const_mul _) (Eventually.of_forall fun t => ?_)
  have e2 : φ t • b (x * t) - φ t • b (s * t) - (x - s) • (Complex.I • ((t:ℂ) * φ t) • d (s * t)) = φ t • (b (x * t) - b (s * t) - (x * t - s * t) • (Complex.I • d (s * t))) := by
    rw [smul_sub, smul_sub]; congr 1
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; push_cast; ring
  rw [e2, norm_smul]
  calc _ ≤ (C * (j1 t)^2) * (M * (x * t - s * t)^2) := mul_le_mul (hC t) (O.sec _ _) (norm_nonneg _) (by positivity)
    _ = C * M * (x - s)^2 * j1 t * (t^2 * j1 t) := by ring
    _ ≤ C * M * (x - s)^2 * j1 t * 1 := mul_le_mul_of_nonneg_left (j1_sq t) (by have := O.M0; have := (j1_pos t).le; positivity)
    _ = _ := mul_one _
omit O in
/-- integrals stay in a closed subspace -/
lemma mem_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (W : Submodule ℝ E) (hW : IsClosed (W : Set E)) {F : ℝ → E} (cF : Continuous F) (iF : Integrable F) (hF : ∀ t, F t ∈ W) : ∫ t, F t ∈ W := by
  haveI : CompleteSpace W := hW.completeSpace_coe
  let F' : ℝ → W := fun t => ⟨F t, hF t⟩
  have c' : Continuous F' := cF.subtype_mk _
  have i' : Integrable F' := by
    refine (iF.norm).mono' c'.aestronglyMeasurable (Eventually.of_forall fun t => le_rfl)
  have := W.subtypeL.integral_comp_comm i'
  have e : ∫ t, F t = W.subtypeL (∫ t, F' t) := this
  rw [e]; exact (∫ t, F' t).2

omit O [CompleteSpace H] in
/-- derivative of `‖v‖²` -/
lemma nsq_der {v : ℝ → H} {v' : H} {s : ℝ} (h : HasDerivAt v v' s) : HasDerivAt (fun s => (inner ℂ (v s) (v s) : ℂ).re) (2 * (inner ℂ (v s) v' : ℂ).re) s := by
  let B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => (inner ℂ x y : ℂ).re) (fun x y z => by beta_reduce; rw [inner_add_left, Complex.add_re])
    (fun c x y => by beta_reduce; rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]; rfl) (fun x y z => by beta_reduce; rw [inner_add_right, Complex.add_re])
    (fun c x y => by beta_reduce; rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]; rfl)
  let C := B.mkContinuous₂ 1 fun x y => by
    rw [one_mul]; exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y)
  have k := C.hasDerivAt_of_bilinear h h
  convert k using 1
  show 2 * _ = (inner ℂ (v s) v' : ℂ).re + (inner ℂ v' (v s) : ℂ).re
  rw [← inner_conj_symm v' (v s), Complex.conj_re]; ring

/-! ## the two kernels -/
def ti (t : ℝ) : ℂ := (t:ℂ) + Complex.I
omit O in
lemma ti_n (t : ℝ) : ‖ti t‖^2 = 1 + t^2 := by
  rw [← Complex.normSq_eq_norm_sq]; unfold ti; rw [Complex.normSq_apply]; simp; ring
omit O in
lemma ti_ne (t : ℝ) : ti t ≠ 0 := fun h => by have := ti_n t; rw [h] at this; simp at this; nlinarith [sq_nonneg t]
omit O in
lemma ti_c : Continuous ti := by unfold ti; fun_prop
def ik (n : ℕ) (t : ℝ) : ℂ := ((ti t)^n)⁻¹
omit O in
lemma ik_c (n : ℕ) : Continuous (ik n) := Continuous.inv₀ (ti_c.pow n) fun t => pow_ne_zero _ (ti_ne t)
omit O in
lemma ik_d (n : ℕ) (t : ℝ) : HasDerivAt (ik n) (-(n:ℂ) * ik (n+1) t) t := by
  have a : HasDerivAt ti 1 t := by unfold ti; exact (Complex.ofRealCLM.hasDerivAt (x := t)).add_const _
  have a2 : HasDerivAt (fun t => ti t ^ n) ((n:ℂ) * ti t ^ (n-1) * 1) t := a.pow n
  have := (hasDerivAt_inv (pow_ne_zero n (ti_ne t))).comp t a2
  convert this using 1
  unfold ik; have := ti_ne t
  cases n with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; field_simp; ring
omit O in
lemma ik_n (t : ℝ) (m : ℕ) : ‖ik (2*m) t‖ = (j1 t)^m := by unfold ik j1; rw [norm_inv, norm_pow, pow_mul, ti_n, inv_pow]
omit O in
lemma ik_le (t : ℝ) {n m : ℕ} (h : 2 * m ≤ n) : ‖ik n t‖ ≤ (j1 t)^m := by
  rw [← ik_n]; unfold ik; rw [norm_inv, norm_inv, norm_pow, norm_pow]
  have h1 : 1 ≤ ‖ti t‖ := by have := ti_n t; nlinarith [norm_nonneg (ti t), sq_nonneg t]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 h)
omit O in
lemma tik (n : ℕ) (t : ℝ) : (t:ℂ) * ik (n+1) t = ik n t - Complex.I * ik (n+1) t := by
  have := ti_ne t
  have e : (t:ℂ) = ti t - Complex.I := by unfold ti; ring
  rw [e, sub_mul]; congr 1; unfold ik; rw [pow_succ]; field_simp
/-- negative frequencies: `v_s` -/
def vk (b : ℝ → H) (s : ℝ) : H := ∫ t, ik 4 t • b (s * t)
lemma Orb.vk_der {s : ℝ} (hs : 0 < s) : HasDerivAt (vk b) (((3 / s : ℝ) : ℂ) • vk b s + vk d s) s := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t:ℂ) * ik 4 t) (-3 * ik 4 t + 4 * Complex.I * ik 5 t) t := fun t => by
    have := (Complex.ofRealCLM.hasDerivAt (x := t)).mul (ik_d 4 t)
    convert this using 1
    show _ = (1:ℂ) * ik 4 t + (t:ℂ) * (-((4:ℕ):ℂ) * ik 5 t)
    have := tik 4 t; push_cast; linear_combination (-4) * (-this)
  have c' : Continuous fun t : ℝ => -3 * ik 4 t + 4 * Complex.I * ik 5 t := ((ik_c 4).const_smul (-3:ℂ)).add ((ik_c 5).const_smul (4 * Complex.I))
  have l1 : ∀ t, (j1 t)^2 ≤ j1 t := fun t => by have := j1_pos t; have := j1_le t; nlinarith
  have hC' : ∀ t, ‖-3 * ik 4 t + 4 * Complex.I * ik 5 t‖ ≤ 7 * j1 t := fun t => by
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_mul]
    have a := (ik_le t (n := 4) (m := 2) (by norm_num)).trans (l1 t); have b := (ik_le t (n := 5) (m := 2) (by norm_num)).trans (l1 t)
    norm_num; linarith
  have k := O.scale (ik_c 4) h c' (C := 7) (fun t => (ik_le t (n := 4) (m := 2) (by norm_num)).trans (by have := sq_nonneg (j1 t); linarith)) hC' hs.ne'
  convert k using 1
  have b4 : ∀ t, ‖ik 4 t‖ ≤ 7 * j1 t := fun t => ((ik_le t (n := 4) (m := 2) (by norm_num)).trans (l1 t)).trans (by have := j1_pos t; linarith)
  have b5 : ∀ t, ‖-((4:ℕ):ℂ) * ik 5 t‖ ≤ 7 * j1 t := fun t => by
    have := (ik_le t (n := 5) (m := 2) (by norm_num)).trans (l1 t); rw [norm_mul]; norm_num; have := j1_pos t; linarith
  have p := O.parts (ik_d 4) ((ik_c 5).const_smul (-((4:ℕ):ℂ))) b4 b5 s
  have i4 := intg (ik_c 4) b4 O.cb O.bb O.M0 s
  have i5 : Integrable fun t => (-((4:ℕ):ℂ) * ik 5 t) • b (s * t) := intg ((ik_c 5).const_smul (-((4:ℕ):ℂ))) b5 O.cb O.bb O.M0 s
  have i4' : Integrable fun t => (-3:ℂ) • ik 4 t • b (s * t) := i4.smul (-3:ℂ)
  have i5' : Integrable fun t => Complex.I • (-((4:ℕ):ℂ) * ik 5 t) • b (s * t) := i5.smul Complex.I
  have e : ∫ t, (-3 * ik 4 t + 4 * Complex.I * ik 5 t) • b (s * t) = (-3:ℂ) • vk b s - Complex.I • ∫ t, (-((4:ℕ):ℂ) * ik 5 t) • b (s * t) := by
    unfold vk; rw [← integral_smul, ← integral_smul, ← integral_sub i4' i5']
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show _ = (-3:ℂ) • ik 4 t • b (s * t) - Complex.I • (-((4:ℕ):ℂ) * ik 5 t) • b (s * t)
    rw [smul_smul, smul_smul, ← sub_smul]; congr 1; push_cast; ring
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [e, p]; show _ = -((s:ℂ)⁻¹ • ((-3:ℂ) • vk b s - Complex.I • -(((s:ℂ) * Complex.I) • vk d s)))
  have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [smul_neg, sub_neg_eq_add, smul_smul, smul_add, smul_smul, smul_smul, neg_add, ← neg_smul, ← neg_smul]
  congr 2
  · push_cast; field_simp
  · rw [show (s:ℂ)⁻¹ * (Complex.I * (s * Complex.I)) = ((s:ℂ)⁻¹ * s) * (Complex.I * Complex.I) by ring, inv_mul_cancel₀ hs', I2]; simp
/-- **positivity kills the negative frequencies** -/
lemma Orb.vk_zero (W : Submodule ℂ (H × H)) (hW : IsClosed (W : Set (H × H))) (hbd : ∀ t, (b t, d t) ∈ W) (pos : ∀ x ∈ W, 0 ≤ (inner ℂ x.1 x.2 : ℂ).re) {s : ℝ} (hs : 0 < s) : vk b s = 0 := by
  have b4 : ∀ t, ‖ik 4 t‖ ≤ 1 * j1 t := fun t => (ik_le t (n := 4) (m := 2) (by norm_num)).trans (by have := j1_pos t; have := j1_le t; nlinarith)
  have mem : ∀ s, (vk b s, vk d s) ∈ W := fun s => by
    have ib := intg (ik_c 4) b4 O.cb O.bb O.M0 s; have id' := intg (ik_c 4) b4 O.cd O.dd O.M0 s
    have i := ib.prodMk id'
    have m := mem_int (W.restrictScalars ℝ) hW (F := fun t => (ik 4 t • b (s * t), ik 4 t • d (s * t))) (((ik_c 4).smul (O.cb.comp (by fun_prop))).prodMk ((ik_c 4).smul (O.cd.comp (by fun_prop)))) i
      fun t => W.smul_mem (ik 4 t) (hbd (s * t))
    have e1 := (ContinuousLinearMap.fst ℝ H H).integral_comp_comm i; have e2 := (ContinuousLinearMap.snd ℝ H H).integral_comp_comm i
    have : (vk b s, vk d s) = ∫ t, (ik 4 t • b (s * t), ik 4 t • d (s * t)) := Prod.ext e1 e2
    rw [this]; exact m
  let N : ℝ → ℝ := fun s => (inner ℂ (vk b s) (vk b s) : ℂ).re
  have Nn : ∀ s, N s = ‖vk b s‖^2 := fun s => by show (inner ℂ _ _ : ℂ).re = _; rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have der : ∀ s, 0 < s → HasDerivAt (fun s => N s * (s^6)⁻¹) (2 * (inner ℂ (vk b s) (vk d s) : ℂ).re * (s^6)⁻¹) s := fun s hs => by
    have a := nsq_der (O.vk_der hs)
    have c : HasDerivAt (fun s : ℝ => (s^6)⁻¹) (-(6 * s^5) / (s^6)^2) s := by have := (hasDerivAt_pow 6 s).inv (pow_ne_zero 6 hs.ne'); simpa using this
    have := a.mul c
    convert this using 1
    rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]; field_simp; ring
  have mono : MonotoneOn (fun s => N s * (s^6)⁻¹) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun s hs => (der s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ioi] at hs; exact (der s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hs; rw [(der s hs).deriv]; have hs : 0 < s := hs
      exact mul_nonneg (mul_nonneg (by norm_num) (pos _ (mem s))) (by positivity)
  set K := (1 * M * ∫ t, j1 t)^2 with hK
  have bd : ∀ s, N s ≤ K := fun s => by rw [Nn]; exact pow_le_pow_left₀ (norm_nonneg _) (intg_le b4 O.bb O.M0 s) 2
  have lim : Tendsto (fun S : ℝ => K * (S^6)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (n := 6) (by norm_num))).const_mul K; simpa using this
  have le0 : N s * (s^6)⁻¹ ≤ 0 := ge_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop s] with S hS
    exact (mono hs (lt_of_lt_of_le hs hS) hS).trans (mul_le_mul_of_nonneg_right (bd S) (by have : 0 < S := lt_of_lt_of_le hs hS; positivity)))
  have : N s ≤ 0 := by by_contra hc; push_neg at hc; have := mul_pos hc (inv_pos.mpr (pow_pos hs 6)); linarith
  rw [Nn] at this; exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _)))

/-! ## the averaging kernel -/
def w (t : ℝ) : ℝ := (3 - t^2) * (j1 t)^3
omit O in
lemma j1_d (t : ℝ) : HasDerivAt j1 (-(2 * t) * (j1 t)^2) t := by
  have h : (1:ℝ) + t^2 ≠ 0 := by positivity
  have := (((hasDerivAt_pow 2 t).const_add 1).inv h)
  convert this using 1; unfold j1; field_simp; norm_num
omit O in
lemma tj (t : ℝ) : t^2 * j1 t = 1 - j1 t := by unfold j1; field_simp; ring
omit O in
lemma w_c : Continuous w := by unfold w; have := j1_cont; fun_prop
omit O in
lemma w_le (t : ℝ) : |w t| ≤ 3 * (j1 t)^2 := by
  have a := j1_pos t; have b := j1_le t; have c := tj t
  have e : w t = (4 * j1 t - 1) * (j1 t)^2 := by unfold w; linear_combination (-(j1 t)^2) * c
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg (j1 t))]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg _)
omit O in
lemma abs_j (t : ℝ) : |t| * j1 t ≤ 1 := by
  have := j1_sq t; have := j1_pos t; have := j1_le t
  have h2 : (|t| * j1 t)^2 ≤ 1 := by rw [mul_pow, sq_abs]; nlinarith
  nlinarith [mul_nonneg (abs_nonneg t) (j1_pos t).le]
def w' (t : ℝ) : ℝ := (4 * t^3 - 20 * t) * (j1 t)^4
omit O in
lemma w_d (t : ℝ) : HasDerivAt w (w' t) t := by
  have a : HasDerivAt (fun t : ℝ => 3 - t^2) (-(2 * t)) t := by simpa using (hasDerivAt_pow 2 t).const_sub 3
  have b : HasDerivAt (fun t : ℝ => (j1 t)^3) (3 * (j1 t)^2 * (-(2 * t) * (j1 t)^2)) t := by simpa using (j1_d t).pow 3
  have := a.mul b
  convert this using 1; unfold w'; linear_combination (-2 * t * (j1 t)^3) * (tj t)
omit O in
lemma w'_le (t : ℝ) : |w' t| ≤ 20 * j1 t := by
  have a := j1_pos t; have b := j1_le t; have c := tj t
  have e : w' t = (4 - 24 * j1 t) * (t * j1 t) * (j1 t)^2 := by unfold w'; linear_combination (4 * t * (j1 t)^3) * c
  rw [e, abs_mul, abs_mul, abs_mul, abs_of_pos a, abs_of_nonneg (sq_nonneg (j1 t))]
  have h1 : |4 - 24 * j1 t| ≤ 20 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 := abs_j t
  calc _ ≤ 20 * 1 * (j1 t)^2 := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by norm_num)) (sq_nonneg _)
    _ ≤ _ := by nlinarith
omit O in
lemma w'_c : Continuous w' := by unfold w'; have := j1_cont; fun_prop
omit O in
lemma ik4_re (t : ℝ) : (ik 4 t).re = (t^4 - 6 * t^2 + 1) * (j1 t)^4 := by
  have h : ti t * ((t:ℂ) - Complex.I) = ((1 + t^2 : ℝ) : ℂ) := by unfold ti; push_cast; linear_combination (-1:ℂ) * Complex.I_sq
  have h1 : ((1 + t^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ) + t^2 ≠ 0)
  have e : ik 4 t = (((j1 t)^4 : ℝ) : ℂ) * ((t:ℂ) - Complex.I)^4 := by
    unfold ik j1; rw [inv_eq_iff_eq_inv, mul_inv, Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, inv_inv, ← h, mul_pow]
    have : (t:ℂ) - Complex.I ≠ 0 := fun h0 => h1 (by rw [← h, h0, mul_zero])
    field_simp
  rw [e, Complex.re_ofReal_mul]
  have : (((t:ℂ) - Complex.I)^4).re = t^4 - 6 * t^2 + 1 := by simp [pow_succ]; ring
  rw [this]; ring
omit O in
lemma tw_d (t : ℝ) : HasDerivAt (fun t => t * w t) (3 * (ik 4 t).re) t := by
  have := (hasDerivAt_id t).mul (w_d t)
  convert this using 1
  rw [ik4_re]; unfold w w'; simp only [id]
  have c := tj t
  have c2 : (1 + t^2) * j1 t = 1 := by linarith
  linear_combination ((3 - t^2) * (j1 t)^3) * c2
omit O in
lemma w_int_pos : 0 < ∫ t, w t := by
  have le3 : ∀ t, (j1 t)^3 ≤ j1 t := fun t => by have a := j1_pos t; have b := j1_le t; nlinarith [mul_pos a a]
  have i3 : Integrable fun t => (j1 t)^3 := j1_int.mono' (j1_cont.pow 3).aestronglyMeasurable (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (by have := j1_pos t; positivity)]; exact le3 t)
  have id' : Integrable fun t => (1 - 3 * t^2) * (j1 t)^3 := by
    refine (j1_int.const_mul 4).mono' (by have := j1_cont; exact (by fun_prop : Continuous fun t : ℝ => (1 - 3 * t^2) * (j1 t)^3).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    have a := j1_pos t; have b := j1_le t; have c := tj t
    have e : (1 - 3 * t^2) * (j1 t)^3 = (4 * j1 t - 3) * (j1 t)^2 := by linear_combination (-3 * (j1 t)^2) * c
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (j1 t))]
    calc _ ≤ 3 * (j1 t)^2 := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg _)
      _ ≤ _ := by nlinarith
  have z : ∫ t, (1 - 3 * t^2) * (j1 t)^3 = 0 := by
    have der : ∀ t, HasDerivAt (fun t => t * (j1 t)^2) ((1 - 3 * t^2) * (j1 t)^3) t := fun t => by
      have b : HasDerivAt (fun t : ℝ => (j1 t)^2) (2 * (j1 t) * (-(2 * t) * (j1 t)^2)) t := by simpa using (j1_d t).pow 2
      have := (hasDerivAt_id t).mul b
      convert this using 1; simp only [id]; linear_combination ((j1 t)^2) * (tj t)
    have lim : ∀ l : Filter ℝ, Tendsto j1 l (𝓝 0) → Tendsto (fun t => t * (j1 t)^2) l (𝓝 0) := fun l hl => squeeze_zero_norm (fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (j1 t))]; have := abs_j t; have := j1_pos t; nlinarith [mul_le_mul_of_nonneg_right (abs_j t) (j1_pos t).le]) hl
    have := integral_of_hasDerivAt_of_tendsto der id' (lim _ j1_bot) (lim _ j1_top); rwa [sub_zero] at this
  have e : ∫ t, w t = 8/3 * ∫ t, (j1 t)^3 := by
    have : w = fun t => 8/3 * (j1 t)^3 + 1/3 * ((1 - 3 * t^2) * (j1 t)^3) := by funext t; unfold w; ring
    rw [this, integral_add (i3.const_mul _) (id'.const_mul _), integral_const_mul, integral_const_mul, z]; ring
  rw [e]
  have : 0 < ∫ t, (j1 t)^3 := by
    rw [integral_pos_iff_support_of_nonneg (fun t => by have := j1_pos t; positivity) i3]
    have : Function.support (fun t => (j1 t)^3) = Set.univ := by ext t; simp [(j1_pos t).ne']
    rw [this]; simp
  linarith
/-- **the orbit argument**: `⟨a, b 0⟩ = 0` -/
theorem orbit_zero (W : Submodule ℂ (H × H)) (hW : IsClosed (W : Set (H × H))) (hbd : ∀ t, (b t, d t) ∈ W) (pos : ∀ x ∈ W, 0 ≤ (inner ℂ x.1 x.2 : ℂ).re)
    (Wh : Submodule ℝ (H × H)) (hWh : IsClosed (Wh : Set (H × H))) (hbh : ∀ t, (b t, d t) ∈ Wh) (a : H) {C : ℝ} (hC : 0 ≤ C)
    (hY : ∀ x ∈ Wh, ((inner ℂ a x.1 : ℂ).re)^2 ≤ C * (inner ℂ x.1 x.2 : ℂ).re) (real : ∀ t, (inner ℂ a (b t) : ℂ).im = 0) : (inner ℂ a (b 0) : ℂ) = 0 := by
  let A : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ a).restrictScalars ℝ)
  have hA : ∀ x, A x = (inner ℂ a x : ℂ).re := fun x => rfl
  have A1 : ∀ x, |A x| ≤ ‖a‖ * ‖x‖ := fun x => (Complex.abs_re_le_norm _).trans (norm_inner_le_norm a x)
  let φ : ℝ → ℂ := fun t => (w t : ℂ)
  have cφ : Continuous φ := Complex.continuous_ofReal.comp w_c
  have nφ : ∀ t, ‖φ t‖ ≤ 20 * (j1 t)^2 := fun t => by show ‖((w t : ℝ):ℂ)‖ ≤ _; rw [Complex.norm_real, Real.norm_eq_abs]; exact (w_le t).trans (by nlinarith [sq_nonneg (j1 t)])
  have sj : ∀ t, (j1 t)^2 ≤ j1 t := fun t => by have := j1_pos t; have := j1_le t; nlinarith
  have nφ1 : ∀ t, ‖φ t‖ ≤ 20 * j1 t := fun t => (nφ t).trans (by have := sj t; linarith)
  let Ob : ℝ → H := fun s => ∫ t, φ t • b (s * t)
  let Od : ℝ → H := fun s => ∫ t, φ t • d (s * t)
  have ib := fun s => intg cφ nφ1 O.cb O.bb O.M0 s
  have id' := fun s => intg cφ nφ1 O.cd O.dd O.M0 s
  have mem : ∀ s, (Ob s, Od s) ∈ Wh := fun s => by
    have i := (ib s).prodMk (id' s)
    have m := mem_int Wh hWh (F := fun t => (φ t • b (s * t), φ t • d (s * t))) ((cφ.smul (O.cb.comp (by fun_prop))).prodMk (cφ.smul (O.cd.comp (by fun_prop)))) i
      fun t => by have := Wh.smul_mem (w t) (hbh (s * t)); rw [Prod.smul_mk, ← Complex.coe_smul, ← Complex.coe_smul] at this; exact this
    have e1 := (ContinuousLinearMap.fst ℝ H H).integral_comp_comm i; have e2 := (ContinuousLinearMap.snd ℝ H H).integral_comp_comm i
    have : (Ob s, Od s) = ∫ t, (φ t • b (s * t), φ t • d (s * t)) := Prod.ext e1 e2
    rw [this]; exact m
  have gA : ∀ s, A (Ob s) = ∫ t, w t * A (b (s * t)) := fun s => by
    rw [← A.integral_comp_comm (ib s)]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show (inner ℂ a ((w t : ℂ) • b (s * t)) : ℂ).re = _; rw [inner_smul_right, Complex.re_ofReal_mul]; rfl
  have b4 : ∀ t, ‖ik 4 t‖ ≤ 1 * j1 t := fun t => (ik_le t (n := 4) (m := 2) (by norm_num)).trans (by have := sj t; linarith)
  -- the derivative of `g` vanishes
  have der : ∀ s, 0 < s → HasDerivAt (fun s => A (Ob s)) 0 s := fun s hs => by
    have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t:ℂ) * φ t) ((3 * (ik 4 t).re : ℝ) : ℂ) t := fun t => by
      have := (tw_d t).ofReal_comp; convert this using 1; funext u; show (u:ℂ) * ((w u : ℝ) : ℂ) = _; push_cast; ring
    have c' : Continuous fun t : ℝ => ((3 * (ik 4 t).re : ℝ) : ℂ) := by have := ik_c 4; exact Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_re.comp this))
    have n' : ∀ t, ‖((3 * (ik 4 t).re : ℝ) : ℂ)‖ ≤ 20 * j1 t := fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]; have := (Complex.abs_re_le_norm (ik 4 t)).trans (b4 t); have := j1_pos t; norm_num; linarith
    have k := A.hasFDerivAt.comp_hasDerivAt s (O.scale cφ h c' nφ n' hs.ne')
    convert k using 1
    have z := O.vk_zero W hW hbd pos hs
    have z1 : A (vk b s) = ∫ t, (ik 4 t).re * A (b (s * t)) := by
      unfold vk; rw [← A.integral_comp_comm (intg (ik_c 4) b4 O.cb O.bb O.M0 s)]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      show (inner ℂ a (ik 4 t • b (s * t)) : ℂ).re = _; rw [inner_smul_right, Complex.mul_re, real, mul_zero, sub_zero]; rfl
    have z2 : A (∫ t, ((3 * (ik 4 t).re : ℝ) : ℂ) • b (s * t)) = 3 * ∫ t, (ik 4 t).re * A (b (s * t)) := by
      rw [← A.integral_comp_comm (intg c' n' O.cb O.bb O.M0 s), ← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      show (inner ℂ a (((3 * (ik 4 t).re : ℝ) : ℂ) • b (s * t)) : ℂ).re = _; rw [inner_smul_right, Complex.re_ofReal_mul, mul_assoc]; rfl
    rw [← z1, z, map_zero, mul_zero] at z2
    rw [map_neg, show (s:ℂ)⁻¹ = ((s⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.coe_smul, map_smul, z2]; simp
  have const : ∀ s, 0 < s → ∀ S, s ≤ S → A (Ob s) = A (Ob S) := fun s hs S hS => by
    have c := fun s (hs : s ∈ Set.Ioi (0:ℝ)) => (der s hs).continuousAt.continuousWithinAt (s := Set.Ioi 0)
    have df : DifferentiableOn ℝ (fun s => A (Ob s)) (interior (Set.Ioi 0)) := fun s hs => by rw [interior_Ioi] at hs; exact (der s hs).differentiableAt.differentiableWithinAt
    have m1 := monotoneOn_of_deriv_nonneg (convex_Ioi 0) c df fun s hs => by rw [interior_Ioi] at hs; rw [(der s hs).deriv]
    have m2 := antitoneOn_of_deriv_nonpos (convex_Ioi 0) c df fun s hs => by rw [interior_Ioi] at hs; rw [(der s hs).deriv]
    exact le_antisymm (m1 hs (lt_of_lt_of_le hs hS) hS) (m2 hs (lt_of_lt_of_le hs hS) hS)
  set J := ∫ t, j1 t with hJ
  have J0 : 0 ≤ J := integral_nonneg fun t => (j1_pos t).le
  have M0 := O.M0
  -- large scale
  have big : A (Ob 1) = 0 := by
    have nb : ∀ s, ‖Ob s‖ ≤ 20 * M * J := fun s => intg_le nφ1 O.bb M0 s
    have nd : ∀ s, 0 < s → ‖Od s‖ ≤ 20 * M * J / s := fun s hs => by
      have p := O.parts (ψ := φ) (ψ' := fun t => (w' t : ℂ)) (fun t => (w_d t).ofReal_comp) (Complex.continuous_ofReal.comp w'_c) nφ1 (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact w'_le t) s
      have q := intg_le (φ := fun t => (w' t : ℂ)) (C := 20) (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact w'_le t) O.bb M0 s
      rw [p, norm_neg, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le] at q
      rw [le_div_iff₀ hs, mul_comm]; exact q
    have key : ∀ s, 1 ≤ s → (A (Ob 1))^2 ≤ (C * (20 * M * J) * (20 * M * J)) * s⁻¹ := fun s hs => by
      have hs0 : 0 < s := by linarith
      rw [const 1 one_pos s hs]
      refine (hY _ (mem s)).trans ?_
      have : (inner ℂ (Ob s) (Od s) : ℂ).re ≤ (20 * M * J) * (20 * M * J / s) := ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans (mul_le_mul (nb s) (nd s hs0) (norm_nonneg _) (by positivity))
      calc _ ≤ C * ((20 * M * J) * (20 * M * J / s)) := mul_le_mul_of_nonneg_left this hC
        _ = _ := by ring
    have lim : Tendsto (fun s : ℝ => (C * (20 * M * J) * (20 * M * J)) * s⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul (C * (20 * M * J) * (20 * M * J))
    have := ge_of_tendsto lim (by filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs using key s hs)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
  -- small scale
  have iw : Integrable w := (j1_int.const_mul 20).mono' w_c.aestronglyMeasurable (Eventually.of_forall fun t => by have := nφ1 t; rwa [show φ t = ((w t : ℝ) : ℂ) from rfl, Complex.norm_real] at this)
  have small : ∀ s, 0 < s → s ≤ 1 → |(∫ t, w t) * A (b 0)| ≤ (‖a‖ * M * 6 * J) * s := fun s hs h1 => by
    have g0 : A (Ob s) = 0 := (const s hs 1 h1).trans big
    have i1 : Integrable fun t => w t * A (b (s * t)) := by
      have := A.integrable_comp (ib s); refine this.congr (Eventually.of_forall fun t => ?_)
      show (inner ℂ a ((w t : ℂ) • b (s * t)) : ℂ).re = _; rw [inner_smul_right, Complex.re_ofReal_mul]; rfl
    have e : (∫ t, w t) * A (b 0) = -∫ t, (w t * A (b (s * t)) - w t * A (b 0)) := by
      rw [integral_sub i1 (iw.mul_const _), ← gA, g0, integral_mul_const]; ring
    rw [e, abs_neg, mul_right_comm, hJ, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (j1_int.const_mul _) (Eventually.of_forall fun t => ?_)
    rw [← mul_sub, ← map_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have n1 : ‖b (s * t) - b 0‖ ≤ M * (s * (|t| + t^2)) := by
      have h := O.sec 0 (s * t); rw [sub_zero] at h
      have h2 := norm_add_le (b (s * t) - b 0 - (s * t) • (Complex.I • d 0)) ((s * t) • (Complex.I • d 0))
      rw [sub_add_cancel, norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hs] at h2
      have h3 := mul_le_mul_of_nonneg_left (O.dd 0) (show 0 ≤ s * |t| by positivity)
      have h4 : M * (s * t)^2 ≤ M * (s * t^2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t, mul_nonneg hs.le (sq_nonneg t)]) M0
      nlinarith
    have t1 := abs_j t; have t2 := j1_sq t; have j0 := j1_pos t
    calc _ ≤ (3 * (j1 t)^2) * (‖a‖ * (M * (s * (|t| + t^2)))) := mul_le_mul (w_le t) ((A1 _).trans (mul_le_mul_of_nonneg_left n1 (norm_nonneg _))) (abs_nonneg _) (by positivity)
      _ = (‖a‖ * M * s * 3 * j1 t) * (|t| * j1 t + t^2 * j1 t) := by ring
      _ ≤ (‖a‖ * M * s * 3 * j1 t) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity)
      _ = _ := by ring
  have fin : |(∫ t, w t) * A (b 0)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    set K := ‖a‖ * M * 6 * J with hK
    have K0 : 0 ≤ K := by positivity
    have := small (min 1 (η / (K + 1))) (by positivity) (min_le_left _ _)
    refine this.trans ?_
    have h1 : K * min 1 (η / (K + 1)) ≤ K * (η / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) K0
    have h2 : K * (η / (K + 1)) ≤ η := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have z := abs_eq_zero.mp (le_antisymm fin (abs_nonneg _))
  have : A (b 0) = 0 := (mul_eq_zero.mp z).resolve_left w_int_pos.ne'
  exact Complex.ext this (real 0)
#print axioms orbit_zero
end V
end FH.HX
