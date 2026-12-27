/-
FH.ER_Sob: Sobolev calculus on `Q` for Part E and **Lemma E.13 derived from Lemma E.12** (`E_13_of`) and the textbook facts `Sob`:
uniqueness of weak gradients; smooth functions are in `H¹(Q)`; density of smooth functions; the trace theorem for the area measure;
Poincare's inequality with constant `1/π`; mollification of Lipschitz functions. Each clause of `Sob` is a true standard statement (not proved here).
-/
import FH.ER_E13
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-- textbook facts on `H¹(Q)`, `Q` the open unit cube -/
structure Sob : Prop where
  uniq : ∀ u p p', W12 Q u p → W12 Q u p' → ∀ᵐ x ∂volume.restrict Q, p x = p' x
  smW : ∀ f, Smooth f → W12 Q f (grad f)
  dens : ∀ u p, W12 Q u p → ∀ ε > 0, ∃ f, Smooth f ∧ h1 (fun x => f x - u x) (fun x => grad f x - p x) < ε
  /-- trace theorem: a density constant on the tiles of one level is in `H^{-1/2}` -/
  trace : ∀ (j : ℕ) (r : Dy j → ℝ), ∃ τ N, Hm τ N ∧ ∀ f, Smooth f → τ f = tcInt r f
  poin : ∀ u p, W12 Q u p → ∫ x in Q, u x = 0 → ∫ x in Q, u x ^ 2 ≤ (Real.pi ^ 2)⁻¹ * en Q p
  /-- mollification of a Lipschitz function -/
  lip : ∀ φ L, Lip φ L → ∃ p, W12 Q φ p ∧ ∀ ε > 0, ∃ f, Smooth f ∧ Lip f L ∧ (∀ x, |f x - φ x| ≤ ε) ∧ h1 (fun x => f x - φ x) (fun x => grad f x - p x) < ε

/-! ## L² calculus -/
theorem sq_le_two (v w : V) : |dot v w| ≤ (sq v + sq w) / 2 := by
  have h1 : |dot v w| ≤ nE v * nE w := abs_le.2 ⟨by
    have := dot_le (-v) w; rw [nE_neg] at this; have e : dot (-v) w = -dot v w := by rw [dot_comm, dot_neg, dot_comm]
    linarith, dot_le v w⟩
  have := nE_sq v; have := nE_sq w; nlinarith [sq_nonneg (nE v - nE w)]
theorem msq {J : V → V} (h : Measurable J) : Measurable fun x => sq (J x) := sq_meas h
theorem L2v.isq {U : Set V} {J : V → V} (h : L2v U J) : IntegrableOn (fun x => sq (J x)) U := by
  refine ⟨(msq h.1).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nn _)]; exact h.2
theorem L2s.isq {U : Set V} {u : V → ℝ} (h : L2s U u) : IntegrableOn (fun x => u x ^ 2) U := by
  refine ⟨(h.1.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]; exact h.2
theorem mdot {J p : V → V} (h : Measurable J) (h' : Measurable p) : Measurable fun x => dot (J x) (p x) := by unfold dot; fun_prop
theorem L2v.dot {U : Set V} {J p : V → V} (h : L2v U J) (h' : L2v U p) : IntegrableOn (fun x => dot (J x) (p x)) U := by
  refine Integrable.mono' ((h.isq.add h'.isq).div_const 2) (mdot h.1 h'.1).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  exact sq_le_two _ _
theorem L2v.of_int {U : Set V} {J : V → V} (hm : Measurable J) (h : IntegrableOn (fun x => sq (J x)) U) : L2v U J := by
  refine ⟨hm, ?_⟩
  have := h.2; rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nn _)] at this
theorem L2v.add {U : Set V} {J p : V → V} (h : L2v U J) (h' : L2v U p) : L2v U fun x => J x + p x := by
  refine L2v.of_int (h.1.add h'.1) (Integrable.mono' ((h.isq.add h'.isq).const_mul 2) (msq (h.1.add h'.1)).aestronglyMeasurable (Eventually.of_forall fun x => ?_))
  rw [Real.norm_of_nonneg (sq_nn _), sq_add]
  have := (abs_le.1 (sq_le_two (J x) (p x))).2
  simp only [Pi.add_apply]; linarith
theorem L2v.smul {U : Set V} {J : V → V} (h : L2v U J) (c : ℝ) : L2v U fun x => c • J x := by
  refine L2v.of_int (h.1.const_smul c) ?_
  simp only [sq_smul]; exact h.isq.const_mul _
theorem L2v.sub {U : Set V} {J p : V → V} (h : L2v U J) (h' : L2v U p) : L2v U fun x => J x - p x := by
  have := h.add (h'.smul (-1)); simpa [sub_eq_add_neg] using this
theorem L2s.add {U : Set V} {u v : V → ℝ} (h : L2s U u) (h' : L2s U v) : L2s U fun x => u x + v x := by
  refine ⟨h.1.add h'.1, ?_⟩
  have h2 : IntegrableOn (fun x => (u x + v x) ^ 2) U :=
    Integrable.mono' ((h.isq.add h'.isq).const_mul 2) ((h.1.add h'.1).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]; nlinarith [sq_nonneg (u x - v x)])
  have := h2.2; rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] at this
theorem L2s.smul {U : Set V} {u : V → ℝ} (h : L2s U u) (c : ℝ) : L2s U fun x => c * u x := by
  refine ⟨h.1.const_mul c, ?_⟩
  have h2 : IntegrableOn (fun x => (c * u x) ^ 2) U := by simp only [mul_pow]; exact h.isq.const_mul _
  have := h2.2; rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] at this
theorem volQ_lt : volume Q < ⊤ := by
  have : Q ⊆ Set.Icc (0 : V) 1 := fun x hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
  exact (measure_mono this).trans_lt isCompact_Icc.measure_lt_top
theorem Q_Icc : Q ⊆ Set.Icc (0 : V) 1 := fun x hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
theorem grad_cont {f : V → ℝ} (h : Smooth f) (i : Fin 3) : Continuous fun x => grad f x i :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const
theorem grad_cont' {f : V → ℝ} (h : Smooth f) : Continuous (grad f) := continuous_pi (grad_cont h)
theorem L2s_cont {f : V → ℝ} (h : Continuous f) : L2s Q f := by
  refine ⟨h.measurable, ?_⟩
  have h2 : IntegrableOn (fun x => f x ^ 2) Q := ((h.pow 2).integrableOn_Icc (a := (0:V)) (b := 1)).mono_set Q_Icc
  have := h2.2; rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] at this
theorem L2v_cont {f : V → V} (h : Continuous f) : L2v Q f :=
  L2v.of_int h.measurable (((sq_cont.comp h).integrableOn_Icc (a := (0:V)) (b := 1)).mono_set Q_Icc)
theorem L2s.mul {u v : V → ℝ} (h : L2s Q u) (h' : L2s Q v) : IntegrableOn (fun x => u x * v x) Q := by
  refine Integrable.mono' ((h.isq.add h'.isq).div_const 2) (h.1.mul h'.1).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  constructor <;> nlinarith [sq_nonneg (u x - v x), sq_nonneg (u x + v x)]
theorem L2v.comp {U : Set V} {J : V → V} (h : L2v U J) (i : Fin 3) : L2s U fun x => J x i := by
  refine ⟨(measurable_pi_apply i).comp h.1, (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_).trans_lt h.2⟩
  exact Finset.single_le_sum (f := fun i => J x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
theorem W12.add {u v : V → ℝ} {p r : V → V} (h : W12 Q u p) (h' : W12 Q v r) : W12 Q (fun x => u x + v x) fun x => p x + r x := by
  refine ⟨h.fn.add h'.fn, h.gr.add h'.gr, fun η hη i => ?_⟩
  have g1 := L2s_cont (grad_cont hη.1 i); have g2 := L2s_cont hη.1.continuous
  simp only [add_mul, Pi.add_apply]
  rw [integral_add (h.fn.mul g1) (h'.fn.mul g1), integral_add ((h.gr.comp i).mul g2) ((h'.gr.comp i).mul g2), h.weak η hη i, h'.weak η hη i]; ring
theorem W12.smul {u : V → ℝ} {p : V → V} (h : W12 Q u p) (c : ℝ) : W12 Q (fun x => c * u x) fun x => c • p x := by
  refine ⟨h.fn.smul c, h.gr.smul c, fun η hη i => ?_⟩
  simp only [mul_assoc, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_const_mul, h.weak η hη i]; ring
theorem W12.sub {u v : V → ℝ} {p r : V → V} (h : W12 Q u p) (h' : W12 Q v r) : W12 Q (fun x => u x - v x) fun x => p x - r x := by
  have := h.add (h'.smul (-1)); simpa [sub_eq_add_neg] using this
theorem en_nn (U : Set V) (J : V → V) : 0 ≤ en U J := integral_nonneg fun _ => sq_nn _
/-- Cauchy-Schwarz -/
theorem cs {U : Set V} {J p : V → V} (h : L2v U J) (h' : L2v U p) : |ip U J p| ≤ Real.sqrt (en U J) * Real.sqrt (en U p) := by
  -- for every `t > 0`: `2|ip| ≤ t en J + en p / t`
  have key : ∀ t > 0, 2 * |ip U J p| ≤ t * en U J + t⁻¹ * en U p := by
    intro t ht
    have h1 : |ip U J p| ≤ ∫ x in U, (t * sq (J x) + t⁻¹ * sq (p x)) / 2 := by
      refine (abs_integral_le_integral_abs).trans (integral_mono (h.dot h').abs (((h.isq.const_mul t).add (h'.isq.const_mul t⁻¹)).div_const 2) fun x => ?_)
      have h2 := sq_le_two (Real.sqrt t • J x) ((Real.sqrt t)⁻¹ • p x)
      have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
      rw [dot_smul, dot_smul_left, ← mul_assoc, inv_mul_cancel₀ hs, one_mul, sq_smul, sq_smul, inv_pow, Real.sq_sqrt ht.le] at h2
      exact h2
    have h3 : ∫ x in U, (t * sq (J x) + t⁻¹ * sq (p x)) / 2 = (t * en U J + t⁻¹ * en U p) / 2 := by
      rw [integral_div, integral_add (h.isq.const_mul t) (h'.isq.const_mul t⁻¹), integral_const_mul, integral_const_mul]; rfl
    rw [h3] at h1; linarith
  set a := Real.sqrt (en U J); set b := Real.sqrt (en U p)
  have ha : a ^ 2 = en U J := Real.sq_sqrt (en_nn _ _)
  have hb : b ^ 2 = en U p := Real.sq_sqrt (en_nn _ _)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [← ha, ← hb] at key
  -- `t = (b+d)/(a+d)`
  obtain ⟨d, hd, hd2⟩ : ∃ d > 0, d * (a + b + d) ≤ ε := by
    refine ⟨min 1 (ε / (a + b + 1)), by positivity, ?_⟩
    have h1 : min 1 (ε / (a + b + 1)) ≤ 1 := min_le_left _ _
    have h2 : min 1 (ε / (a + b + 1)) ≤ ε / (a + b + 1) := min_le_right _ _
    calc _ ≤ ε / (a + b + 1) * (a + b + 1) := by gcongr
      _ = ε := by field_simp
  have h1 := key ((b + d) / (a + d)) (by positivity)
  have h2 : (b + d) / (a + d) * a ^ 2 ≤ (b + d) * (a + d) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : a ^ 2 ≤ (a + d) * (a + d) := by nlinarith
    calc _ ≤ (b + d) * ((a + d) * (a + d)) := by gcongr
      _ = _ := by ring
  have h3 : ((b + d) / (a + d))⁻¹ * b ^ 2 ≤ (b + d) * (a + d) := by
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : b ^ 2 ≤ (b + d) * (b + d) := by nlinarith
    calc _ ≤ (a + d) * ((b + d) * (b + d)) := by gcongr
      _ = _ := by ring
  nlinarith
theorem en_le_h1 (u : V → ℝ) (p : V → V) : Real.sqrt (en Q p) ≤ h1 u p :=
  Real.sqrt_le_sqrt (by have : 0 ≤ ∫ x in Q, u x ^ 2 := integral_nonneg fun _ => sq_nonneg _; linarith)
theorem ip_add {U : Set V} {J p r : V → V} (h : L2v U J) (h1 : L2v U p) (h2 : L2v U r) : ip U J (fun x => p x + r x) = ip U J p + ip U J r := by
  unfold ip; rw [← integral_add (h.dot h1) (h.dot h2)]; simp only [dot_add]
theorem ip_smul (U : Set V) (J p : V → V) (c : ℝ) : ip U J (fun x => c • p x) = c * ip U J p := by
  unfold ip; rw [← integral_const_mul]; simp only [dot_smul]
theorem ip_comm (U : Set V) (J p : V → V) : ip U J p = ip U p J := by unfold ip; simp only [dot_comm]
theorem ip_sub {U : Set V} {J p r : V → V} (h : L2v U J) (h1 : L2v U p) (h2 : L2v U r) : ip U J (fun x => p x - r x) = ip U J p - ip U J r := by
  have := ip_add h h1 (h2.smul (-1)); rw [ip_smul] at this
  simpa [sub_eq_add_neg] using this
theorem ip_congr {U : Set V} {J p r : V → V} (h : ∀ᵐ x ∂volume.restrict U, p x = r x) : ip U J p = ip U J r :=
  integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-! ## Functionals `u ↦ ∫ U·∇u` -/
open Classical in
/-- a weak gradient of `u` -/
def gr (u : V → ℝ) : V → V := if h : ∃ p, W12 Q u p then h.choose else fun _ => 0
theorem gr_ok {u p} (h : W12 Q u p) : W12 Q u (gr u) := by
  have h' : ∃ p, W12 Q u p := ⟨p, h⟩
  unfold gr; rw [dif_pos h']; exact h'.choose_spec
theorem Hm.mono {ℓ N N'} (h : Hm ℓ N) (hN : N ≤ N') : Hm ℓ N' :=
  ⟨h.nn.trans hN, h.add, h.smul, fun u p hu => (h.bd u p hu).trans (mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg _)), h.tr⟩
theorem Hm.plus {ℓ ℓ' N N'} (h : Hm ℓ N) (h' : Hm ℓ' N') : Hm (fun u => ℓ u + ℓ' u) (N + N') :=
  ⟨add_nonneg h.nn h'.nn, fun u p v r hu hv => by rw [h.add u p v r hu hv, h'.add u p v r hu hv]; ring,
    fun c u p hu => by rw [h.smul c u p hu, h'.smul c u p hu]; ring,
    fun u p hu => by
      refine (abs_add_le _ _).trans ?_; rw [add_mul]; exact add_le_add (h.bd u p hu) (h'.bd u p hu),
    fun η hη => by rw [h.tr η hη, h'.tr η hη, add_zero]⟩
theorem Hm.cmul {ℓ N} (h : Hm ℓ N) (c : ℝ) : Hm (fun u => c * ℓ u) (|c| * N) :=
  ⟨mul_nonneg (abs_nonneg _) h.nn, fun u p v r hu hv => by rw [h.add u p v r hu hv]; ring,
    fun c' u p hu => by rw [h.smul c' u p hu]; ring,
    fun u p hu => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.bd u p hu) (abs_nonneg _),
    fun η hη => by rw [h.tr η hη, mul_zero]⟩
theorem Hm.sub' {ℓ N} (h : Hm ℓ N) {u v : V → ℝ} {p r : V → V} (hu : W12 Q u p) (hv : W12 Q v r) : ℓ (fun x => u x - v x) = ℓ u - ℓ v := by
  have h1 := h.add u p (fun x => -1 * v x) _ hu (hv.smul (-1))
  rw [h.smul (-1) v r hv] at h1
  have e : (fun x => u x - v x) = fun x => u x + -1 * v x := by funext x; ring
  rw [e, h1]; ring
section
variable (S : Sob)
include S
theorem ip_gr {U : V → V} {u : V → ℝ} {p : V → V} (hu : W12 Q u p) : ip Q U (gr u) = ip Q U p := ip_congr (S.uniq u _ _ (gr_ok hu) hu)
theorem test_W12 {η : V → ℝ} (h : Test Q η) : W12 Q η (grad η) := S.smW η h.1
theorem HmOf {U : V → V} (hU : L2v Q U) (hd : DivFree Q U) : Hm (fun u => ip Q U (gr u)) (Real.sqrt (en Q U)) := by
  refine ⟨Real.sqrt_nonneg _, fun u p v r hu hv => ?_, fun c u p hu => ?_, fun u p hu => ?_, fun η hη => ?_⟩
  · simp only [ip_gr S hu, ip_gr S hv, ip_gr S (hu.add hv)]; exact ip_add hU hu.gr hv.gr
  · simp only [ip_gr S hu, ip_gr S (hu.smul c)]; exact ip_smul _ _ _ _
  · simp only [ip_gr S hu]
    exact (cs hU hu.gr).trans (mul_le_mul_of_nonneg_left (en_le_h1 u p) (Real.sqrt_nonneg _))
  · simp only [ip_gr S (test_W12 S hη)]; exact hd η hη
end

/-! ## Smooth functions are Lipschitz on the closed cube -/
theorem smooth_lip {f : V → ℝ} (h : Smooth f) : ∃ φ L, Lip φ L ∧ ∀ x ∈ Set.Icc (0:V) 1, φ x = f x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:V)) (b := 1)).exists_bound_of_continuousOn (h.continuous_fderiv (by simp)).continuousOn
  have h1 : LipschitzOnWith (Real.toNNReal M) f (Set.Icc 0 1) := by
    refine (convex_Icc (0:V) 1).lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => (h.differentiable (by simp)) x) fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]; exact (hM x hx).trans (Real.le_coe_toNNReal M)
  obtain ⟨φ, hφ, he⟩ := h1.extend_real
  refine ⟨φ, Real.toNNReal M, fun x y => ?_, fun x hx => (he hx).symm⟩
  have := hφ.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (norm_le_nE _) (NNReal.coe_nonneg _))
theorem fpt_Icc (a : Face) {p : P2} (hp : p ∈ sq01) : fpt a p ∈ Set.Icc (0:V) 1 := by
  constructor
  · intro i
    refine Fin.succAboveCases (α := fun i => (0:V) i ≤ fpt a p i) a.1 ?_ ?_ i
    · simp only [fpt, Fin.insertNth_apply_same, Pi.zero_apply]; unfold lev; split_ifs <;> norm_num
    · intro k; simp only [fpt, Fin.insertNth_apply_succAbove, Pi.zero_apply]; exact (hp k).1
  · intro i
    refine Fin.succAboveCases (α := fun i => fpt a p i ≤ (1:V) i) a.1 ?_ ?_ i
    · simp only [fpt, Fin.insertNth_apply_same, Pi.one_apply]; unfold lev; split_ifs <;> norm_num
    · intro k; simp only [fpt, Fin.insertNth_apply_succAbove, Pi.one_apply]; exact (hp k).2.le
theorem tint_congr {f g : V → ℝ} (h : ∀ x ∈ Set.Icc (0:V) 1, f x = g x) {j : ℕ} (P : Dy j) : tint f P = tint g P :=
  setIntegral_congr_fun (meas_tile P) fun p hp => h _ (fpt_Icc P.1 (tile_sub P hp))
theorem pairJ_congr {f g : V → ℝ} (h : ∀ x ∈ Set.Icc (0:V) 1, f x = g x) (l : Flux) (j : ℕ) : pairJ l j f = pairJ l j g :=
  Finset.sum_congr rfl fun P _ => by rw [tint_congr h]

/-! ## Removing the total -/
/-- the uniform system `m |P| / 6` -/
def unif (m : ℝ) : Flux := fun j _ => m * ((4:ℝ) ^ j)⁻¹ / 6
theorem unif_add (m : ℝ) : Additive (unif m) := by
  intro j P
  have h := meas_children volume P
  simp only [vol_tile] at h
  have h2 : ((4:ℝ) ^ j)⁻¹ = ∑ P' : Dy (j + 1), if par P' = P then ((4:ℝ) ^ (j + 1))⁻¹ else 0 := by
    have h3 := congrArg ENNReal.toReal h
    rw [er, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum fun P' _ => by split_ifs; exacts [ENNReal.ofReal_ne_top, ENNReal.zero_ne_top]] at h3
    rw [h3]; refine Finset.sum_congr rfl fun P' _ => ?_
    split_ifs
    · exact ENNReal.toReal_ofReal (by positivity)
    · rfl
  unfold unif
  rw [h2, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun P' _ => by split_ifs <;> simp
theorem dA_level (f : V → ℝ) (hf : Continuous f) (j : ℕ) : ∑ P : Dy j, tint f P = dA f := by
  have key : ∀ j, ∑ P : Dy j, tint f P = ∑ a, ∫ p in sq01, f (fpt a p) := by
    intro j
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← tile_cover j a, integral_iUnion (fun k => meas_tile _) (fun k k' h => tile_disj h) (by rw [tile_cover]; exact face_int' hf a subset_rfl), tsum_fintype]; rfl
  rw [key j]; exact (key 0).symm
theorem pairJ_unif (m : ℝ) (j : ℕ) {f : V → ℝ} (hf : Continuous f) : pairJ (unif m) j f = m / 6 * dA f := by
  rw [← dA_level f hf j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  unfold unif; field_simp
theorem tot_unif (m : ℝ) : tot (unif m) = m := by
  unfold tot unif
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Dy]; simp; field_simp
/-- (E14) after removing the total: constant `(2 + 2/(1-2^{α-1})) A` -/
theorem E14_sub {α A : ℝ} (hα : α < 1) {l : Flux} (h : E14 α A l) : E14 α ((2 + 2 / (1 - 2 ^ (α - 1))) * A) fun j P => l j P - unif (tot l) j P := by
  intro J
  have hA := E14_nn h
  have hm : tot l ^ 2 ≤ 6 * A := by
    have := tot_le h; rw [← sq_abs]; calc _ ≤ Real.sqrt (6 * A) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := Real.sq_sqrt (by positivity)
  set g : ℝ := 2 ^ (α - 1) with hg
  have hg0 : 0 < g := by positivity
  have hg1 : g < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1 : ∀ j : ℕ, (2:ℝ) ^ (α * j) * ∑ P : Dy j, 2 ^ j * (l j P - unif (tot l) j P) ^ 2 ≤ 2 * ((2:ℝ) ^ (α * j) * ∑ P : Dy j, 2 ^ j * l j P ^ 2) + 2 * A * g ^ j := by
    intro j
    have h2 : ∑ P : Dy j, 2 ^ j * (l j P - unif (tot l) j P) ^ 2 ≤ 2 * (∑ P : Dy j, 2 ^ j * l j P ^ 2) + 2 * ∑ _P : Dy j, 2 ^ j * (tot l * ((4:ℝ) ^ j)⁻¹ / 6) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun P _ => ?_
      have : (l j P - unif (tot l) j P) ^ 2 ≤ 2 * l j P ^ 2 + 2 * (tot l * ((4:ℝ) ^ j)⁻¹ / 6) ^ 2 := by unfold unif; nlinarith [sq_nonneg (l j P + tot l * ((4:ℝ) ^ j)⁻¹ / 6)]
      calc _ ≤ 2 ^ j * (2 * l j P ^ 2 + 2 * (tot l * ((4:ℝ) ^ j)⁻¹ / 6) ^ 2) := by gcongr
        _ = _ := by ring
    have h3 : ∑ _P : Dy j, 2 ^ j * (tot l * ((4:ℝ) ^ j)⁻¹ / 6) ^ 2 = tot l ^ 2 / 6 * ((2:ℝ) ^ j)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Dy]
      have : (4:ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
      rw [this]; field_simp
    have h4 : (2:ℝ) ^ (α * j) * ((2:ℝ) ^ j)⁻¹ = g ^ j := by
      rw [hg, ← Real.rpow_natCast 2 j, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [h3] at h2
    calc _ ≤ (2:ℝ) ^ (α * j) * (2 * (∑ P : Dy j, 2 ^ j * l j P ^ 2) + 2 * (tot l ^ 2 / 6 * ((2:ℝ) ^ j)⁻¹)) := by gcongr
      _ = 2 * ((2:ℝ) ^ (α * j) * ∑ P : Dy j, 2 ^ j * l j P ^ 2) + 2 * (tot l ^ 2 / 6) * ((2:ℝ) ^ (α * j) * ((2:ℝ) ^ j)⁻¹) := by ring
      _ ≤ _ := by rw [h4]; have : tot l ^ 2 / 6 ≤ A := by linarith
                  gcongr
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h5 : ∑ j ∈ Finset.range J, g ^ j ≤ 1 / (1 - g) := by
    rw [geom_sum_eq hg1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have : 0 < 1 - g := by linarith
    gcongr; linarith [pow_pos hg0 J]
  have h6 := h J
  calc _ ≤ 2 * A + 2 * A * (1 / (1 - g)) := by gcongr
    _ = _ := by ring
theorem pairJ_split (l l' : Flux) (j : ℕ) (f : V → ℝ) : pairJ (fun j P => l j P - l' j P) j f = pairJ l j f - pairJ l' j f := by
  unfold pairJ; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## The functional of a limit system -/
/-- **E.13, functional part, from E.12.** The hypotheses are only additivity and (E14). -/
def E13fun : Prop := ∀ α : ℝ, 0 < α → α < 1 → ∃ Cα > 0, ∀ (A : ℝ) (l : Flux), Additive l → E14 α A l → ∃ ℓ : (V → ℝ) → ℝ, Hm ℓ (Cα * Real.sqrt A) ∧ Rep l ℓ ∧
  (∀ φ L, Lip φ L → Tendsto (fun j => pairJ l j φ) atTop (𝓝 (ℓ φ))) ∧ ℓ one = tot l
theorem E13fun_of (S : Sob) (h12 : E_12) : E13fun := by
  intro α hα hα1
  obtain ⟨U₀, W, Ul, _, _, h12⟩ := h12
  obtain ⟨C₁, hC₁, h12⟩ := h12 α hα hα1
  obtain ⟨τ, Nτ, hτ, hτf⟩ := S.trace 0 fun _ => 1
  have hτf' : ∀ f, Smooth f → τ f = dA f := fun f hf => by rw [hτf f hf]; unfold tcInt dA; simp
  set B := 2 + 2 / (1 - (2:ℝ) ^ (α - 1)) with hB
  have hB0 : 0 < B := by
    have : (2:ℝ) ^ (α - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have : 0 < 1 - (2:ℝ) ^ (α - 1) := by linarith
    positivity
  refine ⟨C₁ * Real.sqrt B + Nτ, by have := hτ.nn; positivity, fun A l hl h14 => ?_⟩
  have hA := E14_nn h14
  set m := tot l with hm
  set l₀ : Flux := fun j P => l j P - unif m j P with hl₀
  have a₀ : Additive l₀ := fun j P => by
    simp only [hl₀]; rw [hl j P, unif_add m j P, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have t₀ : tot l₀ = 0 := by
    have : tot l₀ = tot l - tot (unif m) := by unfold tot; simp only [hl₀]; rw [Finset.sum_sub_distrib]
    rw [this, tot_unif]; simp [hm]
  obtain ⟨hbd, hdiv, _, _, _, hUl, hconv, hnorm, _⟩ := h12 (B * A) l₀ a₀ (E14_sub hα1 h14) t₀
  have hUjL : ∀ j, L2v Q (Uj U₀ W l₀ j) := by
    intro j
    have bd : ∀ F : V → V, Bdd F → L2v Q F := fun F hF => by
      obtain ⟨hFm, M, hM⟩ := hF
      refine L2v.of_int hFm (Integrable.mono' (integrableOn_const (C := M ^ 2) volQ_lt.ne) (msq hFm).aestronglyMeasurable (Eventually.of_forall fun x => ?_))
      rw [Real.norm_of_nonneg (sq_nn _), ← nE_sq]; exact pow_le_pow_left₀ (nE_nn _) (hM x) 2
    induction j with
    | zero =>
      have e : Uj U₀ W l₀ 0 = U₀ l₀ := by funext x; simp [Uj]
      rw [e]; exact bd _ hbd.1
    | succ j ih =>
      have := ih.add (bd _ (hbd.2 j))
      have e : (fun x => Uj U₀ W l₀ j x + W j l₀ x) = Uj U₀ W l₀ (j + 1) := by funext x; simp only [Uj]; rw [Finset.sum_range_succ, add_assoc]
      rwa [e] at this
  -- weak limit of the pairings
  have hlim : ∀ p, L2v Q p → Tendsto (fun j => ip Q (Uj U₀ W l₀ j) p) atTop (𝓝 (ip Q (Ul l₀) p)) := by
    intro p hp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun j : ℕ => C₁ * Real.sqrt (B * A) * 2 ^ (-(α * j / 2)) * Real.sqrt (en Q p)) atTop (𝓝 0) := by
      have := ((decay (show 0 < α / 2 by linarith)).const_mul (C₁ * Real.sqrt (B * A))).mul_const (Real.sqrt (en Q p))
      rw [mul_zero, zero_mul] at this
      refine this.congr fun j => ?_
      congr 3; ring
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h1
    have e : ip Q (Uj U₀ W l₀ j) p - ip Q (Ul l₀) p = -ip Q (fun x => Ul l₀ x - Uj U₀ W l₀ j x) p := by
      rw [ip_comm Q (fun x => Ul l₀ x - Uj U₀ W l₀ j x), ip_sub hp hUl (hUjL j), ip_comm Q p, ip_comm Q p]; ring
    rw [e, norm_neg, Real.norm_eq_abs]
    exact (cs (hUl.sub (hUjL j)) hp).trans (mul_le_mul_of_nonneg_right (hconv j) (Real.sqrt_nonneg _))
  have hUdiv : DivFree Q (Ul l₀) := fun η hη => by
    have h1 := hlim _ (L2v_cont (grad_cont' hη.1))
    have h2 : (fun j => ip Q (Uj U₀ W l₀ j) (grad η)) = fun _ => 0 := funext fun j => (hdiv j).1 η hη
    rw [h2] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
  set ℓ : (V → ℝ) → ℝ := fun u => ip Q (Ul l₀) (gr u) + m / 6 * τ u with hℓ
  have hH : Hm ℓ (Real.sqrt (en Q (Ul l₀)) + |m / 6| * Nτ) := (HmOf S hUl hUdiv).plus (hτ.cmul _)
  have hbound : Real.sqrt (en Q (Ul l₀)) + |m / 6| * Nτ ≤ (C₁ * Real.sqrt B + Nτ) * Real.sqrt A := by
    have h1 : |m / 6| ≤ Real.sqrt A := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6), div_le_iff₀ (by norm_num)]
      refine (tot_le h14).trans ?_
      rw [Real.sqrt_mul (by norm_num), mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
    rw [Real.sqrt_mul hB0.le] at hnorm
    have h2 := mul_le_mul_of_nonneg_right h1 hτ.nn
    linarith
  have hRep : Rep l ℓ := by
    intro f hf
    have h1 := hlim _ (L2v_cont (grad_cont' hf))
    have h2 : ∀ j, pairJ l j f = ip Q (Uj U₀ W l₀ j) (grad f) + m / 6 * dA f := fun j => by
      rw [(hdiv j).2 f hf, ← pairJ_unif m j hf.continuous, hl₀, pairJ_split]; ring
    simp only [h2, hℓ, ip_gr S (S.smW f hf), hτf' f hf]
    exact h1.add_const _
  have hLip : ∀ φ L, Lip φ L → Tendsto (fun j => pairJ l j φ) atTop (𝓝 (ℓ φ)) := by
    intro φ L hφ
    obtain ⟨y, hy⟩ := lim_exists hα hl h14 hφ
    obtain ⟨p, hp, happ⟩ := S.lip φ L hφ
    have hL := hφ.nn; have hCal := (Cal_pos hα).le
    set N := Real.sqrt (en Q (Ul l₀)) + |m / 6| * Nτ
    have hN : 0 ≤ N := hH.nn
    suffices h : y = ℓ φ by rwa [h] at hy
    refine eq_of_forall_dist_le fun δ hδ => ?_
    rw [Real.dist_eq]
    have t1 : Tendsto (fun J₀ : ℕ => Cal α * (L + L) * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2)))) atTop (𝓝 0) := by
      have := ((decay' hα).const_mul (Real.sqrt A)).const_mul (Cal α * (L + L))
      simpa only [mul_zero] using this
    obtain ⟨J₀, hJ₀⟩ := (t1.eventually (gt_mem_nhds (show 0 < δ / 3 by linarith))).exists
    set Zl := ∑ P : Dy J₀, |l J₀ P| with hZ
    have hZ0 : 0 ≤ Zl := Finset.sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨f, hf, hfL, hfs, hfh⟩ := happ (δ / (3 * (Zl + N + 1))) (by positivity)
    have hd : Lip (fun x => f x - φ x) (L + L) := fun x x' => by
      have h1 := hfL x x'; have h2 := hφ x x'
      have e : f x - φ x - (f x' - φ x') = (f x - f x') - (φ x - φ x') := by ring
      rw [e, add_mul]; exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hdJ : ∀ j, pairJ l j (fun x => f x - φ x) = pairJ l j f - pairJ l j φ := fun j => by
      unfold pairJ; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      unfold tint; rw [integral_sub (face_int' hf.continuous P.1 (tile_sub P)) (face_int' hφ.cont P.1 (tile_sub P))]; ring
    have h1 : |ℓ f - y| ≤ δ / 3 + δ / 3 := by
      have h2 : Tendsto (fun j => pairJ l j fun x => f x - φ x) atTop (𝓝 (ℓ f - y)) := by simp only [hdJ]; exact (hRep f hf).sub hy
      refine le_of_tendsto h2.abs ?_
      filter_upwards [eventually_ge_atTop J₀] with J hJ
      have h3 := tele14 hα hl h14 hJ hd
      have h4 : |pairJ l J₀ fun x => f x - φ x| ≤ δ / 3 := by
        rw [pairJ_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ P : Dy J₀, |l J₀ P| * (δ / (3 * (Zl + N + 1))) := Finset.sum_le_sum fun P _ => by
              rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have := tme_close hd.cont P (c := 0) (ε := δ / (3 * (Zl + N + 1))) fun p _ => by rw [sub_zero]; exact hfs _
              rwa [sub_zero] at this
          _ = Zl * (δ / (3 * (Zl + N + 1))) := by rw [← Finset.sum_mul]
          _ ≤ (Zl + N + 1) * (δ / (3 * (Zl + N + 1))) := by gcongr; linarith
          _ = δ / 3 := by field_simp
      have e : pairJ l J (fun x => f x - φ x) = (pairJ l J (fun x => f x - φ x) - pairJ l J₀ fun x => f x - φ x) + pairJ l J₀ fun x => f x - φ x := by ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      linarith
    have h5 : |ℓ f - ℓ φ| ≤ δ / 3 := by
      rw [← hH.sub' (S.smW f hf) hp]
      refine (hH.bd _ _ ((S.smW f hf).sub hp)).trans ?_
      calc _ ≤ N * (δ / (3 * (Zl + N + 1))) := mul_le_mul_of_nonneg_left hfh.le hN
        _ ≤ (Zl + N + 1) * (δ / (3 * (Zl + N + 1))) := by gcongr; linarith
        _ = δ / 3 := by field_simp
    have e : y - ℓ φ = -(ℓ f - y) + (ℓ f - ℓ φ) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith
  refine ⟨ℓ, hH.mono hbound, hRep, hLip, ?_⟩
  have h1 := hLip one 0 Lip_one
  simp only [pairJ_one hl] at h1
  exact (tendsto_nhds_unique h1 tendsto_const_nhds)

/-- **Lemma E.13 follows from Lemma E.12 and the textbook facts.** -/
theorem E_13_of_fun (hf : E13fun) : E_13 := by
  refine ⟨4, by norm_num, fun α hα hα1 => ?_⟩
  obtain ⟨C₁, hC₁, hf⟩ := hf α hα hα1
  have hCal := Cal_pos hα
  refine ⟨max C₁ (Cal α), lt_max_of_lt_left hC₁, fun A a jD w ha ha0 hj h15 htv => ⟨fun n φ L hφ J₀ hJ => ?_, ?_⟩⟩
  · refine (E13_est hα (ha n) (h15 n) hφ hJ).trans ?_
    have hL := hφ.nn
    have hA : 0 ≤ A := (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ => mn_nn j (ha n) _)).trans (h15 n)
    have := (ha n).le
    have : Cal α ≤ max C₁ (Cal α) := le_max_right _ _
    gcongr
  · obtain ⟨s, hs, l, hl, hadd, h14⟩ := E13_flux hα (Eventually.of_forall ha) ha0 hj (Eventually.of_forall h15) fun n => fl_add (w n)
    obtain ⟨ℓ, h1, h2, h3, h4⟩ := hf A l hadd h14
    have hst := hs.tendsto_atTop
    refine ⟨s, hs, l, ℓ, hl, hadd, h14, fun φ L hφ => ⟨h3 φ L hφ, ?_⟩, h2, h1.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)), ?_, h4, ?_⟩
    · exact E13_conv hα (fun n => ha (s n)) (ha0.comp hst) (hj.comp hst) (fun n => h15 (s n)) (htv.comp hst) hl hadd h14 hφ (h3 φ L hφ)
    · rw [h4]; exact tendsto_finset_sum _ fun P _ => hl 0 P
    · rw [h4]; exact tot_le h14
theorem E_13_of (S : Sob) (h12 : E_12) : E_13 := E_13_of_fun (E13fun_of S h12)
#print axioms E13fun_of
#print axioms E_13_of
end FHE
