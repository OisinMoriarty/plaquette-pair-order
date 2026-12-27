/-
FH.W14_Tay. Mixed Taylor coefficients of holomorphic functions of four variables, each variable at most once:
`D s φ` for `s ⊆ Fin 4`. Product rule, uniqueness, and exchange with integrals. No axioms, no `sorry`.
-/
import FH.R5_Ana
import FH.C_Defs
import FH.ML.Analysis_Complex_CauchyIntegral
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W14
open Classical FH.C

/-! ## two facts on one variable (from Mathlib.Analysis.Complex.Liouville, which is not compiled here) -/
theorem deriv_circ {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R) (hf : DiffContOnCl ℂ f (Metric.ball 0 R)) :
    deriv f 0 = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, R), (z ^ 2)⁻¹ • f z := by
  lift R to NNReal using hR.le
  refine (hf.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt.deriv.trans ?_
  simp only [cauchyPowerSeries_apply, one_div, pow_one, smul_smul, sub_zero, pow_two, mul_inv]
theorem deriv_nrm {R C : ℝ} {f : ℂ → ℂ} (hR : 0 < R) (hf : DiffContOnCl ℂ f (Metric.ball 0 R)) (hC : ∀ z ∈ Metric.sphere (0:ℂ) R, ‖f z‖ ≤ C) : ‖deriv f 0‖ ≤ C / R := by
  have : ∀ z ∈ Metric.sphere (0:ℂ) R, ‖(z ^ 2)⁻¹ • f z‖ ≤ C / (R * R) := fun z hz => by
    have hz' : ‖z‖ = R := by simpa using hz
    rw [norm_smul, norm_inv, norm_pow, hz', pow_two, inv_mul_eq_div]
    exact (div_le_div_iff_of_pos_right (mul_pos hR hR)).2 (hC z hz)
  rw [deriv_circ hR hf]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le this).trans (le_of_eq ?_)
  field_simp

/-- the unit field in the slot `i` -/
def ee (i : Fin 4) : Fld := Pi.single i 1
theorem ee_norm (i : Fin 4) : ‖ee i‖ = 1 := by
  unfold ee; rw [Pi.norm_single]; exact norm_one
abbrev Bl (r : ℝ) : Set Fld := Metric.ball 0 r
def Hol (r : ℝ) (φ : Fld → ℂ) : Prop := DifferentiableOn ℂ φ (Bl r)
def dd (i : Fin 4) (φ : Fld → ℂ) (y : Fld) : ℂ := deriv (fun z : ℂ => φ (y + z • ee i)) 0

theorem line_h (y : Fld) (i : Fin 4) (z : ℂ) : HasDerivAt (fun z : ℂ => y + z • ee i) (ee i) z := by
  simpa using ((hasDerivAt_id z).smul_const (ee i)).const_add y
variable {r : ℝ} {φ ψ : Fld → ℂ}
theorem Hol.at (h : Hol r φ) {y : Fld} (hy : y ∈ Bl r) : DifferentiableAt ℂ φ y := h.differentiableAt (Metric.isOpen_ball.mem_nhds hy)
theorem dd_f (h : Hol r φ) {y : Fld} (hy : y ∈ Bl r) (i : Fin 4) : dd i φ y = fderiv ℂ φ y (ee i) := by
  have a : HasFDerivAt φ (fderiv ℂ φ y) (y + (0:ℂ) • ee i) := by simpa using (h.at hy).hasFDerivAt
  exact (a.comp_hasDerivAt (0:ℂ) (line_h y i 0)).deriv
theorem dd_h (h : Hol r φ) {y : Fld} (hy : y ∈ Bl r) (i : Fin 4) : HasDerivAt (fun z : ℂ => φ (y + z • ee i)) (dd i φ y) 0 := by
  have a : HasFDerivAt φ (fderiv ℂ φ y) (y + (0:ℂ) • ee i) := by simpa using (h.at hy).hasFDerivAt
  rw [dd_f h hy]; exact a.comp_hasDerivAt (0:ℂ) (line_h y i 0)
theorem dd_congr (h : Set.EqOn φ ψ (Bl r)) (i : Fin 4) : Set.EqOn (dd i φ) (dd i ψ) (Bl r) := fun y hy => by
  refine Filter.EventuallyEq.deriv_eq ?_
  have c : ContinuousAt (fun z : ℂ => y + z • ee i) 0 := (line_h y i 0).continuousAt
  have : Bl r ∈ 𝓝 (y + (0:ℂ) • ee i) := by simpa using Metric.isOpen_ball.mem_nhds hy
  filter_upwards [c this] with z hz using h hz

/-- room around a point -/
theorem room {y : Fld} (hy : y ∈ Bl r) : ∃ ρ > 0, ∀ w : Fld, ‖w‖ < 2 * ρ → y + w ∈ Bl r := by
  rw [mem_ball_zero_iff] at hy
  refine ⟨(r - ‖y‖) / 2, by linarith, fun w hw => ?_⟩
  rw [mem_ball_zero_iff]; have := norm_add_le y w; linarith
/-- Cauchy's formula -/
theorem cauchy (h : Hol r φ) {y : Fld} {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ w : Fld, ‖w‖ < 2 * ρ → y + w ∈ Bl r) (i : Fin 4) :
    dd i φ y = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, ρ), (z ^ 2)⁻¹ • φ (y + z • ee i) := by
  have d : DifferentiableOn ℂ (fun z : ℂ => φ (y + z • ee i)) (Metric.closedBall 0 ρ) := fun z hz => by
    have hz' : ‖z • ee i‖ < 2 * ρ := by rw [norm_smul, ee_norm, mul_one]; have : ‖z‖ ≤ ρ := by simpa using hz
                                        linarith
    exact ((h.at (hr _ hz')).comp z (line_h y i z).differentiableAt).differentiableWithinAt
  have := deriv_circ hρ (DifferentiableOn.diffContOnCl (by rw [closure_ball _ hρ.ne']; exact d))
  simpa [dd] using this
theorem dd_le (h : Hol r φ) {y : Fld} {ρ b : ℝ} (hρ : 0 < ρ) (hr : ∀ w : Fld, ‖w‖ < 2 * ρ → y + w ∈ Bl r) (hb : ∀ x ∈ Bl r, ‖φ x‖ ≤ b) (i : Fin 4) : ‖dd i φ y‖ ≤ b / ρ := by
  refine deriv_nrm hρ ?_ fun z hz => ?_
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hρ.ne']
    intro z hz
    have hz' : ‖z • ee i‖ < 2 * ρ := by rw [norm_smul, ee_norm, mul_one]; have : ‖z‖ ≤ ρ := by simpa using hz
                                        linarith
    exact ((h.at (hr _ hz')).comp z (line_h y i z).differentiableAt).differentiableWithinAt
  · refine hb _ (hr _ ?_)
    rw [norm_smul, ee_norm, mul_one]; have : ‖z‖ = ρ := by simpa using hz
    linarith
/-- integrand of Cauchy's formula -/
def χF (φ : Fld → ℂ) (y v : Fld) (k : ℂ) (w : Fld) : ℂ := k * φ (y + v + w)
/-- the kernel of Cauchy's formula -/
def kr (ρ θ : ℝ) : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹ * (deriv (circleMap 0 ρ) θ * (circleMap 0 ρ θ ^ 2)⁻¹)
theorem small (h : Hol r φ) {y : Fld} (hy : y ∈ Bl r) : ∃ ρ > 0, (∀ w : Fld, ‖w‖ < 4 * ρ → y + w ∈ Bl r) ∧ ∃ b : ℝ, ∀ w : Fld, ‖w‖ < 2 * ρ → ‖φ (y + w)‖ ≤ b := by
  obtain ⟨ρ₀, hρ₀, hr₀⟩ := room hy
  have c : ContinuousAt φ y := (h.at hy).continuousAt
  obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 c 1 one_pos
  have m1 := min_le_left (ρ₀ / 2) (δ / 4)
  have m2 := min_le_right (ρ₀ / 2) (δ / 4)
  refine ⟨min (ρ₀ / 2) (δ / 4), by positivity, fun w hw => hr₀ w (by linarith), ‖φ y‖ + 1, fun w hw => ?_⟩
  have : ‖w‖ < δ := by linarith
  have := H (x := y + w) (by simpa [dist_eq_norm] using this)
  rw [dist_eq_norm] at this
  have := norm_le_norm_add_norm_sub' (φ (y + w)) (φ y); linarith
section kit
variable {y : Fld} {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ w : Fld, ‖w‖ < 4 * ρ → y + w ∈ Bl r)
include hρ
theorem cnz (j : Fin 4) (θ : ℝ) : ‖circleMap 0 ρ θ • ee j‖ = ρ := by rw [norm_smul, ee_norm, mul_one, norm_circleMap_zero, abs_of_pos hρ]
theorem ins (j : Fin 4) {w : Fld} (hw : w ∈ Bl ρ) (θ : ℝ) : ‖circleMap 0 ρ θ • ee j + w‖ < 2 * ρ := by
  rw [mem_ball_zero_iff] at hw
  have := norm_add_le (circleMap 0 ρ θ • ee j) w; rw [cnz hρ] at this; linarith
theorem kr_cont : Continuous (kr ρ) := by
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · have e : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * Complex.I := funext fun θ => deriv_circleMap 0 ρ θ
    rw [e]; exact (continuous_circleMap 0 _).mul continuous_const
  · exact ((continuous_circleMap 0 _).pow 2).inv₀ fun θ => pow_ne_zero _ (circleMap_ne_center hρ.ne')
theorem kr_norm (θ : ℝ) : ‖kr ρ θ‖ = ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ * (ρ * (ρ ^ 2)⁻¹) := by
  unfold kr; rw [norm_mul, norm_mul, norm_inv (_ ^ 2), norm_pow, norm_circleMap_zero, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hρ]
include hr
theorem inB (j : Fin 4) {w : Fld} (hw : w ∈ Bl ρ) (θ : ℝ) : y + circleMap 0 ρ θ • ee j + w ∈ Bl r := by
  rw [add_assoc]; exact hr _ (by have := ins hρ j hw θ; linarith)
theorem rep (h : Hol r φ) (j : Fin 4) {w : Fld} (hw : w ∈ Bl ρ) : dd j φ (y + w) = ∫ θ in Set.Ioc (0:ℝ) (2 * Real.pi), χF φ y (circleMap 0 ρ θ • ee j) (kr ρ θ) w := by
  rw [mem_ball_zero_iff] at hw
  rw [cauchy h hρ (fun w' hw' => by rw [add_assoc]; exact hr _ (by have := norm_add_le w w'; linarith)) j, circleIntegral,
    intervalIntegral.integral_of_le (by positivity), smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [kr, χF, smul_eq_mul]; rw [add_right_comm]; ring
theorem rep_hol (h : Hol r φ) (j : Fin 4) (θ : ℝ) : Hol ρ (χF φ y (circleMap 0 ρ θ • ee j) (kr ρ θ)) := fun w hw =>
  ((DifferentiableAt.comp w (h.at (inB hρ hr j hw θ)) (differentiableAt_id.const_add _)).const_mul (kr ρ θ)).differentiableWithinAt
theorem rep_meas (h : Hol r φ) (j : Fin 4) {w : Fld} (hw : w ∈ Bl ρ) (μ : Measure ℝ) : AEStronglyMeasurable (fun θ => χF φ y (circleMap 0 ρ θ • ee j) (kr ρ θ) w) μ := by
  refine Continuous.aestronglyMeasurable ((kr_cont hρ).mul (continuous_iff_continuousAt.2 fun θ => ?_))
  exact ContinuousAt.comp (f := fun θ => y + circleMap 0 ρ θ • ee j + w) (h.at (inB hρ hr j hw θ)).continuousAt
    ((continuous_const.add ((continuous_circleMap 0 _).smul continuous_const)).add continuous_const).continuousAt
omit hr in
theorem rep_le {b : ℝ} (hb : ∀ w : Fld, ‖w‖ < 2 * ρ → ‖φ (y + w)‖ ≤ b) (j : Fin 4) {w : Fld} (hw : w ∈ Bl ρ) (θ : ℝ) :
    ‖χF φ y (circleMap 0 ρ θ • ee j) (kr ρ θ) w‖ ≤ ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ * (ρ * (ρ ^ 2)⁻¹) * b := by
  unfold χF; rw [norm_mul, kr_norm hρ, add_assoc]
  exact mul_le_mul_of_nonneg_left (hb _ (ins hρ j hw θ)) (by positivity)
end kit
/-- partial derivatives are holomorphic -/
theorem Hol.dd (h : Hol r φ) (i : Fin 4) : Hol r (dd i φ) := fun y hy => by
  obtain ⟨ρ, hρ, hr, b, hb⟩ := small h hy
  have H := FH.R5.hol_int (μ := volume.restrict (Set.Ioc (0:ℝ) (2 * Real.pi))) (F := fun w θ => χF φ y (circleMap 0 ρ θ • ee i) (kr ρ θ) w) (b := fun _ => ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ * (ρ * (ρ ^ 2)⁻¹) * b)
    (fun w hw => rep_meas hρ hr h i hw _) (ae_of_all _ fun θ => rep_hol hρ hr h i θ) (ae_of_all _ fun θ w hw => rep_le hρ hb i hw θ) (integrable_const _)
  have d0 : DifferentiableAt ℂ (fun w : Fld => FH.W14.dd i φ (y + w)) 0 :=
    (H.congr fun w hw => rep hρ hr h i hw).differentiableAt (Metric.ball_mem_nhds 0 hρ)
  have : DifferentiableAt ℂ (fun x : Fld => FH.W14.dd i φ (y + (x - y))) y :=
    DifferentiableAt.comp y (g := fun w : Fld => FH.W14.dd i φ (y + w)) (f := fun x : Fld => x - y) (by dsimp only; rw [sub_self]; exact d0) (differentiableAt_id.sub_const y)
  have e : (fun x : Fld => FH.W14.dd i φ (y + (x - y))) = FH.W14.dd i φ := funext fun x => by rw [add_sub_cancel]
  rw [e] at this; exact this.differentiableWithinAt
section int
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Fld → ℂ} {b : Ω → ℝ}
theorem dd_meas (hd : ∀ᵐ ω ∂μ, Hol r (F ω)) (hm : ∀ y ∈ Bl r, AEStronglyMeasurable (fun ω => F ω y) μ) (i) {y : Fld} (hy : y ∈ Bl r) : AEStronglyMeasurable (fun ω => dd i (F ω) y) μ := by
  obtain ⟨ρ, hρ, hr⟩ := room hy
  let u : ℕ → ℂ := fun n => ((ρ / (n + 1) : ℝ) : ℂ)
  have un : ∀ n, u n ≠ 0 := fun n => by simp only [u]; exact_mod_cast (by positivity : ρ / ((n:ℝ) + 1) ≠ 0)
  have ut : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall un⟩
    have : Tendsto (fun n : ℕ => ρ / ((n:ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0)).const_mul ρ
      simpa [div_eq_mul_inv] using this
    simpa [u, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp this
  have ub : ∀ n, ‖u n • ee i‖ < 2 * ρ := fun n => by
    rw [norm_smul, ee_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ρ / ((n:ℝ) + 1) ≤ ρ := div_le_self hρ.le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    linarith
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ω => (u n)⁻¹ • (F ω (y + u n • ee i) - F ω y)) (fun n => ?_) ?_
  · have := ((hm _ (hr _ (ub n))).sub (hm y hy)).const_smul (u n)⁻¹
    exact this
  filter_upwards [hd] with ω h
  have := (dd_h h hy i).tendsto_slope_zero.comp ut
  simpa [Function.comp_def] using this
theorem dd_int (hd : ∀ᵐ ω ∂μ, Hol r (F ω)) (hm : ∀ y ∈ Bl r, AEStronglyMeasurable (fun ω => F ω y) μ) (hb : ∀ᵐ ω ∂μ, ∀ y ∈ Bl r, ‖F ω y‖ ≤ b ω) (hi : Integrable b μ) (i) {y : Fld} (hy : y ∈ Bl r) :
    dd i (fun y => ∫ ω, F ω y ∂μ) y = ∫ ω, dd i (F ω) y ∂μ := by
  obtain ⟨ρ, hρ, hr⟩ := room hy
  have ln : ∀ z ∈ Metric.ball (0:ℂ) ρ, ‖z • ee i‖ < ρ := fun z hz => by rw [norm_smul, ee_norm, mul_one]; simpa using hz
  have sh : ∀ (φ : Fld → ℂ) (z : ℂ), Hol r φ → z ∈ Metric.ball (0:ℂ) ρ → HasDerivAt (fun z : ℂ => φ (y + z • ee i)) (dd i φ (y + z • ee i)) z := fun φ z h hz => by
    have hz' := hr _ (lt_of_lt_of_le (ln z hz) (by linarith))
    rw [dd_f h hz']; exact (h.at hz').hasFDerivAt.comp_hasDerivAt z (line_h y i z)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ) (F := fun z ω => F ω (y + z • ee i)) (F' := fun z ω => dd i (F ω) (y + z • ee i)) (x₀ := 0) (ε := ρ) (bound := fun ω => b ω / (ρ / 2))
    hρ ?_ ?_ ?_ ?_ (hi.div_const _) ?_
  · have h := this.2.deriv; simpa [dd] using h
  · filter_upwards [Metric.ball_mem_nhds (0:ℂ) hρ] with z hz using hm _ (hr _ (lt_of_lt_of_le (ln z hz) (by linarith)))
  · refine Integrable.mono' hi (by simpa using hm y hy) ?_
    filter_upwards [hb] with ω h using by simpa using h y hy
  · simpa using dd_meas hd hm i hy
  · filter_upwards [hd, hb] with ω h h' z hz
    refine dd_le h (by positivity) (fun w hw => ?_) h' i
    rw [add_assoc]; exact hr _ (by have := norm_add_le (z • ee i) w; have := ln z hz; linarith)
  · filter_upwards [hd] with ω h z hz using sh _ z h hz
end int
/-- the order of the derivatives does not matter -/
theorem dd_comm (h : Hol r φ) (i j : Fin 4) : Set.EqOn (dd i (dd j φ)) (dd j (dd i φ)) (Bl r) := fun y hy => by
  obtain ⟨ρ, hρ, hr, b, hb⟩ := small h hy
  have z : (0:Fld) ∈ Bl ρ := Metric.mem_ball_self hρ
  have e1 : dd i (dd j φ) y = dd i (fun w => dd j φ (y + w)) 0 := by simp only [dd, add_assoc, zero_add]
  rw [e1, dd_congr (r := ρ) (fun w hw => rep hρ hr h j hw) i z,
    dd_int (r := ρ) (b := fun _ => ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ * (ρ * (ρ ^ 2)⁻¹) * b) (ae_of_all _ fun θ => rep_hol hρ hr h j θ)
      (fun w hw => rep_meas hρ hr h j hw _) (ae_of_all _ fun θ w hw => rep_le hρ hb j hw θ) (integrable_const _) i z]
  have := rep hρ hr (h.dd i) j z
  rw [add_zero] at this; rw [this]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  have m := inB hρ hr j z θ
  rw [add_zero] at m
  have := ((dd_h h m i).const_mul (kr ρ θ)).deriv
  unfold χF; dsimp only
  rw [add_zero, ← this]; simp only [dd, zero_add]

/-! ## the family of mixed derivatives -/
def op (i : Fin 4) (s : Finset (Fin 4)) (φ : Fld → ℂ) : Fld → ℂ := if i ∈ s then dd i φ else φ
def D (s : Finset (Fin 4)) (φ : Fld → ℂ) : Fld → ℂ := op 0 s (op 1 s (op 2 s (op 3 s φ)))
theorem Hol.op (h : Hol r φ) (i s) : Hol r (op i s φ) := by unfold FH.W14.op; split_ifs; exacts [h.dd i, h]
theorem Hol.D (h : Hol r φ) (s) : Hol r (D s φ) := (((h.op 3 s).op 2 s).op 1 s).op 0 s
theorem op_congr (h : Set.EqOn φ ψ (Bl r)) (i s) : Set.EqOn (op i s φ) (op i s ψ) (Bl r) := by unfold op; split_ifs; exacts [dd_congr h i, h]
theorem op_comm (h : Hol r φ) (i j s) : Set.EqOn (dd i (op j s φ)) (op j s (dd i φ)) (Bl r) := by
  unfold op; split_ifs; exacts [dd_comm h i j, fun _ _ => rfl]
/-- `Φ` is the family of the mixed derivatives of `φ` -/
structure Ext (r : ℝ) (φ : Fld → ℂ) (Φ : Finset (Fin 4) → Fld → ℂ) : Prop where
  zero : Set.EqOn (Φ ∅) φ (Bl r)
  hol : ∀ s, Hol r (Φ s)
  step : ∀ s i, i ∉ s → Set.EqOn (Φ (insert i s)) (dd i (Φ s)) (Bl r)
theorem ext_D (h : Hol r φ) : Ext r φ fun s => D s φ := by
  refine ⟨fun y _ => by simp [D, op], fun s => h.D s, fun s i hi => ?_⟩
  have o : ∀ j, j ≠ i → ∀ φ, op j (insert i s) φ = op j s φ := fun j hj φ => by simp [op, hj]
  have o' : ∀ φ, op i (insert i s) φ = dd i φ := fun φ => by simp [op]
  have o2 : ∀ φ, op i s φ = φ := fun φ => by simp [op, hi]
  have h3 := h.op 3 s
  have h2 := h3.op 2 s
  have h1 := h2.op 1 s
  unfold D
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at *
    rw [o', o 1 (by decide), o 2 (by decide), o 3 (by decide), o2]; exact fun _ _ => rfl
  · simp only [Fin.mk_one, Fin.isValue] at *
    rw [o', o 0 (by decide), o 2 (by decide), o 3 (by decide), o2]; rw [o2] at h1
    exact (op_comm h1 1 0 s).symm
  · simp only [Fin.reduceFinMk, Fin.isValue] at *
    rw [o', o 0 (by decide), o 1 (by decide), o 3 (by decide), o2]; rw [o2] at h1 h2
    exact ((op_comm h1 2 0 s).trans (op_congr (op_comm h2 2 1 s) 0 s)).symm
  · simp only [Fin.reduceFinMk, Fin.isValue] at *
    rw [o', o 0 (by decide), o 1 (by decide), o 2 (by decide), o2]; rw [o2] at h1 h2 h3
    exact ((op_comm h1 3 0 s).trans (op_congr ((op_comm h2 3 1 s).trans (op_congr (op_comm h3 3 2 s) 1 s)) 0 s)).symm
theorem Ext.uniq {Φ Ψ : Finset (Fin 4) → Fld → ℂ} (a : Ext r φ Φ) (b : Ext r φ Ψ) (s) : Set.EqOn (Φ s) (Ψ s) (Bl r) := by
  induction s using Finset.induction_on with
  | empty => exact a.zero.trans b.zero.symm
  | insert i s hi ih => exact (a.step s i hi).trans ((dd_congr ih i).trans (b.step s i hi).symm)
theorem Ext.eqD {Φ : Finset (Fin 4) → Fld → ℂ} (a : Ext r φ Φ) (h : Hol r φ) (s) : Set.EqOn (D s φ) (Φ s) (Bl r) := (ext_D h).uniq a s
theorem D_congr (h : Hol r φ) (e : Set.EqOn φ ψ (Bl r)) (s) : Set.EqOn (D s φ) (D s ψ) (Bl r) :=
  (Ext.eqD ⟨(ext_D (h.congr e.symm)).zero.trans e.symm, (ext_D (h.congr e.symm)).hol, (ext_D (h.congr e.symm)).step⟩ h s)

/-! ## algebra -/
theorem dd_mul (h : Hol r φ) (k : Hol r ψ) (i) {y : Fld} (hy : y ∈ Bl r) : dd i (fun y => φ y * ψ y) y = dd i φ y * ψ y + φ y * dd i ψ y := by
  have := ((dd_h h hy i).mul (dd_h k hy i)).deriv
  simpa [dd] using this
theorem dd_sum {ι : Type*} (S : Finset ι) {f : ι → Fld → ℂ} (h : ∀ a ∈ S, Hol r (f a)) (i) {y : Fld} (hy : y ∈ Bl r) : dd i (fun y => ∑ a ∈ S, f a y) y = ∑ a ∈ S, dd i (f a) y :=
  (HasDerivAt.fun_sum fun a ha => dd_h (h a ha) hy i).deriv
theorem Hol.mul (h : Hol r φ) (k : Hol r ψ) : Hol r fun y => φ y * ψ y := DifferentiableOn.mul h k
theorem Hol.sum {ι : Type*} (S : Finset ι) {f : ι → Fld → ℂ} (h : ∀ a ∈ S, Hol r (f a)) : Hol r fun y => ∑ a ∈ S, f a y := DifferentiableOn.fun_sum h
theorem hol_const (a : ℂ) : Hol r fun _ => a := differentiableOn_const a
theorem dd_const (a : ℂ) (i y) : dd i (fun _ => a) y = 0 := by simp [dd]

theorem D_mul (h : Hol r φ) (k : Hol r ψ) (s) : Set.EqOn (D s fun y => φ y * ψ y) (fun y => ∑ t ∈ s.powerset, D t φ y * D (s \ t) ψ y) (Bl r) := by
  have a := ext_D h; have b := ext_D k
  refine Ext.eqD (Φ := fun s y => ∑ t ∈ s.powerset, D t φ y * D (s \ t) ψ y) ⟨fun y hy => ?_, fun s => Hol.sum _ fun t _ => (h.D t).mul (k.D _), fun s i hi y hy => ?_⟩ (h.mul k) s
  · simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty]; rw [a.zero hy, b.zero hy]
  · dsimp only
    rw [dd_sum _ (fun t _ => (h.D t).mul (k.D _)) i hy, Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht := Finset.mem_powerset.1 ht
    have it : i ∉ t := fun h => hi (ht h)
    rw [dd_mul (h.D t) (k.D _) i hy, ← a.step t i it hy, ← b.step (s \ t) i (fun h => hi (Finset.mem_sdiff.1 h).1) hy, Finset.insert_sdiff_of_notMem _ it,
      show insert i s \ insert i t = s \ t from by rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi]]
    ring
theorem D_sum {ι : Type*} (S : Finset ι) {f : ι → Fld → ℂ} (h : ∀ a ∈ S, Hol r (f a)) (s) : Set.EqOn (D s fun y => ∑ a ∈ S, f a y) (fun y => ∑ a ∈ S, D s (f a) y) (Bl r) := by
  refine Ext.eqD (Φ := fun s y => ∑ a ∈ S, D s (f a) y) ⟨fun y hy => Finset.sum_congr rfl fun a ha => (ext_D (h a ha)).zero hy, fun s => Hol.sum _ fun a ha => (h a ha).D s, fun s i hi y hy => ?_⟩ (Hol.sum S h) s
  dsimp only
  rw [dd_sum _ (fun a ha => (h a ha).D s) i hy]
  exact Finset.sum_congr rfl fun a ha => (ext_D (h a ha)).step s i hi hy
theorem D_const (a : ℂ) (s) : Set.EqOn (D s fun _ => a) (fun _ => if s = ∅ then a else 0) (Bl r) := by
  refine Ext.eqD (Φ := fun s _ => if s = ∅ then a else 0) ⟨fun y _ => by simp, fun s => hol_const _, fun s i hi y hy => ?_⟩ (hol_const a) s
  simp [dd_const]
/-- a coordinate -/
theorem D_co (j : Fin 4) (s) : D s (fun y => y j) 0 = if s = {j} then 1 else 0 := by
  have hj : Hol 1 fun y : Fld => y j := (differentiable_apply j).differentiableOn
  have d1 : ∀ i y, dd i (fun y : Fld => y j) y = if i = j then 1 else 0 := fun i y => by
    have := ((hasDerivAt_id (0:ℂ)).mul_const (ee i j)).const_add (y j)
    have e : (fun z : ℂ => (y + z • ee i) j) = fun z => y j + id z * ee i j := by funext z; simp
    unfold dd; dsimp only; rw [e, this.deriv]; simp [ee, Pi.single_apply, eq_comm]
  have := Ext.eqD (r := 1) (φ := fun y : Fld => y j) (Φ := fun s y => if s = ∅ then y j else if s = {j} then 1 else 0) ⟨fun y _ => by simp, fun s => ?_, fun s i hi y hy => ?_⟩ hj s (Metric.mem_ball_self one_pos)
  · rw [this]; by_cases h : s = ∅
    · subst h; simp [(Finset.singleton_ne_empty j).symm]
    · simp [h]
  · by_cases h : s = ∅
    · simp only [h, if_true]; exact hj
    · simp only [h, if_false]; exact hol_const _
  · by_cases h : s = ∅
    · subst h; simp [d1]
    · simp only [h, if_false, dd_const, Finset.insert_ne_empty]
      rw [if_neg]; intro e
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.2 h
      have a : i = j := by have := Finset.mem_insert_self i s; rw [e] at this; simpa using this
      have b : k = j := by have := Finset.mem_insert_of_mem (b := i) hk; rw [e] at this; simpa using this
      exact hi (a ▸ b ▸ hk)

/-! ## integrals -/
section int
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Fld → ℂ} {b : Ω → ℝ}
theorem shrink {r' : ℝ} (h : r' ≤ r) (k : Hol r φ) : Hol r' φ := k.mono (Metric.ball_subset_ball h)
theorem D_meas (hd : ∀ᵐ ω ∂μ, Hol r (F ω)) (hm : ∀ y ∈ Bl r, AEStronglyMeasurable (fun ω => F ω y) μ) (s) : ∀ y ∈ Bl r, AEStronglyMeasurable (fun ω => D s (F ω) y) μ := by
  have o : ∀ (i : Fin 4) (G : Ω → Fld → ℂ), (∀ᵐ ω ∂μ, Hol r (G ω)) → (∀ y ∈ Bl r, AEStronglyMeasurable (fun ω => G ω y) μ) → (∀ᵐ ω ∂μ, Hol r (op i s (G ω))) ∧ ∀ y ∈ Bl r, AEStronglyMeasurable (fun ω => op i s (G ω) y) μ := fun i G a b => by
    refine ⟨a.mono fun ω h => h.op i s, fun y hy => ?_⟩
    unfold op; split_ifs
    · exact dd_meas a b i hy
    · exact b y hy
  obtain ⟨a, b⟩ := o 3 F hd hm
  obtain ⟨a, b⟩ := o 2 _ a b
  obtain ⟨a, b⟩ := o 1 _ a b
  exact (o 0 _ a b).2
/-- one derivative of a dominated family is dominated on a smaller ball -/
theorem op_dom {r' : ℝ} (h : r' < r) (hd : ∀ᵐ ω ∂μ, Hol r (F ω)) (hb : ∀ᵐ ω ∂μ, ∀ y ∈ Bl r, ‖F ω y‖ ≤ b ω) (i s) :
    ∀ᵐ ω ∂μ, ∀ y ∈ Bl r', ‖op i s (F ω) y‖ ≤ max 1 (2 / (r - r')) * b ω := by
  filter_upwards [hd, hb] with ω h1 h2 y hy
  rw [mem_ball_zero_iff] at hy
  have b0 : 0 ≤ b ω := (norm_nonneg _).trans (h2 y (mem_ball_zero_iff.2 (hy.trans h)))
  unfold op; split_ifs
  · refine (dd_le h1 (ρ := (r - r') / 2) (by linarith) (fun w hw => mem_ball_zero_iff.2 (by have := norm_add_le y w; linarith)) h2 i).trans ?_
    rw [div_div_eq_mul_div, mul_comm, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) b0
  · exact (h2 y (mem_ball_zero_iff.2 (hy.trans h))).trans (le_mul_of_one_le_left b0 (le_max_left _ _))
theorem op_int (hd : ∀ᵐ ω ∂μ, Hol r (F ω)) (hm : ∀ y ∈ Bl r, AEStronglyMeasurable (fun ω => F ω y) μ) (hb : ∀ᵐ ω ∂μ, ∀ y ∈ Bl r, ‖F ω y‖ ≤ b ω) (hi : Integrable b μ) (i s) :
    Set.EqOn (op i s fun y => ∫ ω, F ω y ∂μ) (fun y => ∫ ω, op i s (F ω) y ∂μ) (Bl r) := fun y hy => by
  unfold op; split_ifs
  · exact dd_int hd hm hb hi i hy
  · rfl
/-- **derivatives and dominated integrals** -/
theorem D_int (h0 : 0 < r) (hd : ∀ᵐ ω ∂μ, Hol r (F ω)) (hm : ∀ y ∈ Bl r, AEStronglyMeasurable (fun ω => F ω y) μ) (hb : ∀ᵐ ω ∂μ, ∀ y ∈ Bl r, ‖F ω y‖ ≤ b ω) (hi : Integrable b μ) (s) :
    (Hol r fun y => ∫ ω, F ω y ∂μ) ∧ D s (fun y => ∫ ω, F ω y ∂μ) 0 = ∫ ω, D s (F ω) 0 ∂μ ∧ Integrable (fun ω => D s (F ω) 0) μ := by
  have hh : Hol r fun y => ∫ ω, F ω y ∂μ := FH.R5.hol_int hm hd hb hi
  have st : ∀ (i : Fin 4) (G : Ω → Fld → ℂ) (ρ ρ' : ℝ) (b : Ω → ℝ), ρ' < ρ → (∀ᵐ ω ∂μ, Hol ρ (G ω)) → (∀ y ∈ Bl ρ, AEStronglyMeasurable (fun ω => G ω y) μ) → (∀ᵐ ω ∂μ, ∀ y ∈ Bl ρ, ‖G ω y‖ ≤ b ω) → Integrable b μ →
      (∀ᵐ ω ∂μ, Hol ρ' (op i s (G ω))) ∧ (∀ y ∈ Bl ρ', AEStronglyMeasurable (fun ω => op i s (G ω) y) μ) ∧ (∀ᵐ ω ∂μ, ∀ y ∈ Bl ρ', ‖op i s (G ω) y‖ ≤ max 1 (2 / (ρ - ρ')) * b ω) ∧ Integrable (fun ω => max 1 (2 / (ρ - ρ')) * b ω) μ ∧
      Set.EqOn (op i s fun y => ∫ ω, G ω y ∂μ) (fun y => ∫ ω, op i s (G ω) y ∂μ) (Bl ρ') := fun i G ρ ρ' b h a1 a2 a3 a4 => by
    have sub : Bl ρ' ⊆ Bl ρ := Metric.ball_subset_ball h.le
    refine ⟨a1.mono fun ω k => shrink h.le (k.op i s), fun y hy => ?_, op_dom h a1 a3 i s, a4.const_mul _, (op_int a1 a2 a3 a4 i s).mono sub⟩
    unfold op; split_ifs
    · exact dd_meas a1 a2 i (sub hy)
    · exact a2 y (sub hy)
  obtain ⟨a1, a2, a3, a4, a5⟩ := st 3 F r (4 * r / 5) b (by linarith) hd hm hb hi
  obtain ⟨b1, b2, b3, b4, b5⟩ := st 2 _ (4 * r / 5) (3 * r / 5) _ (by linarith) a1 a2 a3 a4
  obtain ⟨c1, c2, c3, c4, c5⟩ := st 1 _ (3 * r / 5) (2 * r / 5) _ (by linarith) b1 b2 b3 b4
  obtain ⟨d1, d2, d3, d4, d5⟩ := st 0 _ (2 * r / 5) (r / 5) _ (by linarith) c1 c2 c3 c4
  have z : (0:Fld) ∈ Bl (r / 5) := Metric.mem_ball_self (by positivity)
  refine ⟨hh, ?_, d4.mono' (d2 0 z) (d3.mono fun ω h => h 0 z)⟩
  have sb : ∀ {a b : ℝ}, a ≤ b → Bl a ⊆ Bl b := fun h => Metric.ball_subset_ball h
  have e3 := op_congr a5 2 s
  have e2 := op_congr ((e3.mono (sb (by linarith))).trans b5) 1 s
  have e1 := op_congr ((e2.mono (sb (by linarith))).trans c5) 0 s
  exact ((e1.mono (sb (by linarith))).trans d5) z
end int
#print axioms D_mul
#print axioms D_int
#print axioms D_co
end FH.W14
