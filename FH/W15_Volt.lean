/-
FH.W15_Volt. Volterra equations `F t = K t 0 + ∫_0^t K t s * P s * F s ds` in a Banach algebra, kernels and slopes bounded and only
MEASURABLE in time.
`vo_uniq`: one bounded solution. `resolvent`: if `V` solves the equation of the base kernel `D` with `B`, then a solution about `V` with `P`
solves the equation about `D` with `B + P`. No axioms, no `sorry`.
-/
import FH.AR_Mass
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W15
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- bounded on `[0,T]`, measurable everywhere -/
structure BM (T : ℝ) (f : ℝ → 𝔸) (b : ℝ) : Prop where
  m : StronglyMeasurable f
  b : ∀ s, 0 ≤ s → s ≤ T → ‖f s‖ ≤ b
structure BK (T : ℝ) (K : ℝ → ℝ → 𝔸) (c : ℝ) : Prop where
  m : StronglyMeasurable (Function.uncurry K)
  b : ∀ t s, 0 ≤ s → s ≤ t → t ≤ T → ‖K t s‖ ≤ c

/-- the Volterra operator -/
def vo (K : ℝ → ℝ → 𝔸) (P f : ℝ → 𝔸) (t : ℝ) : 𝔸 := ∫ s in Set.Ioc 0 t, K t s * P s * f s

variable {T c p b b' : ℝ} {K D V : ℝ → ℝ → 𝔸} {P Q f g : ℝ → 𝔸}

theorem BK.sec (h : BK T K c) (t : ℝ) : StronglyMeasurable (K t) := h.m.comp_measurable measurable_prodMk_left
theorem BK.zero (h : BK T K c) (h0 : 0 ≤ T) : BM T (fun t => K t 0) c :=
  ⟨h.m.comp_measurable measurable_prodMk_right, fun s h1 h2 => h.b s 0 le_rfl h1 h2⟩
theorem BM.add (h : BM T f b) (k : BM T g b') : BM T (fun s => f s + g s) (b+b') :=
  ⟨h.m.add k.m, fun s h1 h2 => (norm_add_le _ _).trans (add_le_add (h.b s h1 h2) (k.b s h1 h2))⟩
theorem BM.sub (h : BM T f b) (k : BM T g b') : BM T (fun s => f s - g s) (b+b') :=
  ⟨h.m.sub k.m, fun s h1 h2 => (norm_sub_le _ _).trans (add_le_add (h.b s h1 h2) (k.b s h1 h2))⟩

theorem vo_bd (h : BK T K c) (hP : BM T P p) (c0 : 0 ≤ c) {t s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ t) (h3 : t ≤ T) :
    ‖K t s * P s * f s‖ ≤ c * p * ‖f s‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_mul (h.b t s h1 h2 h3) (hP.b s h1 (h2.trans h3)) (norm_nonneg _) c0)) (norm_nonneg _))

theorem vo_int (h : BK T K c) (hP : BM T P p) (hf : BM T f b) (c0 : 0 ≤ c) (p0 : 0 ≤ p) {t : ℝ} (h3 : t ≤ T) :
    IntegrableOn (fun s => K t s * P s * f s) (Set.Ioc 0 t) := by
  refine Measure.integrableOn_of_bounded (M := c * p * b) (by simp) (((h.sec t).mul hP.m).mul hf.m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (vo_bd h hP c0 hs.1.le hs.2 h3).trans (mul_le_mul_of_nonneg_left (hf.b s hs.1.le (hs.2.trans h3)) (by positivity))

theorem vo_meas (h : BK T K c) (hP : BM T P p) (hf : BM T f b) : StronglyMeasurable (vo K P f) := by
  have e : vo K P f = fun t => ∫ s, Set.indicator {x : ℝ × ℝ | 0 < x.2 ∧ x.2 ≤ x.1} (fun x => K x.1 x.2 * P x.2 * f x.2) (t,s) := by
    funext t
    unfold vo
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  rw [e]
  refine StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) (f := Set.indicator {x : ℝ × ℝ | 0 < x.2 ∧ x.2 ≤ x.1} fun x => K x.1 x.2 * P x.2 * f x.2) ?_
  exact ((h.m.mul (hP.m.comp_measurable measurable_snd)).mul (hf.m.comp_measurable measurable_snd)).indicator
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))

theorem vo_le (h : BK T K c) (hP : BM T P p) (c0 : 0 ≤ c) (p0 : 0 ≤ p) {t : ℝ} (h0 : 0 ≤ t) (h3 : t ≤ T) {k : ℕ} {a : ℝ}
    (ha : ∀ s, 0 ≤ s → s ≤ t → ‖f s‖ ≤ a * (s ^ k / k.factorial)) :
    ‖vo K P f t‖ ≤ c * p * a * (t ^ (k+1) / (k+1).factorial) := by
  have h1 : ‖vo K P f t‖ ≤ ∫ s in Set.Ioc 0 t, c * p * a * (s ^ k / k.factorial) := by
    refine norm_integral_le_of_norm_le ?_ ?_
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine (vo_bd h hP c0 hs.1.le hs.2 h3).trans ?_
      rw [mul_assoc (c*p)]
      exact mul_le_mul_of_nonneg_left (ha s hs.1.le hs.2) (by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le h0, intervalIntegral.integral_div, FH.AR.integral_pow0, Nat.factorial_succ]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem vo_BM (h : BK T K c) (hP : BM T P p) (hf : BM T f b) (c0 : 0 ≤ c) (p0 : 0 ≤ p) (b0 : 0 ≤ b) : BM T (vo K P f) (c * p * b * T) :=
  ⟨vo_meas h hP hf, fun t h0 h3 => by
    have := vo_le h hP c0 p0 h0 h3 (k := 0) (a := b) fun s h1 h2 => by simpa using hf.b s h1 (h2.trans h3)
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left h3 (by positivity))⟩

theorem vo_sub (h : BK T K c) (hP : BM T P p) (hf : BM T f b) (hg : BM T g b') (c0 : 0 ≤ c) (p0 : 0 ≤ p) {t : ℝ} (h3 : t ≤ T) :
    vo K P (fun s => f s - g s) t = vo K P f t - vo K P g t := by
  unfold vo
  rw [← integral_sub (vo_int h hP hf c0 p0 h3) (vo_int h hP hg c0 p0 h3)]
  simp only [mul_sub]

/-- **at most one bounded solution** -/
theorem vo_uniq (h : BK T K c) (hP : BM T P p) (hf : BM T f b) (hg : BM T g b') (c0 : 0 ≤ c) (p0 : 0 ≤ p)
    (ef : ∀ t, 0 ≤ t → t ≤ T → f t = K t 0 + vo K P f t) (eg : ∀ t, 0 ≤ t → t ≤ T → g t = K t 0 + vo K P g t) :
    ∀ t, 0 ≤ t → t ≤ T → f t = g t := by
  have hd := hf.sub hg
  have ed : ∀ t, 0 ≤ t → t ≤ T → f t - g t = vo K P (fun s => f s - g s) t := fun t h0 h3 => by
    rw [vo_sub h hP hf hg c0 p0 h3]; nth_rw 1 [ef t h0 h3, eg t h0 h3]; abel
  have it : ∀ k : ℕ, ∀ t, 0 ≤ t → t ≤ T → ‖f t - g t‖ ≤ (c * p) ^ k * (b + b') * (t ^ k / k.factorial) := fun k => by
    induction k with
    | zero => intro t h0 h3; simpa using hd.b t h0 h3
    | succ k ih =>
      intro t h0 h3
      rw [ed t h0 h3]
      refine (vo_le h hP c0 p0 h0 h3 (k := k) (a := (c*p)^k * (b+b')) fun s h1 h2 => ih s h1 (h2.trans h3)).trans (le_of_eq ?_)
      ring
  intro t h0 h3
  have l : Tendsto (fun k : ℕ => (b+b') * ((c*p*t) ^ k / k.factorial)) atTop (𝓝 ((b+b') * 0)) := (Real.summable_pow_div_factorial (c*p*t)).tendsto_atTop_zero.const_mul _
  rw [mul_zero] at l
  have := ge_of_tendsto' l fun k => (it k t h0 h3).trans (le_of_eq (by rw [mul_pow (c*p)]; ring))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- **change of the base kernel** -/
theorem resolvent {B F : ℝ → 𝔸} {d v β : ℝ} (hT : 0 ≤ T) (hD : BK T D d) (hV : BK T V v) (hB : BM T B β) (hP : BM T P p) (hF : BM T F b)
    (d0 : 0 ≤ d) (v0 : 0 ≤ v) (β0 : 0 ≤ β) (p0 : 0 ≤ p) (b0 : 0 ≤ b)
    (eV : ∀ t s, 0 ≤ s → s ≤ t → t ≤ T → V t s = D t s + ∫ r in Set.Ioc s t, D t r * B r * V r s)
    (eF : ∀ t, 0 ≤ t → t ≤ T → F t = V t 0 + vo V P F t) :
    ∀ t, 0 ≤ t → t ≤ T → F t = D t 0 + vo D (fun s => B s + P s) F t := by
  intro t h0 h3
  let I := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  haveI : IsFiniteMeasure I := ⟨by simp [I]⟩
  let H : ℝ × ℝ → 𝔸 := Set.indicator {x : ℝ × ℝ | x.2 < x.1} fun x => D t x.1 * B x.1 * V x.1 x.2 * (P x.2 * F x.2)
  have Hm : StronglyMeasurable H := by
    refine StronglyMeasurable.indicator ?_ (measurableSet_lt measurable_snd measurable_fst)
    exact ((((hD.sec t).comp_measurable measurable_fst).mul (hB.m.comp_measurable measurable_fst)).mul hV.m).mul
      ((hP.m.comp_measurable measurable_snd).mul (hF.m.comp_measurable measurable_snd))
  have Hi : Integrable H (I.prod I) := by
    refine Integrable.of_bound (C := d * β * v * (p * b)) Hm.aestronglyMeasurable ?_
    have a1 : ∀ᵐ x ∂I.prod I, x.1 ∈ Set.Ioc 0 t := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have a2 : ∀ᵐ x ∂I.prod I, x.2 ∈ Set.Ioc 0 t := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [a1, a2] with x hx hy
    by_cases hs : x ∈ {x : ℝ × ℝ | x.2 < x.1}
    · simp only [H, Set.indicator_of_mem hs]
      have hs : x.2 < x.1 := hs
      have q1 := hD.b t x.1 hx.1.le hx.2 h3
      have q2 := hB.b x.1 hx.1.le (hx.2.trans h3)
      have q3 := hV.b x.1 x.2 hy.1.le hs.le (hx.2.trans h3)
      have q4 := hP.b x.2 hy.1.le (hy.2.trans h3)
      have q5 := hF.b x.2 hy.1.le (hy.2.trans h3)
      refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul q1 q2 (norm_nonneg _) d0)) q3 (norm_nonneg _) (by positivity)))
        ((norm_mul_le _ _).trans (mul_le_mul q4 q5 (norm_nonneg _) p0)) (norm_nonneg _) (by positivity))
    · simp only [H, Set.indicator_of_notMem hs, norm_zero]; positivity
  have fub := integral_integral_swap (f := fun r s => H (r,s)) (μ := I) (ν := I) Hi
  have in1 : ∀ s ∈ Set.Ioc 0 t, ∫ r, H (r,s) ∂I = (V t s - D t s) * (P s * F s) := fun s hs => by
    have e1 : (fun r => H (r,s)) = Set.indicator (Set.Ioi s) fun r => D t r * B r * V r s * (P s * F s) := by
      funext r; rfl
    rw [e1, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      show Set.Ioi s ∩ Set.Ioc 0 t = Set.Ioc s t from by ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]; exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hs.1.trans h.1,h.2⟩⟩]
    have ii : IntegrableOn (fun r => D t r * B r * V r s) (Set.Ioc s t) := by
      refine Measure.integrableOn_of_bounded (M := d * β * v) (by simp) (((hD.sec t).mul hB.m).mul (hV.m.comp_measurable measurable_prodMk_right)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have r0 := hs.1.le.trans hr.1.le
      exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (hD.b t r r0 hr.2 h3) (hB.b r r0 (hr.2.trans h3)) (norm_nonneg _) d0))
        (hV.b r s hs.1.le hr.1.le (hr.2.trans h3)) (norm_nonneg _) (by positivity))
    have : ∫ r in Set.Ioc s t, D t r * B r * V r s * (P s * F s) = (∫ r in Set.Ioc s t, D t r * B r * V r s) * (P s * F s) := by
      have := ((ContinuousLinearMap.mul ℝ 𝔸).flip (P s * F s)).integral_comp_comm ii
      simpa using this
    rw [this, eV t s hs.1.le hs.2 h3, add_sub_cancel_left]
  have in2 : ∀ r ∈ Set.Ioc 0 t, ∫ s, H (r,s) ∂I = D t r * B r * (F r - V r 0) := fun r hr => by
    have e1 : (fun s => H (r,s)) = Set.indicator (Set.Iio r) fun s => D t r * B r * (V r s * P s * F s) := by
      funext s
      by_cases hs : s < r
      · rw [Set.indicator_of_mem (show s ∈ Set.Iio r from hs)]; simp only [H]; rw [Set.indicator_of_mem (show (r,s) ∈ {x : ℝ × ℝ | x.2 < x.1} from hs)]; noncomm_ring
      · rw [Set.indicator_of_notMem (show s ∉ Set.Iio r from hs)]; simp only [H]; rw [Set.indicator_of_notMem (show (r,s) ∉ {x : ℝ × ℝ | x.2 < x.1} from hs)]
    rw [e1, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Set.Iio r ∩ Set.Ioc 0 t = Set.Ioo 0 r from by ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]; exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans hr.2⟩⟩,
      ← integral_Ioc_eq_integral_Ioo]
    have := (ContinuousLinearMap.mul ℝ 𝔸 (D t r * B r)).integral_comp_comm (vo_int hV hP hF v0 p0 (hr.2.trans h3))
    simp only [ContinuousLinearMap.mul_apply'] at this
    rw [this, eF r hr.1.le (hr.2.trans h3), add_sub_cancel_left]; rfl
  have L : ∫ s, (∫ r, H (r,s) ∂I) ∂I = vo V P F t - vo D P F t := by
    rw [integral_congr_ae (g := fun s => V t s * P s * F s - D t s * P s * F s)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; rw [in1 s hs]; noncomm_ring)]
    exact integral_sub (vo_int hV hP hF v0 p0 h3) (vo_int hD hP hF d0 p0 h3)
  have R : ∫ r, (∫ s, H (r,s) ∂I) ∂I = vo D B F t - vo D B (fun r => V r 0) t := by
    rw [integral_congr_ae (g := fun r => D t r * B r * F r - D t r * B r * V r 0)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; rw [in2 r hr, mul_sub])]
    exact integral_sub (vo_int hD hB hF d0 β0 h3) (vo_int hD hB (hV.zero hT) d0 β0 h3)
  have S : vo D (fun s => B s + P s) F t = vo D B F t + vo D P F t := by
    unfold vo
    rw [← integral_add (vo_int hD hB hF d0 β0 h3) (vo_int hD hP hF d0 p0 h3)]
    simp only [mul_add, add_mul]
  have e0 := eV t 0 le_rfl h0 h3
  have e1 : vo D B (fun r => V r 0) t = V t 0 - D t 0 := by rw [e0, add_sub_cancel_left]; rfl
  rw [L, R, e1] at fub
  rw [S, eF t h0 h3]
  have : vo V P F t = vo D B F t - (V t 0 - D t 0) + vo D P F t := by rw [fub]; abel
  rw [this]; abel
#print axioms vo_uniq
#print axioms resolvent
end FH.W15
