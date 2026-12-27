/-
FH.HX_WJ: Lemma E.14, part 1: the trace inequality near a face, in the form `∫∫ |f(x) - f(p)|² ≤ 32 L⁴ ∫ |∇f|²`, `x ∈ Q` and `p` on a face within `L` of `x`.
No axioms, no `sorry`.
-/
import FH.HX_WG
import FH.ER_E13
open MeasureTheory Filter Topology
open scoped ENNReal Interval
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE
abbrev ins (i : Fin 3) (t : ℝ) (p : P2) : V := Fin.insertNth (α := fun _ => ℝ) i t p

/-- the square of an increment by the integral of the squared derivative -/
lemma ftc2 {g g' : ℝ → ℝ} (h : ∀ s, HasDerivAt g (g' s) s) (hc : Continuous g') {a b : ℝ} (hab : a ≤ b) : er ((g b - g a) ^ 2) ≤ er (b - a) * ∫⁻ s in Set.Ioc a b, er (g' s ^ 2) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s) (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le hab]
  have := cauchy_er (volume.restrict (Set.Ioc a b)) (f := g') hc.measurable.aemeasurable
  rwa [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc] at this
lemma vol_nb (L : ℝ) : volume {w : P2 | ∀ m, |w m| ≤ L} = er (2 * L) * er (2 * L) := by
  have : {w : P2 | ∀ m, |w m| ≤ L} = Set.Icc (fun _ => -L) (fun _ => L) := by
    ext w; simp only [Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, abs_le]; exact forall_and
  rw [this, Real.volume_Icc_pi]; simp only [Fin.prod_univ_two]
  rw [show L - -L = 2 * L by ring]; rfl
lemma meas_nb (L : ℝ) : MeasurableSet {w : P2 | ∀ m, |w m| ≤ L} := by
  rw [show {w : P2 | ∀ m, |w m| ≤ L} = ⋂ m, {w | |w m| ≤ L} by ext; simp]
  exact MeasurableSet.iInter fun m => measurableSet_le (by fun_prop) measurable_const
lemma meas_sq : MeasurableSet sq01 := by
  rw [← tile_cover 0 (0, true)]; exact MeasurableSet.iUnion fun k => meas_tile _
/-- averages along segments between nearby points of the square -/
lemma seg {H : P2 → ℝ≥0∞} (hH : Measurable H) {L s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∫⁻ α in sq01, ∫⁻ β in sq01, {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => H (α + s • (β - α))) β ≤ er (2 * L) * er (2 * L) * ∫⁻ p in sq01, H p := by
  set S := {w : P2 | ∀ m, |w m| ≤ L} with hS
  have pt : ∀ α w : P2, sq01.indicator (fun α => sq01.indicator ({β : P2 | ∀ m, |α m - β m| ≤ L}.indicator fun β => H (α + s • (β - α))) (α + w)) α ≤ S.indicator (fun w => sq01.indicator H (α + s • w)) w := fun α w => by
    by_cases h1 : α ∈ sq01
    swap; · rw [Set.indicator_of_notMem h1]; exact zero_le _
    rw [Set.indicator_of_mem h1]
    by_cases h2 : α + w ∈ sq01
    swap; · rw [Set.indicator_of_notMem h2]; exact zero_le _
    rw [Set.indicator_of_mem h2]
    by_cases h3 : w ∈ S
    · rw [Set.indicator_of_mem h3, Set.indicator_of_mem (show α + w ∈ {β : P2 | ∀ m, |α m - β m| ≤ L} from fun m => by simpa using h3 m), Set.indicator_of_mem (show α + s • w ∈ sq01 from fun m => ?_)]
      · rw [add_sub_cancel_left]
      · have a := h1 m; have b := h2 m
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at b ⊢
        constructor
        · nlinarith [a.1, b.1]
        · rcases le_total (w m) 0 with h | h
          · nlinarith [a.2]
          · nlinarith [b.2]
    · rw [Set.indicator_of_notMem (show α + w ∉ {β : P2 | ∀ m, |α m - β m| ≤ L} from fun h => h3 fun m => by simpa using h m)]; exact zero_le _
  have mm : Measurable fun z : P2 × P2 => S.indicator (fun w => sq01.indicator H (z.1 + s • w)) z.2 := by
    have : (fun z : P2 × P2 => S.indicator (fun w => sq01.indicator H (z.1 + s • w)) z.2) = (Prod.snd ⁻¹' S).indicator fun z => sq01.indicator H (z.1 + s • z.2) := by
      funext z; by_cases h : z.2 ∈ S <;> simp [h]
    rw [this]
    exact ((hH.indicator meas_sq).comp (by fun_prop : Measurable fun z : P2 × P2 => z.1 + s • z.2)).indicator (measurable_snd (meas_nb L))
  calc _ = ∫⁻ α, ∫⁻ w, sq01.indicator (fun α => sq01.indicator ({β : P2 | ∀ m, |α m - β m| ≤ L}.indicator fun β => H (α + s • (β - α))) (α + w)) α := by
        rw [← lintegral_indicator meas_sq]
        refine lintegral_congr fun α => ?_
        by_cases h : α ∈ sq01
        · simp only [Set.indicator_of_mem h]
          rw [← lintegral_indicator meas_sq]
          exact (lintegral_add_left_eq_self (μ := (volume : Measure P2)) _ α).symm
        · simp only [Set.indicator_of_notMem h, lintegral_zero]
    _ ≤ ∫⁻ α, ∫⁻ w, S.indicator (fun w => sq01.indicator H (α + s • w)) w := lintegral_mono fun α => lintegral_mono fun w => pt α w
    _ = ∫⁻ w, ∫⁻ α, S.indicator (fun w => sq01.indicator H (α + s • w)) w := lintegral_lintegral_swap mm.aemeasurable
    _ = ∫⁻ w, S.indicator (fun _ => ∫⁻ p in sq01, H p) w := by
        refine lintegral_congr fun w => ?_
        by_cases h : w ∈ S
        · simp only [Set.indicator_of_mem h]
          rw [lintegral_add_right_eq_self (μ := (volume : Measure P2)) (sq01.indicator H) (s • w), lintegral_indicator meas_sq]
        · simp only [Set.indicator_of_notMem h, lintegral_zero]
    _ = _ := by rw [lintegral_indicator (meas_nb L), setLIntegral_const, vol_nb, mul_comm]
lemma ins_add (i : Fin 3) (t : ℝ) (p w : P2) (s : ℝ) : ins i t (p + s • w) = ins i t p + s • ins i 0 w := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩ <;> simp [ins]
lemma ins_sq (i : Fin 3) (w : P2) {L : ℝ} (h : ∀ m, |w m| ≤ L) : sq (ins i 0 w) ≤ 2 * L ^ 2 := by
  have : ∀ m, w m ^ 2 ≤ L ^ 2 := fun m => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h m) 2
  unfold sq; rw [Fin.sum_univ_succAbove _ i]; simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.sum_univ_two]
  linarith [this 0, this 1]
lemma dot2 (v w : V) : dot v w ^ 2 ≤ sq v * sq w := by
  unfold dot sq; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
lemma fd_dot (f : V → ℝ) (x w : V) : fderiv ℝ f x w = dot (grad f x) w := by
  have := LinearMap.pi_apply_eq_sum_univ (fderiv ℝ f x : V →ₗ[ℝ] ℝ) w
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [this]; unfold dot grad; refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]; congr 2; funext j; simp [Pi.single_apply, eq_comm]
section
variable {f : V → ℝ} (hf : Smooth f) (i : Fin 3)
include hf
lemma gm : Continuous fun x => er (sq (grad f x)) := by
  have := grad_cont hf
  exact ENNReal.continuous_ofReal.comp (by unfold sq; fun_prop)
/-- tangential part -/
lemma tang (t : ℝ) {L : ℝ} (hL : 0 ≤ L) : ∫⁻ α in sq01, ∫⁻ β in sq01, {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => er ((f (ins i t α) - f (ins i t β)) ^ 2)) β ≤
    er (8 * L ^ 4) * ∫⁻ p in sq01, er (sq (grad f (ins i t p))) := by
  let H : P2 → ℝ≥0∞ := fun p => er (sq (grad f (ins i t p)))
  have ci : Continuous fun p : P2 => ins i t p := (ins_c i).comp (continuous_const.prodMk continuous_id)
  have cH : Continuous H := (gm hf).comp ci
  have pt : ∀ α β : P2, {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => er ((f (ins i t α) - f (ins i t β)) ^ 2)) β ≤
      ∫⁻ s in Set.Ioc (0:ℝ) 1, er (2 * L ^ 2) * {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => H (α + s • (β - α))) β := fun α β => by
    by_cases h : β ∈ {β : P2 | ∀ m, |α m - β m| ≤ L}
    · simp only [Set.indicator_of_mem h]
      set w := ins i 0 (β - α) with hw
      have sw : sq w ≤ 2 * L ^ 2 := ins_sq i _ fun m => by have := h m; rw [abs_sub_comm] at this; exact this
      have g : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (ins i t α + s • w)) (dot (grad f (ins i t α + s • w)) w) s := fun s => by
        have h1 : HasDerivAt (fun s : ℝ => ins i t α + s • w) w s := by
          have := ((hasDerivAt_id s).smul_const w).const_add (ins i t α); rw [one_smul] at this; exact this
        have := ((hf.differentiable (by simp)) (ins i t α + s • w)).hasFDerivAt.comp_hasDerivAt s h1
        rwa [fd_dot] at this
      have gc : Continuous fun s : ℝ => dot (grad f (ins i t α + s • w)) w := by
        have := grad_cont' hf
        exact dot_cont.comp ((this.comp (by fun_prop)).prodMk continuous_const)
      have := ftc2 g gc zero_le_one
      simp only [zero_smul, add_zero, one_smul, sub_zero] at this
      have e1 : ins i t α + w = ins i t β := by
        have := ins_add i t α (β - α) 1; rw [one_smul, one_smul, add_sub_cancel] at this; exact this.symm
      rw [e1, show er 1 = 1 from ENNReal.ofReal_one, one_mul] at this
      rw [show (f (ins i t α) - f (ins i t β)) ^ 2 = (f (ins i t β) - f (ins i t α)) ^ 2 by ring]
      refine this.trans (lintegral_mono fun s => ?_)
      show _ ≤ er _ * er (sq (grad f (ins i t (α + s • (β - α)))))
      rw [ins_add]; unfold er; rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((dot2 _ _).trans ?_)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right sw (sq_nn _)
    · rw [Set.indicator_of_notMem h]; exact zero_le _
  have mI : Measurable fun z : (P2 × P2) × ℝ => er (2 * L ^ 2) * {β : P2 | ∀ m, |z.1.1 m - β m| ≤ L}.indicator (fun β => H (z.1.1 + z.2 • (β - z.1.1))) z.1.2 := by
    refine Measurable.const_mul ?_ _
    have : (fun z : (P2 × P2) × ℝ => {β : P2 | ∀ m, |z.1.1 m - β m| ≤ L}.indicator (fun β => H (z.1.1 + z.2 • (β - z.1.1))) z.1.2) =
        ((fun z : (P2 × P2) × ℝ => z.1.1 - z.1.2) ⁻¹' {w : P2 | ∀ m, |w m| ≤ L}).indicator fun z => H (z.1.1 + z.2 • (z.1.2 - z.1.1)) := by
      funext z
      by_cases h : ∀ m, |z.1.1 m - z.1.2 m| ≤ L
      · rw [Set.indicator_of_mem (show z.1.2 ∈ {β : P2 | ∀ m, |z.1.1 m - β m| ≤ L} from h), Set.indicator_of_mem (show z ∈ (fun z : (P2 × P2) × ℝ => z.1.1 - z.1.2) ⁻¹' {w : P2 | ∀ m, |w m| ≤ L} from h)]
      · rw [Set.indicator_of_notMem (show z.1.2 ∉ {β : P2 | ∀ m, |z.1.1 m - β m| ≤ L} from h), Set.indicator_of_notMem (show z ∉ (fun z : (P2 × P2) × ℝ => z.1.1 - z.1.2) ⁻¹' {w : P2 | ∀ m, |w m| ≤ L} from h)]
    rw [this]
    exact (cH.measurable.comp (by fun_prop)).indicator ((by fun_prop : Measurable fun z : (P2 × P2) × ℝ => z.1.1 - z.1.2) (meas_nb L))
  calc _ ≤ ∫⁻ α in sq01, ∫⁻ β in sq01, ∫⁻ s in Set.Ioc (0:ℝ) 1, er (2 * L ^ 2) * {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => H (α + s • (β - α))) β := lintegral_mono fun α => lintegral_mono fun β => pt α β
    _ = ∫⁻ α in sq01, ∫⁻ s in Set.Ioc (0:ℝ) 1, ∫⁻ β in sq01, er (2 * L ^ 2) * {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => H (α + s • (β - α))) β :=
        lintegral_congr fun α => lintegral_lintegral_swap (mI.comp (by fun_prop : Measurable fun z : P2 × ℝ => ((α, z.1), z.2))).aemeasurable
    _ = ∫⁻ s in Set.Ioc (0:ℝ) 1, ∫⁻ α in sq01, ∫⁻ β in sq01, er (2 * L ^ 2) * {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => H (α + s • (β - α))) β := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (mI.comp (by fun_prop : Measurable fun z : (P2 × ℝ) × P2 => ((z.1.1, z.2), z.1.2))).lintegral_prod_right'
    _ ≤ ∫⁻ s in Set.Ioc (0:ℝ) 1, er (2 * L ^ 2) * (er (2 * L) * er (2 * L) * ∫⁻ p in sq01, H p) := by
        refine setLIntegral_mono measurable_const fun s hs => ?_
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, er] at *
        exact mul_le_mul_left' (seg cH.measurable hs.1.le hs.2) _
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one, ← mul_assoc]; congr 1
        unfold er; rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
end
/-- slices of `Q` -/
lemma Qsl {G : V → ℝ≥0∞} (hG : Measurable G) (i : Fin 3) : ∫⁻ x in Q, G x = ∫⁻ t in Set.Ioo (0:ℝ) 1, ∫⁻ p in sq01, G (ins i t p) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have ps : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm ⁻¹' Q = Set.Ioo (0:ℝ) 1 ×ˢ (Set.univ.pi fun _ : Fin 2 => Set.Ioo (0:ℝ) 1) := by
    ext ⟨t, p⟩
    show (∀ j, 0 < ins i t p j ∧ ins i t p j < 1) ↔ _
    rw [Fin.forall_iff_succAbove i]; simp [ins, Set.mem_pi]
  have es : (Set.univ.pi fun _ : Fin 2 => Set.Ioo (0:ℝ) 1) =ᵐ[volume] sq01 := by
    have : sq01 = Set.univ.pi fun _ : Fin 2 => Set.Ico (0:ℝ) 1 := by ext p; simp [sq01, Set.mem_pi]
    rw [this]; exact (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ => volume)).trans (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ => volume)).symm
  rw [← mp.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _), ps, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (lintegral_prod _ (hG.comp (MeasurableEquiv.measurable _)).aemeasurable).trans ?_
  refine lintegral_congr fun t => ?_
  exact setLIntegral_congr es
lemma vol_iv (v L : ℝ) : volume {t : ℝ | |t - v| ≤ L} ≤ er (2 * L) := by
  have : {t : ℝ | |t - v| ≤ L} = Set.Icc (v - L) (v + L) := by ext t; simp only [Set.mem_setOf_eq, Set.mem_Icc, abs_le]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [this, Real.volume_Icc]; unfold er; exact ENNReal.ofReal_le_ofReal (by linarith)
/-- `x` is within `L` of the point `p` of the face `x_i = v` -/
def nr (i : Fin 3) (v L : ℝ) (x : V) (p : P2) : Prop := |x i - v| ≤ L ∧ ∀ m, |x (i.succAbove m) - p m| ≤ L
/-- **the trace inequality near a face** -/
theorem strip3 {f : V → ℝ} (hf : Smooth f) (i : Fin 3) {v L : ℝ} (hv : v = 0 ∨ v = 1) (hL : 0 ≤ L) :
    ∫⁻ x in Q, ∫⁻ β in sq01, {β | nr i v L x β}.indicator (fun β => er ((f x - f (ins i v β)) ^ 2)) β ≤ er (32 * L ^ 4) * ∫⁻ x in Q, er (sq (grad f x)) := by
  have fm := hf.continuous.measurable
  have cv : Continuous fun p : P2 => ins i v p := (ins_c i).comp (continuous_const.prodMk continuous_id)
  have mS : MeasurableSet {z : V × P2 | nr i v L z.1 z.2} := by
    have : {z : V × P2 | nr i v L z.1 z.2} = {z | |z.1 i - v| ≤ L} ∩ ⋂ m, {z | |z.1 (i.succAbove m) - z.2 m| ≤ L} := by ext z; simp [nr]
    rw [this]
    exact (measurableSet_le (by fun_prop) measurable_const).inter (MeasurableSet.iInter fun m => measurableSet_le (by fun_prop) measurable_const)
  have mG : Measurable fun x => ∫⁻ β in sq01, {β | nr i v L x β}.indicator (fun β => er ((f x - f (ins i v β)) ^ 2)) β := by
    refine Measurable.lintegral_prod_right' (f := fun z : V × P2 => {β | nr i v L z.1 β}.indicator (fun β => er ((f z.1 - f (ins i v β)) ^ 2)) z.2) ?_
    have : (fun z : V × P2 => {β | nr i v L z.1 β}.indicator (fun β => er ((f z.1 - f (ins i v β)) ^ 2)) z.2) = {z : V × P2 | nr i v L z.1 z.2}.indicator fun z => er ((f z.1 - f (ins i v z.2)) ^ 2) := by
      funext z
      by_cases h : nr i v L z.1 z.2
      · rw [Set.indicator_of_mem (show z.2 ∈ {β | nr i v L z.1 β} from h), Set.indicator_of_mem (show z ∈ {z : V × P2 | nr i v L z.1 z.2} from h)]
      · rw [Set.indicator_of_notMem (show z.2 ∉ {β | nr i v L z.1 β} from h), Set.indicator_of_notMem (show z ∉ {z : V × P2 | nr i v L z.1 z.2} from h)]
    rw [this]
    exact (ENNReal.measurable_ofReal.comp (((fm.comp measurable_fst).sub ((fm.comp cv.measurable).comp measurable_snd)).pow_const 2)).indicator mS
  rw [Qsl mG i, Qsl (gm hf).measurable i]
  set g : ℝ → P2 → ℝ≥0∞ := fun t p => er (sq (grad f (ins i t p))) with hg
  have cg : Continuous fun z : ℝ × P2 => g z.1 z.2 := (gm hf).comp (ins_c i)
  let J : P2 → ℝ≥0∞ := fun p => ∫⁻ s in Set.Ioo (0:ℝ) 1, g s p
  have mJ : Measurable J := (cg.measurable.comp measurable_swap).lintegral_prod_right'
  have eJ : ∫⁻ p in sq01, J p = ∫⁻ t in Set.Ioo (0:ℝ) 1, ∫⁻ p in sq01, g t p := (lintegral_lintegral_swap cg.measurable.aemeasurable).symm
  -- normal part
  have norm : ∀ t ∈ Set.Ioo (0:ℝ) 1, |t - v| ≤ L → ∀ β : P2, er ((f (ins i t β) - f (ins i v β)) ^ 2) ≤ er L * J β := fun t ht hd β => by
    have cc : Continuous fun s : ℝ => ins i s β := (ins_c i).comp (continuous_id.prodMk continuous_const)
    have gc : Continuous fun s : ℝ => grad f (ins i s β) i := (grad_cont hf i).comp cc
    have key : ∀ a b : ℝ, a ≤ b → 0 ≤ a → b ≤ 1 → b - a ≤ L → er ((f (ins i b β) - f (ins i a β)) ^ 2) ≤ er L * J β := fun a b hab ha hb hl => by
      refine (ftc2 (ins_deriv hf i β) gc hab).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hl) ?_)
      rw [setLIntegral_congr (Ioo_ae_eq_Ioc (a := a) (b := b)).symm]
      refine (lintegral_mono_set (Set.Ioo_subset_Ioo ha hb)).trans (lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_)
      exact Finset.single_le_sum (f := fun k => grad f (ins i s β) k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    rcases hv with rfl | rfl
    · exact key 0 t ht.1.le le_rfl ht.2.le (by have := (abs_le.1 hd).2; linarith)
    · rw [show (f (ins i t β) - f (ins i 1 β)) ^ 2 = (f (ins i 1 β) - f (ins i t β)) ^ 2 by ring]
      exact key t 1 ht.2.le ht.1.le le_rfl (by have := (abs_le.1 hd).1; linarith)
  have mI : MeasurableSet {t : ℝ | |t - v| ≤ L} := measurableSet_le (by fun_prop) measurable_const
  -- one slice
  have slice : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∫⁻ α in sq01, ∫⁻ β in sq01, {β | nr i v L (ins i t α) β}.indicator (fun β => er ((f (ins i t α) - f (ins i v β)) ^ 2)) β ≤
      2 * (er (8 * L ^ 4) * ∫⁻ p in sq01, g t p) + {t : ℝ | |t - v| ≤ L}.indicator (fun _ => 2 * (er L * (er (2 * L) * er (2 * L) * ∫⁻ p in sq01, J p))) t := fun t ht => by
    by_cases hd : |t - v| ≤ L
    swap
    · refine le_trans (le_of_eq ?_) (zero_le _)
      refine (lintegral_congr fun α => (lintegral_congr fun β => Set.indicator_of_notMem (fun h => hd ?_) _)).trans (by simp)
      have := h.1; simpa [ins] using this
    rw [Set.indicator_of_mem (show t ∈ {t : ℝ | |t - v| ≤ L} from hd)]
    have mA : ∀ α : P2, Measurable fun β => 2 * {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => er ((f (ins i t α) - f (ins i t β)) ^ 2)) β := fun α => by
      have ct : Continuous fun p : P2 => ins i t p := (ins_c i).comp (continuous_const.prodMk continuous_id)
      refine Measurable.const_mul (Measurable.indicator (ENNReal.measurable_ofReal.comp (((fm.comp ct.measurable).const_sub _).pow_const 2)) ?_) _
      exact (by fun_prop : Measurable fun β : P2 => α - β) (meas_nb L)
    have pt : ∀ α β : P2, {β | nr i v L (ins i t α) β}.indicator (fun β => er ((f (ins i t α) - f (ins i v β)) ^ 2)) β ≤
        2 * {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => er ((f (ins i t α) - f (ins i t β)) ^ 2)) β + 2 * (er L * {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => J (α + (1:ℝ) • (β - α))) β) := fun α β => by
      by_cases h : ∀ m, |α m - β m| ≤ L
      · rw [Set.indicator_of_mem (show β ∈ {β : P2 | ∀ m, |α m - β m| ≤ L} from h), Set.indicator_of_mem (show β ∈ {β : P2 | ∀ m, |α m - β m| ≤ L} from h), one_smul, add_sub_cancel]
        refine (Set.indicator_le_self _ _ _).trans ?_
        refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_left' (norm t ht hd β) 2))
        unfold er
        rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg ((f (ins i t α) - f (ins i t β)) - (f (ins i t β) - f (ins i v β)))]
      · rw [Set.indicator_of_notMem (fun h' => h ?_)]
        · exact zero_le _
        · have := h'.2; simpa [ins] using this
    have mA2 : Measurable fun α : P2 => ∫⁻ β in sq01, 2 * {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => er ((f (ins i t α) - f (ins i t β)) ^ 2)) β := by
      refine Measurable.lintegral_prod_right' (f := fun z : P2 × P2 => 2 * {β : P2 | ∀ m, |z.1 m - β m| ≤ L}.indicator (fun β => er ((f (ins i t z.1) - f (ins i t β)) ^ 2)) z.2) (Measurable.const_mul ?_ _)
      have ct : Continuous fun p : P2 => ins i t p := (ins_c i).comp (continuous_const.prodMk continuous_id)
      have : (fun z : P2 × P2 => {β : P2 | ∀ m, |z.1 m - β m| ≤ L}.indicator (fun β => er ((f (ins i t z.1) - f (ins i t β)) ^ 2)) z.2) = ((fun z : P2 × P2 => z.1 - z.2) ⁻¹' {w : P2 | ∀ m, |w m| ≤ L}).indicator fun z => er ((f (ins i t z.1) - f (ins i t z.2)) ^ 2) := by
        funext z
        by_cases h : ∀ m, |z.1 m - z.2 m| ≤ L
        · rw [Set.indicator_of_mem (show z.2 ∈ {β : P2 | ∀ m, |z.1 m - β m| ≤ L} from h), Set.indicator_of_mem (show z ∈ (fun z : P2 × P2 => z.1 - z.2) ⁻¹' {w : P2 | ∀ m, |w m| ≤ L} from h)]
        · rw [Set.indicator_of_notMem (show z.2 ∉ {β : P2 | ∀ m, |z.1 m - β m| ≤ L} from h), Set.indicator_of_notMem (show z ∉ (fun z : P2 × P2 => z.1 - z.2) ⁻¹' {w : P2 | ∀ m, |w m| ≤ L} from h)]
      rw [this]
      exact (ENNReal.measurable_ofReal.comp ((((fm.comp ct.measurable).comp measurable_fst).sub ((fm.comp ct.measurable).comp measurable_snd)).pow_const 2)).indicator ((by fun_prop : Measurable fun z : P2 × P2 => z.1 - z.2) (meas_nb L))
    calc _ ≤ ∫⁻ α in sq01, ((∫⁻ β in sq01, 2 * {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => er ((f (ins i t α) - f (ins i t β)) ^ 2)) β) +
          ∫⁻ β in sq01, 2 * (er L * {β : P2 | ∀ m, |α m - β m| ≤ L}.indicator (fun β => J (α + (1:ℝ) • (β - α))) β)) :=
          lintegral_mono fun α => (lintegral_mono fun β => pt α β).trans (le_of_eq (lintegral_add_left (mA α) _))
      _ = _ := lintegral_add_left mA2 _
      _ ≤ _ := by
          have two : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
          simp only [lintegral_const_mul' _ _ two, lintegral_const_mul' _ _ (show er L ≠ ⊤ from ENNReal.ofReal_ne_top)]
          exact add_le_add (mul_le_mul_left' (tang hf i t hL) _) (mul_le_mul_left' (mul_le_mul_left' (seg mJ zero_le_one le_rfl) _) _)
  refine (setLIntegral_mono' measurableSet_Ioo slice).trans ?_
  have two : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
  have mg : Measurable fun t => ∫⁻ p in sq01, g t p := cg.measurable.lintegral_prod_right'
  rw [lintegral_add_left ((mg.const_mul _).const_mul _), lintegral_const_mul' _ _ two, lintegral_const_mul' _ _ (show er (8 * L ^ 4) ≠ ⊤ from ENNReal.ofReal_ne_top), eJ]
  set E := ∫⁻ t in Set.Ioo (0:ℝ) 1, ∫⁻ p in sq01, g t p
  have h2 : ∫⁻ t in Set.Ioo (0:ℝ) 1, {t : ℝ | |t - v| ≤ L}.indicator (fun _ => 2 * (er L * (er (2 * L) * er (2 * L) * E))) t ≤ 2 * (er L * (er (2 * L) * er (2 * L) * E)) * er (2 * L) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator mI, setLIntegral_const]
    exact mul_le_mul_left' (vol_iv v L) _
  refine (add_le_add le_rfl h2).trans (le_of_eq ?_)
  have e : ∀ x : ℝ, 0 ≤ x → 2 * er x = er (2 * x) := fun x hx => by unfold er; rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have m2 : ∀ x y : ℝ, 0 ≤ x → er x * er y = er (x * y) := fun x y hx => (ENNReal.ofReal_mul hx).symm
  calc _ = (2 * er (8 * L ^ 4)) * E + (2 * (er L * (er (2 * L) * er (2 * L)) * er (2 * L))) * E := by ring
    _ = _ := by
        rw [m2 _ _ (by positivity), m2 _ _ hL, m2 _ _ (by positivity), e _ (by positivity), e _ (by positivity), ← add_mul]; congr 1
        unfold er; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
end FHE
#print axioms FHE.strip3
