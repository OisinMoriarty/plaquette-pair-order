/-
FH.W15_Dys2. The sum over all words solves the Volterra equation with the total slope (`dy_eq`), with the bound `dy_BM`; a word is the
integral of the ordered product over ordered times (`dk_simp`, `simp_succM` for bounded measurable integrands). No axioms, no `sorry`.
-/
import FH.W15_Dys
open MeasureTheory Filter Topology FH.AR
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W15
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {ι : Type*} [Countable ι]

/-- bounded and measurable everywhere -/
structure Gl (K : ℝ → ℝ → 𝔸) (H : ℝ → ι → 𝔸) (c : ℝ) (m : ι → ℝ) : Prop where
  km : StronglyMeasurable (Function.uncurry K)
  kb : ∀ t s, ‖K t s‖ ≤ c
  hm : ∀ i, StronglyMeasurable fun s => H s i
  hb : ∀ i s, ‖H s i‖ ≤ m i
  sm : Summable m
variable {c : ℝ} {K : ℝ → ℝ → 𝔸} {H : ℝ → ι → 𝔸} {m : ι → ℝ}

theorem Gl.c0 (h : Gl K H c m) : 0 ≤ c := (norm_nonneg _).trans (h.kb 0 0)
theorem Gl.nn (h : Gl K H c m) (i) : 0 ≤ m i := (norm_nonneg _).trans (h.hb i 0)
theorem Gl.bk (h : Gl K H c m) (T : ℝ) : BK T K c := ⟨h.km, fun t s _ _ _ => h.kb t s⟩
theorem Gl.lt (h : Gl K H c m) (T : ℝ) : Lt' T H m := ⟨fun i => ⟨h.hm i, fun s _ _ => h.hb i s⟩, h.nn, h.sm⟩
theorem Gl.dm (h : Gl K H c m) (n) (l : Fin n → ι) : StronglyMeasurable (dk K H n l) := (dk_meas (h.bk 0) h.c0 le_rfl (h.lt 0) n l).1
theorem Gl.db (h : Gl K H c m) (n) (l : Fin n → ι) (t : ℝ) : ‖dk K H n l t‖ ≤ (c * c ^ n * (|t| ^ n / n.factorial)) * ∏ j, m (l j) := by
  rcases le_or_gt 0 t with h0 | h0
  · refine ((dk_meas (h.bk t) h.c0 h0 (h.lt t) n l).2 t h0 le_rfl).trans (le_of_eq ?_)
    rw [abs_of_nonneg h0]; ring
  · have p0 : 0 ≤ ∏ j, m (l j) := Finset.prod_nonneg fun _ _ => h.nn _
    have c0 := h.c0
    cases n with
    | zero => simpa [dk] using h.kb t 0
    | succ n =>
      have : dk K H (n+1) l t = 0 := by
        show vo K _ _ t = 0
        unfold vo; rw [Set.Ioc_eq_empty (not_lt.2 h0.le)]; simp
      rw [this, norm_zero]; positivity
theorem Gl.ds (h : Gl K H c m) (n) (t : ℝ) : Summable fun l : Fin n → ι => ‖dk K H n l t‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => h.db n l t) ((word_sum (h.lt 0) n).summable.mul_left _)
theorem Gl.nb (h : Gl K H c m) (n) (t : ℝ) : ‖dn K H n t‖ ≤ c * ((c * ∑' i, m i) * |t|) ^ n / n.factorial := by
  refine (tsum_of_norm_bounded ((word_sum (h.lt 0) n).mul_left _) fun l => h.db n l t).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow]; ring
theorem Gl.ns (h : Gl K H c m) (t : ℝ) : Summable fun n => ‖dn K H n t‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (h.nb n t).trans (le_of_eq (mul_div_assoc _ _ _))) ((Real.summable_pow_div_factorial _).mul_left _)
theorem Gl.nm (h : Gl K H c m) (n) : StronglyMeasurable (dn K H n) := sm_tsum (fun l => h.dm n l) fun t => (h.ds n t).of_norm
theorem Gl.ym (h : Gl K H c m) : StronglyMeasurable (dy K H) := sm_tsum (fun n => h.nm n) fun t => (h.ns t).of_norm
theorem Gl.tm (h : Gl K H c m) : StronglyMeasurable (tot H) := sm_tsum h.hm fun t => Summable.of_norm_bounded h.sm fun i => h.hb i t
theorem Gl.tb (h : Gl K H c m) (s) : ‖tot H s‖ ≤ ∑' i, m i := tsum_of_norm_bounded h.sm.hasSum fun i => h.hb i s
theorem Gl.M0 (h : Gl K H c m) : 0 ≤ ∑' i, m i := tsum_nonneg h.nn

/-- bound of the series on `[0,T]` -/
def yb (c M T : ℝ) : ℝ := ∑' n : ℕ, c * (((c * M) * T) ^ n / n.factorial)
theorem Gl.nbT (h : Gl K H c m) {T t : ℝ} (h0 : 0 ≤ t) (h3 : t ≤ T) (n) : ‖dn K H n t‖ ≤ c * (((c * ∑' i, m i) * T) ^ n / n.factorial) := by
  have c0 := h.c0
  have M0 := h.M0
  refine (h.nb n t).trans ?_
  rw [mul_div_assoc, abs_of_nonneg h0]
  gcongr
theorem Gl.y_BM (h : Gl K H c m) (T : ℝ) : BM T (dy K H) (yb c (∑' i, m i) T) :=
  ⟨h.ym, fun t h0 h3 => tsum_of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _).hasSum (h.nbT h0 h3)⟩

/-- a dominated sum of Volterra integrals -/
theorem vo_hs {κ : Type*} [Countable κ] (hK : BK T K c) (c0 : 0 ≤ c) {P f : κ → ℝ → 𝔸} {p b : κ → ℝ} (hP : ∀ j, BM T (P j) (p j)) (hf : ∀ j, BM T (f j) (b j))
    (p0 : ∀ j, 0 ≤ p j) (b0 : ∀ j, 0 ≤ b j) (hs : Summable fun j => p j * b j) {t : ℝ} (h0 : 0 ≤ t) (h3 : t ≤ T) :
    HasSum (fun j => vo K (P j) (f j) t) (∫ s in Set.Ioc 0 t, ∑' j, K t s * P j s * f j s) := by
  have ii := fun j => vo_int hK (hP j) (hf j) c0 (p0 j) h3
  refine hasSum_integral_of_summable_integral_norm ii ?_
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_) (hs.mul_left (c * t))
  have : ∫ s in Set.Ioc 0 t, ‖K t s * P j s * f j s‖ ≤ ∫ s in Set.Ioc 0 t, c * p j * b j := by
    refine setIntegral_mono_on (ii j).norm (integrableOn_const (by simp)) measurableSet_Ioc fun s hs => ?_
    exact (vo_bd hK (hP j) c0 hs.1.le hs.2 h3).trans (mul_le_mul_of_nonneg_left ((hf j).b s hs.1.le (hs.2.trans h3)) (mul_nonneg c0 (p0 j)))
  refine this.trans (le_of_eq ?_)
  rw [setIntegral_const]; simp [h0]; ring

set_option maxHeartbeats 1000000 in
theorem dn_succ (h : Gl K H c m) (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) : dn K H (n+1) t = vo K (tot H) (dn K H n) t := by
  have c0 := h.c0
  let q : ℝ := c * c ^ n * (t ^ n / n.factorial)
  have q0 : 0 ≤ q := by positivity
  have hf : ∀ l : Fin n → ι, BM t (dk K H n l) (q * ∏ j, m (l j)) := fun l => ⟨h.dm n l, fun s h1 h2 => (h.db n l s).trans (by
    have p0 : 0 ≤ ∏ j, m (l j) := Finset.prod_nonneg fun _ _ => h.nn _
    rw [abs_of_nonneg h1]; simp only [q]; gcongr)⟩
  have pn : ∀ l : Fin n → ι, 0 ≤ ∏ j, m (l j) := fun l => Finset.prod_nonneg fun _ _ => h.nn _
  have hs : Summable fun x : ι × (Fin n → ι) => m x.1 * (q * ∏ j, m (x.2 j)) :=
    h.sm.mul_of_nonneg ((word_sum (h.lt 0) n).summable.mul_left q) h.nn fun l => mul_nonneg q0 (pn l)
  have g1 : ∀ x : ι × (Fin n → ι), BM t (fun s => H s x.1) (m x.1) := fun x => ⟨h.hm x.1, fun s _ _ => h.hb x.1 s⟩
  have g2 : ∀ x : ι × (Fin n → ι), BM t (dk K H n x.2) (q * ∏ j, m (x.2 j)) := fun x => hf x.2
  have g3 : ∀ x : ι × (Fin n → ι), 0 ≤ q * ∏ j, m (x.2 j) := fun x => mul_nonneg q0 (pn _)
  have k := vo_hs (h.bk t) c0 g1 g2 (fun x => h.nn x.1) g3 hs h0 le_rfl
  have e : dn K H (n+1) t = ∑' x : ι × (Fin n → ι), vo K (fun s => H s x.1) (dk K H n x.2) t := by
    unfold dn
    rw [← (Fin.snocEquiv fun _ : Fin (n+1) => ι).tsum_eq]
    refine tsum_congr fun x => ?_
    simp [Fin.snocEquiv, dk]
  rw [e, k.tsum_eq]
  unfold vo
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  have s1 : Summable fun i => ‖H s i‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => h.hb i s) h.sm
  have h1 := tsum_mul_tsum_of_summable_norm s1 (h.ds n s)
  have h2 : Summable fun x : ι × (Fin n → ι) => H s x.1 * dk K H n x.2 s := summable_mul_of_summable_norm s1 (h.ds n s)
  have h3 := h2.tsum_mul_left (K t s)
  rw [← h1] at h3
  rw [show K t s * tot H s * dn K H n s = K t s * ((∑' i, H s i) * ∑' l, dk K H n l s) from mul_assoc _ _ _, ← h3]
  exact tsum_congr fun x => mul_assoc _ _ _

/-- **the Volterra equation** -/
theorem dy_eq (h : Gl K H c m) {t : ℝ} (h0 : 0 ≤ t) : dy K H t = K t 0 + vo K (tot H) (dy K H) t := by
  have c0 := h.c0
  have M0 := h.M0
  unfold dy
  rw [(h.ns t).of_norm.tsum_eq_zero_add]
  have e0 : dn K H 0 t = K t 0 := by unfold dn; rw [tsum_fintype]; simp [dk]
  rw [e0]
  congr 1
  have k := vo_hs (h.bk t) c0 (P := fun _ : ℕ => tot H) (f := fun n => dn K H n) (p := fun _ => ∑' i, m i) (b := fun n => c * (((c * ∑' i, m i) * t) ^ n / n.factorial))
    (fun _ => ⟨h.tm, fun s _ _ => h.tb s⟩) (fun n => ⟨h.nm n, fun s h1 h2 => h.nbT h1 h2 n⟩) (fun _ => M0) (fun n => by positivity)
    (((Real.summable_pow_div_factorial _).mul_left _).mul_left _) h0 le_rfl
  rw [show (fun n => dn K H (n+1) t) = _ from funext fun n => dn_succ h n h0, k.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  exact (h.ns s).of_norm.tsum_mul_left _

/-! ## ordered times -/
/-- integral over the simplex, last time first, for a bounded measurable integrand -/
theorem simp_succM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {f : (Fin (n+1) → ℝ) → F}
    (hf : IntegrableOn f (Simp (n+1) t)) : ∫ u in Simp (n+1) t, f u = ∫ s in Set.Ioc 0 t, ∫ u in Simp n s, f (Fin.snoc u s) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have hsy : ∀ p : ℝ × (Fin n → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm p = Fin.snoc p.2 p.1 := by
    intro p
    exact Fin.insertNth_last' p.1 p.2
  have hi : Integrable (fun u => (Simp (n+1) t).indicator f u) := (integrable_indicator_iff (simp_meas _ _)).2 hf
  have hi2 : Integrable (fun p : ℝ × (Fin n → ℝ) => (Simp (n+1) t).indicator f (Fin.snoc p.2 p.1)) := by
    have := (hmp.symm _).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.2 hi
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_def, hsy]
  rw [← integral_indicator (simp_meas _ _), ← (hmp.symm _).integral_comp (MeasurableEquiv.measurableEmbedding _)]
  simp only [hsy]
  erw [integral_prod _ hi2]
  rw [integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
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

theorem ck_meas (h : Gl K H c m) (n : ℕ) (l : Fin n → ι) : (StronglyMeasurable fun x : (Fin n → ℝ) × ℝ => ck K H n l x.1 x.2) ∧
    ∀ u t, ‖ck K H n l u t‖ ≤ c * c ^ n * ∏ j, m (l j) := by
  induction n with
  | zero => exact ⟨h.km.comp_measurable (measurable_snd.prodMk measurable_const), fun u t => by simpa [ck] using h.kb t 0⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (Fin.init l)
    have c0 := h.c0
    have q : Measurable fun x : (Fin (n+1) → ℝ) × ℝ => x.1 (Fin.last n) := (measurable_pi_apply _).comp measurable_fst
    have q2 : Measurable fun x : (Fin (n+1) → ℝ) × ℝ => (Fin.init x.1 : Fin n → ℝ) := measurable_pi_lambda _ fun j => (measurable_pi_apply j.castSucc).comp measurable_fst
    refine ⟨((h.km.comp_measurable (measurable_snd.prodMk q)).mul ((h.hm _).comp_measurable q)).mul (a.comp_measurable (q2.prodMk q)), fun u t => ?_⟩
    have p0 : 0 ≤ ∏ j, m (Fin.init l j) := Finset.prod_nonneg fun _ _ => h.nn _
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (h.kb _ _) (h.hb _ _) (norm_nonneg _) c0)) (b _ _) (norm_nonneg _)
      (mul_nonneg c0 (h.nn _))).trans (le_of_eq ?_))
    rw [Fin.prod_univ_castSucc]; simp only [Fin.init]; ring

theorem simp_fin (n : ℕ) (t : ℝ) : volume (Simp n t) < ⊤ := by
  refine (measure_mono (t := Set.univ.pi fun _ : Fin n => Set.Icc 0 t) fun u hu i _ => ⟨(hu.1 i).1.le, (hu.1 i).2.le⟩).trans_lt ?_
  exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top

theorem ck_int (h : Gl K H c m) (n : ℕ) (l : Fin n → ι) (t t' : ℝ) : IntegrableOn (fun u => ck K H n l u t') (Simp n t) := by
  obtain ⟨a, b⟩ := ck_meas h n l
  exact Measure.integrableOn_of_bounded (simp_fin n t).ne (a.comp_measurable measurable_prodMk_right).aestronglyMeasurable (ae_of_all _ fun u => b u t')

/-- **a word is an integral over ordered times** -/
theorem dk_simp (h : Gl K H c m) (n : ℕ) (l : Fin n → ι) {t : ℝ} (h0 : 0 ≤ t) : dk K H n l t = ∫ u in Simp n t, ck K H n l u t := by
  induction n generalizing t with
  | zero =>
    have hS : Simp 0 t = Set.univ := by ext u; simp [Simp, StrictMono]
    rw [hS, Measure.restrict_univ]
    show K t 0 = ∫ u : Fin 0 → ℝ, K t 0
    simp [Measure.real, volume_pi]
  | succ n ih =>
    rw [simp_succM h0 (ck_int h (n+1) l t t)]
    show vo K _ _ t = _
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    show K t s * H s (l (Fin.last n)) * dk K H n (Fin.init l) s = _
    rw [ih (Fin.init l) hs.1.le]
    have := (ContinuousLinearMap.mul ℝ 𝔸 (K t s * H s (l (Fin.last n)))).integral_comp_comm (ck_int h n (Fin.init l) s s)
    simp only [ContinuousLinearMap.mul_apply'] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp [ck]
#print axioms dy_eq
#print axioms dk_simp
end FH.W15
