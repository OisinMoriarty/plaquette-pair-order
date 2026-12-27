/-
FH.K_DA: analysis for Lemma D.15: integration by parts in one coordinate of `ℝ³` for a continuous function whose restrictions to lines are differentiable off a countable set; the class `PL` of
such functions of one variable; the field `∇φ × b` is weakly divergence free. No axioms, no `sorry`.
-/
import FH.D_Stmt2
import FH.ML.MeasureTheory_Integral_DivergenceTheorem
import FH.K_ML3
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Basic
open MeasureTheory Filter Topology
noncomputable section
namespace FH.K
open FH

/-! ## Functions of one variable, differentiable off a countable set -/
def OffC (g : ℝ → ℝ) : Prop := ∃ S : Set ℝ, S.Countable ∧ ∀ t ∉ S, DifferentiableAt ℝ g t
theorem ties_countable (h : ℝ → ℝ) : {t | h t = 0 ∧ ∃ h', h' ≠ 0 ∧ HasDerivAt h h' t}.Countable := by
  set S := {t | h t = 0 ∧ ∃ h', h' ≠ 0 ∧ HasDerivAt h h' t}
  have : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]
    rintro t ⟨-, h', hn, hd⟩
    have := hd.eventually_ne (c := 0) hn
    rw [inf_principal_eq_bot]
    filter_upwards [this] with s hs hs'
    exact hs hs'.1
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
theorem OffC.min {f g : ℝ → ℝ} (hf : OffC f) (hg : OffC g) (cf : Continuous f) (cg : Continuous g) : OffC fun t => min (f t) (g t) := by
  obtain ⟨S, hS, h1⟩ := hf
  obtain ⟨S', hS', h2⟩ := hg
  refine ⟨S ∪ S' ∪ {t | f t - g t = 0 ∧ ∃ h', h' ≠ 0 ∧ HasDerivAt (fun t => f t - g t) h' t}, (hS.union hS').union (ties_countable _), fun t ht => ?_⟩
  simp only [Set.mem_union, not_or] at ht
  obtain ⟨⟨a, b⟩, c⟩ := ht
  have d1 := h1 t a
  have d2 := h2 t b
  rcases lt_trichotomy (f t) (g t) with h | h | h
  · exact d1.congr_of_eventuallyEq (by filter_upwards [cf.continuousAt.eventually_lt cg.continuousAt h] with s hs using min_eq_left hs.le)
  · -- equal values and equal slopes
    have e : deriv f t = deriv g t := by
      by_contra hne
      exact c ⟨by linarith, _, sub_ne_zero.2 hne, d1.hasDerivAt.sub d2.hasDerivAt⟩
    refine HasDerivAt.differentiableAt (f' := deriv f t) ?_
    have k1 := d1.hasDerivAt
    have k2 := d2.hasDerivAt
    rw [← e] at k2
    rw [hasDerivAt_iff_isLittleO] at k1 k2 ⊢
    rw [Asymptotics.isLittleO_iff] at k1 k2 ⊢
    intro ε hε
    filter_upwards [k1 hε, k2 hε] with s a1 a2
    rw [← h] at a2
    rw [← h, min_self]
    rcases le_total (f s) (g s) with h' | h'
    · rw [min_eq_left h']; exact a1
    · rw [min_eq_right h']; exact a2
  · exact d2.congr_of_eventuallyEq (by filter_upwards [cg.continuousAt.eventually_lt cf.continuousAt h] with s hs using min_eq_right hs.le)
theorem OffC.of_diff {f : ℝ → ℝ} (h : Differentiable ℝ f) : OffC f := ⟨∅, Set.countable_empty, fun t _ => h t⟩
theorem OffC.neg {f : ℝ → ℝ} (h : OffC f) : OffC fun t => -f t := by obtain ⟨S, a, b⟩ := h; exact ⟨S, a, fun t ht => (b t ht).neg⟩
theorem OffC.max {f g : ℝ → ℝ} (hf : OffC f) (hg : OffC g) (cf : Continuous f) (cg : Continuous g) : OffC fun t => max (f t) (g t) := by
  have := (hf.neg.min hg.neg cf.neg cg.neg).neg
  simpa [min_neg_neg] using this
theorem OffC.affine {f : ℝ → ℝ} (h : OffC f) (α β : ℝ) : OffC fun t => f (α * t + β) := by
  by_cases hα : α = 0
  · subst hα; simp only [zero_mul]; exact .of_diff (differentiable_const _)
  · obtain ⟨S, a, b⟩ := h
    refine ⟨(fun t => α * t + β) ⁻¹' S, a.preimage (fun x y hxy => by simpa [hα] using hxy), fun t ht => ?_⟩
    exact (b _ ht).comp t (by fun_prop)

/-! ## Partial derivatives of functions on `ℝ³` -/
abbrev E3 (i : Fin 3) : V3_D := Pi.single i 1
def pd (φ : V3_D → ℝ) (i : Fin 3) (x : V3_D) : ℝ := deriv (fun t => φ (Function.update x i t)) (x i)
structure Nice (φ : V3_D → ℝ) (K : ℝ) : Prop where
  cont : Continuous φ
  bd : ∀ i x, |pd φ i x| ≤ K
  line : ∀ (i : Fin 3) (x : V3_D), OffC fun t => φ (Function.update x i t)
theorem pd_meas {φ : V3_D → ℝ} (h : Continuous φ) (i : Fin 3) : Measurable (pd φ i) := by
  have : Continuous (Function.uncurry fun (x : V3_D) (t : ℝ) => φ (Function.update x i t)) := h.comp (continuous_fst.update i continuous_snd)
  exact (measurable_deriv_with_param this).comp (measurable_id.prodMk (measurable_pi_apply i))
def box01 : Set V3_D := Set.Icc 0 1
/-- integral over `ℝ³`, coordinate `i` first -/
theorem fub (i : Fin 3) (H : V3_D → ℝ) : ∫ x, H x = ∫ p : ℝ × (Fin 2 → ℝ), H (i.insertNth p.1 p.2) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  exact (h.integral_comp (MeasurableEquiv.measurableEmbedding _) H).symm
theorem fub_int (i : Fin 3) {H : V3_D → ℝ} (h : Integrable H) : Integrable fun p : ℝ × (Fin 2 → ℝ) => H (i.insertNth p.1 p.2) := by
  have h' := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  exact (h'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h
theorem upd_ins (i : Fin 3) (s t : ℝ) (y : Fin 2 → ℝ) : Function.update (i.insertNth s y : V3_D) i t = i.insertNth t y := by
  ext k; refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · simp
  · rw [Function.update_of_ne (Fin.succAbove_ne i j)]; simp
theorem pd_ins (φ : V3_D → ℝ) (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) : pd φ i (i.insertNth t y) = deriv (fun t => φ (i.insertNth t y)) t := by
  unfold pd; simp only [upd_ins, Fin.insertNth_apply_same]
theorem intgb {H : V3_D → ℝ} (hm : Measurable H) {C : ℝ} (hC : ∀ x, |H x| ≤ C) (h0 : ∀ x ∉ box01, H x = 0) : Integrable H := by
  have : IntegrableOn H box01 := Measure.integrableOn_of_bounded (M := C) (isCompact_Icc.measure_lt_top.ne) hm.aestronglyMeasurable (Eventually.of_forall hC)
  exact (integrableOn_iff_integrable_of_support_subset fun x hx => by by_contra hn; exact hx (h0 x hn)).1 this
theorem pd_zero {φ : V3_D → ℝ} (h0 : ∀ x ∉ box01, φ x = 0) (i : Fin 3) {x : V3_D} (hx : x ∉ box01) : pd φ i x = 0 := by
  unfold pd
  have o : IsOpen (box01ᶜ) := isClosed_Icc.isOpen_compl
  have c : ContinuousAt (fun t => Function.update x i t) (x i) := (continuous_const.update i continuous_id).continuousAt
  have : (fun t => φ (Function.update x i t)) =ᶠ[𝓝 (x i)] fun _ => 0 := by
    filter_upwards [c.eventually (o.mem_nhds (by simpa using hx))] with t ht using h0 _ ht
  rw [this.deriv_eq, deriv_const]
/-- **integration by parts in one coordinate** -/
theorem ibp {φ : V3_D → ℝ} {K : ℝ} (h : Nice φ K) (h0 : ∀ x ∉ box01, φ x = 0) (i : Fin 3) {g : V3_D → ℝ} (hg : ContDiff ℝ 1 g) :
    Integrable (fun x => pd φ i x * g x) ∧ Integrable (fun x => φ x * fderiv ℝ g x (E3 i)) ∧ ∫ x, pd φ i x * g x = -∫ x, φ x * fderiv ℝ g x (E3 i) := by
  have dg : Continuous fun x => fderiv ℝ g x (E3 i) := (hg.continuous_fderiv le_rfl).clm_apply continuous_const
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := (0 : V3_D)) (b := 1)).exists_bound_of_continuousOn hg.continuous.continuousOn
  have i1 : Integrable fun x => pd φ i x * g x := by
    refine intgb (C := |K| * |B1|) ((pd_meas h.cont i).mul hg.continuous.measurable) (fun x => ?_) fun x hx => by rw [pd_zero h0 i hx, zero_mul]
    by_cases hx : x ∈ box01
    · rw [abs_mul]; exact mul_le_mul ((h.bd i x).trans (le_abs_self _)) ((hB1 x hx).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
    · rw [pd_zero h0 i hx, zero_mul, abs_zero]; positivity
  have i2 : Integrable fun x => φ x * fderiv ℝ g x (E3 i) := by
    obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := (0 : V3_D)) (b := 1)).exists_bound_of_continuousOn (h.cont.mul dg).continuousOn
    refine intgb (C := |B2|) (h.cont.mul dg).measurable (fun x => ?_) fun x hx => by rw [h0 x hx, zero_mul]
    by_cases hx : x ∈ box01
    · exact (hB2 x hx).trans (le_abs_self _)
    · rw [h0 x hx, zero_mul, abs_zero]; positivity
  refine ⟨i1, i2, ?_⟩
  rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, fub i]
  refine (integral_prod_symm _ (fub_int i (i1.add i2))).trans ?_
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
  simp only [pd_ins, Pi.add_apply]
  -- one line
  set G : ℝ → ℝ := fun t => φ (i.insertNth t y) * g (i.insertNth t y)
  set f' : ℝ → ℝ := fun t => deriv (fun t => φ (i.insertNth t y)) t * g (i.insertNth t y) + φ (i.insertNth t y) * fderiv ℝ g (i.insertNth t y) (E3 i)
  have out : ∀ t, t ∉ Set.Icc (0 : ℝ) 1 → (i.insertNth t y : V3_D) ∉ box01 := fun t ht hx => ht (by simpa using And.intro (hx.1 i) (hx.2 i))
  have cins : Continuous fun t : ℝ => (i.insertNth t y : V3_D) := by
    have : (fun t : ℝ => (i.insertNth t y : V3_D)) = fun t => Function.update (i.insertNth 0 y : V3_D) i t := by funext t; rw [upd_ins]
    rw [this]; exact continuous_const.update i continuous_id
  obtain ⟨S, hS, hd⟩ := h.line i (i.insertNth 0 y)
  simp only [upd_ins] at hd
  have f0 : ∀ t, t ∉ Set.Icc (0 : ℝ) 1 → f' t = 0 := fun t ht => by
    simp only [f']; rw [← pd_ins, pd_zero h0 i (out t ht), h0 _ (out t ht)]; ring
  have mf : Measurable f' := by
    have : f' = fun t => (pd φ i (i.insertNth t y) * g (i.insertNth t y) + φ (i.insertNth t y) * fderiv ℝ g (i.insertNth t y) (E3 i)) := by funext t; simp only [f', pd_ins]
    rw [this]
    exact (((pd_meas h.cont i).comp cins.measurable).mul (hg.continuous.comp cins).measurable).add ((h.cont.comp cins).mul (dg.comp cins)).measurable
  have ii : IntervalIntegrable f' volume (-1) 2 := by
    obtain ⟨B3, hB3⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn (hg.continuous.comp cins).continuousOn
    obtain ⟨B4, hB4⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn ((h.cont.comp cins).mul (dg.comp cins)).continuousOn
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine Measure.integrableOn_of_bounded (M := |K| * |B3| + B4) (isCompact_Icc.measure_lt_top.ne) mf.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_))
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB4 t ht))
    rw [norm_mul, ← pd_ins]
    exact mul_le_mul ((h.bd i _).trans (le_abs_self _)) ((hB3 t ht).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  have key := integral_eq_of_hasDerivAt_off_countable G f' (a := -1) (b := 2) hS ((h.cont.comp cins).mul (hg.continuous.comp cins)).continuousOn (fun t ht => by
    have a1 := (hd t ht.2).hasDerivAt
    have a2 : HasDerivAt (fun t => g (i.insertNth t y)) (fderiv ℝ g (i.insertNth t y) (E3 i)) t := by
      have l : HasDerivAt (fun t : ℝ => (i.insertNth t y : V3_D)) (E3 i) t := by
        have : (fun t : ℝ => (i.insertNth t y : V3_D)) = fun t => (i.insertNth 0 y : V3_D) + t • E3 i := by
          funext t; rw [← upd_ins i 0 t]; ext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [E3, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
        rw [this]; simpa using ((hasDerivAt_id t).smul_const (E3 i)).const_add (i.insertNth 0 y : V3_D)
      exact ((hg.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t l)
    exact a1.mul a2) ii
  have e : ∫ t, f' t = ∫ t in (-1 : ℝ)..2, f' t := by
    rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    refine f0 t fun h' => ht ⟨by linarith [h'.1], by linarith [h'.2]⟩
  change ∫ t, f' t = 0
  rw [e, key]
  simp only [G]
  rw [h0 _ (out 2 (by norm_num)), h0 _ (out (-1) (by norm_num))]; ring

/-- `∇φ × b` -/
def crossF (φ : V3_D → ℝ) (b : V3_D) (x : V3_D) : V3_D := ![pd φ 1 x * b 2 - pd φ 2 x * b 1, pd φ 2 x * b 0 - pd φ 0 x * b 2, pd φ 0 x * b 1 - pd φ 1 x * b 0]
/-- the weak form of a correction: bounded, measurable, orthogonal to gradients -/
def WZ (V : V3_D → V3_D) : Prop := ∀ f : V3_D → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → Integrable (fun x => ∑ i, V x i * fderiv ℝ f x (E3 i)) ∧ ∫ x, ∑ i, V x i * fderiv ℝ f x (E3 i) = 0
theorem crossF_WZ {φ : V3_D → ℝ} {K : ℝ} (h : Nice φ K) (h0 : ∀ x ∉ box01, φ x = 0) (b : V3_D) : WZ (crossF φ b) := by
  intro f hf
  have c2 : ContDiff ℝ 2 f := hf.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
  have g : ∀ i, ContDiff ℝ 1 fun x => fderiv ℝ f x (E3 i) := fun i => (c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have A := fun i j => ibp h h0 i (g j)
  have sym : ∀ i j x, fderiv ℝ (fun x => fderiv ℝ f x (E3 j)) x (E3 i) = fderiv ℝ (fun x => fderiv ℝ f x (E3 i)) x (E3 j) := fun i j x => by
    have d : DifferentiableAt ℝ (fderiv ℝ f) x := (c2.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl x
    have e : ∀ i j, fderiv ℝ (fun x => fderiv ℝ f x (E3 j)) x (E3 i) = fderiv ℝ (fderiv ℝ f) x (E3 i) (E3 j) := fun i j => by
      rw [fderiv_clm_apply d (differentiableAt_const _)]; simp
    rw [e, e]
    exact (c2.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have anti : ∀ i j, ∫ x, (pd φ i x * fderiv ℝ f x (E3 j) - pd φ j x * fderiv ℝ f x (E3 i)) = 0 := fun i j => by
    rw [integral_sub (A i j).1 (A j i).1, (A i j).2.2, (A j i).2.2]
    simp only [sym i j]; ring
  have e : (fun x => ∑ i, crossF φ b x i * fderiv ℝ f x (E3 i)) = fun x => b 2 * (pd φ 1 x * fderiv ℝ f x (E3 0) - pd φ 0 x * fderiv ℝ f x (E3 1)) +
      b 1 * (pd φ 0 x * fderiv ℝ f x (E3 2) - pd φ 2 x * fderiv ℝ f x (E3 0)) + b 0 * (pd φ 2 x * fderiv ℝ f x (E3 1) - pd φ 1 x * fderiv ℝ f x (E3 2)) := by
    funext x; simp only [Fin.sum_univ_three, crossF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have I := fun i j c => ((A i j).1.sub (A j i).1).const_mul (c : ℝ)
  rw [e]
  refine ⟨((I 1 0 _).add (I 0 2 _)).add (I 2 1 _), ?_⟩
  refine (integral_add ((I 1 0 (b 2)).add (I 0 2 (b 1))) (I 2 1 (b 0))).trans ?_
  have e2 := integral_add (I 1 0 (b 2)) (I 0 2 (b 1))
  simp only [Pi.add_apply, Pi.sub_apply] at e2 ⊢
  rw [e2]
  simp only [integral_const_mul]
  rw [anti, anti, anti]; ring
#print axioms crossF_WZ
end FH.K
