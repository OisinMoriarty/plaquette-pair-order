/-
FH.ER_E15: Theorem E.15 (line 1642), the items that follow from attainment (2), duality (3), Lemmas E.11, E.14 and the textbook facts `Sob`.
* `Cl_mono_all`, `Cl_le_pcT`: outright;
* `E_15_1_of`: item 1 from item 3 and E.11;
* `E_15_4_of`: item 4 except the existence of a maximiser (`DualEx`) from item 3;
* `E_15_7_of`: item 7 from item 2, E.11, E.14;
* `E_15_6_of`: item 6 from item 7;
* `E_15_of`: Theorem E.15 from `Sob`, E.11, E.14, items 2 and 3 and `DualEx`.
-/
import FH.ER_CmpBase
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## Monotone up to `λ = ∞` -/
theorem Feas.tv_sgn {ℓ J ν σ} (h : Feas ℓ J ν) (hs : ν.sgn σ) (hσ : SgnOk σ (ℓ one)) : ν.tv = |ℓ one| := by
  have hm := h.mass
  unfold SM.tv; rw [← hσ.2]
  rcases hσ.1 with h' | h'
  · rw [hs.1 h'] at hm ⊢; rw [h']; simp at hm ⊢; linarith
  · rw [hs.2 h'] at hm ⊢; rw [h']; simp at hm ⊢; linarith
theorem Cl_mono_all {q ℓ σ} (hσ : SgnOk σ (ℓ one)) {lam lam' : ℝ≥0∞} (h : lam ≤ lam') : Cl q ℓ σ lam ≤ Cl q ℓ σ lam' := by
  by_cases h' : lam' = ⊤
  · subst h'
    by_cases h2 : lam = ⊤
    · rw [h2]
    · rw [Cl_top, Cl_fin _ _ _ h2]
      refine iInf_mono fun J => iInf_mono fun ν => le_iInf fun hf => iInf_le_of_le hf.1 ?_
      rw [hf.1.tv_sgn hf.2 hσ]; simp [er]
  · exact Cl_mono q ℓ σ h h'

/-! ## Tile densities as measures -/
def TM {j : ℕ} (P : Dy j) : Measure V := (volume.restrict (tile P)).map (fpt P.1)
theorem vt_lt {j : ℕ} (P : Dy j) : volume (tile P) < ⊤ := by rw [vol_tile]; exact ENNReal.ofReal_lt_top
instance {j : ℕ} (P : Dy j) : IsFiniteMeasure (volume.restrict (tile P)) := ⟨by rw [Measure.restrict_apply_univ]; exact vt_lt P⟩
instance {j : ℕ} (P : Dy j) : IsFiniteMeasure (TM P) := by unfold TM; infer_instance
theorem fpt_bdry (a : Face) {p : P2} (hp : p ∈ sq01) : fpt a p ∈ bdry := by
  have h := fpt_Icc a hp
  refine ⟨fun i => ⟨h.1 i, h.2 i⟩, a.1, ?_⟩
  simp only [fpt, Fin.insertNth_apply_same]; unfold lev; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
theorem meas_bdry : MeasurableSet bdry := by
  have : bdry = Set.Icc (0:V) 1 ∩ ⋃ i : Fin 3, ({x | x i = 0} ∪ {x | x i = 1}) := by
    ext x; simp only [bdry, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iUnion, Set.mem_union, Pi.le_def, forall_and]; rfl
  rw [this]
  exact measurableSet_Icc.inter (MeasurableSet.iUnion fun i => (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).union (measurableSet_eq_fun (measurable_pi_apply i) measurable_const))
theorem TM_supp {j : ℕ} (P : Dy j) : TM P bdryᶜ = 0 := by
  unfold TM
  rw [Measure.map_apply (fpt_cont _).measurable meas_bdry.compl, Measure.restrict_apply ((fpt_cont _).measurable meas_bdry.compl)]
  have : fpt P.1 ⁻¹' bdryᶜ ∩ tile P = ∅ := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h hp => h (fpt_bdry P.1 (tile_sub P hp))
  rw [this, measure_empty]
theorem TM_int {j : ℕ} (P : Dy j) {f : V → ℝ} (hf : Continuous f) : ∫ x, f x ∂TM P = tint f P :=
  integral_map (fpt_cont _).measurable.aemeasurable hf.measurable.aestronglyMeasurable
theorem TM_univ {j : ℕ} (P : Dy j) : TM P Set.univ = er (4 ^ j)⁻¹ := by
  unfold TM; rw [Measure.map_apply (fpt_cont _).measurable MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, vol_tile]
def posM {j : ℕ} (c : Dy j → ℝ) : Measure V := ∑ P, ENNReal.ofReal (c P) • TM P
instance {j : ℕ} (c : Dy j → ℝ) (P : Dy j) : IsFiniteMeasure (ENNReal.ofReal (c P) • TM P) := Measure.smul_finite _ ENNReal.ofReal_ne_top
instance {j : ℕ} (c : Dy j → ℝ) : IsFiniteMeasure (posM c) := by unfold posM; infer_instance
theorem posM_supp {j : ℕ} (c : Dy j → ℝ) : posM c bdryᶜ = 0 := by
  unfold posM; rw [Measure.finset_sum_apply]
  exact Finset.sum_eq_zero fun P _ => by rw [Measure.smul_apply, TM_supp, smul_zero]
theorem posM_int {j : ℕ} (c : Dy j → ℝ) {f : V → ℝ} (hf : Continuous f) : ∫ x, f x ∂posM c = ∑ P, max (c P) 0 * tint f P := by
  unfold posM
  rw [integral_finset_sum_measure fun P _ => (sm_cont (TM P) (TM_supp P) hf).smul_measure ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun P _ => by rw [integral_smul_measure, TM_int P hf, ENNReal.toReal_ofReal', smul_eq_mul]
theorem posM_univ {j : ℕ} (c : Dy j → ℝ) : (posM c Set.univ).toReal = ∑ P, max (c P) 0 / 4 ^ j := by
  unfold posM; rw [Measure.finset_sum_apply, ENNReal.toReal_sum fun P _ => measure_ne_top _ _]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Measure.smul_apply, TM_univ, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal', er, ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]
theorem posM_zero {j : ℕ} {c : Dy j → ℝ} (h : ∀ P, c P ≤ 0) : posM c = 0 := by
  unfold posM; exact Finset.sum_eq_zero fun P _ => by rw [ENNReal.ofReal_of_nonpos (h P), zero_smul]
theorem tcSM {j : ℕ} (r : Dy j → ℝ) : ∃ ν : SM, (∀ f, Continuous f → ν.int f = tcInt r f) ∧ ν.tv ≤ tcL1 r ∧ ((∀ P, 0 ≤ r P) → ν.n = 0) ∧ ((∀ P, r P ≤ 0) → ν.p = 0) := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := jordan (posM r) (posM fun P => -r P) (posM_supp _) (posM_supp _)
  refine ⟨ν, fun f hf => ?_, h2.trans (le_of_eq ?_), fun h => h3 (posM_zero fun P => by linarith [h P]), fun h => h4 (posM_zero h)⟩
  · rw [h1 f hf, posM_int _ hf, posM_int _ hf, ← Finset.sum_sub_distrib]; unfold tcInt
    refine Finset.sum_congr rfl fun P _ => ?_
    rcases le_total 0 (r P) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [posM_univ, posM_univ, ← Finset.sum_add_distrib]; unfold tcL1
    refine Finset.sum_congr rfl fun P _ => ?_
    rcases le_total 0 (r P) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
/-- a pair with a tile density is a competitor in (E18) -/
theorem Cl_le_pcT {q ℓ σ J} {j : ℕ} {r : Dy j → ℝ} (h : FeasT ℓ J r) (hσ : σ = 1 ∨ σ = -1) {lam : ℝ≥0∞} (hs : lam = ⊤ → ∀ P, 0 ≤ σ * r P) : Cl q ℓ σ lam ≤ pc q ℓ lam J (tcL1 r) := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := tcSM r
  have hF : Feas ℓ J ν := ⟨h.1, fun f hf => by rw [h1 f hf.continuous]; exact h.2 f hf⟩
  unfold pc
  by_cases hl : lam = ⊤
  · rw [hl, Cl_top, if_pos rfl, add_zero]
    have hs := hs hl
    refine iInf_le_of_le J (iInf_le_of_le ν (iInf_le_of_le ⟨hF, fun h' => h3 fun P => by have := hs P; rwa [h', one_mul] at this, fun h' => h4 fun P => by have := hs P; rw [h'] at this; linarith⟩ le_rfl))
  · rw [Cl_fin _ _ _ hl, if_neg hl]
    refine iInf_le_of_le J (iInf_le_of_le ν (iInf_le_of_le hF ?_))
    unfold er; gcongr

/-! ## Continuity of the integrals (Lemma E.1(4)) -/
theorem mix_int {J p : V → V} (hJ : L2v Q J) (hp : L2v Q p) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) {F : V → ℝ} (hF : ∀ v w, |F v - F w| ≤ 4 * C * max (nE v) (nE w) * nE (v - w)) (x : V) :
    |F (J x + p x) - F (J x)| ≤ 4 * C * ((t * sq (J x) + t⁻¹ * sq (p x)) / 2 + sq (p x)) := by
  refine (hF _ _).trans ?_
  have e : J x + p x - J x = p x := by abel
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : max (nE (J x + p x)) (nE (J x)) ≤ nE (J x) + nE (p x) := max_le (nE_add _ _) (by linarith [nE_nn (p x)])
  have h2 := nE_nn (p x); have h3 := nE_nn (J x)
  have h4 : nE (J x) * nE (p x) ≤ (t * sq (J x) + t⁻¹ * sq (p x)) / 2 := by
    rw [← nE_sq, ← nE_sq]
    have h5 : 0 ≤ t⁻¹ * (t * nE (J x) - nE (p x)) ^ 2 := by positivity
    have h6 : t⁻¹ * (t * nE (J x) - nE (p x)) ^ 2 = t * nE (J x) ^ 2 - 2 * (nE (J x) * nE (p x)) + t⁻¹ * nE (p x) ^ 2 := by field_simp; ring
    linarith
  have h5 := nE_sq (p x)
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]
/-- error term -/
def errT (C t a b : ℝ) : ℝ := 4 * C * ((t * a + t⁻¹ * b) / 2 + b)
theorem mix_val {J p : V → V} (hJ : L2v Q J) (hp : L2v Q p) (C t : ℝ) :
    IntegrableOn (fun x => 4 * C * ((t * sq (J x) + t⁻¹ * sq (p x)) / 2 + sq (p x))) Q ∧ ∫ x in Q, 4 * C * ((t * sq (J x) + t⁻¹ * sq (p x)) / 2 + sq (p x)) = errT C t (en Q J) (en Q p) := by
  have i1 := hJ.isq.const_mul t; have i2 := hp.isq.const_mul t⁻¹
  have i3 := (i1.add i2).div_const 2
  refine ⟨(i3.add hp.isq).const_mul _, ?_⟩
  unfold errT
  have e1 : ∫ x in Q, (t * sq (J x) + t⁻¹ * sq (p x)) / 2 + sq (p x) = (∫ x in Q, (t * sq (J x) + t⁻¹ * sq (p x)) / 2) + ∫ x in Q, sq (p x) := integral_add i3 hp.isq
  have e2 : ∫ x in Q, (t * sq (J x) + t⁻¹ * sq (p x)) = (∫ x in Q, t * sq (J x)) + ∫ x in Q, t⁻¹ * sq (p x) := integral_add i1 i2
  rw [integral_const_mul, e1, integral_div, e2, integral_const_mul, integral_const_mul]; rfl
theorem cost_add {q cq Cq} (h : E1 q cq Cq) {J p : V → V} (hJ : L2v Q J) (hp : L2v Q p) {t : ℝ} (ht : 0 < t) :
    cost q (fun x => J x + p x) ≤ cost q J + er (errT (1 / (4 * cq)) t (en Q J) (en Q p)) := by
  have hE := E1_conj h
  have hC := hE.Cpos.le
  obtain ⟨i1, i2⟩ := mix_val hJ hp (1 / (4 * cq)) t
  have hnn : ∀ x, 0 ≤ 4 * (1 / (4 * cq)) * ((t * sq (J x) + t⁻¹ * sq (p x)) / 2 + sq (p x)) := fun x => by
    have := sq_nn (J x); have := sq_nn (p x); positivity
  rw [← i2, er, ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall hnn)]
  unfold cost
  have hm : Measurable fun x => ENNReal.ofReal (4 * (1 / (4 * cq)) * ((t * sq (J x) + t⁻¹ * sq (p x)) / 2 + sq (p x))) := by
    have := msq hJ.1; have := msq hp.1; fun_prop
  rw [← lintegral_add_right _ hm]
  refine lintegral_mono fun x => ?_
  have h1 := (abs_le.1 (mix_int hJ hp hC ht (lip_two hE) x)).2
  unfold er
  refine (ENNReal.ofReal_le_ofReal (show conj q (J x + p x) ≤ conj q (J x) + _ from by linarith)).trans ENNReal.ofReal_add_le
theorem q_int {q cq Cq} (h : E1 q cq Cq) {p : V → V} (hp : L2v Q p) : IntegrableOn (fun x => q (p x)) Q := by
  refine Integrable.mono' (hp.isq.const_mul Cq) (h.cont.measurable.comp hp.1).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have := h.lo (p x); have := h.hi (p x); have := mul_nonneg h.pos.le (sq_nn (p x))
  rw [Real.norm_of_nonneg (by linarith)]; exact h.hi _
theorem qint_add {q cq Cq} (h : E1 q cq Cq) {p r : V → V} (hp : L2v Q p) (hr : L2v Q r) {t : ℝ} (ht : 0 < t) :
    ∫ x in Q, q (p x + r x) ≤ (∫ x in Q, q (p x)) + errT Cq t (en Q p) (en Q r) := by
  obtain ⟨i1, i2⟩ := mix_val hp hr Cq t
  rw [← i2, ← integral_add (q_int h hp) i1]
  refine integral_mono (q_int h (hp.add hr)) ((q_int h hp).add i1) fun x => ?_
  have := (abs_le.1 (mix_int hp hr h.Cpos.le ht (lip_two h) x)).2
  simp only [Pi.add_apply]; linarith
/-- with `t = e` and `b ≤ (Ke)²` the error is `≤ C' e` for `e ≤ 1` -/
theorem errT_le {C e a b K : ℝ} (hC : 0 ≤ C) (he : 0 < e) (he1 : e ≤ 1) (hb : b ≤ (K * e) ^ 2) : errT C e a b ≤ 4 * C * (a / 2 + 2 * K ^ 2) * e := by
  unfold errT
  rw [mul_assoc (4 * C)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : e⁻¹ * b ≤ K ^ 2 * e := by
    rw [inv_mul_le_iff₀ he]; calc b ≤ (K * e) ^ 2 := hb
      _ = _ := by ring
  have h2 : b ≤ K ^ 2 * e := hb.trans (by have : (K * e) ^ 2 = K ^ 2 * (e * e) := by ring
                                          rw [this]; have : e * e ≤ e := by nlinarith
                                          gcongr)
  have h3 : 0 ≤ K ^ 2 * e := by positivity
  nlinarith

/-! ## Means and (E19) -/
section
variable (S : Sob)
include S
theorem const_W12 (c : ℝ) : W12 Q (fun _ => c) fun _ => 0 := by
  have h := S.smW (fun _ => c) contDiff_const
  have : grad (fun _ : V => c) = fun _ => 0 := by funext x i; simp [grad]
  rwa [this] at h
theorem shift {u p} (h : W12 Q u p) (c : ℝ) : W12 Q (fun x => u x + c) p := by
  have := h.add (const_W12 S c); simpa using this
theorem Hm.const {ℓ N} (h : Hm ℓ N) (c : ℝ) : ℓ (fun _ => c) = c * ℓ one := by
  have := h.smul c one _ (S.smW one smooth_one); simpa [one] using this
theorem Hm.shift {ℓ N u p} (h : Hm ℓ N) (hu : W12 Q u p) (c : ℝ) : ℓ (fun x => u x + c) = ℓ u + c * ℓ one := by
  rw [← h.const S c]; exact h.add u p _ _ hu (const_W12 S c)
/-- (E19): `ℓ(ψ) ≤ C_P N‖∇ψ‖ + m ψ̄` -/
theorem E19_bd {ℓ N u p} (h : Hm ℓ N) (hu : W12 Q u p) : ℓ u ≤ CP * N * Real.sqrt (en Q p) + (∫ x in Q, u x) * ℓ one := by
  set c := ∫ x in Q, u x with hc
  have hv := shift S hu (-c)
  have hui : IntegrableOn u Q := by
    refine Integrable.mono' (hu.fn.isq.add (integrableOn_const (C := (1:ℝ)) volQ_lt.ne)) hu.fn.1.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]; constructor <;> nlinarith [sq_nonneg (u x - 1), sq_nonneg (u x + 1)]
  have h0 : ∫ x in Q, u x + -c = 0 := by
    rw [integral_add hui (integrableOn_const volQ_lt.ne), setIntegral_const, ← hc]
    have : volume.real Q = 1 := by
      have : Q = Set.univ.pi fun _ : Fin 3 => Set.Ioo (0:ℝ) 1 := by ext x; simp [Q, Set.mem_pi]
      rw [this, Measure.real, volume_pi_pi]; simp
    rw [this]; simp
  have hpo := S.poin _ _ hv h0
  have h2 := h.bd _ _ hv
  have h3 : h1 (fun x => u x + -c) p ≤ CP * Real.sqrt (en Q p) := by
    unfold h1 CP; rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h4 := h.shift S hu (-c)
  have h5 := (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_left h3 h.nn))
  rw [h4] at h5; linarith
omit S in
theorem mean_sgn {ℓ : (V → ℝ) → ℝ} {σ lam ψ p} (hσ : SgnOk σ (ℓ one)) (h : Kl σ lam ψ p) : (∫ x in Q, ψ x) * ℓ one ≤ 0 := by
  have h1 : σ * ∫ x in Q, ψ x ≤ 0 := by
    rw [← integral_const_mul]; exact integral_nonpos_of_ae (h.2.mono fun x hx => hx.1)
  have h2 : ℓ one = σ * |ℓ one| := by rw [← hσ.2]; rcases hσ.1 with h | h <;> rw [h] <;> ring
  rw [h2]; nlinarith [abs_nonneg (ℓ one)]
theorem qint_lo {q cq Cq} (h : E1 q cq Cq) {p : V → V} (hp : L2v Q p) : cq * en Q p ≤ ∫ x in Q, q (p x) := by
  unfold en; rw [← integral_const_mul]; exact integral_mono (hp.isq.const_mul _) (q_int h hp) fun x => h.lo _
/-- `𝒥(ψ) ≤ C_P N x - c_q x²` on `K_λ` -/
theorem Jo_le {q cq Cq ℓ N σ} (lam : ℝ≥0∞) {ψ p} (hd : Dat q cq Cq ℓ N σ) (h : W12 Q ψ p) (hm : (∫ x in Q, ψ x) * ℓ one ≤ 0) :
    Jo q ℓ ψ p ≤ CP * N * Real.sqrt (en Q p) - cq * Real.sqrt (en Q p) ^ 2 := by
  have h1 := E19_bd S hd.2.1 h; have h2 := qint_lo S hd.1 h.gr
  have := lam
  unfold Jo; rw [Real.sq_sqrt (en_nn _ _)]; linarith
theorem Jo_zero {q cq Cq ℓ N σ} (hd : Dat q cq Cq ℓ N σ) : Jo q ℓ (fun _ => 0) (fun _ => 0) = 0 := by
  have h1 := hd.2.1.const S 0
  unfold Jo; simp only [hd.1.F0]; rw [h1]; simp
theorem zero_Kl (σ : ℝ) (lam : ℝ≥0∞) : Kl σ lam (fun _ => 0) fun _ => 0 :=
  ⟨const_W12 S 0, Eventually.of_forall fun x => ⟨by simp, fun _ => by have := ENNReal.toReal_nonneg (a := lam); linarith⟩⟩

/-! ## Correction by E.11 and E.14 -/
/-- a bound on smooth functions is a bound -/
theorem Hm.lower {ℓ N e} (h : Hm ℓ N) (he : 0 ≤ e) (hb : ∀ f, Smooth f → |ℓ f| ≤ e * h1 f (grad f)) : Hm ℓ e := by
  refine ⟨he, h.add, h.smul, fun u p hu => ?_, h.tr⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hN := h.nn
  obtain ⟨f, hf, hf'⟩ := S.dens u p hu (δ / (e + N + 1)) (by positivity)
  have hs := (S.smW f hf).sub hu
  have t := h1_tri hs hu
  have e1 : h1 (fun x => f x - u x + u x) (fun x => grad f x - p x + p x) = h1 f (grad f) := h1_congr (fun x _ => by ring) (Eventually.of_forall fun x => by abel)
  rw [e1] at t
  have h2 := h.sub' (S.smW f hf) hu
  have h3 := h.bd _ _ hs
  rw [h2] at h3
  have h4 := (hb f hf).trans (mul_le_mul_of_nonneg_left t he)
  have h5 : (e + N) * (δ / (e + N + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have h6 := mul_le_mul_of_nonneg_left hf'.le he
  have h7 := mul_le_mul_of_nonneg_left hf'.le hN
  have e2 : ℓ u = ℓ f - (ℓ f - ℓ u) := by ring
  rw [e2]; refine (abs_sub _ _).trans ?_
  nlinarith
/-- E.14 and E.11 together: `ζ = ζ_k + ∇w_k·n` -/
theorem corr (h11 : E_11) (h14 : E_14) {ζ N} (h : Hm ζ N) {e : ℝ} (he : 0 < e) : ∃ (j : ℕ) (r : Dy j → ℝ) (p : V → V), L2v Q p ∧
    (∀ f, Smooth f → ip Q p (grad f) = ζ f - tcInt r f) ∧ en Q p ≤ (CP * e) ^ 2 ∧ tcInt r one = ζ one ∧
    ∀ ν : SM, (∀ f, Smooth f → ζ f = ν.int f) → tcL1 r ≤ ν.tv ∧ (ν.n = 0 → ∀ P, 0 ≤ r P) ∧ (ν.p = 0 → ∀ P, r P ≤ 0) := by
  obtain ⟨j, r, h1', h2, h3⟩ := h14 ζ N h e he
  obtain ⟨τ, Nτ, hτ, hτf⟩ := S.trace j r
  have hd : Hm (fun u => ζ u + -1 * τ u) (N + |(-1:ℝ)| * Nτ) := h.plus (hτ.cmul (-1))
  have he' : Hm (fun u => ζ u + -1 * τ u) e := hd.lower S he.le fun f hf => by
    have := h1' f hf; rw [hτf f hf]; rwa [show ζ f + -1 * tcInt r f = ζ f - tcInt r f by ring]
  obtain ⟨w, p, hw, hp, hb, _⟩ := h11 _ e he' (by simp only [hτf one smooth_one, h2]; ring)
  refine ⟨j, r, p, hw.gr, fun f hf => by rw [hp f _ (S.smW f hf), hτf f hf]; ring, ?_, h2, h3⟩
  rw [← Real.sq_sqrt (en_nn Q p)]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
theorem zero_L2 : L2v Q fun _ => 0 := (const_W12 S 0).gr
/-- **E.15(7)** from E.15(2), E.11, E.14 -/
theorem E_15_7_of (h11 : E_11) (h14 : E_14) (h2 : E_15_2) : E_15_7 := by
  intro q cq Cq ℓ N σ hd ε hε
  have hE := hd.1; have hcq := hE.pos
  -- choice of `e`
  have choice : ∀ a : ℝ, 0 ≤ a → ∃ e > 0, ∀ b, b ≤ (CP * e) ^ 2 → errT (1 / (4 * cq)) e a b ≤ ε := by
    intro a ha
    set B := 4 * (1 / (4 * cq)) * (a / 2 + 2 * CP ^ 2) with hB
    have hB0 : 0 ≤ B := by positivity
    refine ⟨min 1 (ε / (B + 1)), by positivity, fun b hb => (errT_le (by positivity) (by positivity) (min_le_left _ _) hb).trans ?_⟩
    calc B * min 1 (ε / (B + 1)) ≤ B * (ε / (B + 1)) := by gcongr; exact min_le_right _ _
      _ ≤ (B + 1) * (ε / (B + 1)) := by gcongr; linarith
      _ = ε := by field_simp
  constructor
  · intro lam hl
    obtain ⟨J, ν, hF, hs, hc⟩ := h2 q cq Cq ℓ N σ hd lam hl
    have hdiv : DivFree Q J := fun η hη => by
      have h3 := hF.2 η hη.1
      have h4 : ν.int η = 0 := by
        have z : ∀ x ∈ bdry, η x = 0 := fun x hx => by
          by_contra hc
          have h5 := hη.2.2 (subset_tsupport _ hc)
          obtain ⟨i, hi | hi⟩ := hx.2
          · have := (h5 i).1; linarith
          · have := (h5 i).2; linarith
        have z' : ∀ μ : Measure V, μ bdryᶜ = 0 → ∫ x, η x ∂μ = 0 := fun μ hμ => integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.1 hμ).mono fun x hx => z x (not_not.1 hx))
        unfold SM.int; rw [z' _ ν.sp, z' _ ν.sn, sub_zero]
      rw [h4, add_zero, hd.2.1.tr η hη] at h3; exact h3
    set ζ : (V → ℝ) → ℝ := fun u => ℓ u + -1 * ip Q J (gr u) with hζ
    have hζH : Hm ζ _ := hd.2.1.plus ((HmOf S hF.1 hdiv).cmul (-1))
    have hζf : ∀ f, Smooth f → ζ f = ℓ f - ip Q J (grad f) := fun f hf => by simp only [hζ, ip_gr S (S.smW f hf)]; ring
    obtain ⟨e, he, hch⟩ := choice (en Q J) (en_nn _ _)
    obtain ⟨j, r, p, hp, hpf, hpe, hr1, hν⟩ := corr S h11 h14 hζH he
    obtain ⟨n1, n2, n3⟩ := hν ν fun f hf => by rw [hζf f hf, ← hF.2 f hf]; ring
    refine ⟨fun x => J x + p x, j, r, ⟨hF.1.add hp, fun f hf => ?_⟩, ?_, fun hl => ?_, ?_⟩
    · rw [ip_comm, ip_add (L2v_cont (grad_cont' hf)) hF.1 hp, ip_comm Q _ J, ip_comm Q _ p, hpf f hf, hζf f hf]; ring
    · rw [hr1, hζf one smooth_one, ip_grad_one, sub_zero]
    · have hs := hs hl
      rcases hd.2.2.1 with h' | h'
      · intro P; rw [h', one_mul]; exact n2 (hs.1 h') P
      · intro P; rw [h']; have := n3 (hs.2 h') P; linarith
    · rw [← hc]
      have h5 := (cost_add hE hF.1 hp he).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hch _ hpe)))
      unfold pc
      refine (add_le_add h5 le_rfl).trans ?_
      rw [add_right_comm]
      refine add_le_add (add_le_add le_rfl ?_) le_rfl
      split_ifs
      · exact le_rfl
      · unfold er; gcongr
  · obtain ⟨e, he, hch⟩ := choice 0 le_rfl
    obtain ⟨j, r, p, hp, hpf, hpe, hr1, _⟩ := corr S h11 h14 hd.2.1 he
    refine ⟨p, j, r, ⟨hp, fun f hf => by rw [hpf f hf]; ring⟩, hr1, ?_⟩
    have h5 := cost_add hE (zero_L2 S) hp he
    have z0 : conj q 0 = 0 := by
      have h1 := conj_lo hE 0; have h2 := conj_hi hE 0
      rw [sq_zero', zero_div] at h1 h2; exact le_antisymm h2 h1
    have z1 : cost q (fun _ => 0) = 0 := by unfold cost; simp only [z0]; simp [er]
    have z2 : en Q (fun _ => (0:V)) = 0 := by unfold en; simp [sq_zero']
    simp only [zero_add, z1, z2] at h5
    exact h5.trans (ENNReal.ofReal_le_ofReal (hch _ hpe))
omit S in
/-- **E.15(6)** from E.15(7) -/
theorem E_15_6_of (h7 : E_15_7) : E_15_6 := by
  intro q cq Cq ℓ N σ hd
  have key : ∀ ε > 0, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ lam, lam ≠ ⊤ → Cl q ℓ σ lam ≤ er ε + lam * B := fun ε hε => by
    obtain ⟨J, j, r, hF, _, hc⟩ := (h7 q cq Cq ℓ N σ hd ε hε).2
    refine ⟨er (tcL1 r - |ℓ one|), ENNReal.ofReal_ne_top, fun lam hl => (Cl_le_pcT hF hd.2.2.1 fun h => absurd h hl).trans ?_⟩
    unfold pc; rw [if_neg hl]; exact add_le_add hc le_rfl
  constructor
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (zero_le _)
    by_cases hε' : ε = ⊤
    · rw [hε', add_top]; exact le_top
    · obtain ⟨B, _, h⟩ := key ε.toReal (ENNReal.toReal_pos hε.ne' hε')
      have := h 0 ENNReal.zero_ne_top
      rw [zero_mul, add_zero, er, ENNReal.ofReal_toReal hε'] at this; rwa [zero_add]
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    set ε₁ : ℝ≥0∞ := min ε 1 with hε₁
    have h1 : ε₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have h0 : 0 < ε₁ := lt_min hε one_pos
    obtain ⟨B, hB, h⟩ := key (ε₁ / 2).toReal (ENNReal.toReal_pos (ENNReal.half_pos h0.ne').ne' (ENNReal.div_ne_top h1 two_ne_zero))
    have t1 : Tendsto (fun lam : ℝ≥0∞ => lam * B) (𝓝[>] 0) (𝓝 (0 * B)) := (ENNReal.Tendsto.mul_const tendsto_id (Or.inr hB)).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at t1
    have t2 : ∀ᶠ lam : ℝ≥0∞ in 𝓝[>] 0, lam < ⊤ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ENNReal.zero_lt_top)
    filter_upwards [ENNReal.tendsto_nhds_zero.1 t1 _ (ENNReal.half_pos h0.ne'), t2] with lam h2 h3
    refine (h lam h3.ne).trans ?_
    rw [er, ENNReal.ofReal_toReal (ENNReal.div_ne_top h1 two_ne_zero)]
    refine (add_le_add le_rfl h2).trans ?_
    rw [ENNReal.add_halves]; exact min_le_left _ _

/-! ## Items 1 and 4 -/
/-- the pair `(∇w, (m/6)dA)`: finite cost for all `λ` -/
theorem Cl_fin_top (h11 : E_11) {q cq Cq ℓ N σ} (hd : Dat q cq Cq ℓ N σ) : Cl q ℓ σ ⊤ < ⊤ := by
  obtain ⟨τ, Nτ, hτ, hτf⟩ := S.trace 0 fun _ => ℓ one / 6
  have h1' : tcInt (j := 0) (fun _ => ℓ one / 6) one = ℓ one := by
    unfold tcInt
    have : ∀ P : Dy 0, tint one P = 1 := fun P => by have := tme_one P; unfold tme at this; simpa using this
    simp only [this]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Dy]; simp; field_simp
  have hH : Hm (fun u => ℓ u + -1 * τ u) _ := hd.2.1.plus (hτ.cmul (-1))
  obtain ⟨w, p, hw, hp, _, _⟩ := h11 _ _ hH (by simp only [hτf one smooth_one, h1']; ring)
  have hF : FeasT ℓ p (j := 0) fun _ => ℓ one / 6 := ⟨hw.gr, fun f hf => by rw [hp f _ (S.smW f hf), hτf f hf]; ring⟩
  refine (Cl_le_pcT hF hd.2.2.1 fun _ P => ?_).trans_lt ?_
  · have := hd.2.2.2; have := abs_nonneg (ℓ one)
    rw [mul_div_assoc']; linarith
  · unfold pc; rw [if_pos rfl, add_zero]
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (conj_hi hd.1 (p x))) ?_
    have i := hw.gr.isq.div_const (4 * cq)
    have hcq := hd.1.pos
    have := i.2; rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => div_nonneg (sq_nn _) (by positivity))] at this
/-- **E.15(1)** from E.15(3) and E.11 -/
theorem E_15_1_of (h11 : E_11) (h3 : E_15_3) : E_15_1 := by
  intro q cq Cq ℓ N σ hd
  refine ⟨fun lam => (Cl_mono_all hd.2.2 le_top).trans ?_, fun lam lam' h => Cl_mono_all hd.2.2 h⟩
  have hcq := hd.1.pos
  have h1' : (Cl q ℓ σ ⊤).toReal ≤ CP ^ 2 * N ^ 2 / (4 * cq) := by
    refine (h3 q cq Cq ℓ N σ hd ⊤ ENNReal.top_ne_zero).1.2 ?_
    rintro y ⟨ψ, p, hK, rfl⟩
    refine (Jo_le S ⊤ hd hK.1 (mean_sgn hd.2.2 hK)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (CP * N - 2 * cq * Real.sqrt (en Q p))]
  rw [← ENNReal.ofReal_toReal (Cl_fin_top S h11 hd).ne]; exact ENNReal.ofReal_le_ofReal h1'
theorem E_15_4_c {q cq Cq ℓ N σ} (hd : Dat q cq Cq ℓ N σ) (h0 : ℓ one = 0) {y : ℝ} (hy : ∀ ψ p, Kl σ ⊤ ψ p → Jo q ℓ ψ p ≤ y) {ψ p} (hψ : W12 Q ψ p) : Jo q ℓ ψ p ≤ y := by
  have hN := hd.2.1.nn; have hE := hd.1; have hCq := hE.Cpos
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set B := 4 * Cq * (en Q p / 2 + 2 * 1 ^ 2) + N with hB
  have hB0 : 0 ≤ B := by have := en_nn Q p; positivity
  set e := min 1 (δ / (B + 1)) with he
  have he0 : 0 < e := by positivity
  obtain ⟨f, hf, hf'⟩ := S.dens ψ p hψ e he0
  have hs := (S.smW f hf).sub hψ
  -- `f` smooth: shift into `K_∞`
  have hsm : Jo q ℓ f (grad f) ≤ y := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:V)) (b := 1)).exists_bound_of_continuousOn hf.continuous.continuousOn
    have hK : Kl σ ⊤ (fun x => f x + -σ * M) (grad f) := by
      refine ⟨shift S (S.smW f hf) _, ?_⟩
      filter_upwards [ae_restrict_mem meas_Q] with x hx
      refine ⟨?_, fun h => absurd rfl h⟩
      have h1' := abs_le.1 (hM x (Q_Icc hx))
      rcases hd.2.2.1 with h | h <;> rw [h] <;> nlinarith [h1'.1, h1'.2]
    have h2 := hy _ _ hK
    unfold Jo at h2 ⊢; rw [hd.2.1.shift S (S.smW f hf), h0, mul_zero, add_zero] at h2; exact h2
  have h3 := hd.2.1.bd _ _ hs
  rw [hd.2.1.sub' (S.smW f hf) hψ] at h3
  have h4 : en Q (fun x => grad f x - p x) ≤ (1 * e) ^ 2 := by
    rw [← Real.sq_sqrt (en_nn Q fun x => grad f x - p x), one_mul]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((en_le_h1 _ _).trans hf'.le) 2
  have h5 := qint_add hE hψ.gr hs.gr he0
  have e1 : ∀ x, p x + (grad f x - p x) = grad f x := fun x => by abel
  simp only [e1] at h5
  have h6 := errT_le (a := en Q p) hCq.le he0 (min_le_left _ _) h4
  have h7 : B * e ≤ δ := by
    calc _ ≤ B * (δ / (B + 1)) := by gcongr; exact min_le_right _ _
      _ ≤ (B + 1) * (δ / (B + 1)) := by gcongr; linarith
      _ = δ := by field_simp
  have h8 := h3.trans (mul_le_mul_of_nonneg_left hf'.le hN)
  have h9 := (abs_le.1 h8).1
  unfold Jo at hsm ⊢
  rw [hB, add_mul] at h7
  linarith
/-- existence of a dual maximiser: weak compactness, not proved here -/
def DualEx : Prop := ∀ q cq Cq ℓ N σ, Dat q cq Cq ℓ N σ → ∀ lam, lam ≠ 0 → ∃ ψ p, DualMax q ℓ σ lam ψ p
/-- **E.15(4)** from E.15(3) and existence -/
theorem E_15_4_of (h3 : E_15_3) (hex : DualEx) : E_15_4 := by
  intro q cq Cq ℓ N σ hd lam hl
  have hcq := hd.1.pos
  have hub := h3 q cq Cq ℓ N σ hd lam hl
  have grad_bd : ∀ ψ p, W12 Q ψ p → (∫ x in Q, ψ x) * ℓ one ≤ 0 → 0 ≤ Jo q ℓ ψ p → Real.sqrt (en Q p) ≤ CP * N / cq := fun ψ p h hm h0 => by
    have h1' := h0.trans (Jo_le S lam hd h hm)
    have hx := Real.sqrt_nonneg (en Q p)
    rw [le_div_iff₀ hcq]
    rcases hx.eq_or_lt with h' | h'
    · rw [← h', zero_mul]; have := hd.2.1.nn; have : 0 < CP := Real.sqrt_pos.2 (by positivity)
      positivity
    · by_contra hc
      have : CP * N * Real.sqrt (en Q p) < Real.sqrt (en Q p) * cq * Real.sqrt (en Q p) := by
        have := not_le.1 hc; gcongr
      nlinarith
  refine ⟨hex q cq Cq ℓ N σ hd lam hl, fun ψ p h => ?_, fun hl' h0 y hy ψ p hψ => E_15_4_c S hd h0 (by rw [← hl']; exact hy) hψ⟩
  have z := Jo_zero S hd
  rcases h with ⟨hW, _, hK, hmax⟩ | ⟨hW, ⟨h1', h2⟩, hmax⟩
  · refine ⟨le_antisymm (hub.1.1 ⟨ψ, p, hK, rfl⟩) (hub.1.2 ?_), grad_bd ψ p hW (mean_sgn hd.2.2 hK) (by rw [← z]; exact hmax _ _ (zero_Kl S σ lam))⟩
    rintro y ⟨φ, r, hφ, rfl⟩; exact hmax φ r hφ
  · refine ⟨le_antisymm (E_15_4_c S hd h2 (fun φ r hφ => hub.1.1 ⟨φ, r, by rw [h1']; exact hφ, rfl⟩) hW) (hub.1.2 ?_), grad_bd ψ p hW (by rw [h2, mul_zero]) (by rw [← z]; exact hmax _ _ (const_W12 S 0))⟩
    rintro y ⟨φ, r, hφ, rfl⟩; exact hmax φ r hφ.1
/-- **Theorem E.15** from strong duality, attainment, existence of maximisers, E.11, E.14 -/
theorem E_15_of (h11 : E_11) (h14 : E_14) (h2 : E_15_2) (h3 : E_15_3) (hex : DualEx) : E_15 :=
  ⟨E_15_1_of S h11 h3, h2, h3, E_15_4_of S h3 hex, E_15_5_of_2 h2, E_15_6_of (E_15_7_of S h11 h14 h2), E_15_7_of S h11 h14 h2⟩
end
#print axioms Cl_mono_all
#print axioms E_15_of
end FHE
