/-
FH.HX_WI: Theorem E.15(2),(3), part 2: strong duality with attainment, by the algebraic Hahn-Banach theorem on `L² × C × C` and the Riesz-Markov theorem.
**`FHE.E_15_3`** and **`FHE.E_15_2`** outright. No axioms, no `sorry`.
-/
import FH.HX_WH
import FH.HX_WM.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.ContinuousMap.Algebra
open MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff CompactlySupported
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE

/-! ## positive functionals of the boundary values are measures on `∂Q` -/
theorem rmk (P : C(V, ℝ) →ₗ[ℝ] ℝ) (hP : ∀ g : C(V, ℝ), (∀ x ∈ bdry, 0 ≤ g x) → 0 ≤ P g) : ∃ μ : Measure V, IsFiniteMeasure μ ∧ μ bdryᶜ = 0 ∧ ∀ g : C(V, ℝ), ∫ x, g x ∂μ = P g := by
  have P0 : ∀ g : C(V, ℝ), (∀ x ∈ bdry, g x = 0) → P g = 0 := fun g hg => by
    have a := hP g fun x hx => (hg x hx).ge
    have b := hP (-g) fun x hx => by simp [hg x hx]
    rw [map_neg] at b; linarith
  let L₀ : C_c(V, ℝ) →ₗ[ℝ] ℝ := { toFun := fun f => P f.toContinuousMap, map_add' := fun f g => P.map_add _ _, map_smul' := fun c f => P.map_smul _ _ }
  let L : C_c(V, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ L₀ fun f hf => hP _ fun x _ => hf x
  let μ := RealRMK.rieszMeasure L
  have hμ : ∀ f : C_c(V, ℝ), ∫ x, f x ∂μ = P f.toContinuousMap := fun f => RealRMK.integral_rieszMeasure L f
  haveI : μ.Regular := by show (Content.measure _).Regular; infer_instance
  -- cut-offs
  let χ : ℕ → ContDiffBump (0 : V) := fun n => ⟨n + 1, n + 2, by positivity, by linarith⟩
  let cut : ℕ → C(V, ℝ) → C_c(V, ℝ) := fun n g => ⟨⟨fun x => g x * χ n x, g.continuous.mul (χ n).continuous⟩, (χ n).hasCompactSupport.mul_left⟩
  have supp : μ bdryᶜ = 0 := by
    let d : C(V, ℝ) := ⟨fun x => Metric.infDist x bdry, Metric.continuous_infDist_pt _⟩
    have z : ∀ n, μ {x | cut n d x ≠ 0} = 0 := fun n => by
      have i0 : ∫ x, cut n d x ∂μ = 0 := by
        rw [hμ]; refine P0 _ fun x hx => ?_
        show Metric.infDist x bdry * _ = 0
        rw [Metric.infDist_zero_of_mem hx, zero_mul]
      have ii : Integrable (cut n d) μ := (cut n d).continuous.integrable_of_hasCompactSupport (cut n d).hasCompactSupport
      have := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg Metric.infDist_nonneg (χ n).nonneg) ii).1 i0
      exact this
    refine measure_mono_null (t := ⋃ n, {x | cut n d x ≠ 0}) (fun x hx => ?_) (measure_iUnion_null z)
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    have h1 : 0 < Metric.infDist x bdry := (bdry_cpt.isClosed.notMem_iff_infDist_pos ⟨0, zero_bdry⟩).1 hx
    have h2 : χ n x = 1 := (χ n).one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; show ‖x‖ ≤ (n:ℝ) + 1; linarith)
    show Metric.infDist x bdry * χ n x ≠ 0
    rw [h2, mul_one]; exact h1.ne'
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.union_compl_self bdry]
    exact (measure_union_le _ _).trans_lt (by rw [supp, add_zero]; exact bdry_cpt.measure_lt_top)⟩
  refine ⟨μ, fin, supp, fun g => ?_⟩
  have c1 : ∀ x ∈ bdry, χ 0 x = 1 := fun x hx => (χ 0).one_of_mem_closedBall (by
    have := bdry_cl hx; rw [clQ] at this
    rw [mem_closedBall_zero_iff]; refine (pi_norm_le_iff_of_nonneg (by show (0:ℝ) ≤ ((0:ℕ):ℝ) + 1; norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]; have a := this.1 i; have b := this.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at a b
    show -(((0:ℕ):ℝ) + 1) ≤ _ ∧ _ ≤ ((0:ℕ):ℝ) + 1
    push_cast; constructor <;> linarith)
  have e1 : ∫ x, g x ∂μ = ∫ x, cut 0 g x ∂μ := integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 supp).mono fun x hx => by
    show g x = g x * χ 0 x; rw [c1 x (not_not.1 hx), mul_one])
  have e2 := P0 (g - (cut 0 g).toContinuousMap) fun x hx => by show g x - g x * χ 0 x = 0; rw [c1 x hx]; ring
  rw [map_sub, sub_eq_zero] at e2
  rw [e1, hμ, e2]

/-! ## the energy of `J` from its pairings -/
theorem cost_le {q : V → ℝ} {cq Cq : ℝ} (hq : E1 q cq Cq) {J : V → V} (hJ : L2v Q J) {B : ℝ} (h : ∀ p, L2v Q p → ip Q J p - ∫ x in Q, q (p x) ≤ B) : cost q J ≤ er B := by
  classical
  let z : ℕ → V := fun n => Nat.casesOn n 0 (TopologicalSpace.denseSeq V)
  let v : V → V → ℝ := fun x w => dot (J x) w - q w
  let pn : ℕ → V → V := fun n => Nat.rec (fun _ => 0) (fun n p x => if v x (p x) < v x (z (n + 1)) then z (n + 1) else p x) n
  have ps : ∀ n x, pn (n + 1) x = if v x (pn n x) < v x (z (n + 1)) then z (n + 1) else pn n x := fun _ _ => rfl
  have vm : ∀ {p : V → V}, Measurable p → Measurable fun x => v x (p x) := fun hp => (mdot hJ.1 hp).sub (hq.cont.measurable.comp hp)
  have pm : ∀ n, Measurable (pn n) ∧ ∃ M, ∀ x, nE (pn n x) ≤ M := fun n => by
    induction n with
    | zero => exact ⟨measurable_const, 0, fun x => nE_zero.le⟩
    | succ n ih =>
      obtain ⟨m, M, hM⟩ := ih
      refine ⟨Measurable.ite (measurableSet_lt (vm m) (vm measurable_const)) measurable_const m, max M (nE (z (n + 1))), fun x => ?_⟩
      rw [ps]; split_ifs
      · exact le_max_right _ _
      · exact (hM x).trans (le_max_left _ _)
  have pL : ∀ n, L2v Q (pn n) := fun n => Bdd.L2 (pm n)
  have mono : ∀ x n, v x (pn n x) ≤ v x (pn (n + 1) x) ∧ v x (z (n + 1)) ≤ v x (pn (n + 1) x) := fun x n => by
    rw [ps]; split_ifs with h
    · exact ⟨h.le, le_rfl⟩
    · exact ⟨le_rfl, not_lt.1 h⟩
  have p0 : ∀ x, v x (pn 0 x) = 0 := fun x => by show dot (J x) 0 - q 0 = 0; rw [dot_zero, hq.F0, sub_zero]
  have mon : ∀ x, Monotone fun n => v x (pn n x) := fun x => monotone_nat_of_le_succ fun n => (mono x n).1
  have nn : ∀ x n, 0 ≤ v x (pn n x) := fun x n => by rw [← p0 x]; exact mon x (Nat.zero_le n)
  have ge : ∀ x n, v x (z n) ≤ v x (pn n x) := fun x n => by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (mono x n).2
  have sup : ∀ x, er (conj q (J x)) ≤ ⨆ n, er (v x (pn n x)) := fun x => by
    refine le_of_forall_lt fun c hc => ?_
    have cf : c ≠ ⊤ := (hc.trans ENNReal.ofReal_lt_top).ne
    have hc' : c.toReal < conj q (J x) := by rwa [er, ENNReal.lt_ofReal_iff_toReal_lt cf] at hc
    obtain ⟨w, hw⟩ := exists_lt_of_lt_ciSup hc'
    have cv : Continuous (v x) := (by unfold dot; fun_prop : Continuous fun w => dot (J x) w).sub hq.cont
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq V).exists_mem_open (isOpen_lt continuous_const cv) ⟨w, hw⟩
    refine lt_of_lt_of_le ?_ (le_iSup _ (n + 1))
    rw [er, ENNReal.lt_ofReal_iff_toReal_lt cf]
    exact lt_of_lt_of_le hn (ge x (n + 1))
  have ival : ∀ n, IntegrableOn (fun x => v x (pn n x)) Q := fun n => (hJ.dot (pL n)).sub (q_int hq (pL n))
  calc cost q J ≤ ∫⁻ x in Q, ⨆ n, er (v x (pn n x)) := lintegral_mono fun x => sup x
    _ = ⨆ n, ∫⁻ x in Q, er (v x (pn n x)) := lintegral_iSup (fun n => ENNReal.measurable_ofReal.comp (vm (pm n).1)) fun a b hab x => ENNReal.ofReal_le_ofReal (mon x hab)
    _ ≤ er B := iSup_le fun n => by
        unfold er; rw [← ofReal_integral_eq_lintegral_ofReal (ival n) (Eventually.of_forall fun x => nn x n)]
        refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (h _ (pL n)))
        exact integral_sub (hJ.dot (pL n)) (q_int hq (pL n))

/-! ## the Hahn-Banach step -/
def Lq : Submodule ℝ (V → V) where
  carrier := {p | L2v Q p}
  add_mem' := fun h h' => h.add h'
  zero_mem' := W12_one.gr
  smul_mem' := fun c _ h => h.smul c
abbrev Ev := Lq × C(V, ℝ) × C(V, ℝ)
section
variable {q : V → ℝ} {cq Cq : ℝ} {ℓ : (V → ℝ) → ℝ} {N σ : ℝ} {lam : ℝ≥0∞} {D : ℝ}
def ad (lam : ℝ≥0∞) (e : Ev) (t s : ℝ) : Prop := 0 < t ∧ (∀ x ∈ bdry, e.2.1 x ≤ s) ∧ (lam ≠ ⊤ → ∀ x ∈ bdry, e.2.2 x ≤ -s + 2 * lam.toReal * t)
def va (q : V → ℝ) (D m : ℝ) (e : Ev) (t s : ℝ) : ℝ := t * D + t * (∫ x in Q, q (t⁻¹ • (e.1 : V → V) x)) + |m| * s
def NN (q : V → ℝ) (D m : ℝ) (lam : ℝ≥0∞) (e : Ev) : ℝ := sInf {y | ∃ t s, ad lam e t s ∧ y = va q D m e t s}
lemma va_ge (hq : E1 q cq Cq) (hD0 : 0 ≤ D) (m : ℝ) {e : Ev} {t s : ℝ} (h : ad lam e t s) : |m| * e.2.1 0 ≤ va q D m e t s := by
  have a := h.2.1 0 zero_bdry
  have b : 0 ≤ ∫ x in Q, q (t⁻¹ • (e.1 : V → V) x) := integral_nonneg fun x => (mul_nonneg hq.pos.le (sq_nn _)).trans (hq.lo _)
  have c := h.1
  unfold va
  have := mul_le_mul_of_nonneg_left a (abs_nonneg m)
  have : 0 ≤ t * D + t * (∫ x in Q, q (t⁻¹ • (e.1 : V → V) x)) := by positivity
  linarith
lemma NN_bdd (hq : E1 q cq Cq) (hD0 : 0 ≤ D) (m : ℝ) (e : Ev) : BddBelow {y | ∃ t s, ad lam e t s ∧ y = va q D m e t s} := ⟨|m| * e.2.1 0, by rintro _ ⟨t, s, h, rfl⟩; exact va_ge hq hD0 m h⟩
lemma NN_le (hq : E1 q cq Cq) (hD0 : 0 ≤ D) (m : ℝ) {e : Ev} {t s : ℝ} (h : ad lam e t s) : NN q D m lam e ≤ va q D m e t s := csInf_le (NN_bdd hq hD0 m e) ⟨t, s, h, rfl⟩
lemma NN_ne (hl : lam ≠ 0) (m : ℝ) (e : Ev) : {y | ∃ t s, ad lam e t s ∧ y = va q D m e t s}.Nonempty := by
  obtain ⟨M, hM⟩ := bdry_cpt.exists_bound_of_continuousOn e.2.1.continuous.continuousOn
  obtain ⟨M', hM'⟩ := bdry_cpt.exists_bound_of_continuousOn e.2.2.continuous.continuousOn
  by_cases h : lam = ⊤
  · exact ⟨_, 1, M, ⟨one_pos, fun x hx => (le_abs_self _).trans (hM x hx), fun h' => absurd h h'⟩, rfl⟩
  · have l0 := ENNReal.toReal_pos hl h
    have m0 := (norm_nonneg _).trans (hM 0 zero_bdry); have m0' := (norm_nonneg _).trans (hM' 0 zero_bdry)
    refine ⟨_, (M + M' + 1) / (2 * lam.toReal), M, ⟨by positivity, fun x hx => (le_abs_self _).trans (hM x hx), fun _ x hx => ?_⟩, rfl⟩
    have := (le_abs_self _).trans (hM' x hx)
    rw [show 2 * lam.toReal * ((M + M' + 1) / (2 * lam.toReal)) = M + M' + 1 by field_simp]; linarith
lemma NN_hom1 (hq : E1 q cq Cq) (hD0 : 0 ≤ D) (hl : lam ≠ 0) (m : ℝ) {c : ℝ} (hc : 0 < c) (e : Ev) : NN q D m lam (c • e) ≤ c * NN q D m lam e := by
  rw [← div_le_iff₀' hc]
  refine le_csInf (NN_ne hl m e) ?_
  rintro _ ⟨t, s, h, rfl⟩
  rw [div_le_iff₀' hc]
  refine (NN_le hq hD0 m (t := c * t) (s := c * s) ⟨mul_pos hc h.1, fun x hx => ?_, fun h' x hx => ?_⟩).trans (le_of_eq ?_)
  · show c * e.2.1 x ≤ _; exact mul_le_mul_of_nonneg_left (h.2.1 x hx) hc.le
  · show c * e.2.2 x ≤ _; have := mul_le_mul_of_nonneg_left (h.2.2 h' x hx) hc.le; linarith
  · unfold va
    have : ∀ x, (c * t)⁻¹ • ((c • e).1 : V → V) x = t⁻¹ • (e.1 : V → V) x := fun x => by
      show (c * t)⁻¹ • (c • (e.1 : V → V) x) = _
      rw [smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
    simp only [this]; ring
lemma NN_hom (hq : E1 q cq Cq) (hD0 : 0 ≤ D) (hl : lam ≠ 0) (m : ℝ) (c : ℝ) (hc : 0 < c) (e : Ev) : NN q D m lam (c • e) = c * NN q D m lam e := by
  refine le_antisymm (NN_hom1 hq hD0 hl m hc e) ?_
  have := NN_hom1 hq hD0 hl m (inv_pos.2 hc) (c • e)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← div_eq_inv_mul, le_div_iff₀' hc] at this
  exact this
lemma NN_add (hq : E1 q cq Cq) (hD0 : 0 ≤ D) (hl : lam ≠ 0) (m : ℝ) (e e' : Ev) : NN q D m lam (e + e') ≤ NN q D m lam e + NN q D m lam e' := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (NN_ne hl m e) ?_
  rintro _ ⟨t, s, h, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf (NN_ne hl m e') ?_
  rintro _ ⟨t', s', h', rfl⟩
  rw [sub_le_iff_le_add']
  have t0 := h.1; have t0' := h'.1
  have T : 0 < t + t' := by linarith
  refine (NN_le hq hD0 m (t := t + t') (s := s + s') ⟨T, fun x hx => add_le_add (h.2.1 x hx) (h'.2.1 x hx), fun hh x hx => ?_⟩).trans ?_
  · show e.2.2 x + e'.2.2 x ≤ _; have a := h.2.2 hh x hx; have b := h'.2.2 hh x hx; linarith
  · have L1 := (show L2v Q (e.1 : V → V) from e.1.2); have L2 := (show L2v Q (e'.1 : V → V) from e'.1.2)
    have key : (t + t') * ∫ x in Q, q ((t + t')⁻¹ • ((e + e').1 : V → V) x) ≤ t * (∫ x in Q, q (t⁻¹ • (e.1 : V → V) x)) + t' * ∫ x in Q, q (t'⁻¹ • (e'.1 : V → V) x) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add ((q_int hq (L1.smul _)).const_mul _) ((q_int hq (L2.smul _)).const_mul _)]
      refine integral_mono ((q_int hq ((L1.add L2).smul _)).const_mul _) (((q_int hq (L1.smul _)).const_mul _).add ((q_int hq (L2.smul _)).const_mul _)) fun x => ?_
      have c := hq.conv.2 (Set.mem_univ (t⁻¹ • (e.1 : V → V) x)) (Set.mem_univ (t'⁻¹ • (e'.1 : V → V) x)) (div_nonneg t0.le T.le) (div_nonneg t0'.le T.le) (by field_simp)
      have ev : (t / (t + t')) • (t⁻¹ • (e.1 : V → V) x) + (t' / (t + t')) • (t'⁻¹ • (e'.1 : V → V) x) = (t + t')⁻¹ • ((e.1 : V → V) x + (e'.1 : V → V) x) := by
        rw [smul_smul, smul_smul, smul_add]; congr 2 <;> field_simp
      rw [ev] at c
      show (t + t') * q ((t + t')⁻¹ • ((e.1 : V → V) x + (e'.1 : V → V) x)) ≤ t * q _ + t' * q _
      calc _ ≤ (t + t') * _ := mul_le_mul_of_nonneg_left c T.le
        _ = _ := by simp only [smul_eq_mul]; field_simp
    unfold va; linarith
/-- the functional `ℓ` on the graph of `φ ↦ (∇φ, σφ, -σφ)` -/
def gph (hℓ : Hm ℓ N) (σ : ℝ) : Ev →ₗ.[ℝ] ℝ where
  domain := {
    carrier := {e | Smooth e.2.1 ∧ (∀ x, (e.1 : V → V) x = σ • grad e.2.1 x) ∧ e.2.2 = -e.2.1}
    add_mem' := fun {e e'} h h' => ⟨h.1.add h'.1, fun x => by
      show (e.1 : V → V) x + (e'.1 : V → V) x = _
      rw [h.2.1, h'.2.1, ← smul_add]; congr 1; funext i
      have := grad_lin h.1 h'.1 1 x i; simp only [one_mul] at this; exact this.symm, by
      show e.2.2 + e'.2.2 = -(e.2.1 + e'.2.1); rw [h.2.2, h'.2.2]; abel⟩
    zero_mem' := ⟨contDiff_const, fun x => by
      show (0:V) = σ • grad (fun _ => 0) x
      funext i; simp [grad], by simp⟩
    smul_mem' := fun c e h => ⟨contDiff_const.mul h.1, fun x => by
      show c • (e.1 : V → V) x = _
      rw [h.2.1, smul_comm]; congr 1; funext i
      have := grad_lin h.1 (contDiff_const (c := (0:ℝ))) c x i
      have z : grad (fun _ : V => (0:ℝ)) x i = 0 := by simp [grad]
      rw [z, add_zero] at this; simp only [add_zero] at this; exact this.symm, by
      show c • e.2.2 = -(c • e.2.1); rw [h.2.2, smul_neg]⟩ }
  toFun := {
    toFun := fun e => ℓ fun x => σ * e.1.2.1 x
    map_add' := fun e e' => by
      have := hℓ.add _ _ _ _ ((sob_smW _ e.2.1).smul σ) ((sob_smW _ e'.2.1).smul σ)
      rw [← this]; congr 1; funext x; show σ * (e.1.2.1 x + e'.1.2.1 x) = _; ring
    map_smul' := fun c e => by
      have := hℓ.smul c _ _ ((sob_smW _ e.2.1).smul σ)
      show _ = c * _
      rw [← this]; congr 1; funext x; show σ * (c * e.1.2.1 x) = _; ring }
lemma gph_le (hq : E1 q cq Cq) (hℓ : Hm ℓ N) (hσ : SgnOk σ (ℓ one)) (hl : lam ≠ 0) (hD : ∀ ψ, Strict σ lam ψ → Jo q ℓ ψ (grad ψ) ≤ D) (e : (gph hℓ σ).domain) : gph hℓ σ e ≤ NN q D (ℓ one) lam e := by
  obtain ⟨e, h1, h2, h3⟩ := e
  show ℓ (fun x => σ * e.2.1 x) ≤ NN q D (ℓ one) lam e
  refine le_csInf (NN_ne hl _ e) ?_
  rintro _ ⟨t, s, ⟨t0, a1, a2⟩, rfl⟩
  have ss := s2 hσ.1
  set φ : V → ℝ := fun x => σ * e.2.1 x with hφ
  have sφ : Smooth φ := contDiff_const.mul h1
  have wφ := sob_smW φ sφ
  have gφ : ∀ x, grad φ x = (e.1 : V → V) x := fun x => by
    rw [h2]; funext i
    have := grad_lin h1 (contDiff_const (c := (0:ℝ))) σ x i
    have z : grad (fun _ : V => (0:ℝ)) x i = 0 := by simp [grad]
    rw [z, add_zero] at this; simp only [add_zero] at this; exact this
  set ψ : V → ℝ := fun x => t⁻¹ * φ x + (-(t⁻¹ * σ * s)) * one x with hψ
  have sψ : Smooth ψ := (contDiff_const.mul sφ).add (contDiff_const.mul contDiff_const)
  have eψ : ∀ x, σ * ψ x = t⁻¹ * (e.2.1 x - s) := fun x => by
    show σ * (t⁻¹ * (σ * e.2.1 x) + (-(t⁻¹ * σ * s)) * 1) = _
    rw [show σ * (t⁻¹ * (σ * e.2.1 x) + (-(t⁻¹ * σ * s)) * 1) = (σ * σ) * (t⁻¹ * (e.2.1 x - s)) by ring, ss, one_mul]
  have gψ : ∀ x, grad ψ x = t⁻¹ • (e.1 : V → V) x := fun x => by
    funext i; rw [hψ, grad_lin (g := fun x : V => (-(t⁻¹ * σ * s)) * one x) sφ (contDiff_const.mul contDiff_const) t⁻¹ x i]
    have : grad (fun x : V => (-(t⁻¹ * σ * s)) * one x) x i = 0 := by unfold grad one; simp
    rw [this, add_zero, gφ]; rfl
  have ti : 0 < t⁻¹ := inv_pos.2 t0
  have d := dom hq hℓ hσ.1 hl hD sψ (fun x hx => by rw [eψ]; exact mul_nonpos_of_nonneg_of_nonpos ti.le (by linarith [a1 x hx])) (fun h x hx => by
    rw [eψ]
    have := a2 h x hx; rw [h3] at this
    have hh : -(2 * lam.toReal * t) ≤ e.2.1 x - s := by have h' : (-e.2.1) x = -(e.2.1 x) := rfl
                                                        rw [h'] at this; linarith
    have := mul_le_mul_of_nonneg_left hh ti.le
    refine le_trans (le_of_eq ?_) this; field_simp)
  simp only [gψ] at d
  have e2 : ℓ ψ = t⁻¹ * ℓ φ - t⁻¹ * (σ * ℓ one) * s := by rw [hψ, hℓ.add _ _ _ _ (wφ.smul _) (W12_one.smul _), hℓ.smul _ _ _ wφ, hℓ.smul _ _ _ W12_one]; ring
  rw [e2, hσ.2] at d
  have := mul_le_mul_of_nonneg_left d t0.le
  have e3 : t * (t⁻¹ * ℓ φ - t⁻¹ * |ℓ one| * s - ∫ x in Q, q (t⁻¹ • (e.1 : V → V) x)) = ℓ φ - |ℓ one| * s - t * ∫ x in Q, q (t⁻¹ • (e.1 : V → V) x) := by field_simp
  rw [e3] at this; unfold va; linarith
/-- **strong duality with attainment** -/
theorem strong (hd : Dat q cq Cq ℓ N σ) (hl : lam ≠ 0) (hD : ∀ ψ, Strict σ lam ψ → Jo q ℓ ψ (grad ψ) ≤ D) : 0 ≤ D ∧ ∃ J ν, Feas ℓ J ν ∧ (lam = ⊤ → ν.sgn σ) ∧ pc q ℓ lam J ν.tv ≤ er D := by
  obtain ⟨hq, hℓ, hσ⟩ := id hd
  have D0 : 0 ≤ D := by have := Kl_ub hq hℓ hσ.1 hl hD (zero_Kl Sob_proof σ lam); rwa [Jo_zero Sob_proof hd] at this
  refine ⟨D0, ?_⟩
  set m := ℓ one with hm
  have ss := s2 hσ.1
  obtain ⟨Λ, hΛ, hΛN⟩ := exists_extension_of_le_sublinear (gph hℓ σ) (NN q D m lam) (NN_hom hq D0 hl m) (NN_add hq D0 hl m) (gph_le hq hℓ hσ hl hD)
  have le : ∀ {e : Ev} {t s : ℝ}, ad lam e t s → Λ e ≤ va q D m e t s := fun h => (hΛN _).trans (NN_le hq D0 m h)
  have q0 : ∀ t : ℝ, ∫ x in Q, q (t⁻¹ • (0 : V → V) x) = 0 := fun t => by simp [hq.F0]
  have small : ∀ {X : ℝ}, (∀ t : ℝ, 0 < t → X ≤ t * D) → X ≤ 0 := fun {X} h => by
    refine le_of_forall_pos_le_add fun ε hε => (h (ε / (D + 1)) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  let P : C(V, ℝ) →ₗ[ℝ] ℝ := Λ ∘ₗ (LinearMap.inr ℝ Lq (C(V, ℝ) × C(V, ℝ))) ∘ₗ (LinearMap.inl ℝ C(V, ℝ) C(V, ℝ))
  let M : C(V, ℝ) →ₗ[ℝ] ℝ := Λ ∘ₗ (LinearMap.inr ℝ Lq (C(V, ℝ) × C(V, ℝ))) ∘ₗ (LinearMap.inr ℝ C(V, ℝ) C(V, ℝ))
  let X : Lq →ₗ[ℝ] ℝ := Λ ∘ₗ LinearMap.inl ℝ Lq (C(V, ℝ) × C(V, ℝ))
  have split : ∀ p g h, Λ (p, g, h) = X p + P g + M h := fun p g h => by
    show _ = Λ (p, 0) + Λ (0, (g, 0)) + Λ (0, (0, h))
    rw [← map_add, ← map_add]; congr 1; simp
  have l0 : 0 ≤ lam.toReal := ENNReal.toReal_nonneg
  have hP : ∀ g : C(V, ℝ), (∀ x ∈ bdry, 0 ≤ g x) → 0 ≤ P g := fun g hg => by
    have : P (-g) ≤ 0 := small fun t ht => by
      refine (le (e := (0, (-g, 0))) (t := t) (s := 0) ⟨ht, fun x hx => by show -(g x) ≤ 0; linarith [hg x hx], fun _ x _ => by show (0:ℝ) ≤ _; have := mul_nonneg l0 ht.le; linarith⟩).trans (le_of_eq ?_)
      unfold va; show t * D + t * (∫ x in Q, q (t⁻¹ • (0 : V → V) x)) + _ = _; rw [q0]; ring
    rw [map_neg] at this; linarith
  have hMt : lam = ⊤ → ∀ h, M h ≤ 0 := fun hh h => small fun t ht => by
    refine (le (e := (0, (0, h))) (t := t) (s := 0) ⟨ht, fun x _ => le_rfl, fun h' => absurd hh h'⟩).trans (le_of_eq ?_)
    unfold va; show t * D + t * (∫ x in Q, q (t⁻¹ • (0 : V → V) x)) + _ = _; rw [q0]; ring
  have hM : ∀ g : C(V, ℝ), (∀ x ∈ bdry, 0 ≤ g x) → 0 ≤ M g := fun g hg => by
    have : M (-g) ≤ 0 := small fun t ht => by
      refine (le (e := (0, (0, -g))) (t := t) (s := 0) ⟨ht, fun x _ => le_rfl, fun _ x hx => by show -(g x) ≤ _; have := mul_nonneg l0 ht.le; linarith [hg x hx]⟩).trans (le_of_eq ?_)
      unfold va; show t * D + t * (∫ x in Q, q (t⁻¹ • (0 : V → V) x)) + _ = _; rw [q0]; ring
    rw [map_neg] at this; linarith
  obtain ⟨μ₁, f1, s1, r1⟩ := rmk P hP
  obtain ⟨μ₂, f2, s2', r2⟩ := rmk M hM
  -- the field
  have Xb : ∀ p : Lq, X p ≤ D + ∫ x in Q, q ((p : V → V) x) := fun p => by
    refine (le (e := (p, 0)) (t := 1) (s := 0) ⟨one_pos, fun x _ => le_rfl, fun _ x _ => by show (0:ℝ) ≤ _; linarith⟩).trans (le_of_eq ?_)
    unfold va; simp only [inv_one, one_smul]; ring
  have C0 := hq.Cpos
  have Xb2 : ∀ p : Lq, |X p| ≤ Real.sqrt (4 * Cq * D) * Real.sqrt (en Q (p : V → V)) := fun p => by
    have Lp : L2v Q (p : V → V) := p.2
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.abs_le_sqrt ?_
    have h : ∀ c : ℝ, 0 ≤ (Cq * en Q (p : V → V)) * (c * c) + (-X p) * c + D := fun c => by
      have h1 := Xb (c • p)
      rw [map_smul, smul_eq_mul] at h1
      have h2 : ∫ x in Q, q (((c • p : Lq) : V → V) x) ≤ Cq * (c ^ 2 * en Q (p : V → V)) := by
        unfold en; rw [← integral_const_mul, ← integral_const_mul]
        refine integral_mono (q_int hq (c • p).2) ((Lp.isq.const_mul _).const_mul _) fun x => ?_
        refine (hq.hi _).trans (le_of_eq ?_)
        show Cq * sq (c • (p : V → V) x) = _; rw [sq_smul]
      nlinarith
    have := discrim_le_zero h
    unfold discrim at this; nlinarith
  obtain ⟨J, LJ, rep, _⟩ := riesz (U := Q) (S := {s | ∃ p : Lq, s = ((p : V → V), X p)}) (Real.sqrt_nonneg (4 * Cq * D)) ⟨_, 0, rfl⟩ (by rintro _ ⟨p, rfl⟩; exact p.2)
    (by
      rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ c
      refine ⟨c • p + p', ?_⟩
      rw [map_add, map_smul]; rfl) (by rintro _ ⟨p, rfl⟩; exact Xb2 p)
  have repX : ∀ (p : V → V) (h : L2v Q p), ip Q J p = X ⟨p, h⟩ := fun p h => rep (p, X ⟨p, h⟩) ⟨⟨p, h⟩, rfl⟩
  -- the reaction
  have fe : ∀ f, Smooth f → ℓ f = ip Q J (grad f) + σ * ((∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂) := fun f hf => by
    have Lf := L2v_cont (grad_cont' hf)
    let g : C(V, ℝ) := ⟨fun x => σ * f x, continuous_const.mul hf.continuous⟩
    have sg : Smooth (g : V → ℝ) := contDiff_const.mul hf
    have mem : ((⟨grad f, Lf⟩, g, -g) : Ev) ∈ (gph hℓ σ).domain := ⟨sg, fun x => by
      show grad f x = σ • grad (fun x => σ * f x) x
      funext i
      have := grad_lin hf (contDiff_const (c := (0:ℝ))) σ x i
      have z : grad (fun _ : V => (0:ℝ)) x i = 0 := by simp [grad]
      rw [z, add_zero] at this; simp only [add_zero] at this
      show _ = σ * _; rw [this, ← mul_assoc, ss, one_mul], rfl⟩
    have h := hΛ ⟨_, mem⟩
    rw [split, map_neg, ← repX, ← r1, ← r2] at h
    have e1 : gph hℓ σ ⟨_, mem⟩ = ℓ f := by
      show ℓ (fun x => σ * (σ * f x)) = ℓ f
      congr 1; funext x; rw [← mul_assoc, ss, one_mul]
    rw [e1] at h
    have e2 : ∀ μ : Measure V, ∫ x, g x ∂μ = σ * ∫ x, f x ∂μ := fun μ => integral_const_mul _ _
    rw [e2, e2] at h; rw [← h]; ring
  have one1 : P 1 = (μ₁ Set.univ).toReal := by rw [← r1]; simp [Measure.real]
  have one2 : M 1 = (μ₂ Set.univ).toReal := by rw [← r2]; simp [Measure.real]
  have mass : |m| = P 1 - M 1 := by
    have h := fe one contDiff_const
    rw [← hσ.2, ← hm] at *
    have z : ip Q J (grad one) = 0 := ip_grad_one J
    rw [h, z, zero_add, ← mul_assoc, ss, one_mul, one1, one2]; simp [one, Measure.real]
  obtain ⟨ν, n1, n2, n3⟩ : ∃ ν : SM, (∀ f, Continuous f → ν.int f = σ * ((∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂)) ∧ ν.tv ≤ P 1 + M 1 ∧ (μ₂ = 0 → ν.sgn σ) := by
    rw [one1, one2]
    rcases hσ.1 with h | h
    · obtain ⟨ν, a, b, c, d⟩ := jordan μ₁ μ₂ s1 s2'
      exact ⟨ν, fun f hf => by rw [a f hf, h, one_mul], b, fun h0 => ⟨fun _ => c h0, fun h' => by rw [h] at h'; norm_num at h'⟩⟩
    · obtain ⟨ν, a, b, c, d⟩ := jordan μ₂ μ₁ s2' s1
      exact ⟨ν, fun f hf => by rw [a f hf, h]; ring, by rw [add_comm]; exact b, fun h0 => ⟨fun h' => by rw [h] at h'; norm_num at h', fun _ => d h0⟩⟩
  have M0 : 0 ≤ M 1 := hM 1 fun x _ => by simp
  refine ⟨J, ν, ⟨LJ, fun f hf => by rw [n1 f hf.continuous, fe f hf]⟩, fun hh => n3 ?_, ?_⟩
  · have : M 1 = 0 := le_antisymm (hMt hh 1) M0
    rw [one2] at this
    exact Measure.measure_univ_eq_zero.1 ((ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right (measure_ne_top μ₂ _))
  · unfold pc
    by_cases hh : lam = ⊤
    · rw [if_pos hh, add_zero]
      exact cost_le hq LJ fun p hp => by have := Xb ⟨p, hp⟩; rw [repX p hp]; show X ⟨p, hp⟩ - _ ≤ D; linarith
    · rw [if_neg hh]
      have c : ∀ p, L2v Q p → ip Q J p - ∫ x in Q, q (p x) ≤ D - 2 * lam.toReal * M 1 := fun p hp => by
        have h := le (e := (⟨p, hp⟩, (0, (2 * lam.toReal) • (1 : C(V, ℝ))))) (t := 1) (s := 0) ⟨one_pos, fun x _ => le_rfl, fun _ x _ => by show 2 * lam.toReal * 1 ≤ _; linarith⟩
        rw [split, map_zero, map_smul, smul_eq_mul, ← repX] at h
        unfold va at h; simp only [inv_one, one_smul] at h; linarith
      have B0 : 0 ≤ D - 2 * lam.toReal * M 1 := by
        have h := c _ W12_one.gr
        have z : ip Q J (fun _ => 0) = 0 := by unfold ip; simp [dot]
        rw [z] at h; simp only [hq.F0, integral_zero, sub_zero] at h; exact h
      refine (add_le_add (cost_le hq LJ c) (?_ : _ ≤ er (2 * lam.toReal * M 1))).trans (le_of_eq ?_)
      · unfold er
        nth_rewrite 1 [← ENNReal.ofReal_toReal hh]
        rw [← ENNReal.ofReal_mul l0]
        refine ENNReal.ofReal_le_ofReal ?_
        have : ν.tv - |ℓ one| ≤ 2 * M 1 := by rw [← hm, mass]; linarith
        nlinarith [mul_le_mul_of_nonneg_left this l0]
      · unfold er; rw [← ENNReal.ofReal_add B0 (by positivity)]; congr 1; ring
end

/-! ## the two items -/
lemma Cl_le_pc {q ℓ σ J ν} {lam : ℝ≥0∞} (h : Feas ℓ J ν) (hs : lam = ⊤ → ν.sgn σ) : Cl q ℓ σ lam ≤ pc q ℓ lam J ν.tv := by
  unfold pc
  by_cases hl : lam = ⊤
  · rw [hl, Cl_top, if_pos rfl, add_zero]; exact iInf_le_of_le J (iInf_le_of_le ν (iInf_le_of_le ⟨h, hs hl⟩ le_rfl))
  · rw [Cl_fin _ _ _ hl, if_neg hl]; exact iInf_le_of_le J (iInf_le_of_le ν (iInf_le_of_le h le_rfl))
lemma le_Cl {q ℓ σ} {lam : ℝ≥0∞} {y : ℝ≥0∞} (h : ∀ J ν, Feas ℓ J ν → (lam = ⊤ → ν.sgn σ) → y ≤ pc q ℓ lam J ν.tv) : y ≤ Cl q ℓ σ lam := by
  unfold pc at h
  by_cases hl : lam = ⊤
  · subst hl; rw [Cl_top]
    refine le_iInf fun J => le_iInf fun ν => le_iInf fun hF => ?_
    have := h J ν hF.1 fun _ => hF.2; rwa [if_pos rfl, add_zero] at this
  · rw [Cl_fin _ _ _ hl]
    refine le_iInf fun J => le_iInf fun ν => le_iInf fun hF => ?_
    have := h J ν hF fun h' => absurd h' hl; rwa [if_neg hl] at this
lemma Cl_ne {q cq Cq ℓ N σ} (hd : Dat q cq Cq ℓ N σ) (lam : ℝ≥0∞) : Cl q ℓ σ lam ≠ ⊤ := ((Cl_mono_all hd.2.2 le_top).trans_lt (Cl_fin_top Sob_proof E_11_proof hd)).ne
lemma strict_ub {q cq Cq ℓ N σ} (hd : Dat q cq Cq ℓ N σ) {lam : ℝ≥0∞} {ψ : V → ℝ} (h : Strict σ lam ψ) : Jo q ℓ ψ (grad ψ) ≤ (Cl q ℓ σ lam).toReal := by
  obtain ⟨sψ, ε, hε, hb⟩ := h
  have : er (Jo q ℓ ψ (grad ψ)) ≤ Cl q ℓ σ lam := le_Cl fun J ν hF hs => weak_dual hd.1 hF hd.2.2 hs sψ (fun x hx => by linarith [(hb x (bdry_cl hx)).1]) (fun hl x hx => by linarith [(hb x (bdry_cl hx)).2 hl])
  exact (ENNReal.ofReal_le_iff_le_toReal (Cl_ne hd lam)).1 this
lemma Strict.Kl {σ lam ψ} (h : Strict σ lam ψ) : Kl σ lam ψ (grad ψ) := by
  obtain ⟨sψ, ε, hε, hb⟩ := h
  refine ⟨sob_smW ψ sψ, (ae_restrict_mem meas_Q).mono fun x hx => ?_⟩
  have := hb x (subset_closure hx)
  exact ⟨by linarith [this.1], fun hl => by linarith [this.2 hl]⟩
/-- **Theorem E.15(3)** -/
theorem E_15_3_proof : E_15_3 := by
  intro q cq Cq ℓ N σ hd lam hl
  have least : ∀ D : ℝ, (∀ ψ, Strict σ lam ψ → Jo q ℓ ψ (grad ψ) ≤ D) → (Cl q ℓ σ lam).toReal ≤ D := fun D hD => by
    obtain ⟨D0, J, ν, hF, hs, hc⟩ := strong hd hl hD
    exact ENNReal.toReal_le_of_le_ofReal D0 ((Cl_le_pc hF hs).trans hc)
  refine ⟨⟨?_, fun y hy => least y fun ψ h => hy ⟨ψ, _, h.Kl, rfl⟩⟩, ⟨?_, fun y hy => least y fun ψ h => hy ⟨ψ, h, rfl⟩⟩, fun ψ p h ε hε => strict_dens hd.2.2.1 hl h hε⟩
  · rintro _ ⟨ψ, p, h, rfl⟩; exact Kl_ub hd.1 hd.2.1 hd.2.2.1 hl (fun ψ h => strict_ub hd h) h
  · rintro _ ⟨ψ, h, rfl⟩; exact strict_ub hd h
/-- **Theorem E.15(2)** -/
theorem E_15_2_proof : E_15_2 := by
  intro q cq Cq ℓ N σ hd lam hl
  obtain ⟨_, J, ν, hF, hs, hc⟩ := strong hd hl fun ψ h => strict_ub hd h
  refine ⟨J, ν, hF, hs, le_antisymm (hc.trans (le_of_eq (ENNReal.ofReal_toReal (Cl_ne hd lam)))) (Cl_le_pc hF hs)⟩
end FHE
#print axioms FHE.E_15_3_proof
#print axioms FHE.E_15_2_proof
