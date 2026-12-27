/-
FH.HX_WH: Theorem E.15(3), part 1: smooth strict functions are dense in `K_λ`; the truncation step (an admissible smooth function is replaced by a strict one with the same
`ℓ` and no larger energy; by a smooth truncation, so no weak derivative of `min`/`max` is needed). No axioms, no `sorry`.
-/
import FH.HX_WG
import FH.ER_E15
import FH.ER_Misc
open MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE

/-! ## a smooth clamp -/
lemma clamp {a b d : ℝ} (hab : a < b) (hd : 0 < d) : ∃ T : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) T ∧ (∀ y, ∃ τ, HasDerivAt T τ y ∧ 0 ≤ τ ∧ τ ≤ 1) ∧ (∀ y ∈ Set.Icc a b, T y = y) ∧ ∀ y, a - d ≤ T y ∧ T y ≤ b + d := by
  let ρ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, (b - a) / 2 + d, by linarith, by linarith⟩
  have rc : Continuous ρ := ρ.continuous
  have r1 : ∀ y ∈ Set.Icc a b, ρ y = 1 := fun y hy => ρ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; exact ⟨by show -((b - a) / 2) ≤ _; linarith [hy.1], by show _ ≤ (b - a) / 2; linarith [hy.2]⟩)
  have r0 : ∀ y, y ≤ a - d ∨ b + d ≤ y → ρ y = 0 := fun y hy => ρ.zero_of_le_dist (by
    show (b - a) / 2 + d ≤ _
    rw [Real.dist_eq]; rcases hy with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith)
  have ii : ∀ x y, IntervalIntegrable ρ volume x y := fun x y => rc.intervalIntegrable _ _
  let T : ℝ → ℝ := fun y => a + ∫ t in a..y, ρ t
  have hT : ∀ y, HasDerivAt T (ρ y) y := fun y => (intervalIntegral.integral_hasDerivAt_right (ii _ _) (rc.stronglyMeasurableAtFilter _ _) rc.continuousAt).const_add a
  have up1 : ∀ x y, x ≤ y → 0 ≤ ∫ t in x..y, ρ t ∧ ∫ t in x..y, ρ t ≤ y - x := fun x y h => by
    refine ⟨intervalIntegral.integral_nonneg h fun t _ => ρ.nonneg, ?_⟩
    have := intervalIntegral.integral_mono_on h (ii x y) (intervalIntegrable_const (c := (1:ℝ))) fun t _ => ρ.le_one
    simpa using this
  have zz : ∀ x y, (∀ t ∈ Set.uIcc x y, ρ t = 0) → ∫ t in x..y, ρ t = 0 := fun x y h => by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) h]; simp
  refine ⟨T, ?_, fun y => ⟨ρ y, hT y, ρ.nonneg, ρ.le_one⟩, fun y hy => ?_, fun y => ?_⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun y => (hT y).differentiableAt, ?_⟩
    rw [show deriv T = ρ from funext fun y => (hT y).deriv]; exact ρ.contDiff
  · show a + _ = y
    rw [intervalIntegral.integral_congr (g := fun _ => 1) (fun t ht => r1 t (by rw [Set.uIcc_of_le hy.1] at ht; exact ⟨ht.1, ht.2.trans hy.2⟩))]; simp
  · show a - d ≤ a + _ ∧ a + _ ≤ b + d
    rcases le_total a y with h | h
    · have := up1 a y h
      refine ⟨by linarith, ?_⟩
      rcases le_total y (b + d) with h2 | h2
      · linarith
      · rw [← intervalIntegral.integral_add_adjacent_intervals (ii a (b + d)) (ii (b + d) y), zz (b + d) y fun t ht => r0 t (Or.inr (by rw [Set.uIcc_of_le h2] at ht; exact ht.1))]
        linarith [(up1 a (b + d) (by linarith)).2]
    · rw [intervalIntegral.integral_symm]
      have := up1 y a h
      refine ⟨?_, by linarith⟩
      rcases le_total (a - d) y with h2 | h2
      · linarith
      · rw [← intervalIntegral.integral_add_adjacent_intervals (ii y (a - d)) (ii (a - d) a), zz y (a - d) fun t ht => r0 t (Or.inl (by rw [Set.uIcc_of_le h2] at ht; exact ht.2))]
        linarith [(up1 (a - d) a (by linarith)).2]

/-! ## boundary facts -/
lemma clQ : closure Q = Set.Icc (0:V) 1 := by
  have e1 : Q = Set.univ.pi fun _ : Fin 3 => Set.Ioo (0:ℝ) 1 := by ext x; simp [Q, Set.mem_pi]
  rw [e1, closure_pi_set]; simp only [closure_Ioo zero_ne_one]; exact Set.pi_univ_Icc 0 1
lemma bdry_iff {x : V} (hx : x ∈ closure Q) (h : x ∉ Q) : x ∈ bdry := by
  rw [clQ] at hx
  refine ⟨fun i => ⟨hx.1 i, hx.2 i⟩, ?_⟩
  by_contra hc; push_neg at hc
  exact h fun i => ⟨lt_of_le_of_ne (hx.1 i) (hc i).1.symm, lt_of_le_of_ne (hx.2 i) (hc i).2⟩
lemma bdry_cl : bdry ⊆ closure Q := fun x hx => by rw [clQ]; exact ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩
lemma bdry_cpt : IsCompact bdry := by
  have : bdry = Set.Icc (0:V) 1 ∩ ⋃ i : Fin 3, {x | x i = 0 ∨ x i = 1} := by
    ext x; simp only [bdry, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Set.mem_iUnion]
    constructor
    · rintro ⟨h, h2⟩; exact ⟨⟨fun i => (h i).1, fun i => (h i).2⟩, h2⟩
    · rintro ⟨⟨h, h'⟩, h2⟩; exact ⟨fun i => ⟨h i, h' i⟩, h2⟩
  rw [this]
  exact isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun i => (isClosed_eq (continuous_apply i) continuous_const).union (isClosed_eq (continuous_apply i) continuous_const))
lemma zero_bdry : (0:V) ∈ bdry := ⟨fun i => by simp, 0, Or.inl rfl⟩
lemma Q_open : IsOpen Q := by
  have e1 : Q = Set.univ.pi fun _ : Fin 3 => Set.Ioo (0:ℝ) 1 := by ext x; simp [Q, Set.mem_pi]
  rw [e1]; exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
/-- `ℓ` sees only the values in `Q` -/
lemma Hm.eqQ {ℓ N u v p r} (h : Hm ℓ N) (hu : W12 Q u p) (hv : W12 Q v r) (he : ∀ x ∈ Q, u x = v x) : ℓ u = ℓ v := by
  have hd := hu.sub hv
  have z : ∀ x ∈ Q, u x - v x = 0 := fun x hx => by rw [he x hx, sub_self]
  have w : W12 Q (fun x => u x - v x) fun _ => 0 := ⟨hd.fn, W12_one.gr, fun η _ i => by
    rw [setIntegral_congr_fun meas_Q fun x hx => by show (u x - v x) * _ = 0; rw [z x hx, zero_mul] ]; simp⟩
  have b := h.bd _ _ w
  have e : h1 (fun x => u x - v x) (fun _ => 0) = 0 := by
    unfold h1 en; rw [setIntegral_congr_fun meas_Q fun x hx => by show (u x - v x) ^ 2 = 0; rw [z x hx]; norm_num]; simp [sq]
  rw [e, mul_zero, h.sub' hu hv] at b
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm b (abs_nonneg _)))
/-- a smooth function that vanishes near `∂Q` is a test function in `Q` -/
lemma near_test {χ : V → ℝ} (hχ : Smooth χ) {O : Set V} (hO : IsOpen O) (hb : bdry ⊆ O) (h0 : ∀ x ∈ O, χ x = 0) : Test Q (Q.indicator χ) := by
  set L := closure Q \ O with hL
  have cL : IsCompact L := by rw [hL, clQ]; exact isCompact_Icc.diff hO
  have LQ : L ⊆ Q := fun x hx => by by_contra h; exact hx.2 (hb (bdry_iff hx.1 h))
  have z : ∀ x ∉ L, Q.indicator χ x = 0 := fun x hx => by
    by_cases h : x ∈ Q
    · rw [Set.indicator_of_mem h]; refine h0 x ?_; by_contra hc; exact hx ⟨subset_closure h, hc⟩
    · exact Set.indicator_of_notMem h _
  have ts : tsupport (Q.indicator χ) ⊆ L := closure_minimal (fun x hx => by by_contra h; exact hx (z x h)) cL.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, HasCompactSupport.of_support_subset_isCompact cL ((subset_tsupport _).trans ts), ts.trans LQ⟩
  by_cases h : x ∈ Q
  · exact hχ.contDiffAt.congr_of_eventuallyEq (Filter.mem_of_superset (Q_open.mem_nhds h) fun y hy => Set.indicator_of_mem hy _)
  · exact contDiffAt_const.congr_of_eventuallyEq (Filter.mem_of_superset (cL.isClosed.isOpen_compl.mem_nhds fun h' => h (LQ h')) fun y hy => z y hy)

/-! ## truncation -/
section
variable {q : V → ℝ} {cq Cq : ℝ} {ℓ : (V → ℝ) → ℝ} {N σ : ℝ} {lam : ℝ≥0∞}
lemma s2 (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
lemma trunc (hq : E1 q cq Cq) (hℓ : Hm ℓ N) (hσ : σ = 1 ∨ σ = -1) {φ : V → ℝ} (hφ : Smooth φ) {e : ℝ} (he : 0 < e) (h1' : ∀ x ∈ bdry, σ * φ x ≤ -e) (h2 : lam ≠ ⊤ → ∀ x ∈ bdry, -2 * lam.toReal + e ≤ σ * φ x) :
    ∃ ψ, Strict σ lam ψ ∧ ℓ ψ = ℓ φ ∧ ∫ x in Q, q (grad ψ x) ≤ ∫ x in Q, q (grad φ x) := by
  obtain ⟨a, hab, ha, ha2⟩ : ∃ a, a < -(e / 2) ∧ (∀ x ∈ bdry, a < σ * φ x) ∧ (lam ≠ ⊤ → -2 * lam.toReal + e / 4 ≤ a - e / 4) := by
    by_cases hl : lam = ⊤
    · obtain ⟨M, hM⟩ := bdry_cpt.exists_bound_of_continuousOn (f := fun x => σ * φ x) (continuous_const.mul hφ.continuous).continuousOn
      have hM0 := (norm_nonneg _).trans (hM 0 zero_bdry)
      exact ⟨-(M + e), by linarith, fun x hx => by have := (abs_le.1 (hM x hx)).1; linarith, fun h => absurd hl h⟩
    · have := h1' 0 zero_bdry; have := h2 hl 0 zero_bdry
      exact ⟨-2 * lam.toReal + e / 2, by linarith, fun x hx => by linarith [h2 hl x hx], fun _ => by linarith⟩
  obtain ⟨T, T1, T2, T3, T4⟩ := clamp hab (show 0 < e / 4 by linarith)
  have ss := s2 hσ
  let ψ : V → ℝ := fun x => σ * T (σ * φ x)
  have sψ : Smooth ψ := contDiff_const.mul (T1.comp (contDiff_const.mul hφ))
  have hψ : ∀ x, σ * ψ x = T (σ * φ x) := fun x => by show σ * (σ * _) = _; rw [← mul_assoc, ss, one_mul]
  have gψ : ∀ x, ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ grad ψ x = τ • grad φ x := fun x => by
    obtain ⟨τ, h, t0, t1⟩ := T2 (σ * φ x)
    refine ⟨τ, t0, t1, ?_⟩
    have g := (h.comp_hasFDerivAt x (((hφ.differentiable (by simp)) x).hasFDerivAt.const_mul σ)).const_mul σ
    funext i; unfold grad; rw [show ψ = fun x => σ * (T ∘ fun x => σ * φ x) x from rfl, g.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.smul_apply]
    rw [show σ * (τ * (σ * (fderiv ℝ φ x) (Pi.single i 1))) = (σ * σ) * (τ * (fderiv ℝ φ x) (Pi.single i 1)) by ring, ss, one_mul]
  refine ⟨ψ, ⟨sψ, e / 4, by linarith, fun x _ => ?_⟩, ?_, ?_⟩
  · rw [hψ]; have := T4 (σ * φ x); exact ⟨by linarith, fun hl => by have := ha2 hl; linarith⟩
  · have wφ := sob_smW φ hφ; have wψ := sob_smW ψ sψ
    set O : Set V := {x | σ * φ x ∈ Set.Ioo a (-(e / 2))} with hO
    have oO : IsOpen O := isOpen_Ioo.preimage (continuous_const.mul hφ.continuous)
    have sχ : Smooth fun x => φ x - ψ x := hφ.sub sψ
    have t := near_test sχ oO (fun x hx => ⟨ha x hx, by linarith [h1' x hx]⟩) (fun x hx => by
      have : T (σ * φ x) = σ * φ x := T3 _ ⟨hx.1.le, hx.2.le⟩
      show φ x - σ * T (σ * φ x) = 0
      rw [this, ← mul_assoc, ss, one_mul, sub_self])
    have := hℓ.eqQ (wφ.sub wψ) (sob_smW _ t.1) fun x hx => (Set.indicator_of_mem hx (fun x => φ x - ψ x)).symm
    rw [hℓ.sub' wφ wψ, hℓ.tr _ t] at this; linarith
  · refine integral_mono (q_int hq (L2v_cont (grad_cont' sψ))) (q_int hq (L2v_cont (grad_cont' hφ))) fun x => ?_
    obtain ⟨τ, t0, t1, e'⟩ := gψ x
    show q (grad ψ x) ≤ q (grad φ x)
    have c := hq.conv.2 (Set.mem_univ (grad φ x)) (Set.mem_univ 0) t0 (by linarith : 0 ≤ 1 - τ) (by ring)
    rw [hq.F0, smul_zero, add_zero, smul_zero, add_zero, smul_eq_mul] at c
    have p : 0 ≤ q (grad φ x) := (mul_nonneg hq.pos.le (sq_nn _)).trans (hq.lo _)
    rw [e']; exact c.trans (mul_le_of_le_one_left p t1)
/-- the shift towards the interior of the obstacles -/
def kap (lam : ℝ≥0∞) : ℝ := if lam = ⊤ then 1 else lam.toReal
lemma kap_pos (hl : lam ≠ 0) : 0 < kap lam := by unfold kap; split_ifs with h; exacts [one_pos, ENNReal.toReal_pos hl h]
lemma qsc (hq : E1 q cq Cq) (p : V) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : q (δ • p) ≤ δ * q p := by
  have c := hq.conv.2 (Set.mem_univ p) (Set.mem_univ 0) h0 (by linarith : 0 ≤ 1 - δ) (by ring)
  rwa [hq.F0, smul_zero, add_zero, smul_zero, add_zero, smul_eq_mul] at c
/-- **an upper bound over strict functions holds for all smooth functions admissible on `∂Q`** -/
theorem dom (hq : E1 q cq Cq) (hℓ : Hm ℓ N) (hσ : σ = 1 ∨ σ = -1) (hl : lam ≠ 0) {D : ℝ} (hD : ∀ ψ, Strict σ lam ψ → Jo q ℓ ψ (grad ψ) ≤ D) {φ : V → ℝ} (hφ : Smooth φ)
    (h1' : ∀ x ∈ bdry, σ * φ x ≤ 0) (h2 : lam ≠ ⊤ → ∀ x ∈ bdry, -2 * lam.toReal ≤ σ * φ x) : ℓ φ - ∫ x in Q, q (grad φ x) ≤ D := by
  have k0 := kap_pos hl
  set I := ∫ x in Q, q (grad φ x)
  have key : ∀ δ ∈ Set.Ioo (0:ℝ) 1, (1 - δ) * (ℓ φ - I) - δ * (σ * kap lam * ℓ one) ≤ D := fun δ hδ => by
    have wφ := sob_smW φ hφ
    set φ' : V → ℝ := fun x => (1 - δ) * φ x + (-(δ * (σ * kap lam))) * one x with hφ'
    have sφ' : Smooth φ' := (contDiff_const.mul hφ).add (contDiff_const.mul contDiff_const)
    have ss := s2 hσ
    have e1 : ∀ x, σ * φ' x = (1 - δ) * (σ * φ x) - δ * kap lam := fun x => by
      show σ * ((1 - δ) * φ x + (-(δ * (σ * kap lam))) * 1) = _
      rw [show σ * ((1 - δ) * φ x + (-(δ * (σ * kap lam))) * 1) = (1 - δ) * (σ * φ x) - (σ * σ) * (δ * kap lam) by ring, ss, one_mul]
    have g1 : ∀ x, grad φ' x = (1 - δ) • grad φ x := fun x => by
      funext i; rw [hφ', grad_lin (g := fun x : V => (-(δ * (σ * kap lam))) * one x) hφ (contDiff_const.mul contDiff_const) (1 - δ) x i]
      have : grad (fun x => (-(δ * (σ * kap lam))) * one x) x i = 0 := by unfold grad one; simp
      rw [this, add_zero]; rfl
    obtain ⟨ψ, s, a, b⟩ := trunc (lam := lam) hq hℓ hσ sφ' (mul_pos hδ.1 k0) (fun x hx => by rw [e1]; nlinarith [h1' x hx, hδ.2]) (fun h x hx => by
      rw [e1]; have := h2 h x hx; have hk : kap lam = lam.toReal := if_neg h
      rw [hk]; nlinarith [hδ.1, hδ.2, mul_le_mul_of_nonneg_left this (by linarith [hδ.2] : 0 ≤ 1 - δ)])
    have c := hD ψ s
    unfold Jo at c
    have e2 : ℓ φ' = (1 - δ) * ℓ φ - δ * (σ * kap lam * ℓ one) := by
      rw [hφ', hℓ.add _ _ _ _ (wφ.smul _) (W12_one.smul _), hℓ.smul _ _ _ wφ, hℓ.smul _ _ _ W12_one]; ring
    have e3 : ∫ x in Q, q (grad φ' x) ≤ (1 - δ) * I := by
      rw [← integral_const_mul]
      refine integral_mono (q_int hq (L2v_cont (grad_cont' sφ'))) ((q_int hq (L2v_cont (grad_cont' hφ))).const_mul _) fun x => ?_
      show q (grad φ' x) ≤ _
      rw [g1]; exact qsc hq _ (by linarith [hδ.2]) (by linarith [hδ.1])
    rw [a, e2] at c; linarith
  have t : Tendsto (fun δ : ℝ => (1 - δ) * (ℓ φ - I) - δ * (σ * kap lam * ℓ one)) (𝓝[>] 0) (𝓝 (ℓ φ - I)) := by
    have : Continuous fun δ : ℝ => (1 - δ) * (ℓ φ - I) - δ * (σ * kap lam * ℓ one) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); simpa using h
  refine le_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
  exact key δ hδ

/-! ## density of strict functions -/
lemma h1_add {u v : V → ℝ} {p r : V → V} (hu : L2s Q u) (hv : L2s Q v) (hp : L2v Q p) (hr : L2v Q r) : h1 (fun x => u x + v x) (fun x => p x + r x) ≤ (Real.sqrt (∫ x in Q, u x ^ 2) + Real.sqrt (∫ x in Q, v x ^ 2)) + (Real.sqrt (en Q p) + Real.sqrt (en Q r)) := by
  have a := sc_tri hu hv; have b := en_tri hp hr
  refine le_trans ?_ (add_le_add a b)
  unfold h1
  have p1 : 0 ≤ ∫ x in Q, (u x + v x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have p2 := en_nn Q fun x => p x + r x
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt p1, Real.sq_sqrt p2, mul_nonneg (Real.sqrt_nonneg (∫ x in Q, (u x + v x) ^ 2)) (Real.sqrt_nonneg (en Q fun x => p x + r x))]
theorem strict_dens (hσ : σ = 1 ∨ σ = -1) (hl : lam ≠ 0) {ψ : V → ℝ} {p : V → V} (h : Kl σ lam ψ p) {ε : ℝ} (hε : 0 < ε) : ∃ φ, Strict σ lam φ ∧ h1 (fun x => φ x - ψ x) (fun x => grad φ x - p x) < ε := by
  have k0 := kap_pos hl
  have ss := s2 hσ
  have hw := h.1
  -- the distance to the centre
  have wc := (W12_one.smul (-(σ * kap lam))).sub hw
  set R := Real.sqrt (∫ x in Q, (-(σ * kap lam) * one x - ψ x) ^ 2) + Real.sqrt (en Q fun x => -(σ * kap lam) • (0:V) - p x) with hR
  have R0 : 0 ≤ R := by positivity
  set e := min (1/2) (ε / (4 * (R + 1))) with he
  have e0 : 0 < e := lt_min (by norm_num) (by positivity)
  have e1 : e ≤ 1/2 := min_le_left _ _
  have e2 : e * R ≤ ε / 4 := by
    calc _ ≤ ε / (4 * (R + 1)) * (R + 1) := mul_le_mul (min_le_right _ _) (by linarith) R0 (by positivity)
      _ = ε / 4 := by field_simp
  obtain ⟨f, sf, hf, lo, hi⟩ := sob_dens2 ψ p hw (ε / 4) (by positivity)
  have wf := sob_smW f sf
  have wd := wf.sub hw
  -- bounds of `f`
  have bf : ∀ x ∈ closure Q, σ * f x ≤ 0 ∧ (lam ≠ ⊤ → -2 * lam.toReal ≤ σ * f x) := by
    have q1 : ∀ x ∈ Q, σ * f x ≤ 0 ∧ (lam ≠ ⊤ → -2 * lam.toReal ≤ σ * f x) := fun x hx => by
      rcases hσ with s | s <;> subst s
      · exact ⟨by have := hi 0 (h.2.mono fun y hy => by linarith [hy.1]) x hx; linarith, fun hl => by have := lo (-2 * lam.toReal) (h.2.mono fun y hy => by linarith [hy.2 hl]) x hx; linarith⟩
      · exact ⟨by have := lo 0 (h.2.mono fun y hy => by linarith [hy.1]) x hx; linarith, fun hl => by have := hi (2 * lam.toReal) (h.2.mono fun y hy => by linarith [hy.2 hl]) x hx; linarith⟩
    have cf : Continuous fun x => σ * f x := continuous_const.mul sf.continuous
    intro x hx
    exact ⟨closure_minimal (fun y hy => (q1 y hy).1) (isClosed_le cf continuous_const) hx, fun hl => closure_minimal (fun y hy => (q1 y hy).2 hl) (isClosed_le continuous_const cf) hx⟩
  let φ : V → ℝ := fun x => (1 - e) * f x + e * (-(σ * kap lam) * one x)
  have sg : Smooth fun x : V => e * (-(σ * kap lam) * one x) := contDiff_const.mul (contDiff_const.mul contDiff_const)
  have sφ : Smooth φ := (contDiff_const.mul sf).add sg
  have gφ : ∀ x, grad φ x = (1 - e) • grad f x := fun x => by
    funext i; show grad (fun x => (1 - e) * f x + e * (-(σ * kap lam) * one x)) x i = _
    rw [grad_lin sf sg (1 - e) x i]
    have : grad (fun x : V => e * (-(σ * kap lam) * one x)) x i = 0 := by unfold grad one; simp
    rw [this, add_zero]; rfl
  refine ⟨φ, ⟨sφ, e * kap lam, mul_pos e0 k0, fun x hx => ?_⟩, ?_⟩
  · have ex : σ * φ x = (1 - e) * (σ * f x) - e * kap lam := by
      show σ * ((1 - e) * f x + e * (-(σ * kap lam) * 1)) = _
      rw [show σ * ((1 - e) * f x + e * (-(σ * kap lam) * 1)) = (1 - e) * (σ * f x) - (σ * σ) * (e * kap lam) by ring, ss, one_mul]
    obtain ⟨b1, b2⟩ := bf x hx
    rw [ex]
    refine ⟨by nlinarith, fun hl => ?_⟩
    have hk : kap lam = lam.toReal := if_neg hl
    have := b2 hl; rw [hk]; nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - e)]
  · have a1 := wd.smul (1 - e); have a2 := wc.smul e
    have E1' : (fun x => φ x - ψ x) = fun x => (1 - e) * (f x - ψ x) + e * (-(σ * kap lam) * one x - ψ x) := by funext x; show (1 - e) * f x + e * (-(σ * kap lam) * one x) - ψ x = _; ring
    have E2 : (fun x => grad φ x - p x) = fun x => (1 - e) • (grad f x - p x) + e • (-(σ * kap lam) • (0:V) - p x) := by
      funext x i; rw [gφ]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    rw [E1', E2]
    refine (h1_add a1.fn a2.fn a1.gr a2.gr).trans_lt ?_
    have sc : ∀ (c : ℝ), 0 ≤ c → ∀ u : V → ℝ, Real.sqrt (∫ x in Q, (c * u x) ^ 2) = c * Real.sqrt (∫ x in Q, u x ^ 2) := fun c hc u => by
      simp only [mul_pow]; rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    have sv : ∀ (c : ℝ), 0 ≤ c → ∀ u : V → V, Real.sqrt (en Q fun x => c • u x) = c * Real.sqrt (en Q u) := fun c hc u => by
      unfold en; simp only [sq_smul]; rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    rw [sc _ (by linarith) fun x => f x - ψ x, sc _ e0.le fun x => -(σ * kap lam) * one x - ψ x, sv _ (by linarith) fun x => grad f x - p x, sv _ e0.le fun x => -(σ * kap lam) • (0:V) - p x]
    have b1 := (sc_h1 _ _).trans_lt hf; have b2 := (en_le_h1 _ _).trans_lt hf
    have n1 := Real.sqrt_nonneg (∫ x in Q, (f x - ψ x) ^ 2); have n2 := Real.sqrt_nonneg (en Q fun x => grad f x - p x)
    have : e * R = e * Real.sqrt (∫ x in Q, (-(σ * kap lam) * one x - ψ x) ^ 2) + e * Real.sqrt (en Q fun x => -(σ * kap lam) • (0:V) - p x) := by rw [hR]; ring
    nlinarith
/-- an upper bound of the objective over strict functions is one over `K_λ` -/
theorem Kl_ub (hq : E1 q cq Cq) (hℓ : Hm ℓ N) (hσ : σ = 1 ∨ σ = -1) (hl : lam ≠ 0) {D : ℝ} (hD : ∀ ψ, Strict σ lam ψ → Jo q ℓ ψ (grad ψ) ≤ D) {ψ : V → ℝ} {p : V → V} (h : Kl σ lam ψ p) : Jo q ℓ ψ p ≤ D := by
  have hw := h.1
  set K := N + 4 * Cq * (en Q p / 2 + 2 * 1 ^ 2) with hK
  have C0 := hq.Cpos
  have K0 : 0 ≤ K := by have := hℓ.nn; have := en_nn Q p; positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set e := min 1 (ε / (K + 1)) with he
  have e0 : 0 < e := lt_min one_pos (by positivity)
  have e1 : e ≤ 1 := min_le_left _ _
  have e2 : K * e ≤ ε := by
    calc _ ≤ (K + 1) * (ε / (K + 1)) := mul_le_mul (by linarith) (min_le_right _ _) e0.le (by linarith)
      _ = ε := by field_simp
  obtain ⟨φ, sφ, hφ⟩ := strict_dens hσ hl h e0
  have wφ := sob_smW φ sφ.1
  have wd := wφ.sub hw
  have a := hD φ sφ
  have b : ℓ ψ ≤ ℓ φ + N * e := by
    have := hℓ.bd _ _ wd; rw [hℓ.sub' wφ hw] at this
    have := (abs_le.1 (this.trans (mul_le_mul_of_nonneg_left hφ.le hℓ.nn))).1; linarith
  have c := qint_add hq hw.gr wd.gr e0
  simp only [add_sub_cancel] at c
  have d : en Q (fun x => grad φ x - p x) ≤ (1 * e) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((en_le_h1 _ _).trans hφ.le) 2
    rwa [Real.sq_sqrt (en_nn _ _), ← one_mul e] at this
  have f := errT_le C0.le e0 e1 d (a := en Q p)
  unfold Jo at a ⊢
  have : K * e = N * e + 4 * Cq * (en Q p / 2 + 2 * 1 ^ 2) * e := by rw [hK]; ring
  linarith
end
end FHE
#print axioms FHE.dom
#print axioms FHE.strict_dens
#print axioms FHE.Kl_ub
