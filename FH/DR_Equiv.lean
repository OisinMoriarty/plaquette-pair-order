/-
FH.DR_Equiv: second reading of Part D: the duplicated definitions of FH.D_Defs (suffix `_D`) and FH.F_Defs describe the same objects:
`SameFixed`/`SameP`, `Additive`/`FluxSys.Add`, `tot`, `qstar`/`conj3`, `tmean_D`/`tmean`, `pairJ`/`FluxSys.pair`, `Feasible_D`/`Feasible`,
`Clam`/`Cost`, `E1`/`QOk`, `FluxConv`/`FluxLim`. The two space-time types `Fin 3 → ℝ` and `ℝ × ℝ × ℝ` are matched by `L3`.
No axioms, no `sorry`.
-/
import FH.Together_DF
import FH.Fin_Tiles
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.DR
open FH

theorem sameP_iff {P₀ P : Params} : SameP P₀ P ↔ SameFixed P₀ P :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

theorem add_iff {l : Tile → ℝ} : FluxSys.Add l ↔ Additive l := by
  constructor
  · rintro h ⟨f, j, k1, k2⟩ ⟨h1, h2⟩
    rw [h f j k1 k2 h1 h2]; simp [Finset.sum_range_succ]; ring
  · intro h f j k1 k2 h1 h2
    rw [h ⟨f, j, k1, k2⟩ ⟨h1, h2⟩]; simp [Finset.sum_range_succ]; ring

theorem tot_eq (l : Tile → ℝ) : FluxSys.tot l = tot l := rfl
theorem conj_eq (q : V3_D → ℝ) : conj3 q = qstar q := rfl
theorem n3_sq (z : V3_D) : n3 z ^ 2 = V3_D.sq z := by
  unfold n3 V3_D.sq; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem e1_iff (q : V3_D → ℝ) : (∃ cq Cq, QOk q cq Cq) ↔ E1 q := by
  constructor
  · rintro ⟨cq, Cq, h0, h1, h2⟩
    refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, cq, Cq, h0, fun z => by rw [← n3_sq]; exact h2 z⟩
    have := h1 x y a ha (by linarith)
    have hb' : b = 1 - a := by linarith
    subst hb'
    exact this
  · rintro ⟨⟨-, h1⟩, cq, Cq, h0, h2⟩
    refine ⟨cq, Cq, h0, fun x y t h0 h1' => ?_, fun z => by rw [n3_sq]; exact h2 z⟩
    exact h1 (Set.mem_univ x) (Set.mem_univ y) h0 (by linarith : 0 ≤ 1 - t) (by ring)

/-- the coordinates -/
def L3 : V3 ≃L[ℝ] V3_D := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun z => ![z.1, z.2.1, z.2.2]
    invFun := fun x => (x 0, x 1, x 2)
    map_add' := fun a b => by ext i; fin_cases i <;> rfl
    map_smul' := fun r a => by ext i; fin_cases i <;> rfl
    left_inv := fun z => rfl
    right_inv := fun x => by ext i; fin_cases i <;> rfl }
theorem L3_apply (z : V3) : L3 z = ![z.1, z.2.1, z.2.2] := rfl
theorem L3_symm (x : V3_D) : L3.symm x = (x 0, x 1, x 2) := rfl

theorem L3_mp : MeasurePreserving (L3 : V3 → V3_D) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have h2 : MeasurePreserving (fun x : V3_D => L3.symm x) := by
    have h3 := ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp h1
    exact h3
  have h4 := h2.symm (L3.symm.toHomeomorph.toMeasurableEquiv)
  exact h4
def L3m : V3 ≃ᵐ V3_D := L3.toHomeomorph.toMeasurableEquiv
theorem L3m_coe : (L3m : V3 → V3_D) = L3 := rfl

theorem cube_pre : (L3 : V3 → V3_D) ⁻¹' cube = cube01 := by
  ext z; simp [cube, cube01, L3_apply, Set.mem_pi, Fin.forall_fin_succ, Set.mem_prod]
theorem bdry_pre : (L3 : V3 → V3_D) ⁻¹' bdry = bdry01 := by
  ext ⟨a, b, c⟩
  simp only [bdry, bdry01, cube01, Set.mem_preimage, L3_apply, Set.mem_setOf_eq, Fin.forall_fin_succ, Fin.exists_fin_succ, Set.mem_diff, Set.mem_prod,
    Set.mem_Icc, Set.mem_Ioo]
  simp
  intro h1 h1' h2 h2' h3 h3'
  constructor
  · intro h g1 g1' g2 g2' g3
    rcases h with (h | h) | (h | h) | (h | h) <;> linarith
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := hc
    have := h (lt_of_le_of_ne h1 (Ne.symm a1)) (lt_of_le_of_ne h1' a2) (lt_of_le_of_ne h2 (Ne.symm b1)) (lt_of_le_of_ne h2' b2)
      (lt_of_le_of_ne h3 (Ne.symm c1))
    exact c2 (le_antisymm h3' this)

theorem cube_meas : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
theorem lint_cube (g : V3_D → ℝ≥0∞) : ∫⁻ z in cube01, g (L3 z) = ∫⁻ x in cube, g x := by
  rw [← cube_pre]; exact L3_mp.setLIntegral_comp_preimage_emb L3m.measurableEmbedding g cube
theorem int_cube (g : V3_D → ℝ) : ∫ z in cube01, g (L3 z) = ∫ x in cube, g x := by
  rw [← cube_pre]; exact L3_mp.setIntegral_preimage_emb L3m.measurableEmbedding g cube

theorem facePt_eq (f : Face) (p : ℝ × ℝ) : L3 (facePt f p.1 p.2) = faceEmb f p := by cases f <;> rfl

theorem tmean_eq (g : V3_D → ℝ) (hg : Continuous g) (T : Tile) : tmean (fun z => g (L3 z)) T = tmean_D g T := by
  unfold tmean tmean_D unitSq
  congr 1
  have hc : Continuous fun p : ℝ × ℝ => g (faceEmb T.f p) := by
    refine hg.comp ?_
    have : (fun p : ℝ × ℝ => faceEmb T.f p) = fun p => L3 (facePt T.f p.1 p.2) := by ext1 p; rw [facePt_eq]
    rw [show faceEmb T.f = fun p => L3 (facePt T.f p.1 p.2) from this]
    refine L3.continuous.comp ?_
    cases T.f <;> simp only [facePt] <;> fun_prop
  have h1 : (T.k1 : ℝ) / 2 ^ T.j ≤ (T.k1 + 1) / 2 ^ T.j := by gcongr; linarith
  have h2 : (T.k2 : ℝ) / 2 ^ T.j ≤ (T.k2 + 1) / 2 ^ T.j := by gcongr; linarith
  rw [Measure.volume_eq_prod, setIntegral_prod]
  · rw [intervalIntegral.integral_of_le h1, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [intervalIntegral.integral_of_le h2, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [← facePt_eq]
  · exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

theorem pair_iff (l : Tile → ℝ) (g : V3_D → ℝ) (hg : Continuous g) (y : ℝ) :
    FluxSys.pair l (fun z => g (L3 z)) y ↔ Tendsto (pairJ l g) atTop (𝓝 y) := by
  unfold FluxSys.pair pairJ; simp only [tmean_eq g hg]

theorem grad_eq (g : V3_D → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : V3) (i : Fin 3) :
    grad3 (fun z => g (L3 z)) z i = fderiv ℝ g (L3 z) (Pi.single i 1) := by
  have h : fderiv ℝ (fun z => g (L3 z)) z = (fderiv ℝ g (L3 z)).comp (L3 : V3 →L[ℝ] V3_D) := by
    have := (hg.differentiable (by simp) (L3 z)).hasFDerivAt.comp z L3.hasFDerivAt
    exact this.fderiv
  unfold grad3
  rw [h]
  fin_cases i <;> simp [L3_apply] <;> congr 1 <;> ext k <;> fin_cases k <;> simp

theorem work_eq (J : V3 → V3_D) (g : V3_D → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ z in cube01, dot3 (J z) (grad3 (fun z => g (L3 z)) z) = workOf (fun x => J (L3.symm x)) g := by
  unfold workOf
  rw [← int_cube]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [dot3, grad_eq g hg, ContinuousLinearEquiv.symm_apply_apply]

theorem feasible_iff (l : Tile → ℝ) (J : V3 → V3_D) (np nm : Measure V3) :
    Feasible l J np nm ↔ Feasible_D (fun x => J (L3.symm x)) (np.map L3m) (nm.map L3m) l := by
  have hm : ∀ m : Measure V3, m.map L3m bdryᶜ = m bdry01ᶜ := fun m => by
    rw [L3m.map_apply, Set.preimage_compl, L3m_coe, bdry_pre]
  have hu : ∀ m : Measure V3, m.map L3m Set.univ = m Set.univ := fun m => by rw [L3m.map_apply, Set.preimage_univ]
  have hfin : ∀ m : Measure V3, IsFiniteMeasure (m.map L3m) ↔ m Set.univ ≠ ⊤ := fun m =>
    ⟨fun h => by rw [← hu]; exact measure_ne_top _ _, fun h => ⟨by rw [hu]; exact lt_top_iff_ne_top.2 h⟩⟩
  have hL2 : L2 (fun x => J (L3.symm x)) ↔ Measurable J ∧ ∫⁻ z in cube01, er (n3 (J z) ^ 2) ≠ ⊤ := by
    unfold L2
    rw [← lint_cube, ← lt_top_iff_ne_top]
    simp only [ContinuousLinearEquiv.symm_apply_apply, n3_sq]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => h.comp L3.symm.continuous.measurable⟩
    have := h.comp L3.continuous.measurable
    simpa [Function.comp_def] using this
  have hint : ∀ (m : Measure V3) (g : V3_D → ℝ), ∫ x, g x ∂(m.map L3m) = ∫ z, g (L3 z) ∂m := fun m g => integral_map_equiv L3m g
  have key : (∀ f : V3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → FluxSys.pair l f ((∫ z in cube01, dot3 (J z) (grad3 f z)) + (∫ z, f z ∂np) - ∫ z, f z ∂nm)) ↔
      ∀ g : V3_D → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → Tendsto (pairJ l g) atTop
        (𝓝 (workOf (fun x => J (L3.symm x)) g + ∫ x, g x ∂(np.map L3m) - ∫ x, g x ∂(nm.map L3m))) := by
    constructor
    · intro h g hg
      have := h (fun z => g (L3 z)) (hg.comp L3.contDiff)
      rw [work_eq J g hg, pair_iff l g hg.continuous] at this
      rw [hint, hint]; exact this
    · intro h f hf
      have hg : ContDiff ℝ (⊤ : ℕ∞) fun x => f (L3.symm x) := hf.comp L3.symm.contDiff
      have := h _ hg
      rw [hint, hint, ← work_eq J _ hg, ← pair_iff l _ hg.continuous] at this
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using this
  unfold Feasible Feasible_D
  rw [hL2, hfin, hfin, hm, hm, key]
  tauto

theorem tmean_one (T : Tile) : tmean_D (fun _ => 1) T = 1 := by
  rw [← tmean_eq _ continuous_const]
  unfold tmean
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h4 : (4 : ℝ) ^ T.j = 2 ^ T.j * 2 ^ T.j := by rw [← mul_pow]; norm_num
  rw [h4]; field_simp; ring

/-- the sum over a level is the total -/
theorem level_tot {l : Tile → ℝ} (h : Additive l) (j : ℕ) : ∑ T ∈ tilesAt j, l T = tot l := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, Fin.sum_tilesAt, Fin.sum_tilesAt]
    refine Finset.sum_congr rfl fun f _ => ?_
    have e : ∀ k ∈ Finset.range (2 ^ j) ×ˢ Finset.range (2 ^ j), l ⟨f, j, k.1, k.2⟩ =
        ∑ a ∈ Finset.range 2 ×ˢ Finset.range 2, l ⟨f, j + 1, 2 * k.1 + a.1, 2 * k.2 + a.2⟩ := by
      intro k hk
      simp only [Finset.mem_product, Finset.mem_range] at hk
      rw [h ⟨f, j, k.1, k.2⟩ hk, Finset.sum_product]
    rw [Finset.sum_congr rfl e, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun x _ => (2 * x.1.1 + x.2.1, 2 * x.1.2 + x.2.2)) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨⟨a, b⟩, c, d⟩ hx
      simp only [Finset.mem_product, Finset.mem_range, pow_succ] at hx ⊢; omega
    · rintro ⟨⟨a, b⟩, c, d⟩ hx ⟨⟨a', b'⟩, c', d'⟩ hx' he
      simp only [Finset.mem_product, Finset.mem_range, Prod.mk.injEq] at hx hx' he ⊢; omega
    · rintro ⟨a, b⟩ hx
      simp only [Finset.mem_product, Finset.mem_range, pow_succ] at hx
      refine ⟨((a / 2, b / 2), a % 2, b % 2), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]; omega
      · simp only [Prod.mk.injEq]; omega

/-- mass balance of a feasible pair: `νp(1) - νm(1) = ℓ(1)` -/
theorem feasible_tot {l : Tile → ℝ} (h : Additive l) {J : V3_D → V3_D} {np nm : Measure V3_D} (hf : Feasible_D J np nm l) :
    (np Set.univ).toReal - (nm Set.univ).toReal = tot l := by
  have h1 := hf.2.2.2.2.2 (fun _ => 1) contDiff_const
  have h2 : pairJ l (fun _ => 1) = fun _ => tot l := by
    ext j; unfold pairJ; simp only [tmean_one, mul_one]; exact level_tot h j
  rw [h2] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  simp [workOf] at this
  simpa [Measure.real] using this

theorem term_eq (J : V3 → V3_D) (q : V3_D → ℝ) : ∫⁻ z in cube01, er (conj3 q (J z)) = costI q (fun x => J (L3.symm x)) := by
  unfold costI; rw [← lint_cube]; simp only [ContinuousLinearEquiv.symm_apply_apply, conj_eq]

/-- **The two obstacle costs agree** on additive families. -/
theorem cost_eq (q : V3_D → ℝ) (lm : ℝ≥0∞) {l : Tile → ℝ} (hl : Additive l) : Cost q lm l = Clam q l lm := by
  classical
  have hu : ∀ m : Measure V3, m.map L3m Set.univ = m Set.univ := fun m => by rw [L3m.map_apply, Set.preimage_univ]
  -- the reaction terms
  have real : ∀ a b : ℝ≥0∞, a ≠ ⊤ → b ≠ ⊤ → a.toReal - b.toReal = tot l → a + b - er |tot l| = ENNReal.ofReal (a.toReal + b.toReal - |tot l|) := by
    intro a b ha hb _
    rw [ENNReal.ofReal_sub _ (abs_nonneg _), ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
      ENNReal.ofReal_toReal hb]
  apply le_antisymm
  · unfold Clam
    refine le_iInf fun J => le_iInf fun np => le_iInf fun nm => le_iInf fun hf => ?_
    have hmap : ∀ m : Measure V3_D, (m.map L3m.symm).map L3m = m := fun m => by
      rw [Measure.map_map L3m.measurable L3m.symm.measurable]; simp
    have hJ : (fun x => (fun z => J (L3 z)) (L3.symm x)) = J := by ext1 x; simp
    have hF : Feasible l (fun z => J (L3 z)) (np.map L3m.symm) (nm.map L3m.symm) := by
      rw [feasible_iff, hmap, hmap, hJ]; exact hf.1
    unfold Cost
    refine (iInf₂_le_of_le _ _ (iInf₂_le_of_le _ hF le_rfl)).trans ?_
    rw [term_eq, hJ, tot_eq, ← hu (np.map _), ← hu (nm.map _), hmap, hmap]
    have ht := feasible_tot hl hf.1
    have ha : np Set.univ ≠ ⊤ := by have := hf.1.2.1; exact measure_ne_top _ _
    have hb : nm Set.univ ≠ ⊤ := by have := hf.1.2.2.1; exact measure_ne_top _ _
    rw [real _ _ ha hb ht]
    refine add_le_add_left ?_ _
    split_ifs with hlm
    · obtain ⟨h1, h2, h3⟩ := hf.2 hlm
      have hz : (np Set.univ).toReal + (nm Set.univ).toReal - |tot l| ≤ 0 := by
        have n1 : 0 ≤ (np Set.univ).toReal := ENNReal.toReal_nonneg
        have n2 : 0 ≤ (nm Set.univ).toReal := ENNReal.toReal_nonneg
        rcases lt_trichotomy (tot l) 0 with h | h | h
        · have := h2 h; subst this; rw [abs_of_neg h]; simp at ht ⊢; linarith
        · rcases h3 h with h' | h' <;> subst h' <;> rw [h] at ht ⊢ <;> simp at ht ⊢ <;> simp [ht]
        · have := h1 h; subst this; rw [abs_of_pos h]; simp at ht ⊢; linarith
      rw [ENNReal.ofReal_of_nonpos hz, mul_zero]
    · exact le_rfl
  · unfold Cost
    refine le_iInf fun J => le_iInf fun np => le_iInf fun nm => le_iInf fun hF => ?_
    have hf := (feasible_iff l J np nm).1 hF
    have ht := feasible_tot hl hf
    rw [hu, hu] at ht
    have ha := hF.2.2.1
    have hb := hF.2.2.2.1
    rw [term_eq, tot_eq, real _ _ ha hb ht]
    by_cases hlm : lm = ⊤
    · by_cases hz : (np Set.univ).toReal + (nm Set.univ).toReal - |tot l| ≤ 0
      · have n1 : 0 ≤ (np Set.univ).toReal := ENNReal.toReal_nonneg
        have n2 : 0 ≤ (nm Set.univ).toReal := ENNReal.toReal_nonneg
        have hsign : (0 < tot l → nm.map L3m = 0) ∧ (tot l < 0 → np.map L3m = 0) ∧ (tot l = 0 → np.map L3m = 0 ∨ nm.map L3m = 0) := by
          have zero : ∀ m : Measure V3, m Set.univ ≠ ⊤ → (m Set.univ).toReal = 0 → m.map L3m = 0 := fun m h h' => by
            rw [← Measure.measure_univ_eq_zero, hu]; exact ((ENNReal.toReal_eq_zero_iff _).1 h').resolve_right h
          refine ⟨fun h => zero _ hb ?_, fun h => zero _ ha ?_, fun h => Or.inl (zero _ ha ?_)⟩
          · rw [abs_of_pos h] at hz; linarith
          · rw [abs_of_neg h] at hz; linarith
          · rw [h, abs_zero] at hz; linarith
        unfold Clam
        refine iInf₂_le_of_le _ _ (iInf₂_le_of_le _ ⟨hf, fun _ => hsign⟩ ?_)
        rw [if_pos hlm]; exact add_le_add_left (zero_le _) _
      · rw [hlm, ENNReal.top_mul (by simpa using hz)]; simp
    · unfold Clam
      refine iInf₂_le_of_le _ _ (iInf₂_le_of_le _ ⟨hf, fun h => absurd h hlm⟩ ?_)
      rw [if_neg hlm, hu, hu]

#print axioms feasible_iff
#print axioms cost_eq
end FH.DR
