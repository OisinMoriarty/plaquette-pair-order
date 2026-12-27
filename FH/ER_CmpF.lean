/-
FH.ER_CmpF: the Part E statements imply the versions used in Part F.
* `F_E_13`: `FH.Need_E_13 α` for `0 < α < 1`, from `E13fun` (the convergence of tile values and (E14) are proved in ER_E13);
* `F_E_15_1`: `FH.Need_E_15_1`, from `E_15_1` and the textbook facts `Sob` (density of smooth functions), with `K₁ = C_P²/4`.
-/
import FH.F_Cite1
import FH.ER_CmpBase
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## `Fin 3 → ℝ` against `ℝ × ℝ × ℝ` -/
abbrev W3 := ℝ × ℝ × ℝ
def Ph : V →L[ℝ] W3 := (ContinuousLinearMap.proj 0).prod ((ContinuousLinearMap.proj 1).prod (ContinuousLinearMap.proj 2))
def Ps : W3 →L[ℝ] V := ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ), (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))]
theorem Ph_ap (x : V) : Ph x = (x 0, x 1, x 2) := rfl
theorem Ps_Ph (x : V) : Ps (Ph x) = x := by funext i; fin_cases i <;> rfl
theorem Ph_Ps (z : W3) : Ph (Ps z) = z := rfl
def Phe : V ≃ᵐ W3 where
  toFun := Ph
  invFun := Ps
  left_inv := Ps_Ph
  right_inv := Ph_Ps
  measurable_toFun := Ph.continuous.measurable
  measurable_invFun := Ps.continuous.measurable
theorem Ph_mp : MeasurePreserving (Ph : V → W3) volume volume := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact h2.comp h1
theorem Ph_emb : MeasurableEmbedding (Ph : V → W3) := Phe.measurableEmbedding
theorem pre_cube : (Ph : V → W3) ⁻¹' FH.cube01 = Q := by
  ext x; simp [FH.cube01, Q, Ph_ap, Fin.forall_fin_succ, Set.mem_prod]
theorem pre_bdry : (Ph : V → W3) ⁻¹' FH.bdry01 = bdry := by
  ext x
  simp only [FH.bdry01, FH.cube01, bdry, Set.mem_preimage, Ph_ap, Set.mem_diff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, Set.mem_setOf_eq, Fin.forall_fin_succ, Fin.exists_fin_succ, IsEmpty.forall_iff, and_true, IsEmpty.exists_iff, or_false]
  constructor
  · rintro ⟨⟨a, b, c⟩, h⟩
    refine ⟨⟨a, b, c⟩, ?_⟩
    by_contra hc; push_neg at hc
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := hc
    exact h ⟨⟨lt_of_le_of_ne a.1 (Ne.symm a1), lt_of_le_of_ne a.2 a2⟩, ⟨lt_of_le_of_ne b.1 (Ne.symm b1), lt_of_le_of_ne b.2 b2⟩, lt_of_le_of_ne c.1 (Ne.symm c1), lt_of_le_of_ne c.2 c2⟩
  · rintro ⟨⟨a, b, c⟩, h⟩
    refine ⟨⟨a, b, c⟩, ?_⟩
    rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩
    rcases h with (h | h) | (h | h) | h | h
    · exact a1.ne' h
    · exact a2.ne h
    · exact b1.ne' h
    · exact b2.ne h
    · exact c1.ne' h
    · exact c2.ne h
theorem int_cube (g : W3 → ℝ) : ∫ z in FH.cube01, g z = ∫ x in Q, g (Ph x) := by
  rw [← pre_cube]; exact (Ph_mp.setIntegral_preimage_emb Ph_emb g _).symm
theorem lint_cube (g : W3 → ℝ≥0∞) : ∫⁻ z in FH.cube01, g z = ∫⁻ x in Q, g (Ph x) := by
  rw [← pre_cube]; exact (Ph_mp.setLIntegral_comp_preimage_emb Ph_emb g _).symm
theorem n3_sq (v : V) : FH.n3 v ^ 2 = sq v := Real.sq_sqrt (sq_nn v)
theorem conj3_eq (q : V → ℝ) : FH.conj3 q = conj q := by
  funext y; unfold FH.conj3 conj; rw [sSup_range]
  exact iSup_congr fun z => by rw [show FH.dot3 z y = dot y z from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
theorem sm_down {f : W3 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) : Smooth fun x => f (Ph x) := h.comp Ph.contDiff
theorem sm_up {f : V → ℝ} (h : Smooth f) : ContDiff ℝ (⊤ : ℕ∞) fun z => f (Ps z) := ContDiff.comp h Ps.contDiff
theorem grad_down {f : W3 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) (x : V) : grad (fun x => f (Ph x)) x = FH.grad3 f (Ph x) := by
  have h1 : HasFDerivAt (fun x => f (Ph x)) ((fderiv ℝ f (Ph x)).comp Ph) x :=
    (h.differentiable (by simp) (Ph x)).hasFDerivAt.comp x Ph.hasFDerivAt
  funext i
  unfold grad; rw [h1.fderiv]
  fin_cases i
  · change fderiv ℝ f (Ph x) (Ph (Pi.single 0 1)) = fderiv ℝ f (Ph x) (1, 0, 0); congr 1
  · change fderiv ℝ f (Ph x) (Ph (Pi.single 1 1)) = fderiv ℝ f (Ph x) (0, 1, 0); congr 1
  · change fderiv ℝ f (Ph x) (Ph (Pi.single 2 1)) = fderiv ℝ f (Ph x) (0, 0, 1); congr 1
theorem fpF (a : Face) (p : P2) : FH.facePt (fc a) (p 0) (p 1) = Ph (fpt a p) := by
  obtain ⟨i, b⟩ := a
  fin_cases i <;> cases b <;> rfl
theorem tmeanF {f : W3 → ℝ} (hf : Continuous f) {j : ℕ} (P : Dy j) : FH.tmean f (tl P) = tme (fun x => f (Ph x)) P := by
  unfold FH.tmean tme tint
  congr 1
  have h2 : (0:ℝ) < 2 ^ j := by positivity
  set a : Fin 2 → ℝ := fun i => ((P.2 i : ℕ) : ℝ) / 2 ^ j with ha
  set b : Fin 2 → ℝ := fun i => (((P.2 i : ℕ) : ℝ) + 1) / 2 ^ j with hb
  have hab : ∀ i, a i ≤ b i := fun i => by simp only [ha, hb]; gcongr; linarith
  let G : ℝ × ℝ → ℝ := fun p => f (FH.facePt (fc P.1) p.1 p.2)
  have hG : Continuous G := by
    refine hf.comp ?_
    cases fc P.1 <;> (simp only [FH.facePt]; fun_prop)
  have h := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) G (Set.Ico (a 0) (b 0) ×ˢ Set.Ico (a 1) (b 1))
  have e : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹' (Set.Ico (a 0) (b 0) ×ˢ Set.Ico (a 1) (b 1)) = tile P := by
    ext p
    simp only [Set.mem_preimage, tile, Set.mem_prod, Set.mem_Ico, Set.mem_setOf_eq, Fin.forall_fin_two]
    rfl
  rw [e] at h
  have h3 : ∫ p in Set.Ico (a 0) (b 0) ×ˢ Set.Ico (a 1) (b 1), G p = ∫ u in a 0..b 0, ∫ v in a 1..b 1, G (u, v) := by
    have hi : IntegrableOn G (Set.Ico (a 0) (b 0) ×ˢ Set.Ico (a 1) (b 1)) (volume.prod volume) :=
      ((hG.continuousOn (s := Set.Icc (a 0, a 1) (b 0, b 1))).integrableOn_compact isCompact_Icc).mono_set fun p hp => ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩
    rw [Measure.volume_eq_prod, setIntegral_prod _ hi, intervalIntegral.integral_of_le (hab 0), integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    rw [intervalIntegral.integral_of_le (hab 1), integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
  refine h3.symm.trans (h.symm.trans (setIntegral_congr_fun (meas_tile P) fun p _ => congrArg f (fpF P.1 p)))
theorem pairF {f : W3 → ℝ} (hf : Continuous f) (l : FH.Tile → ℝ) (j : ℕ) : ∑ T ∈ FH.tilesAt j, l T * FH.tmean f T = pairJ (toF l) j fun x => f (Ph x) := by
  rw [sum_ta, pairJ_eq]; exact Finset.sum_congr rfl fun P _ => by rw [tmeanF hf]; rfl
theorem totF (l : FH.Tile → ℝ) : FH.FluxSys.tot l = tot (toF l) := by unfold FH.FluxSys.tot; rw [sum_ta]; rfl
theorem four {g : ℕ → ℕ → ℝ} : ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, g a b = g 0 0 + g 1 0 + g 0 1 + g 1 1 := by simp [Finset.sum_range_succ]; ring
theorem addF (l : FH.Tile → ℝ) : FH.FluxSys.Add l ↔ Additive (toF l) := by
  constructor
  · intro h j P
    have h1 := h (fc P.1) j (P.2 0) (P.2 1) (P.2 0).2 (P.2 1).2
    have h2 := sum_children P l; rw [four] at h2
    exact h1.trans h2.symm
  · intro h f j k1 k2 h1 h2
    have h3 := h j (ut ⟨f, j, k1, k2⟩ ⟨h1, h2⟩)
    have h4 := sum_children (ut ⟨f, j, k1, k2⟩ ⟨h1, h2⟩) l; rw [four] at h4
    have h5 : toF l j (ut ⟨f, j, k1, k2⟩ ⟨h1, h2⟩) = l ⟨f, j, k1, k2⟩ := congrArg l (tl_ut _ _)
    rw [h5] at h3
    refine h3.trans (h4.trans ?_)
    have h6 : fc (ut ⟨f, j, k1, k2⟩ ⟨h1, h2⟩).1 = f := fc_fc' f
    rw [h6]; rfl
theorem h1_down {f : W3 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) :
    Real.sqrt (∫ z in FH.cube01, (f z ^ 2 + FH.n3 (FH.grad3 f z) ^ 2)) = h1 (fun x => f (Ph x)) (grad fun x => f (Ph x)) := by
  have hs := sm_down h
  unfold h1 en
  rw [int_cube, ← integral_add (L2s_cont hs.continuous).isq (L2v_cont (grad_cont' hs)).isq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [n3_sq, grad_down h]

/-! ## E.13 -/
theorem F_E_13 (S : Sob) (h13 : E13fun) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : FH.Need_E_13 α := by
  obtain ⟨C, hC, h13⟩ := h13 α hα hα1
  refine ⟨C, hC, fun A a J om _ ha ha0 hJ h15 hk => ?_⟩
  have hadd : ∀ n, Additive (toF (om n)) := fun n => (addF _).1 fun f j k1 k2 h1 h2 => by
    rw [hk n ⟨f, j, k1, k2⟩ h1 h2]; simp [FH.kids]; ring
  have h15' : ∀ᶠ n in atTop, E15a α (a n) A (J n) (toF (om n)) := by
    filter_upwards [h15] with n hn
    refine le_trans (le_of_eq ?_) hn
    unfold FH.E15sum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_ta]; congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    change min _ (((2:ℝ) ^ j)⁻¹ * |om n (tl P)| / a n) = min _ (|om n (tl P)| / (a n * 2 ^ j))
    congr 1
    rw [div_mul_eq_div_div_swap, inv_mul_eq_div]
  obtain ⟨s, hs, l, hl, hla, h14⟩ := E13_flux hα ha ha0 hJ h15' hadd
  obtain ⟨ℓ, h1, h2, _, _⟩ := h13 A l hla h14
  refine ⟨s, hs, fromF l, fun T h1 h2 => ?_, (addF _).2 (by rw [toF_fromF]; exact hla), fun J => ?_, fun f hf => ⟨ℓ fun x => f (Ph x), ?_, ?_⟩⟩
  · have h3 := hl T.j (ut T ⟨h1, h2⟩)
    have e1 : ∀ n, toF (om (s n)) T.j (ut T ⟨h1, h2⟩) = om (s n) T := fun n => congrArg (om (s n)) (tl_ut T _)
    have e2 : fromF l T = l T.j (ut T ⟨h1, h2⟩) := by unfold fromF; rw [dif_pos (show Vld T from ⟨h1, h2⟩)]
    simp only [e1] at h3; rw [e2]; exact h3
  · refine le_trans (le_of_eq ?_) (h14 J)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_ta]; congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    have : fromF l (tl P) = l j P := congrFun (congrFun (toF_fromF l) j) P
    rw [this]
  · have h3 := h2 _ (sm_down hf)
    unfold FH.FluxSys.pair; simp only [pairF hf.continuous, toF_fromF]; exact h3
  · rw [h1_down hf]; exact h1.bd _ _ (S.smW _ (sm_down hf))

/-! ## E.15(1) -/
theorem Cost_le {q : V → ℝ} {l : FH.Tile → ℝ} {ℓ : (V → ℝ) → ℝ} (hr : Rep (toF l) ℓ) (h1 : ℓ one = FH.FluxSys.tot l) {σ : ℝ} (hσ : SgnOk σ (ℓ one)) (lam : ℝ≥0∞) :
    FH.Cost q lam l ≤ Cl q ℓ σ lam := by
  have key : ∀ (J : V → V) (ν : SM), Feas ℓ J ν → FH.Cost q lam l ≤ cost q J + lam * (ν.p Set.univ + ν.n Set.univ - er |ℓ one|) := by
    intro J ν h
    have := ν.fp; have := ν.fn
    have mu : ∀ μ : Measure V, (μ.map Ph) Set.univ = μ Set.univ := fun μ => by rw [Ph_emb.map_apply, Set.preimage_univ]
    have mb : ∀ μ : Measure V, (μ.map Ph) FH.bdry01ᶜ = μ bdryᶜ := fun μ => by rw [Ph_emb.map_apply, Set.preimage_compl, pre_bdry]
    unfold FH.Cost
    refine iInf_le_of_le (fun z => J (Ps z)) (iInf_le_of_le (ν.p.map Ph) (iInf_le_of_le (ν.n.map Ph) (iInf_le_of_le ?_ ?_)))
    · refine ⟨h.1.1.comp Ps.continuous.measurable, ?_, by rw [mu]; exact measure_ne_top _ _, by rw [mu]; exact measure_ne_top _ _, by rw [mb]; exact ν.sp, by rw [mb]; exact ν.sn, fun f hf => ?_⟩
      · rw [lint_cube]; simp only [n3_sq, Ps_Ph]; exact h.1.2.ne
      · have h2 := hr _ (sm_down hf)
        unfold FH.FluxSys.pair; simp only [pairF hf.continuous]
        rw [int_cube, Ph_emb.integral_map, Ph_emb.integral_map]
        have h3 := h.2 _ (sm_down hf)
        unfold ip SM.int at h3
        simp only [grad_down hf] at h3
        simp only [Ps_Ph]
        rw [← h3] at h2
        have e : ∀ a b c : ℝ, a + b - c = a + (b - c) := fun a b c => by ring
        rw [e]; exact h2
    · rw [lint_cube, mu, mu, conj3_eq, h1]; simp only [Ps_Ph]; exact le_rfl
  have fin : ∀ ν : SM, ν.p Set.univ + ν.n Set.univ - er |ℓ one| = er (ν.tv - |ℓ one|) := fun ν => by
    have := ν.fp; have := ν.fn
    unfold SM.tv er
    rw [ENNReal.ofReal_sub _ (abs_nonneg _), ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  by_cases hl : lam = ⊤
  · rw [hl, Cl_top, ← hl]
    refine le_iInf fun J => le_iInf fun ν => le_iInf fun h => (key J ν h.1).trans (le_of_eq ?_)
    have hm := h.1.mass
    have : ν.tv - |ℓ one| = 0 := by
      unfold SM.tv; rw [← hσ.2]
      rcases hσ.1 with hs | hs
      · rw [h.2.1 hs] at hm ⊢; rw [hs]; simp at hm ⊢; linarith
      · rw [h.2.2 hs] at hm ⊢; rw [hs]; simp at hm ⊢; linarith
    rw [fin, this]; simp [er]
  · rw [Cl_fin _ _ _ hl]
    refine le_iInf fun J => le_iInf fun ν => le_iInf fun h => (key J ν h).trans (le_of_eq ?_)
    rw [fin]
theorem CP_pos : 0 < CP := Real.sqrt_pos.2 (by positivity)
theorem test_face {η : V → ℝ} (h : Test Q η) (a : Face) (p : P2) : η (fpt a p) = 0 := by
  by_contra hc
  have h1 := h.2.2 (subset_tsupport _ hc) a.1
  have h2 : fpt a p a.1 = lev a.2 := by simp only [fpt, Fin.insertNth_apply_same]
  rw [h2] at h1; unfold lev at h1; split_ifs at h1 <;> linarith [h1.1, h1.2]
theorem F_E_15_1 (S : Sob) (h : E_15_1) : FH.Need_E_15_1 := by
  refine ⟨CP ^ 2 / 4, by have := CP_pos; positivity, fun q cq Cq hq l N hN hl hd lam => ?_⟩
  have hla := (addF l).1 hl
  have ex : ∀ f, Smooth f → ∃ y, Tendsto (fun j => pairJ (toF l) j f) atTop (𝓝 y) ∧ |y| ≤ N * h1 f (grad f) := by
    intro f hf
    obtain ⟨y, h1', h2⟩ := hd _ (sm_up hf)
    have e : (fun x => f (Ps (Ph x))) = f := funext fun x => by rw [Ps_Ph]
    unfold FH.FluxSys.pair at h1'
    simp only [pairF (sm_up hf).continuous] at h1'
    rw [h1_down (sm_up hf)] at h2
    rw [e] at h1' h2
    exact ⟨y, h1', h2⟩
  set L : (V → ℝ) → ℝ := fun f => limUnder atTop fun j => pairJ (toF l) j f
  have hL : ∀ f, Smooth f → Tendsto (fun j => pairJ (toF l) j f) atTop (𝓝 (L f)) := fun f hf => by
    obtain ⟨y, h1', _⟩ := ex f hf; exact tendsto_nhds_limUnder ⟨y, h1'⟩
  have padd : ∀ f g : V → ℝ, Continuous f → Continuous g → ∀ j, pairJ (toF l) j (fun x => f x + g x) = pairJ (toF l) j f + pairJ (toF l) j g := fun f g hf hg j => by
    unfold pairJ; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    unfold tint; rw [integral_add (face_int' hf P.1 (tile_sub P)) (face_int' hg P.1 (tile_sub P))]; ring
  have psm : ∀ (c : ℝ) (f : V → ℝ) (j), pairJ (toF l) j (fun x => c * f x) = c * pairJ (toF l) j f := fun c f j => by
    unfold pairJ; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    unfold tint; rw [integral_const_mul]; ring
  obtain ⟨ℓ, hH, hext⟩ := Hm_ext S (L := L) hN
    (fun f g hf hg => tendsto_nhds_unique (hL _ (hf.add' hg)) (by simp only [padd f g hf.continuous hg.continuous]; exact (hL f hf).add (hL g hg)))
    (fun c f hf => tendsto_nhds_unique (hL _ (hf.cmul c)) (by simp only [psm]; exact (hL f hf).const_mul c))
    (fun f hf => by obtain ⟨y, h1', h2⟩ := ex f hf; rwa [tendsto_nhds_unique (hL f hf) h1'])
    (fun η hη => tendsto_nhds_unique (hL η hη.1) (by
      have : (fun j => pairJ (toF l) j η) = fun _ => 0 := funext fun j => Finset.sum_eq_zero fun P _ => by unfold tint; simp [test_face hη]
      rw [this]; exact tendsto_const_nhds))
  have hrep : Rep (toF l) ℓ := fun f hf => by rw [hext f hf]; exact hL f hf
  have hone : ℓ one = FH.FluxSys.tot l := by
    rw [totF]; have h1' := hrep one smooth_one; simp only [pairJ_one hla] at h1'; exact tendsto_nhds_unique h1' tendsto_const_nhds
  have hE1 : E1 q cq Cq := by
    refine ⟨hq.1, ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩, fun z => by have := (hq.2.2 z).1; rwa [n3_sq] at this, fun z => by have := (hq.2.2 z).2; rwa [n3_sq] at this⟩
    have h1' := hq.2.1 x y s hs (by linarith)
    rw [show 1 - s = t by linarith] at h1'
    exact h1'
  obtain ⟨σ, hσ⟩ : ∃ σ, SgnOk σ (ℓ one) := by
    rcases le_total 0 (ℓ one) with h0 | h0
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h0, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h0]; ring⟩
  refine (Cost_le hrep hone hσ lam).trans (((h q cq Cq ℓ N σ ⟨hE1, hH, hσ⟩).1 lam).trans (le_of_eq ?_))
  unfold er FH.er; congr 1; field_simp
#print axioms F_E_13
#print axioms F_E_15_1
end FHE
