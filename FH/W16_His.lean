/-
FH.W16_His. Bochner form of `PD.muB_lint`: the integral over the ordinary histories with marks and veto is a sum over the labels at time 0 of
integrals over the words of ordinary events, with the density `PD.go` (`his_lab`). No axioms, no `sorry`.
-/
import FH.W16_Term
import FH.PD_B3
open MeasureTheory FH.AR FH.HI FH.PA FH.PB FH.PD FH.PE FH.C86Z FH.C86Z.Physical FH.W13
open FHG (er)
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical
section wd
variable {A : Type}
theorem mk_emb (c : Σ n : ℕ, Fin n → A) : MeasurableEmbedding (Sigma.mk (β := fun c : (Σ n : ℕ, Fin n → A) => (Fin c.1 → ℝ)) c) := by
  refine ⟨sigma_mk_injective, mk_m c, fun s hs => sg_set fun c' => ?_⟩
  by_cases h : c = c'
  · subst h
    have : {u | (⟨c, u⟩ : Wd A) ∈ Sigma.mk (β := fun c : (Σ n : ℕ, Fin n → A) => (Fin c.1 → ℝ)) c '' s} = s := by
      ext u; exact ⟨fun ⟨v, hv, e⟩ => by rw [← eq_of_heq (Sigma.mk.inj_iff.1 e).2]; exact hv, fun h => ⟨u, h, rfl⟩⟩
    rw [this]; exact hs
  · have : {u | (⟨c', u⟩ : Wd A) ∈ Sigma.mk (β := fun c : (Σ n : ℕ, Fin n → A) => (Fin c.1 → ℝ)) c '' s} = ∅ := by
      ext u; exact ⟨fun ⟨v, hv, e⟩ => h (Sigma.mk.inj_iff.1 e).1, fun h => h.elim⟩
    rw [this]; exact MeasurableSet.empty
theorem lint_WM (β : ℝ) (F : Wd A → ℝ≥0∞) : ∫⁻ w, F w ∂WM A β = ∑' n : ℕ, ∑' l : Fin n → A, ∫⁻ t in Simp n β, F ⟨⟨n, l⟩, t⟩ := by
  unfold WM; rw [lintegral_sum_measure, ENNReal.tsum_sigma']
  exact tsum_congr fun n => tsum_congr fun l => (mk_emb _).lintegral_map _
theorem int_WM [Countable A] (β : ℝ) {F : Wd A → ℂ} (h : Integrable F (WM A β)) : ∫ w, F w ∂WM A β = ∑' n : ℕ, ∑' l : Fin n → A, ∫ t in Simp n β, F ⟨⟨n, l⟩, t⟩ := by
  unfold WM at h ⊢
  have hs := hasSum_integral_measure h
  rw [← hs.tsum_eq, hs.summable.tsum_sigma]
  exact tsum_congr fun n => tsum_congr fun l => (mk_emb _).integral_map _
end wd
section his
variable {d J : ℕ} [NeZero d] [NeZero J]
/-- history of a word -/
def hw (G : List (ℝ × Ac d)) (α : KT d) (e : Wd (EvT d)) : Hs d := hc G α e.1.2 e.2
lemma hw_meas (G : List (ℝ × Ac d)) (α : KT d) : Measurable (hw G α) := sg_meas fun c => hc_meas G α c.2
def rd (P : Params) (J : ℕ) (g : ℝ) (ω : Hs d) : ℝ≥0∞ := er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True))
lemma rd_meas (P : Params) (g : ℝ) : Measurable (rd (d := d) P J g) :=
  ENNReal.measurable_ofReal.comp ((nm_meas fun c => ∏ i, am P g (c.2.2 i)).mul (Real.measurable_exp.comp (ocR_meas.const_mul _)))
def wv (P : Params) (J : ℕ) (g : ℝ) (V : Set (Hs d)) (ω : Hs d) : ℝ≥0∞ := if (Can J ω ∧ cls J ω) ∧ ω ∈ V then rd P J g ω else 0
lemma wv_meas (P : Params) (g : ℝ) {V : Set (Hs d)} (hV : MeasurableSet V) : Measurable (wv P J g V) :=
  Measurable.ite ((can_meas.inter cls_meas).inter hV) (rd_meas P g) measurable_const
theorem muB_eq (P : Params) (g : ℝ) (G : Finset (MkB d J)) {V : Set (Hs d)} (hV : MeasurableSet V) :
    ((muB P J g G).map Subtype.val).restrict V = ∑ α : KT d, ((WM (EvT d) J).withDensity fun e => wv P J g V (hw (unB G) α e)).map (hw (unB G) α) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.map_apply measurable_subtype_coe (hs.inter hV)]
  have mI : Measurable ((s ∩ V).indicator fun _ : Hs d => (1:ℝ≥0∞)) := measurable_const.indicator (hs.inter hV)
  have l := muB_lint P g G mI
  have e1 : ∫⁻ ω : HB d J, (s ∩ V).indicator (fun _ : Hs d => (1:ℝ≥0∞)) ω.1 ∂muB P J g G = muB P J g G (Subtype.val ⁻¹' (s ∩ V)) := by
    rw [← lintegral_indicator_one (measurable_subtype_coe (hs.inter hV))]; rfl
  rw [← e1, l, Measure.finset_sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Measure.map_apply (hw_meas _ α) hs, withDensity_apply _ (hw_meas _ α hs), ← lintegral_indicator (hw_meas _ α hs), lint_WM]
  refine tsum_congr fun n => (tsum_fintype _).symm.trans (tsum_congr fun ev => lintegral_congr fun t => ?_)
  show _ = if hc (unB G) α ev t ∈ s then wv P J g V (hc (unB G) α ev t) else 0
  unfold wv rd
  by_cases a : Can J (hc (unB G) α ev t) ∧ cls J (hc (unB G) α ev t) <;> by_cases c : hc (unB G) α ev t ∈ s <;> by_cases c' : hc (unB G) α ev t ∈ V <;>
    simp only [a, c, c', Set.indicator, Set.mem_inter_iff, and_true, and_false, true_and, false_and, if_true, if_false, mul_one, mul_zero]
theorem his_int (P : Params) (g : ℝ) (G : Finset (MkB d J)) {V : Set (Hs d)} (hV : MeasurableSet V) {f : Hs d → ℂ} (mf : Measurable f) (hf : Integrable (fun ω : HB d J => f ω.1) (muB P J g G)) :
    ∫ ω : HB d J, (if ω.1 ∈ V then f ω.1 else 0) ∂muB P J g G = ∑ α : KT d, ∫ e, ((wv P J g V (hw (unB G) α e)).toReal : ℂ) * f (hw (unB G) α e) ∂WM (EvT d) J := by
  have i0 : Integrable f (((muB P J g G).map Subtype.val).restrict V) := by
    refine Integrable.restrict ?_
    exact (integrable_map_measure mf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).2 hf
  have e0 : ∫ ω : HB d J, (if ω.1 ∈ V then f ω.1 else 0) ∂muB P J g G = ∫ ω, f ω ∂((muB P J g G).map Subtype.val).restrict V := by
    rw [← integral_indicator hV, integral_map measurable_subtype_coe.aemeasurable (mf.indicator hV).aestronglyMeasurable]; rfl
  rw [e0]; rw [muB_eq P g G hV] at i0 ⊢
  rw [integral_finset_sum_measure fun α _ => (integrable_finset_sum_measure.1 i0) α (Finset.mem_univ α)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_map (hw_meas _ α).aemeasurable mf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (f := fun e => wv P J g V (hw (unB G) α e)) ((wv_meas P g hV).comp (hw_meas _ α)) (Filter.Eventually.of_forall fun e => ?_)]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    exact Complex.real_smul
  · dsimp only; unfold wv rd; split_ifs
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
end his
section model
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
/-- merged list of a word of ordinary events and a configuration -/
def Mw (θ : (𝐘).Ω) (e : Wd (EvT d)) : List (ℝ × Itm b ε hor d) := Mt b ε hor d θ e.1.2 e.2
/-- ordinary density of the merged list -/
def gw (g : ℝ) (θ : (𝐘).Ω) (γ : Sl d → b.Λ) (e : Wd (EvT d)) : ℝ :=
  gR b ε hor d g θ * go (Fst b ε hor) (Cst b ε hor P g FHG.Fld.zero) (aL b P.μ FHG.Fld.zero) (Mw b ε hor d θ e) 0 γ J γ
/-- the word avoids the times of the vertices -/
def Gd' (θ : (𝐘).Ω) (e : Wd (EvT d)) : Prop := e.2 ∈ Simp e.1.1 J ∧ ∀ i k, e.2 i ≠ θ.2 k
theorem ae_gd (θ : (𝐘).Ω) : ∀ᵐ e ∂WM (EvT d) J, Gd' b ε hor d J θ e := by
  unfold WM; rw [Measure.ae_sum_iff]; intro c
  rw [(mk_emb c).ae_map_iff]; exact ae_good b ε hor d J θ c.1
theorem hw_eq {θ : (𝐘).Ω} (hθ : θ.2 ∈ Simp θ.1.1 J) {e : Wd (EvT d)} (h : Gd' b ε hor d J θ e) (α : KT d) :
    hw (unB (mkB b ε hor d J (θ, false))) α e = mkH α (exL b ε hor (Mw b ε hor d θ e)) := hc_L b ε hor d J e.1.2 hθ h.1 h.2 α
lemma wR_zero (ω : Hs d) : wR P d J FHG.Fld.zero ω = 1 := by
  have : ∀ a : Ac d, taR d FHG.Fld.zero a = 1 := fun a => by
    cases a with
    | inl e => show Real.exp (dsp FHG.Fld.zero e.1) * (1 + FHG.Fld.zero.s * _) = 1; cases e.1 <;> simp [dsp, FHG.Fld.zero]
    | inr p => rfl
  unfold wR; simp only [this]; simp [FHG.Fld.zero]
theorem wv_go (hD : D.Good) (hτ : P.τ = D.τ) {g : ℝ} (hg : 0 ≤ g) {θ : (𝐘).Ω} (vd : Valid true θ) (hθ : θ.2 ∈ Simp θ.1.1 J) {e : Wd (EvT d)} (h : Gd' b ε hor d J θ e) (α : KT d) :
    (wv P J g {ω | V0 b ε hor θ ω} (hw (unB (mkB b ε hor d J (θ, false))) α e)).toReal = if okA b d θ.1.2.2 α then gw b ε P hor d J g θ (gam b d θ.1.2.2 α) e else 0 := by
  have hf : ∀ x l, θ.1.2.2 x = some l → b.succ l = false := vd.fail
  rw [hw_eq b ε hor d J hθ h]
  have w := L_wt b ε P hor d J FHG.Fld.zero g e.1.2 hθ h.1 h.2 hg α
  have v := L_V0 b ε hor d J e.1.2 hθ h.1 h.2 α
  have cn := L_can b ε hor d J e.1.2 hθ h.1 h.2 α
  have mw : Mt b ε hor d θ e.1.2 e.2 = Mw b ε hor d θ e := rfl
  rw [mw] at w v cn
  have K1 : Real.exp (-(FHG.Fld.zero.v * P.ν * FHG.tvol d J)) = 1 := by simp [FHG.Fld.zero]
  rw [wR_zero, K1] at w
  have w : (if cls J (mkH α (exL b ε hor (Mw b ε hor d θ e))) then rd P J g (mkH α (exL b ε hor (Mw b ε hor d θ e))) else 0) = er (go stA (cA P g FHG.Fld.zero) (aA P FHG.Fld.zero) (exL b ε hor (Mw b ε hor d θ e)) 0 α J α) := by
    have o : er 1 = 1 := ENNReal.ofReal_one
    rw [o, one_mul] at w; rw [← w]; unfold rd; congr 1; exact (mul_one _).symm
  have e1 : wv P J g {ω | V0 b ε hor θ ω} (mkH α (exL b ε hor (Mw b ε hor d θ e))) = if V0 b ε hor θ (mkH α (exL b ε hor (Mw b ε hor d θ e))) then er (go stA (cA P g FHG.Fld.zero) (aA P FHG.Fld.zero) (exL b ε hor (Mw b ε hor d θ e)) 0 α J α) else 0 := by
    rw [← w]; unfold wv
    have cn : Can J (mkH α (exL b ε hor (Mw b ε hor d θ e))) := cn
    by_cases a : cls J (mkH α (exL b ε hor (Mw b ε hor d θ e))) <;> by_cases c : V0 b ε hor θ (mkH α (exL b ε hor (Mw b ε hor d θ e))) <;> simp [cn, a, c]
  rw [e1]
  by_cases o : okA b d θ.1.2.2 α
  · have l := L_lab b ε P hor d J FHG.Fld.zero g e.1.2 hθ h.1 h.2 hD hτ vd (gam b d θ.1.2.2 α) (gam_mk b ε hor d hf α)
    rw [gam_lp b d hf o] at l
    have l : (if Vet b ε hor (Mw b ε hor d θ e) θ.1.2.2 then go stA (cA P g FHG.Fld.zero) (aA P FHG.Fld.zero) (exL b ε hor (Mw b ε hor d θ e)) 0 α J α else 0) = gw b ε P hor d J g θ (gam b d θ.1.2.2 α) e := l
    rw [if_pos o, ← l]
    by_cases ve : Vet b ε hor (Mw b ε hor d θ e) θ.1.2.2
    · rw [if_pos ve] at l ⊢; rw [if_pos (v.2 ⟨ve, o⟩)]
      refine ENNReal.toReal_ofReal ?_
      rw [l]; refine mul_nonneg (gR_nn b ε hor d g hg θ) (go_nn _ _ _ (fun z => ?_) _ _ _ _ _)
      cases z with
      | inl z => exact mul_nonneg (mul_nonneg (by have := P.hτ; cases z.1 <;> unfold amplitude <;> positivity) (Real.exp_pos _).le) (by simp [FHG.Fld.zero])
      | inr z => exact zero_le_one
    · rw [if_neg ve, if_neg fun q => ve (v.1 q).1]; rfl
  · rw [if_neg o, if_neg fun q => o (v.1 q).2]; rfl
/-- **sum over the labels at time 0** -/
theorem his_lab (hD : D.Good) (hτ : P.τ = D.τ) {g : ℝ} (hg : 0 ≤ g) {θ : (𝐘).Ω} (vd : Valid true θ) (hθ : θ.2 ∈ Simp θ.1.1 J) {f : Hs d → ℂ} (mf : Measurable f)
    (hf : Integrable (fun ω : HB d J => f ω.1) (muB P J g (mkB b ε hor d J (θ, false)))) :
    ∫ ω : HB d J, (if veto b ε hor d J ω.1 θ then f ω.1 else 0) ∂muB P J g (mkB b ε hor d J (θ, false)) =
      ∑ γ : Sl d → b.Λ, if mk (Y := 𝐘) γ = θ.1.2.2 then ∫ e, (gw b ε P hor d J g θ γ e : ℂ) * f (mkH (lp b γ) (exL b ε hor (Mw b ε hor d θ e))) ∂WM (EvT d) J else 0 := by
  have hfl : ∀ x l, θ.1.2.2 x = some l → b.succ l = false := vd.fail
  have e0 : ∫ ω : HB d J, (if veto b ε hor d J ω.1 θ then f ω.1 else 0) ∂muB P J g (mkB b ε hor d J (θ, false)) = ∫ ω : HB d J, (if ω.1 ∈ {ω | V0 b ε hor θ ω} then f ω.1 else 0) ∂muB P J g (mkB b ε hor d J (θ, false)) := by
    refine integral_congr_ae ((ae_mkd b ε P hor d J g hθ).mono fun ω h => ?_)
    exact if_congr (veto_iff b ε hor J hθ h) rfl rfl
  rw [e0, his_int P g _ (V0_meas b ε hor d θ) mf hf]
  have e1 : ∀ α : KT d, ∫ e, ((wv P J g {ω | V0 b ε hor θ ω} (hw (unB (mkB b ε hor d J (θ, false))) α e)).toReal : ℂ) * f (hw (unB (mkB b ε hor d J (θ, false))) α e) ∂WM (EvT d) J =
      if okA b d θ.1.2.2 α then ∫ e, (gw b ε P hor d J g θ (gam b d θ.1.2.2 α) e : ℂ) * f (mkH α (exL b ε hor (Mw b ε hor d θ e))) ∂WM (EvT d) J else 0 := fun α => by
    have q := (ae_gd b ε hor d J θ).mono fun e h => by
      show ((wv P J g {ω | V0 b ε hor θ ω} (hw (unB (mkB b ε hor d J (θ, false))) α e)).toReal : ℂ) * f (hw (unB (mkB b ε hor d J (θ, false))) α e) = ((if okA b d θ.1.2.2 α then gw b ε P hor d J g θ (gam b d θ.1.2.2 α) e else 0 : ℝ) : ℂ) * f (mkH α (exL b ε hor (Mw b ε hor d θ e)))
      rw [wv_go b ε P hor d J hD hτ hg vd hθ h, hw_eq b ε hor d J hθ h]
    rw [integral_congr_ae q]; split_ifs
    · rfl
    · simp
  simp only [e1]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun α _ => gam b d θ.1.2.2 α) (fun γ _ => lp b γ) (fun α h => ?_) (fun γ h => ?_) (fun α h => ?_) (fun γ h => ?_) fun α h => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, gam_mk b ε hor d hfl α⟩
  · have h := (Finset.mem_filter.1 h).2; have k : okA b d θ.1.2.2 (lp b γ) := by { rw [← h]; exact lp_ok b ε hor d γ }
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩
  · exact gam_lp b d hfl (Finset.mem_filter.1 h).2
  · have h := (Finset.mem_filter.1 h).2; dsimp only; rw [← h]; exact gam_inv b ε hor d γ
  · dsimp only; rw [gam_lp b d hfl (Finset.mem_filter.1 h).2]
end model
end FH.W16
#print axioms FH.W16.his_lab
