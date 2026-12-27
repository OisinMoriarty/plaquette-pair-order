/-
TT: integrals against the one-cube kernel are translation covariant, first for pairs of measurable
functions, then for arbitrary functions.
-/
import FH.TT_Ker
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J]

open Classical in
def FF (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) (H : Hs d → ℝ≥0∞) {n : ℕ}
    (b : Lb d n) (t : Fin n → ℝ) : ℝ≥0∞ :=
  if okL J Q b ∧ inTs J Q t then Kf P g Q H e (gl Q G e b t) else 0

theorem inTs_meas (Q : Box) (n : ℕ) : MeasurableSet {t : Fin n → ℝ | inTs J Q t} :=
  mall fun i => by
    have mi : Measurable fun t : Fin n → ℝ => t i := measurable_pi_apply i
    exact mi (inT_meas (J:=J) Q)

theorem FF_meas (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) {H : Hs d → ℝ≥0∞}
    (hH : Measurable H) {n : ℕ} (b : Lb d n) : Measurable (FF P g Q G e H b) := by
  classical
  by_cases ok : okL J Q b
  · have m : Measurable fun t : Fin n → ℝ => Kf P g Q H e (glu Q G e ⟨⟨n,b⟩,ok⟩ t) :=
      (Kf_meas P g Q hH).comp (measurable_const.prodMk ((glu_meas Q G ⟨⟨n,b⟩,ok⟩).comp (measurable_const.prodMk measurable_id)))
    have : FF P g Q G e H b = fun t => if inTs J Q t then Kf P g Q H e (glu Q G e ⟨⟨n,b⟩,ok⟩ t) else 0 := by
      funext t; unfold FF; exact if_congr (and_iff_right ok) rfl rfl
    rw [this]
    exact Measurable.ite (inTs_meas Q n) m measurable_const
  · have : FF P g Q G e H b = fun _ => 0 := by funext t; exact if_neg fun q => ok q.1
    rw [this]; exact measurable_const

theorem ker_free (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) {e : ExB d J} (hR : Rok Q e)
    {H : Hs d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω : HB d J, H ω.1 ∂kerC P g Q G e =
      ∑' n : ℕ, ∑' b : Lb d n, ∫⁻ t in AR.Simp n J, FF P g Q G e H b t := by
  classical
  rw [ker_lint P g Q G e hH,if_pos hR]
  let f : (Σ n : ℕ, Lb d n) → ℝ≥0∞ := fun c => ∫⁻ t in AR.Simp c.1 J, FF P g Q G e H c.2 t
  rw [← ENNReal.tsum_sigma' f]
  have z : ∀ c : (Σ n : ℕ, Lb d n), f c ≠ 0 → okL J Q c.2 := by
    intro c hc
    by_contra q
    refine hc ((lintegral_congr fun t => ?_).trans lintegral_zero)
    exact if_neg fun r => q r.1
  have k := tsum_subtype_eq_of_support_subset (f:=f) (s:={c | okL J Q c.2}) z
  refine Eq.trans ?_ k
  refine tsum_congr fun c => ?_
  have ok : okL J Q c.1.2 := c.2
  have e₁ : Ti Q J c.1.1 = {t | inTs J Q t} ∩ AR.Simp c.1.1 J := Set.inter_comm _ _
  rw [e₁,← Measure.restrict_restrict (inTs_meas Q _),← lintegral_indicator (inTs_meas Q _)]
  refine lintegral_congr fun t => ?_
  rw [Set.indicator_apply]
  unfold FF
  exact (if_congr (and_iff_right ok) rfl rfl).symm

variable {w : Site} {c : Fin (J+1)} {Q Q' : Box} {ω ω' : Hs d} {G G' G₁ G₁' : Finset (MkB d J)}
  {P : Params} {g : ℝ} {H H' : Hs d → ℝ≥0∞} {n : ℕ} {j : Fin (n+1)} {t : Fin n → ℝ} {b : Lb d n}

theorem FF_parts {e : ExB d J} (h : FF P g Q G e H b t ≠ 0) :
    okL J Q b ∧ inTs J Q t ∧ Can J (gl Q G e b t) ∧ Kin Q J e.1 e.2.1 (gl Q G e b t) := by
  classical
  unfold FF at h
  obtain ⟨a,h⟩ := ite_ne_right_iff.1 h
  unfold Kf at h
  obtain ⟨b,_⟩ := ite_ne_right_iff.1 h
  exact ⟨a.1,a.2,b.1,b.2⟩

theorem FF_step (h : Ctx w c Q Q' ω ω' G G' G₁ G₁') (hs : Slice c j t)
    (hH : ∀ γ γ', Rot w c γ γ' → H γ = H' γ') (nz : FF P g Q G (extC Q ω G₁) H b t ≠ 0) :
    FF P g Q' G' (extC Q' ω' G₁') H' (Tb w c j Q Q' G (extC Q ω G₁) t b) (spin c j t) =
      FF P g Q G (extC Q ω G₁) H b t := by
  classical
  obtain ⟨ok,ht,can,kin⟩ := FF_parts nz
  have R := rot_rot (w:=w) can (reg_gl h hs ok ht can kin)
  unfold FF
  rw [if_pos ⟨ok_T h hs ok ht can kin,times_T h hs ok ht can kin⟩,if_pos ⟨ok,ht⟩,glue_eq h hs ok ht can kin]
  unfold Kf
  rw [if_pos ⟨R.can',kin_rot h hs ok ht can kin⟩,if_pos ⟨can,kin⟩,Din_same h.s R,hH _ _ R]

theorem FF_sum (h : Ctx w c Q Q' ω ω' G G' G₁ G₁') (hs : Slice c j t)
    (hH : ∀ γ γ', Rot w c γ γ' → H γ = H' γ') :
    ∑' b : Lb d n, FF P g Q G (extC Q ω G₁) H b t =
      ∑' b : Lb d n, FF P g Q' G' (extC Q' ω' G₁') H' b (spin c j t) := by
  have hH' : ∀ γ γ', Rot (-w) (other c) γ γ' → H' γ = H γ' := by
    intro γ γ' r
    have := r.symm
    rw [neg_neg,other_other] at this
    exact (hH _ _ this).symm
  have back : ∀ b, FF P g Q G (extC Q ω G₁) H b t ≠ 0 →
      Tb (-w) (other c) (other j) Q' Q G' (extC Q' ω' G₁') (spin c j t)
        (Tb w c j Q Q' G (extC Q ω G₁) t b) = b := by
    intro b nz
    obtain ⟨ok,ht,can,kin⟩ := FF_parts nz
    exact T_T h hs ok ht can kin
  have B : FH.CN.BRel (fun b b' : Lb d n => FF P g Q G (extC Q ω G₁) H b t ≠ 0 ∧ b' = Tb w c j Q Q' G (extC Q ω G₁) t b)
      (fun b => FF P g Q G (extC Q ω G₁) H b t ≠ 0)
      (fun b' => FF P g Q' G' (extC Q' ω' G₁') H' b' (spin c j t) ≠ 0) := by
    refine ⟨fun b q => ⟨_,q,rfl⟩,fun b' q => ?_,fun _ _ _ p q => p.2.trans q.2.symm,fun a b a' p q => ?_⟩
    · have s := FF_step h.symm hs.spin hH' q
      rw [spin_back] at s
      refine ⟨_,by rw [s]; exact q,?_⟩
      obtain ⟨ok,ht,can,kin⟩ := FF_parts q
      have u := T_T h.symm hs.spin ok ht can kin
      simp only [neg_neg,other_other,spin_back] at u
      exact u.symm
    · rw [← back a p.1,← back b q.1,← p.2,← q.2]
  exact B.tsum (fun _ q => q) (fun _ q => q) fun b b' q => by rw [q.2,FF_step h hs hH q.1]

/-- the kernels correspond on pairs of measurable functions -/
theorem ker_pair (h : Ctx w c Q Q' ω ω' G G' G₁ G₁') (P : Params) (g : ℝ) (mH : Measurable H)
    (mH' : Measurable H') (hH : ∀ γ γ', Rot w c γ γ' → H γ = H' γ') :
    ∫⁻ γ : HB d J, H γ.1 ∂kerC P g Q G (extC Q ω G₁) = ∫⁻ γ : HB d J, H' γ.1 ∂kerC P g Q' G' (extC Q' ω' G₁') := by
  rw [ker_free P g Q G (Rok_ext Q ⟨ω,h.r.can⟩ G₁) mH,ker_free P g Q' G' (Rok_ext Q' ⟨ω',h.r.can'⟩ G₁') mH']
  exact tsum_congr fun n => simplex_labels c _ _ (fun b => FF_meas P g Q G _ mH b)
    (fun b => FF_meas P g Q' G' _ mH' b) fun j u hu => FF_sum h hu hH

/-! ### arbitrary functions -/
theorem rot_meas (w : Site) (c : Fin (J+1)) : Measurable (rot (d:=d) w c) := by
  refine hs_meas fun k => ?_
  have v : Measurable fun t : Fin k.1 → ℝ => fun y : Pl d => PA.vl (⟨k,t⟩ : Hs d) (mv (-w) y) c.val := by
    refine measurable_pi_lambda _ fun y => let_m fun l => ?_
    exact (hs_mk' k) (vl_ms (mv (-w) y) (c.val:ℝ) l)
  refine pat v (F:=fun α t => mkH α (skt ((acs (⟨k,t⟩ : Hs d)).map (tk w c)))) fun α => ?_
  refine Lm.skt (L:=fun t : Fin k.1 → ℝ => (acs (⟨k,t⟩ : Hs d)).map (tk w c)) ?_ α
  exact ⟨k.1,fun i t => turn c (t i),fun i => ac w (k.2.2 i),fun i => (turn_meas c).comp (measurable_pi_apply i),
    fun t => by
      change List.map (tk w c) (List.ofFn fun i => (t i,k.2.2 i)) = _
      rw [List.map_ofFn]; rfl⟩
where hs_mk' (k : Nm d) : Measurable fun t : Fin k.1 → ℝ => (⟨k,t⟩ : Hs d) := FH.PD.hs_mk k

theorem reg_meas' (c : Fin (J+1)) : MeasurableSet {ω : Hs d | Reg c ω} := by
  refine mand (mall fun x => clo_ms x _) (hs_set fun k => ?_)
  have : {t : Fin k.1 → ℝ | (⟨k,t⟩ : Hs d) ∈ {ω : Hs d | ∀ a ∈ acs ω, a.1 ≠ (c.val:ℝ)}} = {t | ∀ i, ¬ (t i = (c.val:ℝ))} := by
    ext t
    exact ⟨fun h i => h _ (mem_acs'.2 ⟨i,rfl⟩),fun h a m => by obtain ⟨i,rfl⟩ := mem_acs'.1 m; exact h i⟩
  rw [this]
  exact mall fun i => mnot (by
    have mi : Measurable fun t : Fin k.1 → ℝ => t i := measurable_pi_apply i
    exact mi (measurableSet_singleton _))

/-- regular canonical histories -/
abbrev RegB (d J : ℕ) [NeZero d] [NeZero J] (c : Fin (J+1)) := {ω : HB d J // Reg c ω.1}
def rotE (w : Site) (c : Fin (J+1)) : RegB d J c ≃ᵐ RegB d J (other c) where
  toFun ω := ⟨⟨rot w c ω.1.1,(rot_rot ω.1.2 ω.2).can'⟩,(rot_rot ω.1.2 ω.2).symm.reg⟩
  invFun ω := ⟨⟨rot (-w) (other c) ω.1.1,(rot_rot ω.1.2 ω.2).can'⟩,by
    have := (rot_rot (w:=-w) ω.1.2 ω.2).symm.reg
    rwa [other_other] at this⟩
  left_inv ω := Subtype.ext (Subtype.ext (rot_back ω.1.2 ω.2))
  right_inv ω := Subtype.ext (Subtype.ext (by
    have := rot_back (w:=-w) ω.1.2 ω.2
    simpa only [neg_neg,other_other] using this))
  measurable_toFun := by
    have m : Measurable fun ω : RegB d J c => rot w c ω.1.1 :=
      (rot_meas w c).comp (measurable_subtype_coe.comp measurable_subtype_coe)
    exact Measurable.subtype_mk (Measurable.subtype_mk m)
  measurable_invFun := by
    have m : Measurable fun ω : RegB d J (other c) => rot (-w) (other c) ω.1.1 :=
      (rot_meas (-w) (other c)).comp (measurable_subtype_coe.comp measurable_subtype_coe)
    exact Measurable.subtype_mk (Measurable.subtype_mk m)

theorem regB_meas (c : Fin (J+1)) : MeasurableSet {ω : HB d J | Reg c ω.1} := measurable_subtype_coe (reg_meas' c)

theorem ker_null (h : Ctx w c Q Q' ω ω' G G' G₁ G₁') (P : Params) (g : ℝ) :
    kerC P g Q G (extC Q ω G₁) {ω : HB d J | Reg c ω.1}ᶜ = 0 := by
  have m := (reg_meas' (d:=d) c).compl
  have := ker_pair h P g (H:=({ω : Hs d | Reg c ω}ᶜ).indicator 1) (H':=fun _ => 0)
    (measurable_one.indicator m) measurable_const fun γ γ' r => Set.indicator_of_notMem (show γ ∉ {ω : Hs d | Reg c ω}ᶜ from fun q => q r.reg) _
  rw [lintegral_zero,← ENNReal.coe_zero] at this
  rw [← lintegral_indicator_one (regB_meas c).compl]
  exact this

theorem ker_map (h : Ctx w c Q Q' ω ω' G G' G₁ G₁') (P : Params) (g : ℝ) :
    ((kerC P g Q G (extC Q ω G₁)).comap (Subtype.val : RegB d J c → HB d J)).map (rotE w c) =
      (kerC P g Q' G' (extC Q' ω' G₁')).comap (Subtype.val : RegB d J (other c) → HB d J) := by
  have e₁ : MeasurableEmbedding (Subtype.val : RegB d J c → HB d J) := MeasurableEmbedding.subtype_coe (regB_meas (d:=d) c)
  have e₂ : MeasurableEmbedding (Subtype.val : RegB d J (other c) → HB d J) := MeasurableEmbedding.subtype_coe (regB_meas (d:=d) (other c))
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (rotE w c).measurable hs,e₁.comap_apply,e₂.comap_apply]
  have m₂ := e₂.measurableSet_image.2 hs
  have m₁ := e₁.measurableSet_image.2 ((rotE w c).measurable hs)
  have v := FH.PD.val_emb (d:=d) (J:=J)
  have u₁ := v.measurableSet_image.2 m₁
  have u₂ := v.measurableSet_image.2 m₂
  have := ker_pair h P g (measurable_one.indicator u₁) (measurable_one.indicator u₂) (fun γ γ' r => by
    have q : γ ∈ Subtype.val '' (Subtype.val '' ((rotE w c) ⁻¹' s)) ↔ γ' ∈ Subtype.val '' (Subtype.val '' s) := by
      constructor
      · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
        exact ⟨_,⟨_,hz,rfl⟩,r.eq.symm⟩
      · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
        refine ⟨_,⟨⟨⟨γ,r.can⟩,r.reg⟩,?_,rfl⟩,rfl⟩
        have : rotE w c ⟨⟨γ,r.can⟩,r.reg⟩ = z := Subtype.ext (Subtype.ext r.eq.symm)
        change rotE w c _ ∈ s
        rw [this]; exact hz
    by_cases k : γ ∈ Subtype.val '' (Subtype.val '' ((rotE w c) ⁻¹' s))
    · rw [Set.indicator_of_mem k,Set.indicator_of_mem (q.1 k)]; rfl
    · rw [Set.indicator_of_notMem k,Set.indicator_of_notMem (mt q.2 k)])
  have f : ∀ {A : Set (HB d J)}, MeasurableSet A → ∀ μ : Measure (HB d J),
      ∫⁻ γ : HB d J, (Subtype.val '' A).indicator (1 : Hs d → ℝ≥0∞) γ.1 ∂μ = μ A := by
    intro A hA μ
    rw [← lintegral_indicator_one hA]
    refine lintegral_congr fun γ => ?_
    by_cases k : γ ∈ A
    · rw [Set.indicator_of_mem k,Set.indicator_of_mem (Set.mem_image_of_mem _ k)]; rfl
    · rw [Set.indicator_of_notMem k,Set.indicator_of_notMem (show γ.1 ∉ Subtype.val '' A from fun ⟨a,p,q⟩ => k (Subtype.val_injective q ▸ p))]
  rwa [f m₁,f m₂] at this

/-- **the kernel, for arbitrary functions** -/
theorem kernel (h : Ctx w c Q Q' ω ω' G G' G₁ G₁') (P : Params) (g : ℝ) {F F' : HB d J → ℂ}
    (hF : ∀ γ γ' : HB d J, Rot w c γ.1 γ'.1 → F γ = F' γ') :
    ∫ γ, F γ ∂kerC P g Q G (extC Q ω G₁) = ∫ γ, F' γ ∂kerC P g Q' G' (extC Q' ω' G₁') := by
  have a : ∀ {c : Fin (J+1)} {μ : Measure (HB d J)} {F : HB d J → ℂ}, μ {ω : HB d J | Reg c ω.1}ᶜ = 0 →
      ∫ γ, F γ ∂μ = ∫ γ : RegB d J c, F γ.1 ∂μ.comap Subtype.val := by
    intro c μ F z
    have : μ.restrict {ω : HB d J | Reg c ω.1} = μ := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact z)
    conv_lhs => rw [← this]
    exact (integral_subtype_comap (regB_meas c) F).symm
  rw [a (ker_null h P g),a (ker_null h.symm P g),← ker_map h P g,(rotE w c).measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun γ => hF _ _ (rot_rot γ.1.2 γ.2))
end FH.TT
#print axioms FH.TT.ker_pair
#print axioms FH.TT.kernel
