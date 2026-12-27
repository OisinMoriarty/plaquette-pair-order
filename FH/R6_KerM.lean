/-
FH.R6_KerM: **measurability of the records and kernels of `pmC`**: the record is a measurable function of the history (`extC_meas`), the history `star Q e` and the glued histories are measurable in the record (`star_meas`, `glu_meas`), the conditions `Rok`, `Aok` are measurable, and
`e ↦ μ^Q_G(· | e)` is measurable (`kerC_meas`), with `ker_lint` = its integral formula. No axioms, no `sorry`.
-/
import FH.R6_Real
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FH.PD (dec_m fun_fac mkH_of hs_mk lint_val val_emb)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma mcg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f g : α → β} (h : Measurable f) (e : ∀ a, f a = g a) : Measurable g := funext e ▸ h
/-! ## functions on `Hs × β` -/
abbrev Nm (d : ℕ) [NeZero d] := Σ n : ℕ, (Pl d → Letter) × (Fin n → Ac d)
lemma nm_set (c : Nm d) : MeasurableSet {ω : Hs d | ω.1 = c} := hs_set fun c' => MeasurableSet.const (c' = c)
open Classical in
def rt (c : Nm d) (ω : Hs d) : Fin c.1 → ℝ := if h : ω.1 = c then h ▸ ω.2 else 0
lemma rt_eq (c : Nm d) (t : Fin c.1 → ℝ) : rt c ⟨c, t⟩ = t := by unfold rt; rw [dif_pos rfl]
lemma rt_meas (c : Nm d) : Measurable (rt c) := by
  classical
  refine hs_meas fun c' => ?_
  by_cases h : c' = c
  · subst h; simp only [rt_eq]; exact measurable_id
  · have : (fun t : Fin c'.1 → ℝ => rt c ⟨c', t⟩) = fun _ => 0 := funext fun t => dif_neg h
    rw [this]; exact measurable_const
theorem hs_prod {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {f : Hs d × β → γ} (h : ∀ c : Nm d, Measurable fun p : (Fin c.1 → ℝ) × β => f (⟨c, p.1⟩, p.2)) : Measurable f := by
  intro s hs
  have : f ⁻¹' s = ⋃ c : Nm d, {p | p.1.1 = c} ∩ (fun p : Hs d × β => (rt c p.1, p.2)) ⁻¹' ((fun p : (Fin c.1 → ℝ) × β => f (⟨c, p.1⟩, p.2)) ⁻¹' s) := by
    ext ⟨⟨c, t⟩, b⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨c, rfl, by rw [rt_eq]; exact h⟩, fun ⟨c', h1, h2⟩ => by subst h1; rw [rt_eq] at h2; exact h2⟩
  rw [this]
  exact MeasurableSet.iUnion fun c => (measurable_fst (nm_set c)).inter ((((rt_meas c).comp measurable_fst).prodMk measurable_snd) (h c hs))
lemma pat {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] [MeasurableSpace γ] {v : α → β} (hv : Measurable v) {F : β → α → γ} (hF : ∀ b, Measurable (F b)) : Measurable fun a => F (v a) a :=
  (measurable_from_prod_countable_right (f := fun p : β × α => F p.1 p.2) hF).comp (hv.prodMk measurable_id)
/-! ## records -/
lemma let_m {α : Type*} [MeasurableSpace α] {f : α → Letter} (h : ∀ l, MeasurableSet {a | f a = l}) : Measurable f := measurable_to_countable' fun l => h l
open Classical in
theorem extC_meas (Q : Box) (G : Finset (MkB d J)) : Measurable fun ω : Hs d => extC Q ω G := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ measurable_const))
  · refine measurable_pi_lambda _ fun x => ?_
    by_cases q : inS Q x
    · simp only [if_pos q]; exact let_m fun l => vl_ms x _ l
    · simp only [if_neg q]; exact measurable_const
  · refine measurable_pi_lambda _ fun x => ?_
    by_cases q : inS Q x
    · simp only [if_pos q]; exact let_m fun l => vm_ms x _ l
    · simp only [if_neg q]; exact measurable_const
  · refine hs_meas fun c => ?_
    set β : Pl d → Letter := fun x => if seam Q J x then .e else c.2.1 x with hβ
    have mv : Measurable fun (t : Fin c.1 → ℝ) (i : Fin c.1) => decide (¬ inA Q J (t i, c.2.2 i)) := measurable_pi_lambda _ fun i => dec_m (mnot (by
      have mi : Measurable fun t : Fin c.1 → ℝ => t i := measurable_pi_apply i
      exact mand (mi (inT_meas (J := J) Q)) (MeasurableSet.const (∀ u ∈ uo (c.2.2 i), inS Q u.1))))
    let F : (Fin c.1 → Bool) → (Fin c.1 → ℝ) → Hs d := fun p t => mkH β (((List.finRange c.1).filter fun i => p i).map fun i => (t i, c.2.2 i))
    have mF : ∀ p, Measurable (F p) := fun p => by
      let L := (List.finRange c.1).filter fun i => p i
      have e : ∀ t : Fin c.1 → ℝ, F p t = ⟨⟨L.length, β, fun j => c.2.2 (L.get j)⟩, fun j => t (L.get j)⟩ := fun t => by
        have : (L.map fun i => (t i, c.2.2 i)) = List.ofFn fun j => (t (L.get j), c.2.2 (L.get j)) := by
          conv_lhs => rw [← List.ofFn_get L]
          rw [List.map_ofFn]; rfl
        show mkH β (L.map fun i => (t i, c.2.2 i)) = _
        rw [this]; exact mkH_of β _
      rw [funext e]
      exact (hs_mk (⟨L.length, β, fun j => c.2.2 (L.get j)⟩ : Nm d)).comp (measurable_pi_lambda _ fun j => measurable_pi_apply (L.get j))
    have := pat mv mF
    refine mcg this fun t => ?_
    show mkH β (((List.finRange c.1).filter _).map _) = mkH β ((List.ofFn fun i => (t i, c.2.2 i)).filter _)
    rw [List.ofFn_eq_map, List.filter_map]; rfl
/-! ## sorted lists -/
section app
variable {β : Type*} [MeasurableSpace β]
/-- lists of measurable times with fixed names -/
def Lm (L : β → List (ℝ × Ac d)) : Prop := ∃ (m : ℕ) (τ : Fin m → β → ℝ) (a : Fin m → Ac d), (∀ i, Measurable (τ i)) ∧ ∀ b, L b = List.ofFn fun i => (τ i b, a i)
lemma Lm.of {m : ℕ} {τ : Fin m → β → ℝ} (h : ∀ i, Measurable (τ i)) (a : Fin m → Ac d) : Lm fun b => List.ofFn fun i => (τ i b, a i) := ⟨m, τ, a, h, fun _ => rfl⟩
lemma Lm.const (l : List (ℝ × Ac d)) : Lm fun _ : β => l := ⟨l.length, fun i _ => (l.get i).1, fun i => (l.get i).2, fun _ => measurable_const, fun _ => (List.ofFn_get l).symm⟩
lemma Lm.app {L L' : β → List (ℝ × Ac d)} (h : Lm L) (h' : Lm L') : Lm fun b => L b ++ L' b := by
  obtain ⟨m, τ, a, h1, h2⟩ := h; obtain ⟨m', τ', a', h1', h2'⟩ := h'
  refine ⟨m + m', Fin.append τ τ', Fin.append a a', fun i => ?_, fun b => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact h1 j
    · rw [Fin.append_right]; exact h1' j
  · show L b ++ L' b = _
    rw [h2, h2', ← List.ofFn_fin_append]
    congr 1; funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
lemma Lm.skt {L : β → List (ℝ × Ac d)} (h : Lm L) (α : Pl d → Letter) : Measurable fun b => mkH α (FH.PB.skt (L b)) := by
  obtain ⟨m, τ, a, h1, h2⟩ := h
  simp only [h2]; exact skt_m α τ h1 a
end app
lemma la_meas (Q : Box) (c : Nm d) : Measurable fun t : Fin c.1 → ℝ => la Q J (⟨c, t⟩ : Hs d) := by
  have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Option (Fin c.1)))) ⟨none, Finset.mem_univ _⟩ (f := fun o (t : Fin c.1 → ℝ) => o.elim (lo Q J) fun i => if t i < mdR J Q.t1 then t i else lo Q J) (fun o _ => by
    cases o with
    | none => exact measurable_const
    | some i => exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const) (measurable_pi_apply i) measurable_const)
  refine mcg h fun t => ?_
  rw [Finset.sup'_apply]; rfl
theorem star_meas (Q : Box) : Measurable (star Q : ExB d J → Hs d) := by
  have h : Measurable fun p : (Pl d → Letter) × Hs d => mkH p.2.1.2.1 (skt (acs p.2 ++ usl Q J p.1 p.2)) := by
    refine measurable_from_prod_countable_right fun w => hs_meas fun c => ?_
    exact Lm.skt (α := c.2.1) (L := fun t : Fin c.1 → ℝ => acs (⟨c, t⟩ : Hs d) ++ usl Q J w (⟨c, t⟩ : Hs d))
      (Lm.app (Lm.of (τ := fun i (t : Fin c.1 → ℝ) => t i) (fun i => measurable_pi_apply i) c.2.2) (Lm.of (τ := fun _ t => us Q J (⟨c, t⟩ : Hs d)) (fun _ => ((la_meas Q c).add_const _).div_const _) _))
  exact h.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
theorem glu_meas (Q : Box) (G : Finset (MkB d J)) (c : Lin Q J d) : Measurable fun p : ExB d J × (Fin c.1.1 → ℝ) => glu Q G p.1 c p.2 := by
  classical
  have h : Measurable fun p : Hs d × (Fin c.1.1 → ℝ) => mkH (fun x => if seam Q J x then c.1.2.1 x else p.1.1.2.1 x) (skt (acs p.1 ++ (List.ofFn fun i => (p.2 i, (Sum.inl (c.1.2.2 i) : Ac d))) ++ unB G)) := by
    refine hs_prod fun b => ?_
    exact Lm.skt (α := fun x => if seam Q J x then c.1.2.1 x else b.2.1 x) (L := fun p : (Fin b.1 → ℝ) × (Fin c.1.1 → ℝ) => acs (⟨b, p.1⟩ : Hs d) ++ (List.ofFn fun i => (p.2 i, (Sum.inl (c.1.2.2 i) : Ac d))) ++ unB G)
      (Lm.app (Lm.app (Lm.of (τ := fun i (p : (Fin b.1 → ℝ) × (Fin c.1.1 → ℝ)) => p.1 i) (fun i => (measurable_pi_apply i).comp measurable_fst) b.2.2) (Lm.of (τ := fun i (p : (Fin b.1 → ℝ) × (Fin c.1.1 → ℝ)) => p.2 i) (fun i => (measurable_pi_apply i).comp measurable_snd) _)) (Lm.const _))
  exact h.comp ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
/-! ## conditions -/
lemma e_w0 : Measurable fun e : ExB d J => e.1 := measurable_fst
lemma e_w1 : Measurable fun e : ExB d J => e.2.1 := measurable_fst.comp measurable_snd
lemma e_h : Measurable fun e : ExB d J => e.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
lemma e_G : Measurable fun e : ExB d J => e.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
theorem Rok_meas (Q : Box) : MeasurableSet {e : ExB d J | Rok Q e} := by
  have a1 : MeasurableSet {h : Hs d | Can J h} := can_meas
  have a2 : MeasurableSet {h : Hs d | ∀ a ∈ acs h, ¬ inA Q J a} := hs_set fun c => by
    have : {t : Fin c.1 → ℝ | (⟨c, t⟩ : Hs d) ∈ {h : Hs d | ∀ a ∈ acs h, ¬ inA Q J a}} = {t | ∀ i, ¬ inA Q J (t i, c.2.2 i)} := by
      ext t; simp only [Set.mem_setOf_eq]
      exact ⟨fun h i => h _ (mem_acs'.2 ⟨i, rfl⟩), fun h a ha => by obtain ⟨i, rfl⟩ := mem_acs'.1 ha; exact h i⟩
    rw [this]
    exact mall fun i => mnot (by
      have mi : Measurable fun t : Fin c.1 → ℝ => t i := measurable_pi_apply i
      exact mand (mi (inT_meas (J := J) Q)) (MeasurableSet.const (∀ u ∈ uo (c.2.2 i), inS Q u.1)))
  have a3 : MeasurableSet {h : Hs d | ∀ x, seam Q J x → h.1.2.1 x = .e} := hs_set fun c => MeasurableSet.const (∀ x, seam Q J x → c.2.1 x = .e)
  have a4 : MeasurableSet {w : (Pl d → Letter) × (Pl d → Letter) | ∀ x, ¬ inS Q x → w.1 x = .e ∧ w.2 x = .e} := (Set.to_countable _).measurableSet
  have a5 : MeasurableSet {G : Finset (MkB d J) | ∀ z ∈ G, ¬ 0 < dep Q z.cell} := trivial
  have : {e : ExB d J | Rok Q e} = {e | ((e.2.2.1 ∈ {h : Hs d | Can J h} ∧ e.2.2.1 ∈ {h : Hs d | ∀ a ∈ acs h, ¬ inA Q J a}) ∧ (e.2.2.1 ∈ {h : Hs d | ∀ x, seam Q J x → h.1.2.1 x = .e} ∧ (e.1, e.2.1) ∈ {w : (Pl d → Letter) × (Pl d → Letter) | ∀ x, ¬ inS Q x → w.1 x = .e ∧ w.2 x = .e})) ∧ e.2.2.2 ∈ {G : Finset (MkB d J) | ∀ z ∈ G, ¬ 0 < dep Q z.cell}} := by
    ext e; exact ⟨fun h => ⟨⟨⟨h.can, Rok.out h⟩, h.sm, h.w0⟩, h.mks⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩⟩
  rw [this]
  exact mand (mand (mand (e_h a1) (e_h a2)) (mand (e_h a3) ((e_w0.prodMk e_w1) a4))) (e_G a5)
lemma eq_m {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] {f g : α → β} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {a | f a = g a} :=
  set_fac (hf.prodMk hg) fun a a' e => by rw [Prod.mk.injEq] at e; rw [e.1, e.2]
theorem Aok_meas (Q : Box) : MeasurableSet {e : ExB d J | Aok Q J e} := by
  refine mand (Rok_meas Q) (mand (mall fun x => mimp _ (eq_m ?_ ((measurable_pi_apply x).comp e_w0))) (star_meas Q (Bou_meas Q)))
  exact (let_m fun l => vl_ms x _ l : Measurable fun ω : Hs d => vl ω x (md J Q.t0)).comp (star_meas Q)
theorem Kin_jm (Q : Box) : MeasurableSet {p : ExB d J × Hs d | Kin Q J p.1.1 p.1.2.1 p.2} := by
  have h : MeasurableSet {p : ((Pl d → Letter) × (Pl d → Letter)) × Hs d | Kin Q J p.1.1 p.1.2 p.2} := by
    have := measurable_from_prod_countable_right (f := fun p : ((Pl d → Letter) × (Pl d → Letter)) × Hs d => Kin Q J p.1.1 p.1.2 p.2) fun w => measurableSet_setOf.1 (Kin_meas Q w.1 w.2)
    exact measurableSet_setOf.2 this
  exact ((((e_w0.prodMk e_w1).comp measurable_fst).prodMk measurable_snd)) h
/-! ## the kernels -/
variable (P : Params) (g : ℝ)
/-- the domain of the times of a label -/
def Ti (Q : Box) (J : ℕ) (n : ℕ) : Set (Fin n → ℝ) := {t | t ∈ AR.Simp n J ∧ ∀ i, inT Q J (t i)}
lemma Ti_meas (Q : Box) (n : ℕ) : MeasurableSet (Ti Q J n) := (AR.simp_meas _ _).inter (mall fun i => by
  have mi : Measurable fun t : Fin n → ℝ => t i := measurable_pi_apply i
  exact mi (inT_meas (J := J) Q))
open Classical in
/-- integrand of the kernel -/
def Kf (Q : Box) (H : Hs d → ℝ≥0∞) (e : ExB d J) (ω : Hs d) : ℝ≥0∞ := if Can J ω ∧ Kin Q J e.1 e.2.1 ω then Din P g Q J ω * H ω else 0
open Classical in
theorem ker_lint (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) {H : Hs d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω : HB d J, H ω.1 ∂kerC P g Q G e = if Rok Q e then ∑' c : Lin Q J d, ∫⁻ t in Ti Q J c.1.1, Kf P g Q H e (glu Q G e c t) else 0 := by
  by_cases hR : Rok Q e
  swap
  · rw [show kerC P g Q G e = 0 from if_neg hR, lintegral_zero_measure, if_neg hR]
  rw [if_pos hR, show kerC P g Q G e = _ from if_pos hR, lint_val, restrict_withDensity can_meas]
  have mA : MeasurableSet ({ω : Hs d | Can J ω} ∩ {ω | Kin Q J e.1 e.2.1 ω}) := can_meas.inter (Kin_meas Q _ _)
  rw [lintegral_withDensity_eq_lintegral_mul _ (Din_meas P g Q) hH, Measure.restrict_restrict can_meas, ← lintegral_indicator mA, lintegral_sum_measure]
  refine tsum_congr fun c => ?_
  refine (lintegral_map (((Din_meas P g Q).mul hH).indicator mA) ((glu_meas Q G c).comp (measurable_const.prodMk measurable_id))).trans (lintegral_congr fun t => ?_)
  exact Set.indicator_apply _ _ _
theorem Kf_meas (Q : Box) {H : Hs d → ℝ≥0∞} (hH : Measurable H) : Measurable fun p : ExB d J × Hs d => Kf P g Q H p.1 p.2 := by
  classical
  exact Measurable.ite (mand (measurable_snd can_meas) (Kin_jm Q)) (((Din_meas P g Q).mul hH).comp measurable_snd) measurable_const
theorem kl_meas (Q : Box) (G : Finset (MkB d J)) {H : Hs d → ℝ≥0∞} (hH : Measurable H) : Measurable fun e : ExB d J => ∫⁻ ω : HB d J, H ω.1 ∂kerC P g Q G e := by
  classical
  simp only [ker_lint P g Q G _ hH]
  refine Measurable.ite (Rok_meas Q) (Measurable.ennreal_tsum fun c => ?_) measurable_const
  have : Measurable fun p : ExB d J × (Fin c.1.1 → ℝ) => Kf P g Q H p.1 (glu Q G p.1 c p.2) := (Kf_meas P g Q hH).comp (measurable_fst.prodMk (glu_meas Q G c))
  exact this.lintegral_prod_right'
/-- **`e ↦ μ^Q_G(· | e)` is measurable** -/
theorem kerC_meas (Q : Box) (G : Finset (MkB d J)) : Measurable (kerC P g Q G : ExB d J → Measure (HB d J)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have ms := val_emb.measurableSet_image.2 hs
  have := kl_meas (J := J) P g Q G (H := (Subtype.val '' s).indicator 1) (measurable_one.indicator ms)
  refine mcg this fun e => ?_
  rw [← lintegral_indicator_one hs]
  refine lintegral_congr fun ω => ?_
  by_cases h : ω ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_image_of_mem _ h)]; rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by rintro ⟨a, h1, h2⟩; exact h (Subtype.val_injective h2 ▸ h1))]
end FH.R6
#print axioms FH.R6.extC_meas
#print axioms FH.R6.star_meas
#print axioms FH.R6.Aok_meas
#print axioms FH.R6.ker_lint
#print axioms FH.R6.kerC_meas
