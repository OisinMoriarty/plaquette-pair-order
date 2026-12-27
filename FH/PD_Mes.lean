/-
FH.PD_Mes: measurability on the histories of `pmB`, and **the integral against `muB` with marks as a sum of time integrals** (`muB_lint`). `hs_set`, `hs_meas`, `can_meas` are as in FH.R6_Can (copied, not imported). No axioms, no `sorry`.
-/
import FH.PD_Vto
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.PB
open FHG (er)
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
theorem set_fac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] {v : α → β} (hv : Measurable v) {p : α → Prop}
    (h : ∀ a a', v a = v a' → (p a ↔ p a')) : MeasurableSet {a | p a} := by
  have : {a | p a} = ⋃ b ∈ {b | ∃ a, v a = b ∧ p a}, v ⁻¹' {b} := by
    ext a; simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, exists_prop, exists_eq_right']
    exact ⟨fun ha => ⟨a, rfl, ha⟩, fun ⟨a', h1, h2⟩ => (h a' a h1).1 h2⟩
  rw [this]; exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => hv (measurableSet_singleton b)
theorem fun_fac {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] [MeasurableSpace γ] {v : α → β} (hv : Measurable v) {f : α → γ}
    (h : ∀ a a', v a = v a' → f a = f a') : Measurable f := fun s hs => set_fac hv (p := fun a => f a ∈ s) fun a a' e => by show f a ∈ s ↔ f a' ∈ s; rw [h a a' e]
variable {d : ℕ} [NeZero d] {J : ℕ}
theorem hs_set {s : Set (Hs d)} (h : ∀ c, MeasurableSet {t : Fin c.1 → ℝ | (⟨c, t⟩ : Hs d) ∈ s}) : MeasurableSet s := MeasurableSpace.measurableSet_iInf.2 fun c => h c
theorem hs_meas {γ : Type*} [MeasurableSpace γ] {f : Hs d → γ} (h : ∀ c, Measurable fun t : Fin c.1 → ℝ => f ⟨c, t⟩) : Measurable f := fun s hs => hs_set fun c => h c hs
theorem hs_mk (c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → Ac d))) : Measurable fun t : Fin c.1 → ℝ => (⟨c, t⟩ : Hs d) := fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs c
lemma mlt {n : ℕ} (i j : Fin n) : MeasurableSet {t : Fin n → ℝ | t i < t j} := measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
lemma meq {n : ℕ} (i j : Fin n) : MeasurableSet {t : Fin n → ℝ | t i = t j} := measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
lemma dec_m {α : Type*} [MeasurableSpace α] {p : α → Prop} [DecidablePred p] (h : MeasurableSet {a | p a}) : Measurable fun a => decide (p a) := measurable_to_bool (by
  have : (fun a => decide (p a)) ⁻¹' {true} = {a | p a} := by ext a; simp
  rw [this]; exact h)
theorem can_meas : MeasurableSet {ω : Hs d | Can J ω} := by
  classical
  refine hs_set fun c => ?_
  refine set_fac (β := (Fin c.1 → Fin c.1 → Bool) × (Fin c.1 → Fin c.1 → Bool) × (Fin c.1 → Bool)) (v := fun t : Fin c.1 → ℝ => (fun i j => decide (t i < t j), fun i j => decide (t i = t j), fun i => decide (0 < t i ∧ t i < (J:ℝ))))
    ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => dec_m (mlt i j)).prodMk ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => dec_m (meq i j)).prodMk
      (measurable_pi_lambda _ fun i => dec_m (p := fun t : Fin c.1 → ℝ => 0 < t i ∧ t i < (J:ℝ)) ((measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const))))) ?_
  have key : ∀ t t' : Fin c.1 → ℝ, (∀ i j, t i < t j ↔ t' i < t' j) → (∀ i j, t i = t j ↔ t' i = t' j) → (∀ i, (0 < t i ∧ t i < J) ↔ (0 < t' i ∧ t' i < J)) → Can J (⟨c, t⟩ : Hs d) → Can J (⟨c, t'⟩ : Hs d) := fun t t' a b e h =>
    ⟨fun i j k => Prod.Lex.toLex_lt_toLex.2 ((Prod.Lex.toLex_lt_toLex.1 (h.ord k)).imp (a i j).1 fun q => ⟨(b i j).1 q.1, q.2⟩), fun i => (e i).1 (h.tm i), h.gd, fun i j k q => h.dj i j k ((b i j).2 q)⟩
  intro t t' e
  simp only [Prod.mk.injEq, funext_iff, decide_eq_decide] at e
  exact ⟨key t t' e.1 e.2.1 e.2.2, key t' t (fun i j => (e.1 i j).symm) (fun i j => (e.2.1 i j).symm) fun i => (e.2.2 i).symm⟩
theorem val_emb : MeasurableEmbedding (Subtype.val : HB d J → Hs d) := MeasurableEmbedding.subtype_coe can_meas
theorem lint_val (μ : Measure (Hs d)) (F : Hs d → ℝ≥0∞) : ∫⁻ ω : HB d J, F ω.1 ∂μ.comap Subtype.val = ∫⁻ ω in {ω | Can J ω}, F ω ∂μ := by
  rw [← val_emb.lintegral_map, val_emb.map_comap, show Set.range (Subtype.val : HB d J → Hs d) = {ω | Can J ω} from Subtype.range_val]
theorem cls_meas : MeasurableSet {ω : Hs d | cls J ω} := by
  classical
  refine hs_set fun c => ?_
  refine set_fac (β := (Fin c.1 → Fin c.1 → Bool) × (Fin c.1 → Bool)) (v := fun t : Fin c.1 → ℝ => (fun i j => decide (t i < t j), fun i => decide (t i ≤ (J:ℝ))))
    ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => dec_m (mlt i j)).prodMk (measurable_pi_lambda _ fun i => dec_m (measurableSet_le (measurable_pi_apply i) measurable_const))) fun t t' e => ?_
  simp only [Prod.mk.injEq, funext_iff, decide_eq_decide] at e
  have e1 : ∀ i x, vm (⟨c, t⟩ : Hs d) x (t i) = vm (⟨c, t'⟩ : Hs d) x (t' i) := fun i x => by unfold vm; simp only [e.1]
  have e2 : ∀ x, vl (⟨c, t⟩ : Hs d) x J = vl (⟨c, t'⟩ : Hs d) x J := fun x => by unfold vl; simp only [e.2]
  show (Cons _ _ ∧ _) ↔ (Cons _ _ ∧ _)
  unfold Cons; dsimp only; simp only [e1, e2]
theorem ocR_meas : Measurable fun ω : Hs d => ocR J ω fun _ _ => True := by
  classical
  refine hs_meas fun c => ?_
  unfold ocR; simp only [if_true]
  refine Finset.measurable_sum _ fun x _ => ?_
  have jm : Measurable fun p : (Fin c.1 → ℝ) × ℝ => ((vl (⟨c, p.1⟩ : Hs d) x p.2).n : ℝ) := by
    refine fun_fac (β := Fin c.1 → Bool) (v := fun p i => decide (p.1 i ≤ p.2)) (measurable_pi_lambda _ fun i => dec_m (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd)) fun p p' e => ?_
    simp only [funext_iff, decide_eq_decide] at e
    unfold vl; simp only [e]
  simp only [intervalIntegral.integral_of_le (Nat.cast_nonneg (α := ℝ) J)]
  exact (jm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioc (0:ℝ) J))).measurable
/-- functions of the names -/
theorem nm_meas {γ : Type*} [MeasurableSpace γ] (f : (Σ n : ℕ, (Pl d → Letter) × (Fin n → Ac d)) → γ) : Measurable fun ω : Hs d => f ω.1 := hs_meas fun c => (measurable_const : Measurable fun _ : Fin c.1 → ℝ => f c)

/-! ## the sorted list -/
lemma mkH_of {m : ℕ} (α : KT d) (f : Fin m → ℝ × Ac d) : mkH α (List.ofFn f) = ⟨⟨m, α, fun i => (f i).2⟩, fun i => (f i).1⟩ := by
  let Φ : (Σ n, Fin n → ℝ × Ac d) → Hs d := fun p => ⟨⟨p.1, α, fun i => (p.2 i).2⟩, fun i => (p.2 i).1⟩
  have e2 : (⟨(List.ofFn f).length, (List.ofFn f).get⟩ : Σ n, Fin n → ℝ × Ac d) = ⟨m, f⟩ := List.equivSigmaTuple.apply_symm_apply ⟨m, f⟩
  exact congrArg Φ e2
lemma skt_unique {l l' : List (ℝ × Ac d)} (h : l.Perm l') (s : l'.Pairwise fun a a' => key a ≤ key a') : skt l = l' :=
  perm_eq (fun a a' h1 h2 => key_inj (le_antisymm h1 h2)) ((List.mergeSort_perm _ _).trans h) (skt_pw l) s
lemma ex_sort {m : ℕ} (κ : Fin m → ℝ ×ₗ ℕ) : ∃ σ : Equiv.Perm (Fin m), ∀ i j, i < j → κ (σ i) ≤ κ (σ j) := by
  classical
  set L := (List.finRange m).mergeSort fun i j => decide (κ i ≤ κ j) with hL
  have pm : L.Perm (List.finRange m) := List.mergeSort_perm _ _
  have len : L.length = m := pm.length_eq.trans List.length_finRange
  have nd : L.Nodup := pm.nodup_iff.2 (List.nodup_finRange m)
  have so := List.sorted_mergeSort (le := fun i j => decide (κ i ≤ κ j)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) (List.finRange m)
  let s : Fin m → Fin m := fun i => L.get (i.cast len.symm)
  have inj : Function.Injective s := fun i j h => by exact Fin.cast_injective _ (List.nodup_iff_injective_get.1 nd h)
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 inj), fun i j h => of_decide_eq_true (List.pairwise_iff_get.1 so (i.cast len.symm) (j.cast len.symm) h)⟩
lemma skt_ofFn_meas {n m : ℕ} (α : KT d) (τ : Fin m → (Fin n → ℝ) → ℝ) (hτ : ∀ i, Measurable (τ i)) (a : Fin m → Ac d) : Measurable fun t : Fin n → ℝ => mkH α (skt (List.ofFn fun i => (τ i t, a i))) := by
  intro s hs
  have cov : ∀ t, ∃ σ : Equiv.Perm (Fin m), ∀ i j, i < j → key (τ (σ i) t, a (σ i)) ≤ key (τ (σ j) t, a (σ j)) := fun t =>
    ex_sort fun i => key (τ i t, a i)
  have eq : ∀ t (σ : Equiv.Perm (Fin m)), (∀ i j, i < j → key (τ (σ i) t, a (σ i)) ≤ key (τ (σ j) t, a (σ j))) → mkH α (skt (List.ofFn fun i => (τ i t, a i))) = ⟨⟨m, α, fun i => a (σ i)⟩, fun i => τ (σ i) t⟩ := fun t σ h => by
    rw [skt_unique (l' := List.ofFn fun i => (τ (σ i) t, a (σ i))) (Equiv.Perm.ofFn_comp_perm σ (fun i => (τ i t, a i))).symm (List.pairwise_ofFn.2 fun i j k => h i j k)]
    exact mkH_of α _
  have : (fun t : Fin n → ℝ => mkH α (skt (List.ofFn fun i => (τ i t, a i)))) ⁻¹' s = ⋃ σ : Equiv.Perm (Fin m), {t | ∀ i j, i < j → key (τ (σ i) t, a (σ i)) ≤ key (τ (σ j) t, a (σ j))} ∩ {t | (⟨⟨m, α, fun i => a (σ i)⟩, fun i => τ (σ i) t⟩ : Hs d) ∈ s} := by
    ext t; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro h; obtain ⟨σ, hσ⟩ := cov t; exact ⟨σ, hσ, by rw [← eq t σ hσ]; exact h⟩
    · rintro ⟨σ, hσ, h⟩; rw [eq t σ hσ]; exact h
  rw [this]
  refine MeasurableSet.iUnion fun σ => MeasurableSet.inter ?_ ?_
  · have e : {t : Fin n → ℝ | ∀ i j, i < j → key (τ (σ i) t, a (σ i)) ≤ key (τ (σ j) t, a (σ j))} = ⋂ i, ⋂ j, ⋂ (_ : i < j), {t | τ (σ i) t < τ (σ j) t ∨ τ (σ i) t = τ (σ j) t ∧ Encodable.encode (a (σ i)) ≤ Encodable.encode (a (σ j))} := by
      ext t; simp only [Set.mem_iInter, Set.mem_setOf_eq]
      exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => Prod.Lex.toLex_le_toLex
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurableSet_lt (hτ _) (hτ _)).union ((measurableSet_eq_fun (hτ _) (hτ _)).inter (MeasurableSet.const _))
  · exact (hs_mk (⟨m, α, fun i => a (σ i)⟩ : Σ n : ℕ, (Pl d → Letter) × (Fin n → Ac d))).comp (measurable_pi_lambda _ fun i => hτ (σ i)) hs
/-- the history of a component -/
abbrev hc (G : List (ℝ × Ac d)) (α : KT d) {n : ℕ} (ev : Fin n → EvT d) (t : Fin n → ℝ) : Hs d := mkH α (skt ((List.ofFn fun i => (t i, (Sum.inl (ev i) : Ac d))) ++ G))
lemma hc_meas (G : List (ℝ × Ac d)) (α : KT d) {n : ℕ} (ev : Fin n → EvT d) : Measurable (hc G α ev) := by
  have e : ∀ t : Fin n → ℝ, (List.ofFn fun i => (t i, (Sum.inl (ev i) : Ac d))) ++ G = List.ofFn fun i : Fin (n + G.length) =>
      ((Fin.append t (fun j => (G.get j).1) : Fin (n + G.length) → ℝ) i, (Fin.append (fun i => (Sum.inl (ev i) : Ac d)) (fun j => (G.get j).2) : Fin (n + G.length) → Ac d) i) := fun t => by
    conv_lhs => rw [← List.ofFn_get G]
    exact (lst_app t (fun j => (G.get j).1) (fun i => (Sum.inl (ev i) : Ac d)) fun j => (G.get j).2).symm
  unfold hc; simp only [e]
  refine skt_ofFn_meas α (fun i t => (Fin.append t (fun j => (G.get j).1) : Fin (n + G.length) → ℝ) i) (fun i => ?_) _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact measurable_pi_apply j
  · simp only [Fin.append_right]; exact measurable_const
open Classical in
/-- **integrals against `muB`** -/
theorem muB_lint [NeZero J] (P : Params) (g : ℝ) (G : Finset (MkB d J)) {H : Hs d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω : HB d J, H ω.1 ∂muB P J g G = ∑ α : KT d, ∑' n : ℕ, ∑ ev : Fin n → EvT d, ∫⁻ t in Simp n J,
      if Can J (hc (unB G) α ev t) ∧ cls J (hc (unB G) α ev t) then er ((∏ i, am P g ((hc (unB G) α ev t).1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J (hc (unB G) α ev t) fun _ _ => True)) * H (hc (unB G) α ev t) else 0 := by
  let ρ : Hs d → ℝ≥0∞ := fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True))
  have mρ : Measurable ρ := ENNReal.measurable_ofReal.comp ((nm_meas fun c => ∏ i, am P g (c.2.2 i)).mul (Real.measurable_exp.comp (ocR_meas.const_mul _)))
  have mA : MeasurableSet ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}) := can_meas.inter cls_meas
  unfold muB; rw [lint_val, restrict_withDensity can_meas, lintegral_withDensity_eq_lintegral_mul _ mρ hH, Measure.restrict_restrict can_meas, ← lintegral_indicator mA, lintegral_sum_measure, ENNReal.tsum_sigma']
  refine (tsum_congr fun n => (ENNReal.tsum_prod' (f := fun q : (Pl d → Letter) × (Fin n → EvT d) => _)).trans (tsum_fintype _)).trans ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun α _ => tsum_congr fun n => (tsum_fintype _).trans (Finset.sum_congr rfl fun ev _ => ?_)
  refine (lintegral_map ((mρ.mul hH).indicator mA) (hc_meas (unB G) α ev)).trans (lintegral_congr fun t => ?_)
  exact Set.indicator_apply _ _ _
end FH.PD
#print axioms FH.PD.muB_lint
#print axioms FH.PD.ocR_meas
