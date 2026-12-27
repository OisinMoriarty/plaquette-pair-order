/-
FH.PF_Mout: functions OF a mark list are measurable for `mGB` if they are measurable functions of injective enumerations (`mG_out`); and **`G ↦ μ_G` is measurable** (`mmuC`). No axioms, no `sorry`.
-/
import FH.R6_MG
open MeasureTheory FH.C FH.PA FH.PB FH.R6
open scoped ENNReal
open FHG (er)
set_option linter.all false
noncomputable section
namespace FH.PF
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
def z0 (d J : ℕ) [NeZero d] [NeZero J] : MkB d J := .ps (0, 0) 0
section out
open Classical
/-- the lists that the partition `k` separates, with the classes `p` -/
def Dk {n : ℕ} (k : ℕ) (p : Fin n → Cd d J × ℤ) : Set (Finset (MkB d J)) := {G | G.card = n ∧ ∀ i, ∃ z ∈ G, z ∈ {z | pc k z = p i}}
lemma Dk_m {n : ℕ} (k : ℕ) (p : Fin n → Cd d J × ℤ) : MeasurableSet[mGB d J] (Dk k p) := by
  letI : MeasurableSpace (Finset (MkB d J)) := mGB d J
  have h1 : MeasurableSet {G : Finset (MkB d J) | G.card = n} := by
    have := cnt_m (d := d) (J := J) MeasurableSet.univ {n}
    refine (congrArg MeasurableSet (Set.ext fun G => ?_)).mp this
    simp
  have h2 : MeasurableSet {G : Finset (MkB d J) | ∀ i, ∃ z ∈ G, z ∈ {z | pc k z = p i}} := by
    have : {G : Finset (MkB d J) | ∀ i, ∃ z ∈ G, z ∈ {z | pc k z = p i}} = ⋂ i, {G | ∃ z ∈ G, z ∈ {z | pc k z = p i}} := by ext; simp
    rw [this]; exact MeasurableSet.iInter fun i => hit_m (pc_m k (p i))
  exact h1.inter h2
def en {n : ℕ} (k : ℕ) (p : Fin n → Cd d J × ℤ) (G : Finset (MkB d J)) (i : Fin n) : MkB d J := if h : G ∈ Dk k p then (h.2 i).choose else z0 d J
lemma en_spec {n : ℕ} {k : ℕ} {p : Fin n → Cd d J × ℤ} (hp : Function.Injective p) {G : Finset (MkB d J)} (h : G ∈ Dk k p) :
    (∀ i, en k p G i ∈ G ∧ pc k (en k p G i) = p i) ∧ Function.Injective (en k p G) ∧ Finset.univ.image (en k p G) = G := by
  have a : ∀ i, en k p G i ∈ G ∧ pc k (en k p G i) = p i := fun i => by unfold en; rw [dif_pos h]; exact (h.2 i).choose_spec
  have b : Function.Injective (en k p G) := fun i l e => hp (by rw [← (a i).2, ← (a l).2, e])
  refine ⟨a, b, Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact (a i).1
  · rw [Finset.card_image_of_injective _ b, Finset.card_univ, Fintype.card_fin, h.1]
lemma en_m {n : ℕ} (k : ℕ) {p : Fin n → Cd d J × ℤ} (hp : Function.Injective p) : @Measurable _ _ (mGB d J) _ (en k p) := by
  letI : MeasurableSpace (Finset (MkB d J)) := mGB d J
  refine measurable_pi_iff.2 fun i A hA => ?_
  have e : (fun G => en k p G i) ⁻¹' A = (Dk k p ∩ {G | ∃ z ∈ G, z ∈ A ∩ {z | pc k z = p i}}) ∪ ((Dk k p)ᶜ ∩ {_G | z0 d J ∈ A}) := by
    ext G
    by_cases h : G ∈ Dk k p
    · obtain ⟨a, b, c⟩ := en_spec hp h
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, h, true_and, Set.mem_compl_iff, not_true, false_and, or_false, Set.mem_setOf_eq]
      constructor
      · intro hA; exact ⟨_, (a i).1, hA, (a i).2⟩
      · rintro ⟨z, hz, hzA, hzp⟩
        rw [← c] at hz
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hz
        have : l = i := hp (by rw [← (a l).2, hzp])
        rwa [← this]
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, h, false_and, Set.mem_compl_iff, not_false_eq_true, true_and, false_or, Set.mem_setOf_eq]
      unfold en; rw [dif_neg h]
  rw [e]
  exact ((Dk_m k p).inter (hit_m (hA.inter (pc_m k (p i))))).union ((Dk_m k p).compl.inter (MeasurableSet.const _))
/-- **functions of a mark list** -/
theorem mG_out {β : Type*} [MeasurableSpace β] (f : Finset (MkB d J) → β) (gs : ∀ n, (Fin n → MkB d J) → β) (mg : ∀ n, Measurable (gs n)) (h : ∀ n (v : Fin n → MkB d J), Function.Injective v → f (Finset.univ.image v) = gs n v) :
    @Measurable _ _ (mGB d J) _ f := by
  letI : MeasurableSpace (Finset (MkB d J)) := mGB d J
  intro s hs
  have e : f ⁻¹' s = ⋃ (k : ℕ) (n : ℕ) (p : {p : Fin n → Cd d J × ℤ // Function.Injective p}), Dk k p.1 ∩ (fun G => gs n (en k p.1 G)) ⁻¹' s := by
    ext G
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro hG
      obtain ⟨k, hk⟩ := pc_sep G
      let q : Fin G.card → MkB d J := fun i => (G.equivFin.symm i).1
      have hp : Function.Injective fun i => pc k (q i) := fun i l e => G.equivFin.symm.injective (Subtype.ext (hk (G.equivFin.symm i).2 (G.equivFin.symm l).2 e))
      have hD : G ∈ Dk k fun i => pc k (q i) := ⟨rfl, fun i => ⟨q i, (G.equivFin.symm i).2, rfl⟩⟩
      obtain ⟨-, b, c⟩ := en_spec hp hD
      exact ⟨k, _, ⟨_, hp⟩, hD, by rw [← h _ _ b, c]; exact hG⟩
    · rintro ⟨k, n, ⟨p, hp⟩, hD, hG⟩
      obtain ⟨-, b, c⟩ := en_spec hp hD
      rw [← h _ _ b, c] at hG; exact hG
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun p => (Dk_m k p.1).inter ((mg n).comp (en_m k p.2) hs)
end out
/-! ## the measures -/
open FH.PD hiding can_meas lint_val
/-- `μ` with a list of inserted actions -/
def muL (P : Params) (J : ℕ) [NeZero J] (g : ℝ) (l : List (ℝ × Ac d)) : Measure (HB d J) :=
  (((Measure.sum fun c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → EvT d)) => ((volume : Measure (Fin c.1 → ℝ)).restrict (AR.Simp c.1 J)).map fun t =>
      mkH c.2.1 (skt ((List.ofFn fun i => (t i, (Sum.inl (c.2.2 i) : Ac d))) ++ l))).restrict {ω | cls J ω}).withDensity
    fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True))).comap Subtype.val
theorem muL_eq (P : Params) (g : ℝ) (G : Finset (MkB d J)) : muB P J g G = muL P J g (unB G) := rfl
theorem muL_pm (P : Params) (g : ℝ) {l l' : List (ℝ × Ac d)} (h : l.Perm l') : muL P J g l = muL P J g l' := by
  have e : ∀ L : List (ℝ × Ac d), skt (L ++ l) = skt (L ++ l') := fun L => skt_unique ((h.append_left L).trans (List.mergeSort_perm _ _).symm) (skt_pw _)
  unfold muL; simp only [e]
open Classical in
theorem muL_lint (P : Params) (g : ℝ) (l : List (ℝ × Ac d)) {H : Hs d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω : HB d J, H ω.1 ∂muL P J g l = ∑ α : KT d, ∑' n : ℕ, ∑ ev : Fin n → EvT d, ∫⁻ t in AR.Simp n J,
      ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * H ω) (hc l α ev t) := by
  let ρ : Hs d → ℝ≥0∞ := fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True))
  have mρ : Measurable ρ := ENNReal.measurable_ofReal.comp ((nm_meas fun c => ∏ i, am P g (c.2.2 i)).mul (Real.measurable_exp.comp (ocR_meas.const_mul _)))
  have mA : MeasurableSet ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}) := can_meas.inter cls_meas
  unfold muL; rw [lint_val, restrict_withDensity can_meas, lintegral_withDensity_eq_lintegral_mul _ mρ hH, Measure.restrict_restrict can_meas, ← lintegral_indicator mA, lintegral_sum_measure, ENNReal.tsum_sigma']
  refine (tsum_congr fun n => (ENNReal.tsum_prod' (f := fun q : (Pl d → Letter) × (Fin n → EvT d) => _)).trans (tsum_fintype _)).trans ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun α _ => tsum_congr fun n => (tsum_fintype _).trans (Finset.sum_congr rfl fun ev _ => ?_)
  exact lintegral_map ((mρ.mul hH).indicator mA) (hc_meas l α ev)
/-! ### the inserted actions of an enumeration -/
def lv {n : ℕ} (v : Fin n → MkB d J) : List (ℝ × Ac d) := (List.ofFn v).filterMap MkB.act
theorem lv_pm {n : ℕ} {v : Fin n → MkB d J} (h : Function.Injective v) : (unB (open Classical in Finset.univ.image v)).Perm (lv v) := by
  classical
  unfold unB lv
  refine List.Perm.filterMap _ ?_
  refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_ofFn.2 h)).2 fun z => ?_
  rw [Finset.mem_toList, Finset.mem_image, List.mem_ofFn]; simp
/-- with fixed codes the actions are fixed and the times are coordinates -/
theorem lv_cd : ∀ (n : ℕ) (q : Fin n → Cd d J), ∃ (m : ℕ) (ι : Fin m → Fin n) (a : Fin m → Ac d), ∀ v : Fin n → MkB d J, (fun i => cd (v i)) = q → lv v = List.ofFn fun j => (tmk (v (ι j)), a j)
  | 0, q => ⟨0, id, fun i => i.elim0, fun v _ => by simp [lv]⟩
  | n + 1, q => by
    obtain ⟨m, ι, a, h⟩ := lv_cd n fun i => q i.succ
    have ls : ∀ v : Fin (n + 1) → MkB d J, lv v = (v 0).act.toList ++ lv fun i => v i.succ := fun v => by
      unfold lv; rw [List.ofFn_succ, List.filterMap_cons]; cases (v 0).act <;> rfl
    rcases hq : q 0 with ⟨x, b, b', s⟩ | r
    · refine ⟨m + 1, Fin.cons 0 fun j => (ι j).succ, Fin.cons (.inr ([(x, b, b')], some s, decide (s ≠ 0))) a, fun v hv => ?_⟩
      rw [ls, h (fun i => v i.succ) (funext fun i => congrFun hv i.succ), List.ofFn_succ]
      have h0 : cd (v 0) = .inl (x, b, b', s) := (congrFun hv 0).trans hq
      cases hz : v 0 with
      | un x' u c c' s' =>
        rw [hz] at h0
        simp only [cd, Sum.inl.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
        simp only [Fin.cons_zero, Fin.cons_succ, MkB.act, Option.toList, List.singleton_append, hz, tmk]
      | ps => rw [hz] at h0; simp [cd] at h0
      | ed => rw [hz] at h0; simp [cd] at h0
    · refine ⟨m, fun j => (ι j).succ, a, fun v hv => ?_⟩
      rw [ls, h (fun i => v i.succ) (funext fun i => congrFun hv i.succ)]
      have h0 : cd (v 0) = .inr r := (congrFun hv 0).trans hq
      cases hz : v 0 with
      | un x' u c c' s' => rw [hz] at h0; simp [cd] at h0
      | ps => simp [MkB.act]
      | ed => simp [MkB.act]
/-- joint measurability of the history in the marks and the times -/
theorem hcv_m {n : ℕ} (α : KT d) {N : ℕ} (ev : Fin N → EvT d) : Measurable fun p : (Fin n → MkB d J) × (Fin N → ℝ) => hc (lv p.1) α ev p.2 := by
  intro s hs
  have mc : Measurable fun v : Fin n → MkB d J => fun i => cd (v i) := measurable_pi_lambda _ fun i => cd_m.comp (measurable_pi_apply i)
  choose m ι a h using lv_cd (d := d) (J := J) n
  have e : (fun p : (Fin n → MkB d J) × (Fin N → ℝ) => hc (lv p.1) α ev p.2) ⁻¹' s = ⋃ q : Fin n → Cd d J, {p | (fun i => cd (p.1 i)) = q} ∩
      {p | hc (List.ofFn fun j => (tmk (p.1 (ι q j)), a q j)) α ev p.2 ∈ s} := by
    ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hp; exact ⟨_, rfl, by rw [← h _ p.1 rfl]; exact hp⟩
    · rintro ⟨q, hq, hp⟩; rw [h q p.1 hq]; exact hp
  rw [e]
  refine MeasurableSet.iUnion fun q => (mc.comp measurable_fst (measurableSet_singleton q)).inter ?_
  have k := skt_ofFn_meas (n := N + m q) α (fun i t => t i) (fun i => measurable_pi_apply i) (Fin.append (fun i => (Sum.inl (ev i) : Ac d)) (a q))
  have ap : Measurable fun p : (Fin n → MkB d J) × (Fin N → ℝ) => (Fin.append p.2 (fun j => tmk (p.1 (ι q j))) : Fin (N + m q) → ℝ) := by
    refine measurable_pi_iff.2 fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact (measurable_pi_apply j).comp measurable_snd
    · simp only [Fin.append_right]; exact tmk_m.comp ((measurable_pi_apply (ι q j)).comp measurable_fst)
  have e2 : (fun p : (Fin n → MkB d J) × (Fin N → ℝ) => hc (List.ofFn fun j => (tmk (p.1 (ι q j)), a q j)) α ev p.2) = (fun t : Fin (N + m q) → ℝ => mkH α (skt (List.ofFn fun i => (t i, (Fin.append (fun i => (Sum.inl (ev i) : Ac d)) (a q) : Fin (N + m q) → Ac d) i)))) ∘
      fun p => (Fin.append p.2 (fun j => tmk (p.1 (ι q j))) : Fin (N + m q) → ℝ) := funext fun p => by
    show mkH α (skt _) = mkH α (skt _)
    congr 2
    exact (lst_app p.2 (fun j => tmk (p.1 (ι q j))) (fun i => (Sum.inl (ev i) : Ac d)) (a q)).symm
  have r := k.comp ap
  rw [← e2] at r
  exact r hs
/-- **`mmu`** -/
theorem mmuC (P : Params) (g : ℝ) : @Measurable _ _ (mGB d J) _ fun G : Finset (MkB d J) => muB P J g G := by
  classical
  refine mG_out _ (fun n v => muL P J g (lv v)) (fun n => ?_) fun n v hv => by rw [muL_eq]; exact muL_pm P g (lv_pm hv)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  obtain ⟨s', hs', rfl⟩ := hs
  have e : ∀ v : Fin n → MkB d J, muL P J g (lv v) (Subtype.val ⁻¹' s') = ∫⁻ ω : HB d J, s'.indicator 1 ω.1 ∂muL P J g (lv v) := fun v => by
    have : (fun ω : HB d J => s'.indicator (1 : Hs d → ℝ≥0∞) ω.1) = (Subtype.val ⁻¹' s').indicator 1 := rfl
    rw [this, lintegral_indicator_one (measurable_subtype_coe hs')]
  have m1 : Measurable (s'.indicator (1 : Hs d → ℝ≥0∞)) := measurable_one.indicator hs'
  simp only [e, muL_lint P g _ m1]
  refine Finset.measurable_sum _ fun α _ => Measurable.ennreal_tsum fun N => Finset.measurable_sum _ fun ev _ => ?_
  have mΦ : Measurable (({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * s'.indicator (1 : Hs d → ℝ≥0∞) ω)) :=
    ((ENNReal.measurable_ofReal.comp ((nm_meas fun c => ∏ i, am P g (c.2.2 i)).mul (Real.measurable_exp.comp (ocR_meas.const_mul _)))).mul m1).indicator (can_meas.inter cls_meas)
  exact Measurable.lintegral_prod_right' (f := fun p : (Fin n → MkB d J) × (Fin N → ℝ) => _) (mΦ.comp (hcv_m α ev))
end FH.PF
#print axioms FH.PF.mG_out
#print axioms FH.PF.mmuC
