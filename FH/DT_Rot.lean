/-
FH.DT_Rot: the change of variables of Lemma D.11: opening the time circle at `t0` and the space torus at `p` preserves the sum over the labels and the integral over the ordered times (`J_rot`). No axioms, no `sorry`.
-/
import FH.DT_Geo
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh
theorem rr_meas (m : ℕ) (t0 : ℝ) : Measurable (rr m t0) := Measurable.ite measurableSet_Ioi measurable_id (measurable_id.add_const _)
theorem rr_mp {m : ℕ} {t0 : ℝ} (h0 : 0 ≤ t0) (h1 : t0 < m) : MeasurePreserving (rr m t0) (volume.restrict (Set.Ioo 0 (m : ℝ))) (volume.restrict (Set.Ioo t0 (t0 + m))) := by
  refine ⟨rr_meas m t0, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (rr_meas m t0) hs, Measure.restrict_apply ((rr_meas m t0) hs), Measure.restrict_apply hs]
  have e1 : rr m t0 ⁻¹' s ∩ Set.Ioo 0 (m : ℝ) = (fun t => t + (m : ℝ)) ⁻¹' (s ∩ Set.Ioc (m : ℝ) (t0 + m)) ∪ (s ∩ Set.Ioo t0 m) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
    unfold rr; split_ifs with h
    · constructor
      · rintro ⟨a, b, c⟩; exact Or.inr ⟨a, h, c⟩
      · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
        · linarith
        · exact ⟨a, by linarith, c⟩
    · constructor
      · rintro ⟨a, b, c⟩; exact Or.inl ⟨a, by linarith, by linarith⟩
      · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
        · exact ⟨a, by linarith, by linarith⟩
        · exact absurd b h
  have e2 : volume (s ∩ Set.Ioo t0 (t0 + (m : ℝ))) = volume (s ∩ Set.Ioc (m : ℝ) (t0 + m) ∪ s ∩ Set.Ioo t0 m) := by
    refine measure_congr ?_
    have n1 : ∀ᵐ t : ℝ, t ≠ m := by rw [ae_iff]; simp
    have n2 : ∀ᵐ t : ℝ, t ≠ t0 + m := by rw [ae_iff]; simp
    filter_upwards [n1, n2] with t a b
    refine propext ?_
    show (t ∈ s ∧ t0 < t ∧ t < t0 + m) ↔ ((t ∈ s ∧ m < t ∧ t ≤ t0 + m) ∨ (t ∈ s ∧ t0 < t ∧ t < m))
    constructor
    · rintro ⟨c, d, e⟩
      rcases lt_or_gt_of_ne a with f | f
      · exact Or.inr ⟨c, d, f⟩
      · exact Or.inl ⟨c, f, e.le⟩
    · rintro (⟨c, d, e⟩ | ⟨c, d, e⟩)
      · exact ⟨c, by linarith, lt_of_le_of_ne e b⟩
      · exact ⟨c, d, by linarith⟩
  have d1 : Disjoint ((fun t => t + (m : ℝ)) ⁻¹' (s ∩ Set.Ioc (m : ℝ) (t0 + m))) (s ∩ Set.Ioo t0 m) := by
    rw [Set.disjoint_left]; rintro t ⟨-, -, a⟩ ⟨-, b, -⟩; linarith
  have d2 : Disjoint (s ∩ Set.Ioc (m : ℝ) (t0 + m)) (s ∩ Set.Ioo t0 m) := by
    rw [Set.disjoint_left]; rintro t ⟨-, a, -⟩ ⟨-, -, b⟩; linarith
  rw [e1, e2, measure_union d1 (hs.inter measurableSet_Ioo), measure_union d2 (hs.inter measurableSet_Ioo), measure_preimage_add_right]
theorem cb_pi (a b : ℝ) (n : ℕ) : (volume : Measure (Fin n → ℝ)).restrict (Cb a b (Fin n)) = Measure.pi fun _ => volume.restrict (Set.Ioo a b) := by
  rw [show Cb a b (Fin n) = Set.univ.pi fun _ => Set.Ioo a b by ext; simp [Cb], volume_pi, Measure.restrict_pi_pi]
theorem rr_int {m : ℕ} {t0 : ℝ} (h0 : 0 ≤ t0) (h1 : t0 < m) {n : ℕ} {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ ts in Cb 0 (m : ℝ) (Fin n), f (fun i => rr m t0 (ts i)) = ∫⁻ ts in Cb t0 (t0 + m) (Fin n), f ts := by
  rw [cb_pi, cb_pi]
  exact (measurePreserving_pi _ _ fun _ : Fin n => rr_mp h0 h1).lintegral_comp hf
theorem lfE_inj {m : ℕ} (hm : 0 < m) {p : Site} {e e' : FreeEvent} (h : Mv m e) (h' : Mv m e') (he : lfE m p e = lfE m p e') : e = e' := by
  obtain ⟨x, o, a, b, a', b', rfl, h1, -⟩ := h
  obtain ⟨x', o', c, d, c', d', rfl, h2, -⟩ := h'
  simp only [lfE, FreeEvent.move.injEq] at he ⊢
  refine ⟨?_, he.2⟩
  have := congrArg (FHG.redT m) he.1
  rwa [red_lf hm, red_lf hm, bx_red h1, bx_red h2] at this
/-- **opening the torus in the integral** -/
theorem J_rot {m : ℕ} (hm : 0 < m) {y : Site × ℝ} (h0 : 0 ≤ y.2) (h1 : y.2 < m) {G : Multiset Ev → ℝ≥0∞} (hG : MM G) :
    J 0 (m : ℝ) (fun M => HX.Sh.ind (∀ z ∈ M, Mv m z.2) * G (M.map (lfY m y))) ≤ J y.2 (y.2 + m) G := by
  classical
  refine ENNReal.tsum_le_tsum fun n => ?_
  have mp : ∀ (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), (ms ts ev).map (lfY m y) = ms (fun i => rr m y.2 (ts i)) (fun i => lfE m y.1 (ev i)) := fun ts ev => by
    unfold ms; rw [Multiset.map_map]; rfl
  have mrr : Measurable fun ts : Fin n → ℝ => fun i => rr m y.2 (ts i) := measurable_pi_lambda _ fun i => (rr_meas m y.2).comp (measurable_pi_apply i)
  have hG' : MM fun M => HX.Sh.ind (∀ z ∈ M, Mv m z.2) * G (M.map (lfY m y)) := by
    refine MM.indmul (G := fun M => G (M.map (lfY m y))) (fun n ev => ?_) (p := fun _ e => Mv m e) fun e => MeasurableSet.const _
    have : (fun ts : Fin n → ℝ => G ((ms ts ev).map (lfY m y))) = fun ts => G (ms (fun i => rr m y.2 (ts i)) fun i => lfE m y.1 (ev i)) := by
      funext ts; unfold ms; rw [Multiset.map_map]; rfl
    rw [this]
    exact (hG n _).comp (measurable_pi_lambda _ fun i => (rr_meas m y.2).comp (measurable_pi_apply i))
  have o1 := ord (E := FreeEvent) (Ψ := fun M => HX.Sh.ind (∀ z ∈ M, Mv m z.2) * G (M.map (lfY m y))) (hΨ := hG') (a := 0) (b := (m : ℝ)) n
  have o2 := ord (E := FreeEvent) (Ψ := G) (hΨ := hG) (a := y.2) (b := y.2 + m) n
  have f0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  refine (ENNReal.mul_le_mul_left f0 (ENNReal.natCast_ne_top _)).1 ?_
  rw [← o1, ← o2]
  let F : (Fin n → FreeEvent) → ℝ≥0∞ := fun ev => ∫⁻ ts in Cb y.2 (y.2 + m) (Fin n), G (ms ts ev)
  have a1 : ∀ ev : Fin n → FreeEvent, ∫⁻ ts in Cb 0 (m : ℝ) (Fin n), HX.Sh.ind (∀ z ∈ ms ts ev, Mv m z.2) * G ((ms ts ev).map (lfY m y)) = ({ev | ∀ i, Mv m (ev i)} : Set (Fin n → FreeEvent)).indicator (fun ev => F fun i => lfE m y.1 (ev i)) ev := fun ev => by
    simp only [mp]
    have : ∀ ts : Fin n → ℝ, HX.Sh.ind (∀ z ∈ ms ts ev, Mv m z.2) = HX.Sh.ind (∀ i, Mv m (ev i)) := fun ts => congrArg _ (propext (ms_forall (p := fun _ e => Mv m e)))
    simp only [this]
    by_cases h : ∀ i, Mv m (ev i)
    · rw [Set.indicator_of_mem (show ev ∈ {ev | ∀ i, Mv m (ev i)} from h), ind_t h]; simp only [one_mul]
      exact rr_int h0 h1 (f := fun ts => G (ms ts fun i => lfE m y.1 (ev i))) (hG n _)
    · rw [Set.indicator_of_notMem (show ev ∉ {ev | ∀ i, Mv m (ev i)} from h), ind_f h]; simp
  rw [tsum_congr a1, ← tsum_subtype]
  refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun ev : {ev : Fin n → FreeEvent | ∀ i, Mv m (ev i)} => fun i => lfE m y.1 (ev.1 i)) (fun ev ev' h => Subtype.ext (funext fun i => ?_)) F
  exact lfE_inj hm (ev.2 i) (ev'.2 i) (congrFun h i)
end FH.DT
#print axioms FH.DT.J_rot
