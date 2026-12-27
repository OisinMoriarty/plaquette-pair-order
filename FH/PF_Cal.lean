/-
FH.PF_Cal: calculus of the terms of (C5) for the proof of Theorem C.5. `Te E y L` = the term of a family `L` of labels with the density `E(ω,G)` in place of `w e^U`. What is used of a label at the field `y`: `LO`
(from `FH.R5.Ok5`: `LO.of5`); of the model: `Ev`, measurable finite measures `μ_G`; of the density: `EO`, `∫|E| dμ_G ≤ K` for every `G`. Proved: absolute convergence of a term (`in_ae`, `in_int`, `Te_le`). No axioms, no `sorry`.
-/
import FH.R6_Lab
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF
open FH.C FH.R5 FH.R6 Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
/-- the measures `μ_G`: measurable in `G`, finite -/
structure Ev (M : PM) (mG : MeasurableSpace (ML M)) (g : ℝ) : Prop where
  un : Measurable fun p : ML M × ML M => p.1 ∪ p.2
  mmu : Measurable fun G : ML M => M.mu g G
  fin : ∀ G, IsFiniteMeasure (M.mu g G)
/-- a density -/
structure EO (mG : MeasurableSpace (ML M)) (g : ℝ) (E : M.Hist → ML M → ℂ) (K : ℝ≥0) : Prop where
  meas : Measurable fun p : M.Hist × ML M => E p.1 p.2
  bd : ∀ G, ∫⁻ ω, ‖E ω G‖ₑ ∂M.mu g G ≤ K
/-- what is used of a label at the field `y` -/
structure LO (mG : MeasurableSpace (ML M)) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (y : Fld) (L : Label M g) : Prop where
  prob : IsProbabilityMeasure L.π
  mm : Measurable L.marks
  inside : ∀ θ, ∀ z ∈ L.marks θ, M.mcell z ∈ L.S
  A0 : 0 ≤ L.A
  ex : ∃ h : (M.Hist × ML M) × L.Θ → ℂ, Measurable h ∧ ∀ᵐ θ ∂L.π, (∀ ω G, L.f ω G θ.1 θ.2 y = h ((ω, G), θ)) ∧ (∀ ω G, ‖L.f ω G θ.1 θ.2 y‖ ≤ L.A) ∧
    ∀ p q, Same M agree L.S p q → L.f p.1 p.2 θ.1 θ.2 y = L.f q.1 q.2 θ.1 θ.2 y
theorem LO.of5 {κ δ : ℝ} {L : Label M g} (hκ : 0 ≤ κ) (h : Ok5 mG agree κ δ L) {y : Fld} (hy : ‖y‖ ≤ δ) : LO mG agree y L := by
  haveI := h.prob
  haveI := fun i => (h.tri i).1
  haveI : IsProbabilityMeasure (Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) := inferInstance
  have pp : IsProbabilityMeasure L.π := by unfold Label.π; infer_instance
  refine ⟨pp, h.mm, h.inside, h.A0, ?_⟩
  obtain ⟨gd, g1, g2, g3⟩ := h.gd
  obtain ⟨hh, mh, eh⟩ := g2 y
  refine ⟨hh, mh, ?_⟩
  have a1 : ∀ᵐ θ ∂L.π, gd θ.1 := Measure.quasiMeasurePreserving_fst.ae g1
  have a2 : ∀ᵐ θ ∂L.π, ∀ i, TCl (L.x i) (L.r i) (θ.2 i) := by
    have : ∀ᵐ s ∂(Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))), ∀ i, TCl (L.x i) (L.r i) (s i) := ae_all_iff.2 fun i =>
      (Measure.quasiMeasurePreserving_eval (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) i).ae (h.tri i).2
    exact Measure.quasiMeasurePreserving_snd.ae this
  filter_upwards [a1, a2] with θ h1 h2
  obtain ⟨b1, b2, -, -⟩ := g3 θ.1 h1 θ.2 h2
  refine ⟨eh _ h1 _ h2, fun ω G => (b2 ω G y hy).trans ?_, fun p q => b1 p q y⟩
  have i1 := ind01 L ω G θ.2
  have e1 : Real.exp (-(κ * M.kE (L.marks θ.1))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ (Nat.cast_nonneg _)))
  calc _ ≤ L.A * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left e1 h.A0) i1.2 i1.1 (by linarith [h.A0])
    _ = _ := by ring
section term
variable {I : Type} [Fintype I] (L : I → Label M g)
/-- all marks -/
def unM (θ : ∀ i, (L i).Θ) : ML M := Finset.univ.biUnion fun i => (L i).marks (θ i).1
abbrev piM : Measure (∀ i, (L i).Θ) := Measure.pi fun i => (L i).π
/-- the inner integral -/
def inn (E : M.Hist → ML M → ℂ) (y : Fld) (θ : ∀ i, (L i).Θ) : ℂ := ∫ ω, E ω (unM L θ) * ∏ i, (L i).f ω (unM L θ) (θ i).1 (θ i).2 y ∂M.mu g (unM L θ)
/-- a term of (C5) -/
def Te (E : M.Hist → ML M → ℂ) (y : Fld) : ℂ := ∫ θ, inn L E y θ ∂piM L
variable {L} {E : M.Hist → ML M → ℂ} {K : ℝ≥0} {y : Fld} (ev : Ev M mG g) (hE : EO mG g E K) (hL : ∀ i, LO mG agree y (L i))
include ev in
theorem un_m {α : Type*} [MeasurableSpace α] (G : I → α → ML M) (h : ∀ i, Measurable (G i)) : Measurable fun a => Finset.univ.biUnion fun i => G i a := by
  have : ∀ J : Finset I, Measurable fun a => J.biUnion fun i => G i a := fun J => by
    induction J using Finset.induction_on with
    | empty => simp only [Finset.biUnion_empty]; exact measurable_const
    | insert i J hi ih => simp only [Finset.biUnion_insert]; exact ev.un.comp ((h i).prodMk ih)
  exact this _
include ev hL in
theorem unM_m : Measurable (unM L) := un_m ev (fun i (θ : ∀ i, (L i).Θ) => (L i).marks (θ i).1) fun i => (hL i).mm.comp (measurable_fst.comp (measurable_pi_apply i))
include hL in
theorem pr_L : IsProbabilityMeasure (piM L) := by haveI := fun i => (hL i).prob; infer_instance
include hL in
/-- almost every `θ` is good in all coordinates -/
theorem ae_L {p : ∀ i, (L i).Θ → Prop} (h : ∀ i, ∀ᵐ θ ∂(L i).π, p i θ) : ∀ᵐ θ ∂piM L, ∀ i, p i (θ i) := by
  haveI := fun i => (hL i).prob
  exact ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => (L i).π) i).ae (h i)
include ev hE in
theorem Em (G : ML M) : AEStronglyMeasurable (fun ω => E ω G) (M.mu g G) := (hE.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
include ev hE in
theorem E_int (G : ML M) : Integrable (fun ω => E ω G) (M.mu g G) := ⟨Em ev hE G, lt_of_le_of_lt (hE.bd G) ENNReal.coe_lt_top⟩
include hE in
theorem E_nint (G : ML M) : ∫ ω, ‖E ω G‖ ∂M.mu g G ≤ K := by
  by_cases h : Integrable (fun ω => E ω G) (M.mu g G)
  · rw [integral_norm_eq_lintegral_enorm h.1]
    exact ENNReal.toReal_le_coe_of_le_coe (hE.bd G)
  · rw [integral_undef fun h' => h ⟨(hE.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, (h'.2 : HasFiniteIntegral _ _).mono' (Filter.Eventually.of_forall fun ω => by simp)⟩]; exact K.2
omit [Fintype I] in
include ev hE in
/-- a bounded factor -/
theorem Eb {G : ML M} {f : M.Hist → ℂ} {b : ℝ} (b0 : 0 ≤ b) (hb : ∀ ω, ‖f ω‖ ≤ b) (hm : Measurable f) : Integrable (fun ω => E ω G * f ω) (M.mu g G) ∧ ‖∫ ω, E ω G * f ω ∂M.mu g G‖ ≤ K * b ∧ ∫ ω, ‖E ω G * f ω‖ ∂M.mu g G ≤ K * b := by
  have i1 := E_int ev hE G
  have i2 : Integrable (fun ω => E ω G * f ω) (M.mu g G) := by
    simp only [mul_comm (E _ G)]; exact Integrable.bdd_mul i1 hm.aestronglyMeasurable ⟨b, hb⟩
  have n1 : ∫ ω, ‖E ω G * f ω‖ ∂M.mu g G ≤ K * b := by
    calc _ ≤ ∫ ω, ‖E ω G‖ * b ∂M.mu g G := integral_mono i2.norm (i1.norm.mul_const b) fun ω => by
            dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _)
      _ = (∫ ω, ‖E ω G‖ ∂M.mu g G) * b := integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (E_nint hE G) b0
  exact ⟨i2, (norm_integral_le_integral_norm _).trans n1, n1⟩
/-- the measurable versions -/
def hh (hL : ∀ i, LO mG agree y (L i)) (i : I) : (M.Hist × ML M) × (L i).Θ → ℂ := (hL i).ex.choose
lemma hh_m (i : I) : Measurable (hh hL i) := (hL i).ex.choose_spec.1
lemma hh_ae : ∀ᵐ θ ∂piM L, ∀ i, (∀ ω G, (L i).f ω G (θ i).1 (θ i).2 y = hh hL i ((ω, G), θ i)) ∧ (∀ ω G, ‖(L i).f ω G (θ i).1 (θ i).2 y‖ ≤ (L i).A) ∧
    ∀ p q, Same M agree (L i).S p q → (L i).f p.1 p.2 (θ i).1 (θ i).2 y = (L i).f q.1 q.2 (θ i).1 (θ i).2 y := ae_L hL fun i => (hL i).ex.choose_spec.2
include hL in
lemma prA0 : 0 ≤ ∏ i, (L i).A := Finset.prod_nonneg fun i _ => (hL i).A0
include ev in
lemma hh_pm (G : ML M) (θ : ∀ i, (L i).Θ) : Measurable fun ω => ∏ i, hh hL i ((ω, G), θ i) := Finset.measurable_prod _ fun i _ => (hh_m hL i).comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
include ev hE hL in
/-- **absolute convergence of the inner integral**, with an additional bounded factor -/
theorem in_ae : ∀ᵐ θ ∂piM L, Integrable (fun ω => E ω (unM L θ) * ∏ i, (L i).f ω (unM L θ) (θ i).1 (θ i).2 y) (M.mu g (unM L θ)) ∧ ‖inn L E y θ‖ ≤ K * ∏ i, (L i).A ∧
    ∫ ω, ‖E ω (unM L θ) * ∏ i, (L i).f ω (unM L θ) (θ i).1 (θ i).2 y‖ ∂M.mu g (unM L θ) ≤ K * ∏ i, (L i).A := by
  filter_upwards [hh_ae hL] with θ h
  have e : (fun ω => ∏ i, (L i).f ω (unM L θ) (θ i).1 (θ i).2 y) = fun ω => ∏ i, hh hL i ((ω, unM L θ), θ i) := funext fun ω => Finset.prod_congr rfl fun i _ => (h i).1 _ _
  refine Eb ev hE (prA0 hL) (fun ω => ?_) (by rw [e]; exact hh_pm ev hL _ θ)
  rw [norm_prod]; exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => (h i).2.1 _ _
include ev hE hL in
theorem in_m : AEStronglyMeasurable (inn L E y) (piM L) := by
  have m : Measurable fun θ : ∀ i, (L i).Θ => ∫ ω, E ω (unM L θ) * ∏ i, hh hL i ((ω, unM L θ), θ i) ∂M.mu g (unM L θ) := by
    refine meas_int (ev.mmu.comp (unM_m ev hL)) (fun _ => ev.fin _) (f := fun θ ω => E ω (unM L θ) * ∏ i, hh hL i ((ω, unM L θ), θ i)) ?_
    have m1 : Measurable fun p : (∀ i, (L i).Θ) × M.Hist => (p.2, unM L p.1) := measurable_snd.prodMk ((unM_m ev hL).comp measurable_fst)
    exact (hE.meas.comp m1).mul (Finset.measurable_prod _ fun i _ => (hh_m hL i).comp (m1.prodMk ((measurable_pi_apply i).comp measurable_fst)))
  refine m.aestronglyMeasurable.congr ?_
  filter_upwards [hh_ae hL] with θ h
  unfold inn
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only; rw [Finset.prod_congr rfl fun i _ => (h i).1 _ _])
include ev hE hL in
/-- **absolute convergence of the outer integral** -/
theorem in_int : Integrable (inn L E y) (piM L) := by
  haveI := pr_L hL
  exact Integrable.of_bound (in_m ev hE hL) (K * ∏ i, (L i).A) ((in_ae ev hE hL).mono fun θ h => h.2.1)
include ev hE hL in
theorem Te_le : ‖Te L E y‖ ≤ K * ∏ i, (L i).A := by
  haveI := pr_L hL
  refine (norm_integral_le_of_norm_le_const ((in_ae ev hE hL).mono fun θ h => h.2.1)).trans ?_
  rw [Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
include ev hE hL in
/-- the iterated absolute integral is finite -/
theorem Te_abs : ∫⁻ θ, ∫⁻ ω, ‖E ω (unM L θ) * ∏ i, (L i).f ω (unM L θ) (θ i).1 (θ i).2 y‖ₑ ∂M.mu g (unM L θ) ∂piM L ≤ ENNReal.ofReal (K * ∏ i, (L i).A) := by
  haveI := pr_L hL
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (K * ∏ i, (L i).A)) ((in_ae ev hE hL).mono fun θ h => ?_)).trans (by rw [lintegral_const, measure_univ, mul_one])
  rw [← ofReal_integral_norm_eq_lintegral_enorm h.1]
  exact ENNReal.ofReal_le_ofReal h.2.2
end term
/-! ## change of the index set -/
section index
variable {I I' : Type} [Fintype I] [Fintype I'] {E : M.Hist → ML M → ℂ} {y : Fld}
/-- general change of the auxiliary variables -/
theorem Te_map {L : I → Label M g} {L' : I' → Label M g} (e : (∀ i, (L i).Θ) ≃ᵐ ∀ i, (L' i).Θ) (he : MeasurePreserving e (piM L) (piM L')) (c : ℂ)
    (h : ∀ θ, inn L E y θ = c * inn L' E y (e θ)) : Te L E y = c * Te L' E y := by
  unfold Te; simp only [h]
  rw [integral_const_mul]; congr 1
  exact he.integral_comp e.measurableEmbedding _
theorem Te_re (σ : I ≃ I') (L : I' → Label M g) (hL : ∀ i, SigmaFinite (L i).π) : Te (fun i => L (σ i)) E y = Te L E y := by
  refine (Te_map (L' := L) (MeasurableEquiv.piCongrLeft (fun i => (L i).Θ) σ) (measurePreserving_piCongrLeft (fun i => (L i).π) σ) 1 fun θ => ?_).trans (one_mul _)
  have ap : ∀ i, (MeasurableEquiv.piCongrLeft (fun i => (L i).Θ) σ θ) (σ i) = θ i := fun i => Equiv.piCongrLeft_apply_apply _ _ _ _
  have u : unM (fun i => L (σ i)) θ = unM L (MeasurableEquiv.piCongrLeft (fun i => (L i).Θ) σ θ) := by
    unfold unM; ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, h⟩; exact ⟨σ i, by rw [ap]; exact h⟩
    · rintro ⟨i, h⟩; obtain ⟨i, rfl⟩ := σ.surjective i; exact ⟨i, by rw [ap] at h; exact h⟩
  rw [one_mul]; unfold inn; rw [u]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only; congr 1
  rw [← σ.prod_comp]; exact Finset.prod_congr rfl fun i _ => by rw [ap]
end index
end FH.PF
#print axioms FH.PF.Te_abs
#print axioms FH.PF.in_int
#print axioms FH.PF.Te_re
