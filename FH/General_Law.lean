/-
All actual torus ensembles, including prescribed input lists, and exterior
record measures are concentrated on histories in free general position.
-/
import FH.General_Core
import FH.PD_Mes
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.General
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

variable {P : Params} {g : ℝ} {ω : Hs d} {e : ExB d J} {Q : Box} {G : Finset (MkB d J)}

theorem no_unB {t : ℝ} {a : EvT d} : (t,.inl a) ∉ unB G := by
  intro h
  obtain ⟨z,_,hz⟩ := mem_unB.mp h
  cases z <;> simp [MkB.act] at hz

theorem p_simple (α : R6.KT d) {n : ℕ} (ev : Fin n → EvT d) (ts : Fin n → ℝ)
    (h : Function.Injective ts) : Simple (PD.hc (unB G) α ev ts) := by
  have p : ∀ t (a : EvT d), (t,.inl a) ∈ acs (PD.hc (unB G) α ev ts) →
      ∃ i, ts i = t ∧ ev i = a := by
    intro t a he
    change (t,.inl a) ∈ acs (mkH α (skt (lf ev ts ++ unB G))) at he
    rw [acs_mkH', (skt_pm _).mem_iff, List.mem_append] at he
    obtain ⟨i,hi⟩ := mem_lf.mp (he.resolve_right no_unB)
    exact ⟨i,(Prod.mk.inj hi).1,Sum.inl.inj (Prod.mk.inj hi).2⟩
  intro t a b _ _ ha hb
  obtain ⟨i,h1,rfl⟩ := p t a ha
  obtain ⟨j,h2,rfl⟩ := p t b hb
  exact congrArg _ (h (h1.trans h2.symm))

omit [NeZero J] in
theorem ae_from_lint {μ : Measure (HB d J)} {p : Hs d → Prop}
    (mp : MeasurableSet {ω | p ω})
    (h : ∫⁻ ω : HB d J, ({ω : Hs d | ¬ p ω}.indicator 1 ω.1 : ℝ≥0∞) ∂μ = 0) :
    ∀ᵐ ω ∂μ, p ω.1 := by
  have mH : Measurable fun ω : HB d J => ({ω : Hs d | ¬ p ω}.indicator 1 ω.1 : ℝ≥0∞) :=
    (measurable_one.indicator mp.compl).comp measurable_subtype_coe
  filter_upwards [(lintegral_eq_zero_iff mH).1 h] with ω hω
  by_contra q
  have : ({ω : Hs d | ¬ p ω}.indicator 1 ω.1 : ℝ≥0∞) = 1 := Set.indicator_of_mem q _
  exact one_ne_zero (this.symm.trans hω)

theorem law (P : Params) (g : ℝ) (G : Finset (MkB d J)) :
    ∀ᵐ ω ∂muB P J g G, Simple ω.1 := by
  classical
  apply ae_from_lint Simple.ms
  rw [PD.muB_lint P g G (H:={ω : Hs d | ¬ Simple ω}.indicator 1)
    (measurable_one.indicator Simple.ms.compl)]
  refine Finset.sum_eq_zero fun α _ => ENNReal.tsum_eq_zero.mpr fun n =>
    Finset.sum_eq_zero fun ev _ => ?_
  rw [setLIntegral_congr_fun (g:=fun _ => 0) (AR.simp_meas n J) fun t ht => ?_]
  · simp
  · split_ifs
    · rw [Set.indicator_of_notMem (not_not.mpr (p_simple (G:=G) α ev t ht.2.injective)), mul_zero]
    · rfl

theorem Apart.star {see : ℝ → EvT d → Prop} (h : Apart see e.2.2.1) (Q : Box) :
    Apart see (R6.star Q e) := by
  have p : ∀ t (a : EvT d), (t,.inl a) ∈ acs (R6.star Q e) → (t,.inl a) ∈ acs e.2.2.1 := by
    intro t a ha
    refine (acs_star.mp ha).resolve_right ?_
    intro hu
    obtain ⟨x,_,hx⟩ := mem_usl.mp hu
    simp [uac] at hx
  exact fun t a b h1 h2 h3 h4 => h t a b h1 h2 (p t a h3) (p t b h4)

theorem exterior (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) :
    ∀ᵐ e ∂rhoC P g Q G, Simple e.2.2.1 := by
  classical
  have mS : MeasurableSet {e : ExB d J | Simple e.2.2.1} := e_h Simple.ms
  unfold rhoC
  rw [ae_withDensity_iff (Xd_meas P g Q), Measure.ae_sum_iff]
  intro c
  have h : ∀ᵐ e ∂((volume : Measure (Fin c.2.1.1 → ℝ)).restrict (HX.Sh.Sx 0 J c.2.1.1)).map
      (Er G c.2.2 c.1 c.2.1.2), Simple e.2.2.1 := by
    rw [ae_map_iff (Er_meas G _ _ _).aemeasurable mS]
    have eq : HX.Sh.Sx 0 J c.2.1.1 = AR.Simp c.2.1.1 J :=
      Set.ext fun _ => ⟨fun ht => ⟨ht.2,ht.1⟩, fun ht => ⟨ht.2,ht.1⟩⟩
    rw [eq]
    filter_upwards [ae_restrict_mem (AR.simp_meas _ _)] with t ht
    exact p_simple (G:=G) c.1 c.2.1.2 t ht.2.injective
  exact h.mono fun _ he _ => he

end FH.RiskH.General
#print axioms FH.RiskH.General.law
#print axioms FH.RiskH.General.exterior
#print axioms FH.RiskH.General.Apart.star
