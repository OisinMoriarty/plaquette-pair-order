/-
The unmarked periodic law in C_Defs is supported on consistent live
ordinary words. Proved directly for PB.muB, including zero-weight events,
then transported to arbitrary absolutely continuous tilts.
-/
import FH.C86B_Interface

open MeasureTheory Filter FH.PA FH.PB FH.R6 FH.C86B
open scoped ENNReal
noncomputable section
namespace FH.C86P.Physical
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J]

def Ordinary (ω : Hs d) : Prop := ∀ i, isMk (ω.1.2.2 i) = false

structure Live (P : Params) (J : ℕ) (ω : Hs d) : Prop where
  closed : cls J ω
  free : Ordinary ω
  nonzero : ∀ i, am P 0 (ω.1.2.2 i) ≠ 0

theorem ordinary_meas : MeasurableSet {ω : Hs d | Ordinary ω} :=
  PD.hs_set fun c => MeasurableSet.const (∀ i, isMk (c.2.2 i) = false)

theorem ordinary_empty (α : Pl d → Letter) {n : ℕ} (ev : Fin n → EvT d)
    (t : Fin n → ℝ) :
    Ordinary (PD.hc (unB (∅ : Finset (MkB d J))) α ev t) := by
  let γ := PD.hc (unB (∅ : Finset (MkB d J))) α ev t
  intro i
  have hi : (γ.2 i, γ.1.2.2 i) ∈ acs γ := mem_acs'.mpr ⟨i,rfl⟩
  unfold γ PD.hc at hi
  rw [acs_mkH', (skt_pm _).mem_iff, List.mem_append] at hi
  rcases hi with h | h
  · obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
    rw [← (Prod.mk.inj hj).2]
    rfl
  · obtain ⟨z,hz,_⟩ := mem_unB.mp h
    exact absurd hz (Finset.notMem_empty z)

def raw (d J : ℕ) [NeZero d] [NeZero J] : Measure (Hs d) :=
  Measure.sum fun c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → EvT d)) =>
    ((volume : Measure (Fin c.1 → ℝ)).restrict (AR.Simp c.1 J)).map
      (PD.hc (unB (∅ : Finset (MkB d J))) c.2.1 c.2.2)

theorem ae_ordinary (d J : ℕ) [NeZero d] [NeZero J] :
    ∀ᵐ ω ∂raw d J, Ordinary ω := by
  rw [raw, Measure.ae_sum_iff]
  intro c
  exact (ae_map_iff (PD.hc_meas _ _ _).aemeasurable ordinary_meas).mpr
    (Eventually.of_forall fun t => ordinary_empty _ _ t)

theorem live_mu (P : Params) :
    ∀ᵐ γ : HB d J ∂muB P J 0 ∅, Live P J γ.1 := by
  have hm : Measurable (dens P 0 J : Hs d → ℝ≥0∞) :=
    ENNReal.measurable_ofReal.comp
      ((PD.nm_meas fun c => ∏ i, am P 0 (c.2.2 i)).mul
        (Real.measurable_exp.comp (PD.ocR_meas.const_mul _)))
  change ∀ᵐ γ : HB d J ∂(((raw d J).restrict {ω | cls J ω}).withDensity
      (dens P 0 J)).comap Subtype.val, Live P J γ.1
  refine ae_subtype (p := Live P J) ?_
  rw [ae_withDensity_iff hm]
  filter_upwards [ae_restrict_of_ae (ae_ordinary d J), ae_restrict_mem PD.cls_meas]
    with ω ho hc
  intro hw
  refine ⟨hc,ho,?_⟩
  intro i hi
  apply hw
  unfold dens
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
  exact ENNReal.ofReal_zero

theorem live_tilt (P : Params) {ν : Measure (HB d J)} (h : ν ≪ muB P J 0 ∅) :
    ∀ᵐ γ ∂ν, Live P J γ.1 := h.ae_le (live_mu P)

#print axioms ordinary_meas
#print axioms ordinary_empty
#print axioms ae_ordinary
#print axioms live_mu
#print axioms live_tilt
end FH.C86P.Physical
