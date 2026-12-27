/-
Transfer the common dominating kernel and both densities, with no
change in the parameter, trial rule, or kernel prices.
-/
import FH.CY_Common
import FH.General_Prior
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Cycle
open FH.C Classical FH.CY FH.RiskH.Part

variable {H : Type} [MeasurableSpace H] {a b μ : Measure H}
    {g R : ℝ} {p : H → Prop} {S : Set H}

theorem dens (m : MeasurableSet S) (h : ∀ᵐ x ∂μ, x ∈ S) (f : H → ℝ≥0∞) :
    (μ.withDensity f).comap (Subtype.val : S → H) =
      (μ.comap Subtype.val).withDensity (fun x : S => f x.1) := by
  ext t ht
  have e := MeasurableEmbedding.subtype_coe m
  rw [e.comap_apply,withDensity_apply _ (e.measurableSet_image' ht),
    withDensity_apply _ ht,← lintegral_indicator (e.measurableSet_image' ht),
    ← lintegral_indicator ht]
  have l := e.lintegral_map (μ:=μ.comap Subtype.val) ((Subtype.val '' t).indicator f)
  rw [map_val m h] at l
  rw [l]
  congr 1
  funext x
  simp [Set.indicator]

theorem coupled (m : MeasurableSet S) (h : ∀ᵐ x ∂μ, x ∈ S)
    (u : Coupled a b μ g p) : Coupled (a.comap Subtype.val) (b.comap Subtype.val)
      (μ.comap Subtype.val) g (fun x : S => p x.1) := by
  obtain ⟨f,k,hf,hk,rfl,rfl,t⟩ := u
  exact ⟨_,_,hf.comp measurable_subtype_coe,hk.comp measurable_subtype_coe,
    dens m h f,dens m h k,ae_val m t⟩

variable {M : PM} {T : Set M.Hist} {E : M.Ext → Prop}
def dom (T : Set M.Hist) (D : Domain M) : Domain (keep M T) where
  good X ω G := D.good X ω.1 G
  balanced := D.balanced
  empty := D.empty
  sub b u := D.sub b u

theorem stable (h : Cover M T E) {D : Domain M} (u : Stable D g R) :
    Stable (dom T D) g R := by
  refine ⟨u.nT,?_,?_⟩
  · intro x Q ω G A q w o a b
    exact u.tests (ω:=ω.1) ⟨q.s1,q.s2,q.sub,q.deep⟩ w o a b
  intro x Q ω G A q w o a
  exact coupled h.ms (h.ker_ae (h.take Q ω.1 G ω.2) _ _ _)
    (u.couple (ω:=ω.1) ⟨q.s1,q.s2,q.sub,q.deep⟩ w o a)

end FH.RiskH.Cycle
#print axioms FH.RiskH.Cycle.stable
