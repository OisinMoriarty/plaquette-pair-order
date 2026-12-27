/-
H.8(a) gives identities almost everywhere. Preserve them by integration
against an absolutely continuous probability and then by a limit. This
does not identify a raw value of a BV kernel on a null set of times.
-/
import FH.J86E_All

open FH.HI MeasureTheory Filter
open scoped Topology
noncomputable section
namespace FH.J86.E

variable {L J : ℕ} [NeZero L] {α : Type*} {B : Book L J α}
variable {V : Type*} [NormedAddCommGroup V] {X Y : Finset (HI.Site L)} {m : ℝ}

/-- Closedness of both cancellations and all entry bounds under a common limit. -/
theorem PairOK.limit {ι : Type*} {u : Filter ι} [u.NeBot] {K : ι → Density L V}
    {F : Density L V} (h : ∀ᶠ r in u, PairOK X Y m (K r))
    (ht : ∀ x y, Tendsto (fun r => K r x y) u (𝓝 (F x y))) : PairOK X Y m F := by
  refine ⟨fun y => ?_, fun x => ?_, fun x y => ?_⟩
  · have hs := tendsto_finset_sum (f := fun x r => K r x y)
      Finset.univ (fun x _ => ht x y)
    exact tendsto_nhds_unique hs (tendsto_const_nhds.congr' (h.mono fun _ hr => (hr.left y).symm))
  · have hs := tendsto_finset_sum (f := fun y r => K r x y)
      Finset.univ (fun y _ => ht x y)
    exact tendsto_nhds_unique hs (tendsto_const_nhds.congr' (h.mono fun _ hr => (hr.right x).symm))
  · exact le_of_tendsto (ht x y).norm (h.mono fun _ hr => hr.entry x y)

variable [NormedSpace ℝ V]
variable {S : Type*} [MeasurableSpace S] {μ ν : Measure S}

/-- Normalize a mollifier by regarding it as a probability. No inverse
width factor survives the bound. S may be a product of two time spaces. -/
theorem PairOK.average [IsProbabilityMeasure ν] (hac : ν ≪ μ)
    {K : S → Density L V}
    (hk : ∀ᵐ t ∂μ, PairOK X Y m (K t))
    (hmeas : ∀ x y, AEStronglyMeasurable (fun t => K t x y) μ) :
    PairOK X Y m (fun x y => ∫ t, K t x y ∂ν) := by
  have hk' : ∀ᵐ t ∂ν, PairOK X Y m (K t) := hk.filter_mono hac.ae_le
  have hi : ∀ x y, Integrable (fun t => K t x y) ν := fun x y =>
    (integrable_const (if x ∈ X ∧ y ∈ Y then m else 0)).mono'
      ((hmeas x y).mono_ac hac) (hk'.mono fun _ h => h.entry x y)
  refine ⟨fun y => ?_, fun x => ?_, fun x y => ?_⟩
  · rw [← integral_finset_sum Finset.univ (f := fun x t => K t x y) (fun x _ => hi x y)]
    exact (integral_congr_ae (g := fun _ => 0) (hk'.mono fun _ h => h.left y)).trans
      (integral_zero _ _)
  · rw [← integral_finset_sum Finset.univ (f := fun y t => K t x y) (fun y _ => hi x y)]
    exact (integral_congr_ae (g := fun _ => 0) (hk'.mono fun _ h => h.right x)).trans
      (integral_zero _ _)
  · refine (norm_integral_le_of_norm_le
      (integrable_const (if x ∈ X ∧ y ∈ Y then m else 0))
      (hk'.mono fun _ h => h.entry x y)).trans ?_
    simp

theorem VV.sampled {ι : Type*} {u : Filter ι} [u.NeBot] {ν : ι → Measure S}
    [∀ r, IsProbabilityMeasure (ν r)] {A : ℝ} {a : α} {k l : Fin J}
    {K : S → Density L V} {F : Density L V} (hac : ∀ r, ν r ≪ μ)
    (hk : ∀ᵐ t ∂μ, VV B A a k l (K t))
    (hmeas : ∀ x y, AEStronglyMeasurable (fun t => K t x y) μ)
    (ht : ∀ x y, Tendsto (fun r => ∫ t, K t x y ∂ν r) u (𝓝 (F x y))) :
    VV B A a k l F :=
  PairOK.limit (K := fun r x y => ∫ t, K t x y ∂ν r)
    (Eventually.of_forall fun r => PairOK.average (hac r) hk hmeas) ht

omit [NormedSpace ℝ V] in
/-- Useful for the sum over sites after anchoring. At this stage the
entry-wise sampling times may even be unrelated. -/
theorem PairOK.entry_sup {T : Type*} [Nonempty T] {K : T → Density L V}
    (hk : ∀ t, PairOK X Y m (K t)) (x y : HI.Site L) :
    (⨆ t, ‖K t x y‖) ≤ if x ∈ X ∧ y ∈ Y then m else 0 :=
  ciSup_le fun t => (hk t).entry x y

theorem pair_meas (f : Link L → HI.Site L → ℝ) (i j : Link L) {K : S → Density L V}
    (hmeas : ∀ x y, AEStronglyMeasurable (fun t => K t x y) μ) :
    AEStronglyMeasurable (fun t => pair f i j (K t)) μ := by
  have hs := Finset.aestronglyMeasurable_sum (μ := μ)
    (f := fun x => ∑ y, fun t => f i x • f j y • K t x y) Finset.univ
    (fun x _ => Finset.aestronglyMeasurable_sum Finset.univ fun y _ =>
      ((hmeas x y).const_smul (f j y)).const_smul (f i x))
  have he : (fun t => pair f i j (K t)) =
      ∑ x, ∑ y, fun t => f i x • f j y • K t x y := by
    funext t
    simp only [pair, Finset.sum_apply]
  rw [he]
  exact hs

end FH.J86.E

#print axioms FH.J86.E.PairOK.limit
#print axioms FH.J86.E.PairOK.average
#print axioms FH.J86.E.VV.sampled
#print axioms FH.J86.E.PairOK.entry_sup
#print axioms FH.J86.E.pair_meas
