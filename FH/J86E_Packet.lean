/-
Local contractions of an already differentiated kernel. A packet records
a weighted sum or integral of legal density samples. Its budget is total
variation. The samples and coefficients can depend on the history.
-/
import FH.J86E_Measure

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace FH.J86.E
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Finite atoms, an absolutely summable representation, or a Bochner
integral. The limit permits approximating an infimal mass or passing to a
chosen value of mollified samples. -/
inductive Packet (ok : V → Prop) : ℝ → V → Prop where
  | zero : Packet ok 0 0
  | finite {ι 𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 V]
      (s : Finset ι) (w : ι → 𝕜) (v : ι → V)
      (hv : ∀ t ∈ s, ok (v t)) :
      Packet ok (∑ t ∈ s, ‖w t‖) (∑ t ∈ s, w t • v t)
  | series {ι 𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 V]
      (w : ι → 𝕜) (v : ι → V)
      (hw : Summable (fun t => ‖w t‖)) (hv : ∀ t, ok (v t)) :
      Packet ok (∑' t, ‖w t‖) (∑' t, w t • v t)
  | measured {S 𝕜 : Type} [MeasurableSpace S] [NormedField 𝕜] [NormedSpace 𝕜 V]
      (μ : Measure S) (w : S → 𝕜) (v : S → V)
      (hw : Integrable w μ) (hm : AEStronglyMeasurable v μ) (hv : ∀ᵐ t ∂μ, ok (v t)) :
      Packet ok (∫ t, ‖w t‖ ∂μ) (∫ t, w t • v t ∂μ)
  | add {m n : ℝ} {x y : V} (hx : Packet ok m x) (hy : Packet ok n y) :
      Packet ok (m + n) (x + y)
  | mono {m n : ℝ} {x : V} (h : Packet ok m x) (hm : m ≤ n) : Packet ok n x
  | limit {m : ℝ} {x : V} {b : ℕ → ℝ} {v : ℕ → V} (h : ∀ n, Packet ok (b n) (v n))
      (hb : Tendsto b atTop (𝓝 m)) (hv : Tendsto v atTop (𝓝 x)) : Packet ok m x

variable {ok : V → Prop} {m q : ℝ} {z : V}

theorem Packet.nonneg (h : Packet ok m z) : 0 ≤ m := by
  induction h with
  | zero => exact le_rfl
  | finite => exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  | series => exact tsum_nonneg fun _ => norm_nonneg _
  | measured => exact integral_nonneg fun _ => norm_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
  | mono _ hm ih => exact ih.trans hm
  | limit _ hb _ ih => exact ge_of_tendsto hb (Eventually.of_forall ih)

omit [NormedSpace ℝ V] in
theorem weighted_integrable {S 𝕜 : Type} [MeasurableSpace S] [NormedField 𝕜] [NormedSpace 𝕜 V]
    {μ : Measure S} {w : S → 𝕜} {v : S → V}
    (hw : Integrable w μ) (hm : AEStronglyMeasurable v μ)
    (hv : ∀ᵐ t ∂μ, ‖v t‖ ≤ q) : Integrable (fun t => w t • v t) μ := by
  refine (hw.norm.const_mul q).mono' (hw.aestronglyMeasurable.smul hm) ?_
  filter_upwards [hv] with t h
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem Packet.bound (h : Packet ok m z) (hq : 0 ≤ q)
    (hv : ∀ v, ok v → ‖v‖ ≤ q) : ‖z‖ ≤ q * m := by
  induction h with
  | zero => simp
  | finite s w v ht =>
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun t hts => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hv _ (ht t hts)) (norm_nonneg _)
  | series w v hw ht =>
    have hb : ∀ t, ‖w t • v t‖ ≤ q * ‖w t‖ := fun t => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hv _ (ht t)) (norm_nonneg _)
    have hs := Summable.of_nonneg_of_le (fun t => norm_nonneg _) hb (hw.mul_left q)
    rw [← hw.tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hs).trans <| hs.tsum_le_tsum hb (hw.mul_left q)
  | measured μ w v hw hm ht =>
    have hi := weighted_integrable hw hm (ht.mono fun t h => hv _ h)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hi.norm (hw.norm.const_mul q) ?_
    filter_upwards [ht] with t h
    change ‖w t • v t‖ ≤ q * ‖w t‖
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hv _ h) (norm_nonneg _)
  | add _ _ ih jh =>
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add ih jh)
  | mono _ hmn ih => exact ih.trans (mul_le_mul_of_nonneg_left hmn hq)
  | limit _ hb ht ih =>
    exact le_of_tendsto_of_tendsto ht.norm (hb.const_mul q) (Eventually.of_forall ih)

theorem Packet.events {ι 𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 V]
    (s : Finset ι) (w : ι → 𝕜) (v : ι → V) (hv : ∀ t ∈ s, ok (v t))
    {D : ℝ} (hw : ∀ t ∈ s, ‖w t‖ ≤ D) :
    Packet ok (D * s.card) (∑ t ∈ s, w t • v t) := by
  refine (Packet.finite s w v hv).mono ((Finset.sum_le_sum hw).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

omit [NormedSpace ℝ V] in
theorem weighted_summable [CompleteSpace V] {ι 𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 V]
    {w : ι → 𝕜} {v : ι → V} (hw : Summable (fun t => ‖w t‖)) (hv : ∀ t, ‖v t‖ ≤ q) :
    Summable (fun t => w t • v t) := by
  refine (hw.mul_left q).of_norm_bounded ?_
  intro t
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hv t) (norm_nonneg _)

end FH.J86.E
#print axioms FH.J86.E.weighted_summable

#print axioms FH.J86.E.Packet.nonneg
#print axioms FH.J86.E.weighted_integrable
#print axioms FH.J86.E.Packet.bound
#print axioms FH.J86.E.Packet.events
