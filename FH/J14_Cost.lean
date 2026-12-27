/- Pay translation costs by summing pointwise over the finite draw
   first. No event measurability premise is needed in this direction. -/
import FH.J14_Mean
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J14
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

variable {ι : Type} {f g : List Ev → ℝ≥0∞} {x y : ℝ≥0∞}


lemma Sample.nz (h : Sample P₀ c S Q a b lam C) :
    Zfree S b .open_ Q lam ≠ 0 :=
  (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) h.mass).ne'

lemma Sample.fin (h : Sample P₀ c S Q a b lam C) :
    Zfree S b .open_ Q lam ≠ ⊤ := by
  obtain ⟨Φ,sup⟩ := h.rep
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (FH.KQ.crude sup h.ok.mu (J8.fixed h.ok h.pos sup).nu h.tilt h.len lam)

lemma le_hist_add (f g : List Ev → ℝ≥0∞) :
    hist S b Q lam f + hist S b Q lam g ≤ hist S b Q lam (fun ℓ => f ℓ + g ℓ) := by
  unfold hist FHG.kernelF
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun e => ?_
  simp only [mul_add]
  exact le_lintegral_add _ _

lemma le_hist_sum (s : Finset ι) (f : ι → List Ev → ℝ≥0∞) :
    (∑ i ∈ s, hist S b Q lam (f i)) ≤ hist S b Q lam (fun ℓ => ∑ i ∈ s, f i ℓ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_hist_add _ _)

variable [Fintype ι]

lemma Sample.fixed (h : Sample P₀ c S Q a b lam C)
    {f : ι → ℝ → List Ev → ℝ≥0∞} {p : ι → List Ev → ℝ≥0∞}
    (h₁ : ∀ i, ∀ t ∈ phases, hist S b Q lam (f i t) ≤ hist S b Q lam (p i))
    (h₂ : hist S b Q lam (fun ℓ => ∑ i, p i ℓ) ≤ Fintype.card ι * x * Zfree S b .open_ Q lam) :
    J12.Cost S b Q lam f x := by
  refine ⟨fun i _ => hist S b Q lam (p i) / Zfree S b .open_ Q lam,fun _ => measurable_const,
    fun i t ht => ?_,?_⟩
  · rw [ENNReal.div_mul_cancel h.nz h.fin]
    exact h₁ i t ht
  simp only [setLIntegral_const,v1,mul_one,div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv,ENNReal.div_le_iff h.nz h.fin]
  exact (le_hist_sum _ _).trans h₂

end FH.J14
#print axioms FH.J14.Sample.fixed
