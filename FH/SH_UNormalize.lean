/-
  Exact normalization and finite sums of dominated costs under a common law.
-/
import FH.SH_ULaw
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
open FH.QG.SH.Gauge
variable {μ : Mean} {Q : Box} {ρ f g : FreeList → ℝ≥0∞} {Z : ℝ≥0∞} {a A : ℝ} {ι : Type}

namespace Law
variable (h : Law Q ρ Z)

def mean (h : Law Q ρ Z) : Mean where
  E := fun f => weigh Q ρ f / Z
  live := live Q ρ
  mono := fun e => ENNReal.div_le_div_right (weigh_mono e) _
  add := fun e => by rw [weigh_add h.borel e,ENNReal.add_div]
  smul := fun a f => by rw [weigh_mul,div_eq_mul_inv,div_eq_mul_inv,mul_assoc]
  const := fun a => by
    have e : (fun _ : FreeList => er a) = (fun _ => er a * 1) := by simp
    rw [e,weigh_mul,h.mass,ENNReal.mul_div_cancel_right h.nz h.fin]

theorem normalize (f : FreeList → ℝ≥0∞) : h.mean.E f * Z = weigh Q ρ f :=
  ENNReal.div_mul_cancel h.nz h.fin

theorem sum_bound (I : Finset ι) (f : ι → FreeList → ℝ≥0∞) :
    ∑ i ∈ I, h.mean.E (f i) ≤ h.mean.E (fun fl => ∑ i ∈ I, f i fl) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact zero_le _
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    refine (add_le_add le_rfl ih).trans ?_
    simp only [mean,ENNReal.div_add_div_same]
    exact ENNReal.div_le_div_right (weigh_super _ _ _ _) _

theorem bound_paid (I : Finset ι) {f : FreeList → ι → ℝ} (hf : ∀ fl i, 0 ≤ f fl i)
    (hp : Paid h.mean (fun fl => ∑ i ∈ I, f fl i) A) :
    ∑ i ∈ I, h.mean.E (fun fl => er (f fl i)) ≤ er A := by
  refine (h.sum_bound I (fun i fl => er (f fl i))).trans ?_
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf _ i)] using hp.le

end Law

#print axioms Law.bound_paid
#print axioms Law.normalize
end FH.QG.SH.MF.Tr
