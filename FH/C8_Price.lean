/-
Separate the inherited and raw cells when applying the lower bounds of D.14 and D.8′.
-/
import FH.C8_Cost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
variable {J : Type} [Fintype J] {B : Option J → Box} {S : State} {F : Fill}
    {L : ℝ} {r : J → (Fin F.m → ℝ) → Record}

theorem lower_prod {ι : Type} [Fintype ι] {x : ι → ℝ} {Z : ι → ℝ≥0∞}
    (h : ∀ i, lower (x i) (Z i)) : er (Real.exp (∑ i, x i)) ≤ ∏ i, Z i := by
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  exact Finset.prod_le_prod' (fun i _ => of_lower (h i))

theorem priced (hj : F.nU = 0) (ij : (Fin F.nV ⊕ Fin F.nW) ≃ J)
    (bv : ∀ i, B (some (ij (.inl i))) = F.V i)
    (bw : ∀ i, B (some (ij (.inr i))) = F.W i)
    (rv : ∀ i, r (ij (.inl i)) = F.rV i)
    (rw' : ∀ i, r (ij (.inr i)) = F.rW i) :
    FillGlue S F L (pay L (value S B r F.Sl)) := by
  intro u v w h
  haveI : IsEmpty (Fin F.nU) := by rw [hj]; infer_instance
  apply low_of
  rw [Fintype.sum_empty, zero_add, sub_eq_neg_add]
  rw [Real.exp_add, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left' (le_iInf fun t => le_iInf fun ht => ?_) _
  rw [← Equiv.prod_comp ij (fun j => Zfree S 0 .open_ (B (some j)) (r j t)),
    Fintype.prod_sum_type, Real.exp_add, ENNReal.ofReal_mul (by positivity)]
  simp only [bv,bw,rv,rw']
  exact mul_le_mul' (lower_prod fun i => (h t ht).2.1 i .open_ trivial)
    (lower_prod fun i => (h t ht).2.2 i .open_ trivial)
end FH.C8
#print axioms FH.C8.priced
