/-
FH.W13_Residual. H.6 residual without invoking an asymptotic expansion.
-/
import FH.W13_TaylorBound
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13
open Classical
namespace Jet
open Slot
variable {α : Type} [Fintype α]

theorem exp_lip {X : Jet α} (h : mass X ≤ 1) :
    mass (expJ X - 1) ≤ 6 * mass X := by
  have hz := le_mass X vacant
  have hy := (mass_part X).trans h
  have de := Complex.norm_exp_sub_one_le (hz.trans h)
  have eq : expJ X - 1 =
      scalar (Complex.exp (X vacant)-1) * taylor (part X) + (taylor (part X)-1) := by
    rw [expJ,map_sub,map_one,sub_mul,one_mul]; abel
  rw [eq]
  refine (mass_add _ _).trans ?_
  rw [mass_scalar]
  have ht := mul_le_mul de (taylor_small hy) (mass_nn _) (by positivity)
  linarith only [ht,taylor_lip hy,norm_split X,mass_nn (part X)]

theorem residual {X : Jet α} {r : ℝ} (h : mass X ≤ r) (hr : r ≤ 1) :
    mass (1 - expJ (-X)) ≤ 6 * r := by
  rw [← mass_neg,neg_sub]
  have h' : mass (-X) ≤ r := (mass_neg X).trans_le h
  exact (exp_lip (h'.trans hr)).trans (by gcongr)

/-- No assumption on the real part of the scalar term is needed here. -/
theorem exp_vacant (X : Jet α) :
    expJ X vacant = Complex.exp (X vacant) := by
  change zeroProbe (scalar (Complex.exp (X vacant)) * taylor (part X)) = _
  rw [map_mul,unperturbed,scalar_0]
  have e : zeroProbe (taylor (part X)) = 1 := by
    unfold taylor numerator
    simp only [map_mul,map_add,map_ofNat,map_pow,unperturbed,scalar_0,part_vacant]
    norm_num
  rw [e,mul_one]

theorem residual_sum {ι : Type*} (s : Finset ι) (X : ι → Jet α)
    {r : ℝ} (hr : r ≤ 1) (h : ∑ i ∈ s, mass (X i) ≤ r) :
    mass (1 - expJ (-(∑ i ∈ s, X i))) ≤ 6*r :=
  residual ((mass_sum _ _).trans h) hr

end Jet
#print axioms Jet.residual_sum
#print axioms Jet.exp_vacant
end FH.W13
