/-
Count all translated supports through a cell by the multiplicity of a torus fibre.
-/
import FH.CY_Iteration
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.HI FH.PA FH.PB FH.R6 FH.C13
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
  {U V : Pot (pmC d J P hor)} {δ g ε μ m B : ℝ} {y : Fld}
  {X : Finset Cell} {A : FHG.Marks} {H : History}
  {D₀ : Local} {b : SBas D₀} {cst : CstF} {F : FHG.Fix3} {q : FHG.Par} {k : ℕ}

variable (p : PairP (model d J P hor) δ y U V)

def PairP.bill (X : Finset Cell) (i : U.ι) : ℝ :=
  if fits d J X ∧ hul (U.sup i) = img d J X then p.b i else 0

theorem PairP.bill_le (X : Finset Cell) (i : U.ι) :
    0 ≤ p.bill X i ∧ p.bill X i ≤ p.b i := by
  unfold bill;split <;> exact ⟨by first | exact p.nonneg i | exact le_rfl,
    by first | exact p.nonneg i | exact le_rfl⟩

theorem PairP.bills (X : Finset Cell) : Summable (p.bill X) :=
  Summable.of_nonneg_of_le (fun i => (p.bill_le X i).1) (fun i => (p.bill_le X i).2) p.sum

theorem PairP.localBound :
    LocalBound ((d:ℝ)*d*J*δ) (fun X => ∑' i, p.bill X i) := by
  refine ⟨fun X => tsum_nonneg fun i => (p.bill_le X i).1,?_⟩
  intro z S e
  have a : ∀ i, ∑ X ∈ S, p.bill X i ≤ (d:ℝ)*d*J*p.b i := by
    intro i
    unfold bill
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fib_card S z e (hul (U.sup i))) (p.nonneg i)
  have h := summable_sum (f := fun X => p.bill X) (s:=S) (fun X _ => p.bills X)
  rw [←Summable.tsum_finsetSum (fun X _ => p.bills X)]
  refine (h.tsum_le_tsum a (p.sum.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left p.bound (by positivity)

#print axioms PairP.localBound
end FH.CY
