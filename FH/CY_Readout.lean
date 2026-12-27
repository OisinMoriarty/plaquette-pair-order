/-
Project a finite comparison to the actual chosen representative in each prefix term.
-/
import FH.CY_Fiber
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

abbrev chartCells (d J : ℕ) (X : Finset Cell) := shiftCells (sA d X) (sT J X) X

abbrev chartMarks (d J : ℕ) [NeZero d] [NeZero J] (X : Finset Cell) (A : FHG.Marks) :=
  FH.R6.mrX d J (chartCells d J X) (FH.R6.mkS (sA d X) (sT J X) A)

def evalTerm (U : Pot (pmC d J P hor)) (X : Finset Cell) (A : FHG.Marks) (y : Fld)
    (h : HB d J) (i : U.ι) : ℝ :=
  if hul (U.sup i) = img d J X then (U.val i h (chartMarks d J X A) y).re else 0

theorem PairP.read (p : PairP (model d J P hor) δ y U V)
    (hd : 16 ≤ d) (hJ : 16 ≤ J) (k : fits d J X) (r : Clean X H A)
    {h : HB d J} (sh : Shw (chartCells d J X) (H.shift (sA d X) (sT J X)) h) :
    |(∑' i, evalTerm U X A y h i) - ∑' i, evalTerm V X A y h i| ≤ ∑' i, p.bill X i := by
  rw [←p.e.tsum_eq,←Real.norm_eq_abs]
  refine series (p.bills X) fun i => ?_
  unfold evalTerm bill
  simp only [←p.S i,k,true_and]
  split
  next q =>
    rw [Real.norm_eq_abs,←Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (p.val i _ _ (fun off => regular_view r k q hd hJ sh off))
  rw [sub_zero,norm_zero]

local notation "P₁" => Pm' D₀ F q μ m
theorem read_prefix (p : PairP (model d J P₁ hor) δ y
      (R6.stB D₀ b cst F q μ m d J hor g k).1 (R6.stB D₀ b cst F q μ m d J hor 0 k).1)
    (hd : 16 ≤ d) (hJ : 16 ≤ J) (f : FHG.Fld) (hf : f.hor = hor) (hy : FH.W.cx f = y) :
    Delta ((d:ℝ)*d*J*δ) (R6.prefTB D₀ b cst F q μ m d J k f g)
      (R6.prefTB D₀ b cst F q μ m d J k f 0) := by
  refine ⟨_,p.localBound,?_⟩
  intro X H A r
  have z : 0 ≤ ∑' i, p.bill X i := tsum_nonneg fun i => (p.bill_le X i).1
  simp only [R6.prefTB,r.1,and_false,↓reduceIte,hf,hy]
  split
  next u =>
    unfold R6.valB
    split
    next sh => exact p.read hd hJ u r sh.choose_spec
    simpa using z
  simpa using z

#print axioms read_prefix
end FH.CY
