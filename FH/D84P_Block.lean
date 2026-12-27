/-
H.10.  Contractions of two-leg kernels over a finite family of rectangles.
Row and column variation control the correction.  The residual needs only one
variation bound per pair of bonds, uniform over disjoint rectangles.
-/
import FH.HY_H13a

noncomputable section
namespace FH.HR.D84P

variable {ι : Type*} [Fintype ι]

/-- Quadratic test of a real two-leg kernel. -/
def quad (w : ι → ℝ) (a : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * a i j * w j

/-- Variation budgets for a correction on a common finite list of rectangles.
One particular application takes rectangle m to be Iₘ × Iₘ. -/
structure CrossTV (n : ℕ) (a : ℕ → ι → ι → ℝ) (b : ℝ) : Prop where
  row : ∀ i, ∑ j, ∑ m ∈ Finset.range n, |a m i j| ≤ b
  col : ∀ j, ∑ i, ∑ m ∈ Finset.range n, |a m i j| ≤ b

/-- One residual budget per bond pair over the whole list. -/
def PairTV (n : ℕ) (a : ℕ → ι → ι → ℝ) (b : ℝ) : Prop :=
  ∀ i j, ∑ m ∈ Finset.range n, |a m i j| ≤ b

variable {n : ℕ} {a : ℕ → ι → ι → ℝ} {b : ℝ}

theorem quad_sum (w : ι → ℝ) (a : ℕ → ι → ι → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, quad w (a m) =
      quad w (fun i j => ∑ m ∈ Finset.range n, a m i j) := by
  unfold quad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]

/-- The deterministic Schur estimate with no factor n. -/
theorem CrossTV.contract (h : CrossTV n a b) (w : ι → ℝ) :
    |∑ m ∈ Finset.range n, quad w (a m)| ≤ b * ∑ i, w i ^ 2 := by
  rw [quad_sum]
  have r : ∀ i, ∑ j, |∑ m ∈ Finset.range n, a m i j| ≤ b :=
    fun i => (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans (h.row i)
  have c : ∀ j, ∑ i, |∑ m ∈ Finset.range n, a m i j| ≤ b :=
    fun j => (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans (h.col j)
  exact (FH.HY.schur _ w w r c).trans (by ring_nf; exact le_rfl)

/-- The residual is spent once on the union of the rectangles. -/
theorem PairTV.contract (h : PairTV n a b) (w : ι → ℝ) :
    |∑ m ∈ Finset.range n, quad w (a m)| ≤ b * (∑ i, |w i|) ^ 2 := by
  rw [quad_sum]
  unfold quad
  calc
    _ ≤ ∑ i, ∑ j, b * (|w i| * |w j|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [abs_mul, abs_mul, mul_comm |w i|, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (h i j))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by simp only [sq, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]

/-- Every interval may be tested in one direction simultaneously. -/
theorem CrossTV.contract_abs (h : CrossTV n a b) (w : ι → ℝ) :
    ∑ m ∈ Finset.range n, |quad w (a m)| ≤ b * ∑ i, w i ^ 2 := by
  let a' : ℕ → ι → ι → ℝ := fun m i j => |a m i j|
  have h' : CrossTV n a' b := by
    constructor
    · simpa only [a', abs_abs] using h.row
    · simpa only [a', abs_abs] using h.col
  have ht := h'.contract (fun i => |w i|)
  simp only [sq_abs] at ht
  refine le_trans ?_ ((le_abs_self _).trans ht)
  refine Finset.sum_le_sum fun m _ => ?_
  unfold quad
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      by simp only [a', abs_mul]; exact le_rfl))

theorem PairTV.contract_abs (h : PairTV n a b) (w : ι → ℝ) :
    ∑ m ∈ Finset.range n, |quad w (a m)| ≤ b * (∑ i, |w i|) ^ 2 := by
  let a' : ℕ → ι → ι → ℝ := fun m i j => |a m i j|
  have h' : PairTV n a' b := by simpa only [PairTV, a', abs_abs] using h
  have ht := h'.contract (fun i => |w i|)
  simp only [abs_abs] at ht
  refine le_trans ?_ ((le_abs_self _).trans ht)
  refine Finset.sum_le_sum fun m _ => ?_
  unfold quad
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      by simp only [a', abs_mul]; exact le_rfl))

#print axioms quad_sum
#print axioms CrossTV.contract
#print axioms PairTV.contract
#print axioms CrossTV.contract_abs
#print axioms PairTV.contract_abs

end FH.HR.D84P
