/-
FH.O10_Matrix. Bounds for entrywise comparison of two transfer matrices and their products.
-/
import FH.GR_10
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.O10
open FH FHG Classical
local notation "er" => ENNReal.ofReal
open Matrix
variable {n u v L : ℕ} {B C r s : ℝ} {Z : ℕ → ℝ≥0∞}
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {A D T U : Sq n} {M : ℕ → Sq n}
def mass (A : Sq n) := ∑ i, ∑ j, A i j
def NN (A : Sq n) := ∀ i j, 0 ≤ A i j
def Below (A D : Sq n) (s : ℝ) := ∀ i j, Real.exp (-s) * A i j ≤ D i j

theorem NN.mul (a : NN A) (b : NN D) : NN (A * D) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (a i k) (b k j)

theorem NN.pow (a : NN A) (l : ℕ) : NN (A ^ l) := by
  induction l with
  | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ l ih => rw [pow_succ]; exact ih.mul a

theorem NN.mass_nn (a : NN A) : 0 ≤ mass A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => a i j

theorem Below.self (A : Sq n) : Below A A 0 := by intro i j; simp

theorem Below.more (h : Below A D s) (a : NN A) (l : s ≤ r) : Below A D r :=
  fun i j => (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg l)) (a i j)).trans (h i j)

theorem Below.trans (h : Below A D r) (k : Below D T s) : Below A T (s+r) := by
  intro i j
  rw [neg_add,Real.exp_add,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h i j) (Real.exp_pos _).le).trans (k i j)

theorem Below.mul (h : Below A D r) (k : Below T U s) (b : NN T) (d : NN D) :
    Below (A*T) (D*U) (r+s) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,neg_add,Real.exp_add]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul (h i t) (k t j) (mul_nonneg (Real.exp_pos _).le (b _ _)) (d _ _)

theorem Below.total (h : Below A D s) :
    Real.exp (-s) * mass A ≤ mass D := by
  unfold mass
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

theorem Below.back (h : Below A D s) : mass A ≤ Real.exp s * mass D := by
  simpa [←mul_assoc,←Real.exp_add] using mul_le_mul_of_nonneg_left h.total (Real.exp_pos s).le

theorem mass_mul (a : NN A) (b : NN D) : mass (A*D) ≤ mass A * mass D := by
  unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f:=fun k => ∑ t, D k t) (fun k _ => Finset.sum_nonneg fun t _ => b _ _) hj) (a i j)

#print axioms Below.mul
#print axioms mass_mul
end FH.O10
