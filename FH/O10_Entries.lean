/-
FH.O10_Entries. Nonnegative entries indexed by a finite word alphabet. Finiteness justifies conversion to real entries.
-/
import FH.O10_Slab
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.O10
open FH FHG Classical
local notation "er" => ENNReal.ofReal
variable {ι : Type} [Fintype ι] {B : ℝ} {L u v : ℕ} {Z : ℕ → ℝ≥0∞}
variable {W : ℕ → ι → ι → ℝ≥0∞}

def entries (W : ℕ → ι → ι → ℝ≥0∞) (u : ℕ) : Sq (Fintype.card ι) :=
  Matrix.of fun i j => (W u ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)).toReal

def whole (W : ℕ → ι → ι → ℝ≥0∞) (u : ℕ) := ∑ i, ∑ j, W u i j

def through (W : ℕ → ι → ι → ℝ≥0∞) (u v : ℕ) (x y : ι) := ∑ j, W u x j * W v j y

structure Bounds (W : ℕ → ι → ι → ℝ≥0∞) (Z : ℕ → ℝ≥0∞) (L : ℕ) (B : ℝ) : Prop where
  dim : (Fintype.card ι:ℝ) ≤ Real.exp (2*(L:ℝ)^2)
  fin : ∀ u, 1 ≤ u → ∀ i j, W u i j ≠ ⊤
  pos : ∀ u, 1 ≤ u → 0 < whole W u
  cut : ∀ u v, 1 ≤ u → 1 ≤ v → ∀ i j,
    er (Real.exp (-(B*L^2))) * W (u+v) i j ≤ through W u v i j
  glue : ∀ u v, 1 ≤ u → 1 ≤ v → ∀ i j,
    er (Real.exp (-(B*L^2))) * through W u v i j ≤ W (u+v) i j
  flip : ∀ u, 1 ≤ u → ∀ i j, W u i j = W u j i
  shut : ∀ u, 1 ≤ u → er (Real.exp (-(B*L^2))) * (∑ i, W u i i) ≤ Z u
  opn : ∀ u, 1 ≤ u → Z u ≤ er (Real.exp (B*L^2)) * (∑ i, W u i i)

theorem entries_nn (W : ℕ → ι → ι → ℝ≥0∞) (u : ℕ) : NN (entries W u) :=
  fun _ _ => ENNReal.toReal_nonneg

theorem dot_ne_top (a : ∀ i j, W u i j ≠ ⊤) (b : ∀ i j, W v i j ≠ ⊤) (i j : ι) :
    through W u v i j ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun k _ => ENNReal.mul_ne_top (a i k) (b k j)

theorem entries_product (a : ∀ i j, W u i j ≠ ⊤) (b : ∀ i j, W v i j ≠ ⊤)
    (i j : Fin (Fintype.card ι)) :
    (entries W u * entries W v) i j = (through W u v
      ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)).toReal := by
  rw [Matrix.mul_apply,through,ENNReal.toReal_sum
    (fun k _ => ENNReal.mul_ne_top (a _ k) (b k _))]
  simp only [ENNReal.toReal_mul]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun k =>
    (W u ((Fintype.equivFin ι).symm i) k).toReal * (W v k ((Fintype.equivFin ι).symm j)).toReal)

theorem mass_eq (a : ∀ i j, W u i j ≠ ⊤) : mass (entries W u) = (whole W u).toReal := by
  have r : ∀ i, (∑ j, W u i j) ≠ ⊤ := fun i => ENNReal.sum_ne_top.mpr fun j _ => a i j
  rw [mass,whole,ENNReal.toReal_sum (fun i _ => r i)]
  rw [←Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => (∑ j, W u i j).toReal)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_sum (fun j _ => a _ j)]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun j => (W u ((Fintype.equivFin ι).symm i) j).toReal)

theorem trace_eq (a : ∀ i j, W u i j ≠ ⊤) :
    (entries W u).trace = (∑ i, W u i i).toReal := by
  rw [ENNReal.toReal_sum (fun i _ => a i i)]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => (W u i i).toReal)

#print axioms entries_product
#print axioms mass_eq
end FH.O10
