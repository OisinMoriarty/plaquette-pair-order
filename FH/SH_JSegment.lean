/-
  Converting finite lattice sums into half-open interval sums on either spatial coordinate.
-/
import FH.SH_JObserver
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}

theorem interval_sum (x : ℤ) (n : ℕ) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.range n, f (x+i) = ∑ z ∈ Finset.Ico x (x+n), f z := (Tr.int_sum _ _ _).symm

theorem mark_row (x y : ℤ) (z : Site) (n : ℕ) :
    ∑ j ∈ Finset.range n, mark z (x,y+j) =
      if z.1 = x ∧ z.2 ∈ Finset.Ico y (y+n) then 1 else 0 := by
  rw [interval_sum y n (fun i => mark z (x,i))]
  by_cases h : z.1 = x
  · simp [mark,Prod.ext_iff,h,Finset.sum_ite_eq]
  · simp [mark,Prod.ext_iff,h]

theorem mark_col (x y : ℤ) (z : Site) (n : ℕ) :
    ∑ j ∈ Finset.range n, mark z (x+j,y) =
      if z.2 = y ∧ z.1 ∈ Finset.Ico x (x+n) then 1 else 0 := by
  rw [interval_sum x n (fun i => mark z (i,y))]
  by_cases h : z.2 = y
  · simp [mark,Prod.ext_iff,h,Finset.sum_ite_eq]
  · simp [mark,Prod.ext_iff,h]

theorem plane_sum (B : Patch) (V : Box) (f : Site → ℝ) :
    ∑ i ∈ Finset.range B.h, ∑ j ∈ Finset.range B.w, f (V.x1+B.x+j,V.x2+B.y+i) =
      ∑ z ∈ B.sites V, f z := by
  rw [Patch.sites,Finset.sum_product,Finset.sum_comm]
  rw [interval_sum (V.x1+B.x) B.w (fun j => ∑ i ∈ Finset.range B.h, f (j,V.x2+B.y+i))]
  exact Finset.sum_congr rfl fun j _ => interval_sum _ _ (fun i => f (j,i))

#print axioms mark_row
#print axioms mark_col
#print axioms plane_sum
end FH.QG.SH.Avg
