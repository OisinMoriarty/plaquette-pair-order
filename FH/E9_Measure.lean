/-
FH.E9_Measure. A scaled local bound on the trace density with constants independent of the regularization parameters.
-/
import FH.E9_Balance
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

theorem cutoff_nn (s R : ℝ) (x y : V) : 0 ≤ cutoff s R x y := by
  have a (i : Fin 3) : 0 ≤ strip s R x i y :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  exact mul_nonneg (mul_nonneg (a 0) (a 1)) (mul_nonneg (a 2) (a 2))

theorem coord_abs (v : V) (i : Fin 3) : |v i| ≤ nE v := by
  apply le_of_sq_le_sq _ (nE_nn v)
  rw [sq_abs,nE_sq]
  exact coord_sq v i

theorem form_le (hk : ∀ i j, |D i j| ≤ K) (v : V) :
    |form D v| ≤ 9*K*sq v := by
  have d := (abs_nonneg _).trans (hk 0 0)
  have c : ∀ i, |dot (D i) v| ≤ 3*(K*nE v) := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have b : ∀ j, |D i j * v j| ≤ K*nE v := fun j =>
      by rw [abs_mul]; exact mul_le_mul (hk i j) (coord_abs _ _) (abs_nonneg _) d
    rw [Fin.sum_univ_three]
    linarith only [b 0,b 1,b 2]
  have a : ∀ i, |v i * mv D v i| ≤ nE v * (3*(K*nE v)) := fun i =>
    by rw [abs_mul]; exact mul_le_mul (coord_abs _ _) (c i) (abs_nonneg _) (nE_nn _)
  unfold form
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_three,← nE_sq]
  linarith only [a 0,a 1,a 2]

theorem Profile.curve (p : Profile δ K f) (y v : V) :
    |curvature f y v| ≤ 9*(K/δ^2)*sq v := form_le (p.next y) v

theorem local_mu (hr : ρ < s) (hs : s < R)
    (p : Jac (Qs R x) J Y) (d : DivFree (Qs R x) J)
    (b : ∀ᵐ y ∂volume.restrict (Qs s x), 0 ≤ mu (Y y))
    (k : Profile (s-ρ) K (cutoff ρ s x)) :
    (∫ y in Qs ρ x, mu (Y y)) ≤ 9*(K/(s-ρ)^2)*en (Qs s x) J := by
  let U := Qs s x
  let W := Qs ρ x
  have sub : W ⊆ U := box_sub hr.le x
  have r := p.mono (meas_Qs R x) (box_sub hs.le x)
  have cut := jac_balance hs (cutoff_test hr x) p d
  have i := r.int_mu.indicator (meas_Qs ρ x)
  have z := r.field.isq.const_mul (9*(K/(s-ρ)^2))
  have a : (∫ y in U, W.indicator (fun y => mu (Y y)) y) = ∫ y in W, mu (Y y) := by
    rw [integral_indicator (meas_Qs ρ x),Measure.restrict_restrict (meas_Qs ρ x),
      Set.inter_eq_left.mpr sub]
  rw [←a,en,←integral_const_mul]
  apply cut.to_le i z
  filter_upwards [b] with y hy
  have e := (le_abs_self _).trans (k.curve y (J y))
  by_cases u : y ∈ W
  · rw [Set.indicator_of_mem u,cutoff_one hr u,one_mul]
    linarith only [e]
  · rw [Set.indicator_of_notMem u]
    linarith only [e,mul_nonneg (cutoff_nn ρ s x y) hy]

#print axioms local_mu
end FHE.Interior
