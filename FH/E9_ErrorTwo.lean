/-
FH.E9_ErrorTwo. Simultaneous control of three errors.
-/
import FH.E9_ApproxTwo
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

def err₂t (f u : V → ℝ) (P : V → V) (Y : V → Tensor) (y : V) :=
  ((f y-u y)^2 + sq (grad f y-P y)^2) + hh (hess f y-Y y)

theorem Approx₂.loss (h : Approx₂ U φ u P Y) :
    Vanish U (fun n => err₂t (φ n) u P Y) :=
  (h.val.loss.add h.grad₄.loss).add (Vanish.sum (fun i => (h.high i).loss) Finset.univ)

theorem hh_lower (D : Tensor) (i : Fin 3) : sq (D i) ≤ hh D :=
  Finset.single_le_sum (f:=fun j => sq (D j)) (fun _ _ => sq_nn _) (Finset.mem_univ i)

theorem hh_add (D B : Tensor) : hh (D+B) ≤ 2*hh D+2*hh B := by
  simp only [hh,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => quad_bound _ _

theorem hh_move (D B : Tensor) : hh D ≤ 2*hh (D-B)+2*hh B :=
  by simpa only [sub_add_cancel] using hh_add (D-B) B

theorem sq_move (v w : V) : sq v^2 ≤ 8*(sq (v-w)^2+sq w^2) := by
  simpa only [sub_add_cancel] using quad_four (v-w) w

theorem err₂t_lim (h : Tendsto (fun n => err₂t (φ n) u P Y y) atTop (𝓝 0)) :
    Tendsto (fun n => φ n y) atTop (𝓝 (u y)) ∧
    Tendsto (fun n => grad (φ n) y) atTop (𝓝 (P y)) ∧
    Tendsto (fun n => hess (φ n) y) atTop (𝓝 (Y y)) := by
  have a : Tendsto (fun n => (φ n y-u y)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n => (le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_right (hh_nn _))) h
  have b : Tendsto (fun n => sq (grad (φ n) y-P y)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans
      (le_add_of_nonneg_right (hh_nn _))) h
  have c : Tendsto (fun n => hh (hess (φ n) y-Y y)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => hh_nn _) (fun _ => le_add_of_nonneg_left
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) h
  have vec {d : ℕ → V} {v : V} (h : Tendsto (fun n => sq (d n-v)) atTop (𝓝 0)) :
      Tendsto d atTop (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have w := squeeze_zero (fun n => sq_nonneg ‖d n-v‖) (fun _ => nsq _) h
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using w.sqrt
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_,vec ?_,tendsto_pi_nhds.mpr fun i => vec ?_⟩
  · simpa only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using a.sqrt
  · simpa only [Real.sqrt_sq (sq_nn _),Real.sqrt_zero] using b.sqrt
  · exact squeeze_zero (fun _ => sq_nn _) (fun n => hh_lower (hess (φ n) y-Y y) i) c

#print axioms err₂t_lim
end FHE.Interior
