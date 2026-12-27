/-
FH.E9_SmoothDiff. Strong convergence of smooth difference quotients on any bounded cube.
-/
import FH.E9_Quotient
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

theorem sq_dif {a b : ℝ} : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]

theorem smooth_quot (hf : Smooth f) (v : V) (s : ℝ) (x : V) :
    Two (Qs s x) (dq f v) (directional (grad f) v) := by
  have g := grad_cont' hf
  have c := d_cont g v
  refine ⟨fun n => cont_box (dq_cont hf.continuous v n) s x, cont_box c s x, ?_⟩
  obtain ⟨M,hM⟩ := (isCompact_closedBall x (‖v‖+s)).exists_bound_of_continuousOn
    (sq_cont.comp g).continuousOn
  have b (y : V) (hy : y ∈ Qs s x) :
      ∀ z ∈ Metric.closedBall y ‖v‖, sq (grad f z) ≤ M := by
    intro z hz
    have e := (dist_triangle z y x).trans
      (add_le_add (Metric.mem_closedBall.mp hz) (box_mem.mp hy).le)
    exact (le_abs_self _).trans (hM _ (Metric.mem_closedBall.mpr e))
  let d := fun n y => (dq f v n y - directional (grad f) v y)^2
  have k : Tendsto (fun n => ∫ y in Qs s x, d n y) atTop (𝓝 (∫ _ in Qs s x, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 4*(sq v*M))
      (fun n => (((dq_cont hf.continuous v n).sub c).pow 2).aestronglyMeasurable)
      (integrableOn_const (box_fin s x).ne) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem (meas_Qs s x)] with y hy
      have a := dq_bound hf v n y (b y hy)
      have w := (dot_sq (grad f y) v).trans
        (mul_le_mul_of_nonneg_right (b y hy _ (Metric.mem_closedBall_self (norm_nonneg v))) (sq_nn v))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [d,directional]
      exact sq_dif.trans (by linarith only [a,w])
    · refine Eventually.of_forall fun y => ?_
      have z := ((dq_pt hf v y).sub_const (directional (grad f) v y)).pow 2
      simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using z
  rw [integral_zero] at k
  exact k

def basis (i : Fin 3) : V := Pi.single i 1

theorem basis_dot (v : V) (i : Fin 3) : dot v (basis i) = v i := by
  rw [dot_comm,basis,dot_single,one_mul]

theorem basis_sq (i : Fin 3) : sq (basis i) = 1 := by
  rw [←dot_self,basis_dot]
  simp [basis]

theorem coordinate_dq (hf : Smooth f) (i : Fin 3) (s : ℝ) (x : V) :
    Two (Qs s x) (dq f (basis i)) (fun y => grad f y i) := by
  have b : directional (grad f) (basis i) = fun y => grad f y i :=
    funext fun y => basis_dot _ _
  rw [← b]
  exact smooth_quot hf (basis i) s x

#print axioms coordinate_dq
end FHE.Interior
