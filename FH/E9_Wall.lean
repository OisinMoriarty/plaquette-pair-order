/-
FH.E9_Wall. A one-sided cutoff with uniform derivative bounds.
-/
import FH.E9_Profile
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

def wall (i : Fin 3) (a b : ℝ) (x : V) := step (linear i a b x)

theorem lin_bound (x : V) (i j : Fin 3) (a b : ℝ) : |grad (linear i a b) x j| ≤ |a| := by
  rw [lin_grad]
  by_cases h : i = j
  · subst i; simp
  · simp [Pi.single_eq_of_ne h]

theorem wall_grad (x : V) (i j : Fin 3) (a b : ℝ) :
    grad (wall i a b) x j = deriv step (linear i a b x) * grad (linear i a b) x j :=
  grad_chain (contDiff_infty_iff_deriv.mp step_sm).1 (linear_sm i a b) x j

theorem wall_next (x : V) (i j k : Fin 3) (a b : ℝ) :
    second (wall i a b) x j k =
      grad (linear i a b) x j * (deriv (deriv step) (linear i a b x) * grad (linear i a b) x k) := by
  have d := (contDiff_infty_iff_deriv.mp step_sm).2
  have e : (fun y => grad (wall i a b) y j) =
      fun y => grad (linear i a b) x j * deriv step (linear i a b y) := by
    funext y
    rw [wall_grad,lin_grad,lin_grad,mul_comm]
  have w : Smooth (fun y => deriv step (linear i a b y)) := d.comp (linear_sm i a b)
  rw [second,e,grad_times w,Pi.smul_apply,smul_eq_mul,
    grad_chain (contDiff_infty_iff_deriv.mp d).1 (linear_sm i a b)]

theorem wall_control :
    ∃ K : ℝ, 0 < K ∧ ∀ δ > 0, ∀ a : ℝ, |a| ≤ 2/δ → ∀ (b : ℝ) (i : Fin 3),
      Profile δ K (wall i a b) := by
  obtain ⟨B,hb,d,e⟩ := step_limits
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hb
  refine ⟨4*B,by positivity,fun δ hd a ha b i => ?_⟩
  have s := fun x j => (lin_bound x i j a b).trans ha
  refine ⟨step_sm.comp (linear_sm i a b),?_,?_,?_⟩
  · intro x
    rw [wall,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · intro x j
    rw [wall_grad,abs_mul]
    refine (mul_le_mul (d _) (s x j) (abs_nonneg _) hB.le).trans ?_
    field_simp
    linarith
  · intro x j k
    rw [wall_next,abs_mul,abs_mul]
    refine (mul_le_mul (s x j) (mul_le_mul (e _) (s x k) (abs_nonneg _) hB.le)
      (by positivity) (by positivity)).trans_eq ?_
    field_simp
    ring

#print axioms wall_control
end FHE.Interior
