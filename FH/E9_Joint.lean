/-
FH.E9_Joint. Simultaneous directional derivatives of gradient and flux along a common subsequence.
-/
import FH.E9_Diagonal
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

def mv (D : Tensor) (v : V) : V := fun i => dot (D i) v

theorem mv_add (D : Tensor) (v w : V) : mv D (v+w) = mv D v + mv D w := by
  funext i;exact dot_add _ _ _

theorem mv_sub (D : Tensor) (v w : V) : mv D (v-w) = mv D v - mv D w := by
  funext i;exact dot_sub _ _ _

theorem mv_smul (D : Tensor) (t : ℝ) (v : V) : mv D (t • v) = t • mv D v := by
  funext i;exact dot_smul _ _ _

theorem mv_basis (D : Tensor) (i j : Fin 3) : mv D (basis i) j = D j i :=
  basis_dot _ _

theorem mv_cont (D : Tensor) : Continuous (mv D) :=
  continuous_pi fun _ => dot_c continuous_const continuous_id

def dqv (P : V → V) (v : V) (n : ℕ) (x : V) :=
  (tick n)⁻¹ • (P (x + tick n • v) - P x)

def aligns (P : V → V) (Y : V → Tensor) (m : ℕ → ℕ) (v x : V) :=
  Tendsto (fun n => dqv P v (m n) x) atTop (𝓝 (mv (Y x) v))

def miss (P : V → V) (Y : V → Tensor) (v : V) (n : ℕ) (x : V) :=
  ∑ i, (err (fun y => P y i) (fun y => Y y i) v n x)^2

theorem miss_nn (P : V → V) (Y : V → Tensor) (v : V) (n : ℕ) (x : V) :
    0 ≤ miss P Y v n x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem miss_le (P : V → V) (Y : V → Tensor) (v : V) (n : ℕ) (x : V) :
    ‖dqv P v n x - mv (Y x) v‖ ^ 2 ≤ miss P Y v n x :=
  nsq (dqv P v n x - mv (Y x) v)

theorem aligns_of (h : Tendsto (fun n => miss P Y v (m n) x) atTop (𝓝 0)) :
    aligns P Y m v x := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have e := h.sqrt
  rw [Real.sqrt_zero] at e
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (Real.le_sqrt_of_sq_le (miss_le P Y v (m n) x))) e

theorem joint_deriv (p : Jac (Qs R x) P Y) (z : Jac (Qs R x) J Z') (hs : s < R) (d : ℕ → V) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᵐ y ∂volume.restrict (Qs s x), ∀ k, aligns P Y m (d k) y ∧ aligns J Z' m (d k) y := by
  have k : ∀ k, Vanish (Qs s x) (fun n y => miss P Y (d k) n y + miss J Z' (d k) n y) :=
    fun k => (Vanish.sum (fun i => vanish_dq (p i) hs (d k)) Finset.univ).add
      (Vanish.sum (fun i => vanish_dq (z i) hs (d k)) Finset.univ)
  obtain ⟨m,b,f⟩ := diagonal k
  refine ⟨m,b,?_⟩
  filter_upwards [f] with y hy k
  exact ⟨aligns_of (squeeze_zero (fun _ => miss_nn _ _ _ _ _)
      (fun _ => le_add_of_nonneg_right (miss_nn _ _ _ _ _)) (hy k)),
    aligns_of (squeeze_zero (fun _ => miss_nn _ _ _ _ _)
      (fun _ => le_add_of_nonneg_left (miss_nn _ _ _ _ _)) (hy k))⟩

#print axioms joint_deriv
end FHE.Interior
