/-
FH.E9_Radial. Symmetry and positivity of the paired derivative form by midpoint subdivision.
-/
import FH.E9_Tangent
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

theorem flat {f : ℝ → ℝ} (h : ∀ a b : ℝ, f a - f b ≤ K*(a-b)^2) (a b : ℝ) :
    f a = f b := by
  have e : ∀ (n : ℕ) (r s : ℝ), f r - f s ≤ (1/2:ℝ)^n * K*(r-s)^2 := by
    intro n
    induction n with
    | zero => simpa only [pow_zero,one_mul] using h
    | succ n ih =>
      intro r s
      rw [pow_succ]
      linarith only [ih r ((r+s)/2),ih ((r+s)/2) s]
  have d (r s : ℝ) : f r ≤ f s := by
    have c := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const K).mul_const ((r-s)^2)
    rw [zero_mul,zero_mul] at c
    exact sub_nonpos.mp (ge_of_tendsto c (Eventually.of_forall fun n => e n r s))
  exact le_antisymm (d a b) (d b a)

namespace Tangent
variable (h : Tangent D B g K)
include h

theorem zero : g 0 = 0 := by
  have a := h.range 0
  rw [Set.mem_Icc,sq_zero',mul_zero] at a
  exact le_antisymm a.2 a.1

theorem radial (v : V) : 2*g (mv D v) = dot (mv B v) (mv D v) := by
  let q := dot (mv B v) (mv D v)
  let f := fun s : ℝ => 2*g (s • mv D v) - q*s^2
  have e : ∀ a b : ℝ, f a - f b ≤ q*(a-b)^2 := by
    intro a b
    have z := h.plane (a • v) (b • mv D v)
    rw [mv_smul,mv_smul,dot_smul_left,dot_sub,dot_smul,dot_smul] at z
    unfold f q
    linarith only [z]
  have w := flat e 1 0
  simp only [f,one_smul,zero_smul,h.zero,one_pow,zero_pow (by decide : 2 ≠ 0),
    mul_zero,mul_one,sub_zero] at w
  exact sub_eq_zero.mp w

theorem symmetric_le (v w : V) :
    dot (mv B v) (mv D w) ≤ dot (mv B w) (mv D v) := by
  apply sub_nonpos.mp
  apply closed_tangent (M := dot (mv B w) (mv D w))
  intro s hs _
  have a := h.plane v (mv D (v+s • w))
  have b := h.radial (v+s • w)
  rw [mv_add,mv_smul,add_sub_cancel_left,dot_smul] at a
  simp only [mv_add,mv_smul,dot_add_left,dot_add,dot_smul_left,dot_smul] at b
  apply le_of_mul_le_mul_left _ hs
  linarith only [a,b,h.radial v]

theorem symmetry (v w : V) :
    dot (mv B v) (mv D w) = dot (mv B w) (mv D v) :=
  le_antisymm (h.symmetric_le _ _) (h.symmetric_le _ _)

theorem nonneg (v : V) : 0 ≤ dot (mv B v) (mv D v) := by
  rw [←h.radial]
  exact mul_nonneg (by norm_num) (h.range _).1

theorem vanish (v : V) (hz : dot (mv B v) (mv D v) = 0) : mv B v = 0 := by
  have e : sq (mv B v) ≤ 0 := by
    apply closed_tangent (M := K * sq (mv B v))
    intro s hs _
    have b := (h.plane v (s • mv B v)).trans (h.range _).2
    rw [dot_sub,dot_smul,dot_self,hz,sq_smul] at b
    apply le_of_mul_le_mul_left _ hs
    linarith only [b,(h.range (mv D v)).1]
  exact sq_eq_zero' (by unfold nE;exact (Real.sqrt_eq_zero_of_nonpos e).le)

end Tangent

#print axioms Tangent.symmetry
#print axioms Tangent.vanish
end FHE.Interior
