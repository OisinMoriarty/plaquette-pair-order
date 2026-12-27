/-
FH.E9_Peel. Removing a rank-one component preserves the positive symmetric pairing and increases its kernel.
-/
import FH.E9_Radial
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
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ}

def SelfAdj (D : Tensor) := ∀ v w, dot v (mv D w) = dot (mv D v) w

structure Compatible (D B : Tensor) : Prop where
  sym : ∀ v w, dot (mv B v) (mv D w) = dot (mv B w) (mv D v)
  nn : ∀ v, 0 ≤ dot (mv B v) (mv D v)
  ker : ∀ v, dot (mv B v) (mv D v) = 0 → mv B v = 0

theorem Tangent.compatible (h : Tangent D B g K) : Compatible D B :=
  ⟨h.symmetry,h.nonneg,h.vanish⟩

def trim (B : Tensor) (k : ℝ) (a b : V) : Tensor := fun i => B i - (k*a i) • b

theorem trim_mv (B : Tensor) (k : ℝ) (a b v : V) :
    mv (trim B k a b) v = mv B v - (k*dot b v) • a := by
  funext i
  simp only [mv,trim,dot_sub_left,dot_smul_left,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def peel (D B : Tensor) (v : V) :=
  trim B (dot (mv B v) (mv D v))⁻¹ (mv B v) (mv D (mv B v))

def neutral (D B : Tensor) (v w : V) :=
  w - ((dot (mv B v) (mv D v))⁻¹ * dot (mv B v) (mv D w)) • v

theorem peel_mv (d : SelfAdj D) (B : Tensor) (v w : V) :
    mv (peel D B v) w = mv B (neutral D B v w) := by
  rw [peel,trim_mv,neutral,mv_sub,mv_smul,d (mv B v) w]

namespace Compatible
variable (h : Compatible D B) (d : SelfAdj D)
include h

theorem nz (e : mv B v ≠ 0) : 0 < dot (mv B v) (mv D v) :=
  lt_of_le_of_ne (h.nn _) (fun b => e (h.ker _ b.symm))

theorem orth (e : mv B v ≠ 0) (w : V) :
    dot (mv B (neutral D B v w)) (mv D v) = 0 := by
  rw [h.sym,neutral,mv_sub,mv_smul,dot_sub,dot_smul]
  have b := h.nz e
  field_simp
  ring

theorem silent (e : mv B v ≠ 0) (w z : V) :
    dot (mv B (neutral D B v w)) (mv D (neutral D B v z)) =
    dot (mv B (neutral D B v w)) (mv D z) := by
  conv_lhs => arg 2;rw [neutral,mv_sub,mv_smul]
  rw [dot_sub,dot_smul,h.orth e w,mul_zero,sub_zero]

include d
theorem peeled (e : mv B v ≠ 0) : Compatible D (peel D B v) := by
  constructor
  · intro w z
    rw [peel_mv d,peel_mv d,←h.silent e w z,←h.silent e z w,h.sym]
  · intro w
    rw [peel_mv d,←h.silent e w w]
    exact h.nn _
  · intro w hy
    rw [peel_mv d,←h.silent e w w] at hy
    rw [peel_mv d]
    exact h.ker _ hy

theorem kills (e : mv B v ≠ 0) : mv (peel D B v) v = 0 := by
  rw [peel,trim_mv,←d, inv_mul_cancel₀ (h.nz e).ne',one_smul,sub_self]

theorem keeps (v w : V) (hw : mv B w = 0) : mv (peel D B v) w = 0 := by
  rw [peel,trim_mv,←d (mv B v) w,h.sym v w,hw,dot_comm 0,dot_zero,mul_zero,zero_smul,sub_self]
end Compatible

#print axioms Compatible.peeled
end FHE.Interior
