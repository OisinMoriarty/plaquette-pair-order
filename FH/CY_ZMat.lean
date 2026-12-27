/-
A signed permutation conjugation, including adjoints, via entries.
-/
import FH.CY_ZFlip
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC Matrix
open scoped Kronecker
variable {S : Type} [Fintype S] {o : S → ℕ} {e : S ≃ S}

variable {T : Type} [Fintype T] [DecidableEq T] {q : T ≃ T} {ρ : T → ZMod 2}
  {A B : Matrix T T ℂ}

def signMat (q : T ≃ T) (ρ : T → ZMod 2) : Matrix T T ℂ :=
  fun x y => if q x = y then AR.sg (ρ x) else 0

theorem mul_sign (q : T ≃ T) (ρ : T → ZMod 2) (A : Matrix T T ℂ) (x y : T) :
    (A * signMat q ρ) x (q y) = A x y * AR.sg (ρ y) := by
  simp [Matrix.mul_apply,signMat]

theorem sign_mul (q : T ≃ T) (ρ : T → ZMod 2) (A : Matrix T T ℂ) (x y : T) :
    (signMat q ρ * A) x (q y) = AR.sg (ρ x) * A (q x) (q y) := by
  simp [Matrix.mul_apply,signMat]

def Crosses (q : T ≃ T) (ρ : T → ZMod 2) (A B : Matrix T T ℂ) :=
  ∀ x y, B (q x) (q y) = AR.sg (ρ x + ρ y) * A x y

omit [Fintype T] [DecidableEq T] in
theorem Crosses.star (h : Crosses q ρ A B) : Crosses q ρ Aᴴ Bᴴ := by
  intro x y
  simp only [conjTranspose_apply,h y x,StarMul.star_mul,z_star]
  rw [add_comm (ρ y),mul_comm]

theorem Crosses.intertwine (h : Crosses q ρ A B) :
    A * signMat q ρ = signMat q ρ * B := by
  ext x y : 1
  obtain ⟨y,rfl⟩ := q.surjective y
  rw [mul_sign,sign_mul,h x y,z_add,← mul_assoc,← mul_assoc,z_sq,one_mul,mul_comm]

theorem Crosses.inter (h : Crosses q ρ A B) : IT (signMat q ρ) A B :=
  ⟨h.intertwine,h.star.intertwine⟩

theorem crosses_of_it (h : IT (signMat q ρ) A B) : Crosses q ρ A B := by
  intro x y
  have h' := congrArg (fun D : Matrix T T ℂ => D x (q y)) h.eq
  dsimp only at h'
  rw [mul_sign,sign_mul] at h'
  rw [z_add,mul_assoc,mul_comm (AR.sg (ρ y)),h',← mul_assoc,z_sq,one_mul]

#print axioms crosses_of_it
end FH.CY.GT
