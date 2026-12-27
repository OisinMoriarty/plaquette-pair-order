import FH.CT_Alg
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

namespace IT
variable {R : Matrix S T ℂ} {A : Matrix S S ℂ} {B : Matrix T T ℂ}

lemma specEq (h : IT R A B) (ha : Herm A) (hb : Herm B) (f : ℝ → ℂ) :
    HI.fcal A f * R = R * HI.fcal B f := by
  let U := eU A ha
  let V := eU B hb
  let X := Uᴴ * R * V
  have u : Uᴴ * U = 1 := eU_mul' A ha
  have v : Vᴴ * V = 1 := eU_mul' B hb
  have a : Uᴴ * A = diagonal (fun i => (eE A ha i : ℂ)) * Uᴴ := by
    calc _ = Uᴴ * (U * diagonal (fun i => (eE A ha i : ℂ)) * Uᴴ) :=
               congrArg (Uᴴ * ·) (eU_spec A ha)
         _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, u, Matrix.one_mul]
  have b : B * V = V * diagonal (fun j => (eE B hb j : ℂ)) := by
    calc _ = V * diagonal (fun i => (eE B hb i : ℂ)) * Vᴴ * V :=
               congrArg (· * V) (eU_spec B hb)
         _ = _ := by rw [Matrix.mul_assoc, v, Matrix.mul_one]
  have e : diagonal (fun i => (eE A ha i : ℂ)) * X =
      X * diagonal (fun j => (eE B hb j : ℂ)) := by
    unfold X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc Uᴴ A, h.eq,
      Matrix.mul_assoc, Matrix.mul_assoc, b]
    simp only [Matrix.mul_assoc]
  have ef : diagonal (fun i => f (eE A ha i)) * X = X * diagonal (fun j => f (eE B hb j)) := by
    ext i j
    have ec := congrFun (congrFun e i) j
    rw [diagonal_mul,mul_diagonal] at ec ⊢
    by_cases h : X i j = 0
    · simp [h]
    rw [mul_comm (X i j)] at ec
    rw [Complex.ofReal_injective (mul_right_cancel₀ h ec), mul_comm]
  have eq := congrArg (fun M => U * M * Vᴴ) ef
  dsimp only [X] at eq
  have v' : V * Vᴴ = 1 := eU_mul B hb
  have u' : U * Uᴴ = 1 := eU_mul A ha
  rw [fcal_def ha, fcal_def hb]
  simp only [Matrix.mul_assoc] at eq
  rw [v',Matrix.mul_one,← Matrix.mul_assoc U Uᴴ,u',Matrix.one_mul] at eq
  simpa only [U,V,Matrix.mul_assoc] using eq

theorem fc (h : IT R A B) (ha : Herm A) (hb : Herm B) (f : ℝ → ℂ) :
    IT R (HI.fcal A f) (HI.fcal B f) :=
  ⟨h.specEq ha hb f, by rw [fcal_star ha, fcal_star hb]; apply h.specEq ha hb⟩
end IT

#print axioms IT.fc
end FH.CT
