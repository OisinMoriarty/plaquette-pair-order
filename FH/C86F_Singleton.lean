/-
A single labelled direction in the square-free four-slot ring. This is
the projection used to compare C86Z with the real C86P first response.
-/
import FH.C86Z_Guard

open FH.W13 FH.W13.Slot FH.C86Z
noncomputable section
namespace FH.C86F
variable {α : Type}

def singletonCF (i : Fin 4) (a : α) (J : Jet α) :=
  J (Function.update vacant i (some a))

lemma singletonCF_base (i : Fin 4) (a : α) (c : ℂ) :
    singletonCF i a (Jet.base c) = 0 := by
  have h : Function.update vacant i (some a) ≠ vacant := by
    intro q
    simpa [vacant] using congrFun q i
  exact if_neg h

lemma singletonCF_one (i : Fin 4) (a : α) :
    singletonCF i a 1 = 0 := singletonCF_base i a 1

variable [Fintype α]

lemma singletonCF_hit (i : Fin 4) (a : α) (J : Jet α) :
    Jet.zeroProbe (hit (fun _ : Unit => a) i J) = singletonCF i a J := by
  change (hit (fun _ : Unit => a) i J) vacant = _
  simp [hit_apply, singletonCF, vacant]

lemma zero_blank (i : Fin 4) (J : Jet α) :
    Jet.zeroProbe (blank i J) = Jet.zeroProbe J := by
  change (blank i J) vacant = _
  rw [blank_apply, if_pos (show vacant i = (none : Option α) from rfl)]
  rfl

theorem singletonCF_mul (i : Fin 4) (a : α) (A B : Jet α) :
    singletonCF i a (A * B) =
      Jet.zeroProbe A * singletonCF i a B + singletonCF i a A * Jet.zeroProbe B := by
  rw [← singletonCF_hit, hit_mul, map_add, map_mul, map_mul, zero_blank, zero_blank,
    singletonCF_hit, singletonCF_hit]

theorem singletonCF_exp (i : Fin 4) (a : α) (A : Jet α) :
    singletonCF i a (expJ A) = Complex.exp (Jet.zeroProbe A) * singletonCF i a A := by
  rw [← singletonCF_hit, hit_expJ, map_mul, zero_blank, zero_expJ, singletonCF_hit]

/-- At a zero constant both sides are zero only by the Lean
totalization. The inverse specification still needs a nonzero constant. -/
theorem singletonCF_inv (i : Fin 4) (a : α) (A : Jet α) :
    singletonCF i a (invJ A) =
      -((Jet.zeroProbe A)⁻¹ * (Jet.zeroProbe A)⁻¹ * singletonCF i a A) := by
  by_cases h : Jet.zeroProbe A = 0
  · have hb : (Jet.base 0 : Jet α) = 0 := map_zero Jet.scalar
    rw [invJ, h, inv_zero, hb, zero_mul, zero_mul, zero_mul, neg_zero]
    rfl
  have hm := singletonCF_mul i a (invJ A) A
  rw [invJ_mul h, singletonCF_one, zero_invJ] at hm
  apply mul_right_cancel₀ h
  rw [neg_mul, mul_right_comm _ (singletonCF i a A), mul_assoc _ _ (Jet.zeroProbe A),
    inv_mul_cancel₀ h, mul_one]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hm.symm)

end FH.C86F

#print axioms FH.C86F.singletonCF_base
#print axioms FH.C86F.singletonCF_one
#print axioms FH.C86F.singletonCF_hit
#print axioms FH.C86F.zero_blank
#print axioms FH.C86F.singletonCF_mul
#print axioms FH.C86F.singletonCF_exp
#print axioms FH.C86F.singletonCF_inv
