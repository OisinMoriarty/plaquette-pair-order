/-
Positive transfer norm bounds from a sum of entries, or from a nonnegative linear majorant acting on the word basis.
-/
import FH.DT_Reflection
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Transfer
open Classical FH.F4
variable {X : Type} [Fintype X] [DecidableEq X] {M N T : Op X} {a b c : ℝ} {f g : Eu X}

theorem by_sum (h : ∑ x, ∑ y, M x y ≤ er (Real.exp a)) : Bound M a := by
  apply of_square
  intro f hf
  have one (y : X) : er (f y) ≤ er ‖f‖ :=
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (PiLp.norm_apply_le f y))
  have k : ∑ x, action M f x ≤ er (Real.exp a * ‖f‖) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine le_trans ?_ (mul_le_mul_right' h _)
    simp only [action,Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_left' (one y) _
  rw [ENNReal.ofReal_pow (by positivity),sq]
  refine le_trans ?_ (mul_le_mul' k k)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => by
    rw [sq]
    exact mul_le_mul_left' (Finset.single_le_sum (f:=fun y => action M f y) (fun _ _ => zero_le _)
      (Finset.mem_univ _)) _

theorem by_card (h : ∀ x y, M x y ≤ er (Real.exp a))
    (hX : (Fintype.card X:ℝ) ≤ Real.exp b) : Bound M (b+b+a) := by
  apply by_sum
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Real.exp_add,Real.exp_add,mul_assoc,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  have v : (Fintype.card X:ℝ≥0∞) ≤ er (Real.exp b) := by
    simpa using ENNReal.ofReal_le_ofReal hX
  exact mul_le_mul' v (mul_le_mul_right' v _)

variable {R : Finset Site}
open Probe

theorem transform (L : Eu (XR R) →L[ℝ] Eu (XR R)) (f : Eu (XR R)) (x : XR R) :
    ∑ y, L (basis R y) x * f y = L f x := by
  have d : ∑ y, f y • basis R y = f := by
    ext z
    change cd z (∑ y, f y • basis R y) = _
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    change (∑ y, f y * basis R y z) = f z
    simp [basis_apply]
  have h := congrArg (fun g => cd x (L g)) d
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact (Finset.sum_congr rfl (fun y _ => mul_comm _ _)).trans h

theorem by_map {M : Op (XR R)} (L : Eu (XR R) →L[ℝ] Eu (XR R))
    (n : ∀ f : Eu (XR R), Pos f → Pos (L f)) (b : ‖L‖ ≤ Real.exp a)
    (h : ∀ x y, M x y ≤ er (L (basis R y) x)) : Bound M a := by
  intro f hf
  refine ⟨L f,n f hf,(L.le_opNorm f).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _)),fun x => ?_⟩
  have k : ∀ y, 0 ≤ L (basis R y) x := fun y => n _ (dl_nn _) x
  refine (Finset.sum_le_sum (fun y _ => mul_le_mul_right' (h x y) (er (f y)))).trans ?_
  simp only [← ENNReal.ofReal_mul (k _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (k y) (hf y)), transform]

end Transfer
end FH.DT
#print axioms FH.DT.Transfer.by_sum
#print axioms FH.DT.Transfer.by_card
#print axioms FH.DT.Transfer.by_map

