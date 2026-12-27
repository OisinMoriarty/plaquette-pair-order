/-
The operator norm of a positive matrix is at most the square root of the bound on its reflected product. Extended-real kernels are allowed throughout.
-/
import FH.DT_Positive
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

def adj (M : Op X) : Op X := fun x y => M y x

theorem quadratic (h : Bound M a) (hf : Pos f) :
    ∑ x, er (f x) * action M f x ≤ er (Real.exp a * ‖f‖^2) := by
  obtain ⟨g,hg,u,v⟩ := h f hf
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_left' (v x) (er (f x))).trans ?_
  simp only [← ENNReal.ofReal_mul (hf _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hf x) (hg x))]
  apply ENNReal.ofReal_le_ofReal
  have s : ∑ x, f x * g x = Inner.inner ℝ g f := by
    simp [PiLp.inner_apply,RCLike.inner_apply]
  rw [s]
  refine (real_inner_le_norm _ _).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right u (norm_nonneg _)

theorem quadratic_identity (M : Op X) (f : Eu X) :
    ∑ x, (action M f x)^2 = ∑ y, er (f y) * action (product (adj M) M) f y := by
  have e (z : X) : action (product (adj M) M) f z = ∑ x, M x z * action M f x := by
    simp only [action,product,adj,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  simp only [e,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sq]
  conv_lhs => lhs; unfold action
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ac_rfl

theorem of_square (h : ∀ f : Eu X, Pos f →
    ∑ x, (action M f x)^2 ≤ er ((Real.exp a * ‖f‖)^2)) : Bound M a := by
  intro f hf
  have p := h f hf
  let g : Eu X := WithLp.toLp 2 fun x => (action M f x).toReal
  have b (x : X) : action M f x = er (g x) := by
    have v : (action M f x)^2 ≤ ∑ y, (action M f y)^2 :=
      Finset.single_le_sum (f:=fun y => (action M f y)^2) (fun _ _ => zero_le _) (Finset.mem_univ _)
    have u := (v.trans p).trans_lt ENNReal.ofReal_lt_top
    have n : action M f x ≠ ⊤ := by
      intro e
      rw [e] at u
      simp at u
    exact (ENNReal.ofReal_toReal n).symm
  have hg : Pos g := fun x => ENNReal.toReal_nonneg
  refine ⟨g,hg,?_,fun x => (b x).le⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [b, ← ENNReal.ofReal_pow (hg _)] at p
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => sq_nonneg _)] at p
  simpa only [Real.norm_eq_abs,sq_abs] using
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 p

theorem halve (h : Bound (product (adj M) M) (2*a)) : Bound M a := by
  apply of_square
  intro f hf
  rw [quadratic_identity,mul_pow]
  have u := quadratic h hf
  rw [two_mul,Real.exp_add,← sq] at u
  exact u

end Transfer
end FH.DT
#print axioms FH.DT.Transfer.halve

