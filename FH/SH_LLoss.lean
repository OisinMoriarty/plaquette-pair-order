/-
  A lower-priority slab meeting the selected slab loses a summable fraction of the selected truncated-square energy.
-/
import FH.SH_LTail
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ}

namespace Thin

theorem h_nn (x : ℝ) : 0 ≤ hfun x := le_min (sq_nonneg x) (abs_nonneg x)
theorem h_eq {x : ℝ} (hx : 0 ≤ x) : hfun x = x*min x 1 := by
  rw [mul_min_of_nonneg _ _ hx,mul_one,←sq]
  exact (congrArg (min (x^2)) (abs_of_nonneg hx))

theorem loss {x y : ℝ} (hs : 1 ≤ s) (hd : (k:ℝ) ≤ s+t)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hb : t*min y 1 ≤ B) (hu : B ≤ 2*s*min x 1) :
    hfun y ≤ 16*tail s k*hfun x := by
  have hm : 0 ≤ min y 1 := le_min hy zero_le_one
  have hm' : min y 1 ≤ min x 1 := min_le_min hyx le_rfl
  have hs' : 0 < s := by linarith
  have h₁ : (s+k)*min y 1 ≤ 4*s*min x 1 := by
    linarith only [mul_le_mul_of_nonneg_right hd hm,hb,hu,
      mul_le_mul_of_nonneg_left hm' hs'.le]
  have h₂ : (s+k)*y ≤ 4*s*x := by
    rcases le_total y 1 with h|h
    · rw [min_eq_left h] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    · rw [min_eq_right h,min_eq_right (h.trans hyx),mul_one,mul_one] at h₁
      exact mul_le_mul h₁ hyx hy (by positivity)
  have hx := hy.trans hyx
  have hx' := le_min hx zero_le_one
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (by positivity)
  rw [h_eq hy,h_eq hx,tail]
  field_simp
  linarith only [h₃]

theorem delete (x a : Pos → ℝ) (hp : 1 ≤ a p) (hh : B ≤ 2*a p*min (x p) 1)
    (hv : ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ x p ∧ 1 ≤ a q ∧ a q*min (x q) 1 ≤ B ∧
      q.2 = p.2 ∧ (gap p q:ℝ) ≤ a p + a q) :
    ∑ q ∈ S, hfun (x q) ≤ 64*a p*hfun (x p) := by
  refine (Finset.sum_le_sum (s:=S) (fun q hq => loss hp (hv q hq).2.2.2.2.2
    (hv q hq).1 (hv q hq).2.1 (hv q hq).2.2.2.1 hh)).trans ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have ht := column hp (S:=S) (p:=p) (fun q hq => (hv q hq).2.2.2.2.1)
  exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (h_nn _)

end Thin

#print axioms Thin.delete
end FH.QG.SH.MF.Tr
