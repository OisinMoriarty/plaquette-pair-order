/-
  Absolute mass bounds for lattice fields, valid on arbitrary finite sets and preserved by shifts.
-/
import FH.SH_QRolling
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


def Variation (μ : Mean) (f : Sheet) (M : ℝ) :=
  ∀ S : Finset Pos, Paid μ (fun fl => ∑ p ∈ S, |f fl p|) M

namespace Variation

theorem price (h : Variation μ f M) : 0 ≤ M := (h ∅).nn

theorem tr (h : Variation μ f M) (x : Pos) :
    Variation μ (slide x f) M := by
  intro S
  have hh := h (S.image fun p => p+x)
  simpa only [slide_apply,Finset.sum_image (show Set.InjOn (fun p => p+x) (S : Set Pos)
    from fun _ _ _ _ e => add_right_cancel e)] using hh

theorem sub (hf : Variation μ f A) (hg : Variation μ g B) :
    Variation μ (f-g) (A+B) := by
  intro S
  refine ((hf S).add (hg S)).shrink ?_
  intro fl _
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub _ _

theorem interval (h : Variation μ f M) (x : Pos) (n : ℕ) :
    Variation μ (roll x n f) (n*M) := by
  intro S
  have hh := Paid.sum (Finset.range n) (C:=fun _ => M) fun i _ => h.tr (i•x) S
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  refine hh.shrink ?_
  intro fl _
  rw [Finset.sum_comm]
  simp only [roll_apply,slide_apply]
  exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _

theorem uniform (h : Variation μ f M) (S : Finset Pos) (hb : 0 ≤ B)
    (he : ∀ fl, μ.live fl → ∀ p ∈ S, |e fl p| ≤ B) :
    Uniform μ S e f 0 (B*M) := by
  intro x
  refine ((h.tr x S).mul hb).shrink fun fl hf => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_right (he fl hf p hp) (abs_nonneg _)

end Variation

theorem gain_add (hV : 0 < V) (x y : ℝ) : gain V (x+y) ≤ 2*gain V x + 2*|y| := by
  rw [gain_eq hV,gain_eq hV]
  let v := min (|x+y|/V) 1
  have hv : 0 ≤ v := le_min (by positivity) zero_le_one
  have hv' : v ≤ 1 := min_le_right _ _
  have h₁ := mul_le_mul_of_nonneg_left (abs_add_le x y) hv
  have h₂ : v * |y| ≤ |y| := mul_le_of_le_one_left (abs_nonneg _) hv'
  change v * _ ≤ _
  by_cases h : |x| ≤ V
  · rw [min_eq_left ((div_le_one hV).2 h)]
    by_cases r : |y| ≤ |x|
    · have hh : v ≤ 2 * (|x|/V) := by
        refine (min_le_left _ _).trans ?_
        rw [←mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith [abs_add_le x y]) hV.le
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hh (abs_nonneg x),abs_nonneg y]
    · have hh := mul_le_of_le_one_left (abs_nonneg x) hv'
      linarith only [h₁,h₂,hh,le_of_not_ge r,show 0 ≤ |x|/V*|x| by positivity]
  · rw [min_eq_right ((one_le_div hV).2 (le_of_not_ge h))]
    linarith only [h₁,h₂,mul_le_of_le_one_left (abs_nonneg x) hv',abs_nonneg x,abs_nonneg y]

theorem Energy.plus (h : Energy μ S f V C) (hV : 0 < V) (hg : Variation μ g M) :
    Energy μ S (f+g) V (2*C+2*M) := by
  intro x
  refine (((h x).mul zero_le_two).add ((hg.tr x S).mul zero_le_two)).shrink fun fl _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => gain_add hV _ _

#print axioms Variation.interval
#print axioms Variation.uniform
#print axioms Energy.plus
end FH.QG.SH.MF.Tr
