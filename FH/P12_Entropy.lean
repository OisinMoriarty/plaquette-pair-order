/- Uniform upper bound for the entropy of a list of admissible slabs. -/
import FH.P12_Select
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v : ℕ}
variable {f g e : Sheet} {S : Finset Pos}
variable {F : Field} {P : Sheet}
variable {H : Observer} {o : Fin 3} {Q : Box}
variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ} {hb : 0 < R.b}
variable {test : Test} {d : Depth} {x : Sheet}

namespace Thin

def entropy (σ D : ℝ) := (100000 + 5/σ)*D^σ

theorem exp_entropy (hd : 1 ≤ D) (hσ : 0 < σ) :
    100000*D^5 ≤ Real.exp (entropy σ D) := by
  have hd' := zero_lt_one.trans_le hd
  rw [←Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,entropy,add_mul]
  norm_num
  refine add_le_add ?_ ?_
  · exact le_trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100000)] :
      Real.log 100000 ≤ 100000) (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hd hσ.le))
  have h := Real.log_le_sub_one_of_pos (show 0 < D^σ by positivity)
  rw [Real.log_rpow hd'] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hσ]
  linarith

theorem stages_le (R : Patch) : (R.stages.card:ℝ) ≤ R.r := by
  have h := Finset.sum_le_sum (s:=R.stages) (f:=fun _ => (1:ℝ))
    (g:=fun k => (2:ℝ)^k) (fun _ _ => one_le_pow₀ (by norm_num))
  simpa using h.trans R.geom

theorem card_entropy (hd : 1 ≤ D) (hσ : 0 < σ) (hr : R.r ≤ 2*D)
    (hn : (n:ℝ) ≤ 2*R.r) (hs : (S.card:ℝ) ≤ 4096*D^3) :
    (S.card:ℝ)*R.stages.card*(2*n+1) ≤ Real.exp (entropy σ D) := by
  have hd' := zero_lt_one.trans_le hd
  have hq : (2:ℝ)*n+1 ≤ 9*D := by linarith
  refine (mul_le_mul (mul_le_mul hs ((stages_le R).trans hr) (by positivity) (by positivity))
    hq (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (exp_entropy hd hσ)
  linarith only [show 0 ≤ D^5 by positivity]

end Thin
#print axioms Thin.card_entropy
end FH.QG.SH.MF.Tr
