/- A polynomial margin covers every price in the qualifying-list estimate. -/
import FH.P12_Entropy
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

def slabPrice (C σ : ℝ) := 16*(12 + C*262^2) + (100000 + 5/σ)

theorem total_fee (hd : 1 ≤ D) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hc : 0 ≤ C)
    (hr : R.r ≤ 2*D) (hn : (n:ℝ) ≤ 2*R.r) :
    per C σ n + entropy σ D ≤ slabPrice C σ * D^σ * R.r^2 := by
  have hd' := zero_lt_one.trans_le hd
  have hr' := R.pos
  have h₁ := Real.rpow_le_rpow (Nat.cast_nonneg n) (show (n:ℝ) ≤ 4*D by linarith) hσ.le
  rw [Real.mul_rpow (by norm_num) hd'.le] at h₁
  have h₂ := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) hσ'
  rw [Real.rpow_one] at h₂
  have h₃ := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
    (h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))) (by positivity) (by positivity)
  unfold per entropy slabPrice
  conv_rhs => rw [add_mul,add_mul]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 12 + C*262^2)).trans_eq (by ring)
  · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ R.one)

theorem size (hd : 1 ≤ D) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hc : 0 ≤ C)
    (hr : R.r ≤ 2*D) (hs : (S.card:ℝ) ≤ 4096*D^3)
    (h : slabPrice C σ * D^σ ≤ ε/128 * (B*τ₀)) :
    Size R S ⌈R.r⌉₊ C σ ε (entropy σ D) B τ₀ := by
  have hn : (⌈R.r⌉₊:ℝ) ≤ 2*R.r := by linarith [Nat.ceil_lt_add_one R.pos.le,R.one]
  refine ⟨Nat.ceil_pos.mpr R.pos,Nat.le_ceil _,hn,card_entropy hd hσ hr hn hs,?_⟩
  exact (total_fee hd hσ hσ' hc hr hn).trans
    ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring))

end Thin
#print axioms Thin.size
end FH.QG.SH.MF.Tr
