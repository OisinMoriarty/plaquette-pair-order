/- Exact largest affordable dyadic depth. The coefficient spent on a source is bounded at every earlier scale. -/
import FH.P12_Select
import FH.SH_TFree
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

namespace Patch
variable (R : Patch) (F : Field) (B : ℝ)

def stop : Depth := fun fl p =>
  Nat.findGreatest (fun k => 2^k * R.test F fl p ≤ B) R.m

theorem stop_le (fl : FreeList) (p : Pos) : R.stop F B fl p ≤ R.m :=
  Nat.findGreatest_le _

theorem afford (hb : 1 ≤ B) (fl : FreeList) (p : Pos) :
    2^(R.stop F B fl p) * R.test F fl p ≤ B := by
  refine Nat.findGreatest_spec (P:=fun k => 2^k * R.test F fl p ≤ B) (Nat.zero_le _) ?_
  simp only [pow_zero,one_mul]
  exact (le_abs_self _).trans ((R.test_le F fl p).trans hb)

theorem full (h : R.stop F B fl p < R.m) :
    B ≤ 2*2^(R.stop F B fl p) * R.test F fl p := by
  by_contra! h'
  have h₁ := Nat.le_findGreatest (P:=fun k => 2^k * R.test F fl p ≤ B)
    (Nat.succ_le_of_lt h) (by simp only [pow_succ'];exact h'.le)
  exact (Nat.not_succ_le_self _) h₁

theorem upto (hb : 1 ≤ B) (h : test = before (R.stop F B) k ∨
    test = last (R.stop F B) k) (fl : FreeList) (p : Pos) :
    |mask test (R.test F) fl p| ≤ B/2^k := by
  rw [mask]
  split_ifs with ht
  · have hk : k ≤ R.stop F B fl p := by
      rcases h with rfl|rfl
      · exact le_of_lt ht
      · exact le_of_eq ht
    rw [abs_of_nonneg (R.test_nn F fl p),le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
      (R.test_nn F fl p)).trans (R.afford F B hb fl p)
  rw [abs_zero]
  exact div_nonneg (zero_le_one.trans hb) (by positivity)

theorem adaptive (h : Data μ S F R.r δ A V σ) (hp : Variation μ P M)
    (hb : 1 ≤ B) :
    R.levels μ S F P (R.test F) (R.stop F B) (2*A) (2*V) σ (B*M) := by
  refine R.level_data h (R.test_unit F) ?_
  intro k _ t ht
  rw [mul_div_right_comm]
  exact hp.uniform S (div_nonneg (zero_le_one.trans hb) (by positivity))
    fun fl _ p _ => R.upto F B hb ht fl p

end Patch
#print axioms Patch.adaptive
end FH.QG.SH.MF.Tr
