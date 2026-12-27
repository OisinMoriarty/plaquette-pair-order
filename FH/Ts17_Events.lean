/-
FH.Ts17_Events. Keep only the high frozen-volume portion of the original failure event. The other terms split at the short and full trace thresholds.
-/
import FH.Ts17_Conditional
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record} {n : ℕ}
variable {L u : ℝ} {X : Fixd} {H₀ : ℝ≥0∞}
open FH.Sv17 (cutoff)

def last (rk : RankRule) (c : Case) (h : MHist) (R : Box) : ℝ≥0∞ :=
  if Sv17.last rk c h R = 1 ∧
    (R.s^(-10*c.P.σ) * TT c.P c.H R.s)/2 < coldCost c.P R (candRec rk h R)
  then 1 else 0

def large (rk : RankRule) (c : Case) (h : MHist) (R : Box) :=
  er ((cutoff c)⁻¹) * trR rk c 1 h R

def fine (rk : RankRule) (c : Case) (h : MHist) (R : Box) :=
  er (cutoff c ^ 18) * trR rk c ((cutoff c ^ 20)⁻¹) h R

theorem rebate {y x : ℝ} (p : 0 < x) (h : x ≤ y) :
    1 ≤ er (x⁻¹) * er y := by
  rw [← ENNReal.ofReal_mul (by positivity),inv_mul_eq_div]
  exact ENNReal.one_le_ofReal.mpr ((one_le_div p).mpr h)

theorem split_test (p : 0 < cutoff c) (rk : RankRule) (h : MHist) (R : Box) :
    Sv17.last rk c h R ≤ large rk c h R + (fine rk c h R + (last rk c h R + calm rk c h R)) := by
  by_cases x : Sv17.last rk c h R = 1
  · rw [x]
    have y := x
    unfold Sv17.last at y
    split at y
    · rename_i k
      obtain ⟨_,f,_,reg,_,no⟩ := k
      by_cases b : trace rk c 1 h R ≤ cutoff c
      · by_cases w : trace rk c ((cutoff c ^ 20)⁻¹) h R ≤ (cutoff c ^ 18)⁻¹
        · by_cases q : (R.s^(-10*c.P.σ) * TT c.P c.H R.s)/2 < coldCost c.P R (candRec rk h R)
          · have g : last rk c h R = 1 := if_pos ⟨x,q⟩
            rw [g];exact le_self_add.trans (le_add_self.trans le_add_self)
          have g : calm rk c h R = 1 := if_pos ⟨f,no,b,w,le_of_not_gt q⟩
          rw [g];exact le_add_self.trans (le_add_self.trans le_add_self)
        refine le_trans ?_ (le_self_add.trans le_add_self)
        unfold fine trR
        rw [if_neg reg]
        simpa only [inv_inv] using rebate (by positivity) (le_of_not_ge w)
      refine le_trans ?_ le_self_add
      unfold large trR
      rw [if_neg reg]
      exact rebate p (le_of_not_ge b)
    simp at y
  have a : Sv17.last rk c h R = 0 := by unfold Sv17.last at *;split <;> simp_all
  rw [a];exact zero_le _

#print axioms split_test
end FH.Ts17
