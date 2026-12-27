/-
FH.Ins_Intensity. Along every sequence the selected-event rate is eventually at most D raised to any given positive power.
-/
import FH.Ins_Regime
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.T FH.F8 FH.QG.SH
variable {X : FHG.Fix3} {Cs ps B C Cb C₀ K β γ : ℝ} {c : Case} {w : Wit}

theorem absorb {η x : ℝ} (p : 0 < η) :
    3*x ≤ η/2*x^2 + 9/(2*η) := by
  apply (mul_le_mul_iff_right₀ p).mp
  have y : η*(9/(2*η)) = 9/2 := by field_simp
  rw [mul_add,y]
  nlinarith only [sq_nonneg (η*x-3)]

theorem intensity {η : ℝ} {P₀ : Params} (p : 0 < η)
    (h : SameP P₀ c.P) (d : 1 ≤ c.D)
    (l : Real.log (2*P₀.τ) + 164 + 9/(2*η) ≤ η/2 * Real.log c.D) :
    rate c.P (cap c) ≤ c.D^η := by
  have y := zero_lt_one.trans_le d
  have a : 3*cap c ≤ 72 + η/2 * Real.log c.D + 9/(2*η) := by
    unfold cap
    split_ifs with u
    · have := Real.log_nonneg d
      linarith [show 0 ≤ η/2*Real.log c.D by positivity,show 0 ≤ 9/(2*η) by positivity]
    · have r := Real.log_lt_log (Real.exp_pos _) (lt_of_not_ge u)
      rw [Real.log_exp] at r
      linarith only [absorb (x:=c.Λ) p,mul_le_mul_of_nonneg_left r.le (half_pos p).le]
  have ht := P₀.hτ
  have q : 0 < 2*P₀.τ := by positivity
  rw [rate,h.1,Real.rpow_def_of_pos y,← Real.exp_log q,← Real.exp_add,Real.exp_le_exp]
  linarith only [a,l]

theorem intensity_seq {η : ℝ} {cs : ℕ → Case} {Y : Fixd}
    (p : 0 < η) (h : U.Sq rk Y cs) :
    ∀ᶠ i in atTop, rate (cs i).P (cap (cs i)) ≤ (cs i).D^η := by
  let C := Real.log (2*Y.P₀.τ) + 164 + 9/(2*η)
  have k := Real.tendsto_log_atTop.comp h.top
  filter_upwards [h.top.eventually_ge_atTop 1,k.eventually_ge_atTop (C/(η/2))] with i d l
  exact intensity p (h.pri i).same d ((div_le_iff₀' (half_pos p)).mp l)
#print axioms intensity_seq
end FH.Ins
