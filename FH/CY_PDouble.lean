/-
Doubling the rate gains at least three halves when a pin is present, after the per-pin cost.
-/
import FH.CY_PWeight
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FHG
variable {i k : Fin n} {p q : ℤ × ℤ × ℤ}
open FH.RiskC
variable {P : Params} {Φ Ψ Υ : FHG.MPot} {ε δ E r : ℝ} {z : Fin 3 → ℝ}

def countP (ev : Fin n → FreeEvent) := (Finset.univ.filter fun i => (ev i).isPin = true).card

def bonus (n : ℕ) : ℝ := if n = 0 then 1 else 3/2

theorem amp_factor (P : Params) (ev : Fin n → FreeEvent) (c g : ℝ) :
    (∏ i, amplitude P (c*g) (ev i)) = c^countP ev * ∏ i, amplitude P g (ev i) := by
  have e : c^countP ev = ∏ i, if (ev i).isPin = true then c else 1 := by
    rw [←Finset.prod_filter,Finset.prod_const,countP]
  rw [e,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases ev i <;> simp [amplitude,FreeEvent.isPin]
  ring

theorem bonus_pay (m : ℕ) : bonus m * Real.exp ((m:ℝ)/8) ≤ 2^m := by
  have t : (3/2:ℝ) * Real.exp (1/8) ≤ 2 := by
    have b := Real.add_one_le_exp (-(1/8:ℝ))
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at b
    linarith
  have p : bonus m ≤ (3/2:ℝ)^m := by
    unfold bonus
    split_ifs with h
    · simp [h]
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 3/2 by norm_num) (show 1 ≤ m by omega)
  refine (mul_le_mul_of_nonneg_right p (Real.exp_pos _).le).trans ?_
  rw [show (m:ℝ)/8 = m*(1/8:ℝ) by ring,Real.exp_nat_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) t _

theorem fee_double (P : Params) (g0 : 0 ≤ g) (ev : Fin n → FreeEvent)
    (A W bias E : ℝ) (pay : A-W ≤ (countP ev:ℝ)/8 + E) :
    FHG.er (bonus (countP ev)) * feeT P g bias A ev ≤
      FHG.er (Real.exp E) * feeT P (2*g) bias W ev := by
  have a : 0 ≤ ∏ i, amplitude P g (ev i) := by
    refine Finset.prod_nonneg fun i _ => ?_
    have := P.hτ
    cases ev i <;> simp only [amplitude] <;> positivity
  have b : 0 ≤ bonus (countP ev) := by unfold bonus;split <;> norm_num
  unfold feeT FHG.er
  rw [←ENNReal.ofReal_mul b,←ENNReal.ofReal_mul (Real.exp_pos _).le,amp_factor]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ bonus (countP ev) * ((∏ i, amplitude P g (ev i)) *
      Real.exp ((countP ev:ℝ)/8 + (E+(bias+W)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) a) b
    _ = bonus (countP ev) * Real.exp ((countP ev:ℝ)/8) *
          ((∏ i, amplitude P g (ev i)) * Real.exp (E+(bias+W))) := by
        rw [Real.exp_add];ring
    _ ≤ 2^countP ev * ((∏ i, amplitude P g (ev i)) * Real.exp (E+(bias+W))) :=
      mul_le_mul_of_nonneg_right (bonus_pay _) (mul_nonneg a (Real.exp_pos _).le)
    _ = _ := by rw [Real.exp_add];ring

#print axioms fee_double
end FH.CY
