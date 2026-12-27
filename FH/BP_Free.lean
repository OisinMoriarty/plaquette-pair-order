/-
FH.BP_Free. Uniform B.27 estimate for the free-event part, including the event count, all incoming gaps and all possible cap penalties.
-/
import FH.BP_Series
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {b : Fin 3 → ℝ} {l q : ℝ} {L : List ℝ}

theorem term_le (hq : 0 < q) (hl : 0 < l) (small : (2 + 4*L.length)*q*l ≤ 1)
    (large : 16 * B.totRate P b Q ≤ l) (n : ℕ) :
    (∑' ev : Fin n → FreeEvent, rates P b Q ev *
      (E n * (∫⁻ ts in simplex Q n, mult q L Q.t0 ts))) ≤
      E (l*Q.len) * er (1/2)^n := by
  rw [ENNReal.tsum_mul_right,rate_sum,ENNReal.ofReal_pow (tot_nn ..),E_nat]
  refine (mul_le_mul_left' (mul_le_mul_left' (mult_simplex L hq hl Q n) _) _).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_left' (pow_le_pow_left' (contract hq hl small large) n) _)
  rw [mul_pow,mul_pow]
  ring

theorem free_le (hq : 0 < q) (hl : 0 < l) (small : (2 + 4*L.length)*q*l ≤ 1)
    (large : 16 * B.totRate P b Q ≤ l) :
    (∑' n : ℕ, ∑' ev : Fin n → FreeEvent, rates P b Q ev *
      (E n * (∫⁻ ts in simplex Q n, mult q L Q.t0 ts))) ≤ E (l*Q.len+1) := by
  refine (ENNReal.tsum_le_tsum (term_le hq hl small large)).trans ?_
  rw [ENNReal.tsum_mul_left,E_add]
  exact mul_le_mul_left' geo _

def bill (q a : ℝ) (L : List ℝ) {n : ℕ} (ts : Fin n → ℝ) : ℝ :=
  n + sumPeak q a L ts / 2

theorem bill_exp (q a : ℝ) (L : List ℝ) {n : ℕ} (ts : Fin n → ℝ) :
    E (bill q a L ts) = E n * mult q L a ts := by
  unfold bill mult
  rw [E_add]

theorem bill_ge (q a : ℝ) (L : List ℝ) {n : ℕ} (ts : Fin n → ℝ) : (n:ℝ) ≤ bill q a L ts := by
  have k : 0 ≤ sumPeak q a L ts := Finset.sum_nonneg fun _ _ => peak_nn ..
  unfold bill
  linarith

theorem unmarked (hq : 0 < q) (hl : 0 < l) (small : (2 + 4*L.length)*q*l ≤ 1)
    (large : 16 * B.totRate P b Q ≤ l) :
    (∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n,
      rates P b Q ev * E (bill q Q.t0 L ts)) ≤ E (l*Q.len+1) := by
  refine le_trans (le_of_eq ?_) (free_le hq hl small large)
  refine tsum_congr fun n => tsum_congr fun ev => ?_
  simp only [bill_exp]
  rw [lintegral_const_mul' _ _ (rates_ne P b Q ev), lintegral_const_mul' _ _ (E_ne _)]

#print axioms unmarked
end FH.BP
