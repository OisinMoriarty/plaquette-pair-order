/-
FH.Hot8_CellTail. Exponential saving for each crowded cell at threshold T and total volume scale D cubed.
-/
import FH.Hot8_Factorial
import FH.DT_Power
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Hot8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

open FH.HX.Sh (J MM.indmul J_congr J_classes ms_forall)
open FH.DT.Charge (card_ms card_mm)
variable {I S : Finset Cell} {z z' : Cell} {t : ℝ} {e : FreeEvent}
    {M' : Multiset Ev} {F : Cell → ℕ → ℝ≥0∞}

def bill (T : ℝ) (k : ℕ) := if T < (k:ℝ) then (k:ℝ)*Real.log k else 0
def prize (T : ℝ) (_z : Cell) (k : ℕ) : ℝ≥0∞ :=
  if T < (k:ℝ) then er (Real.exp (bill T k / 4)) else 0

structure Fits (D T r : ℝ) : Prop where
  one : 1 ≤ D
  pos : 0 < price r
  ln : Real.log (D^3) ≤ T
  gain : ∀ n : ℕ, T < (n:ℝ) → Real.log (price r) + 3 ≤ 3/4 * Real.log n
theorem rich_term (h : Fits D T r) (hn : T < n) :
    Real.exp (bill T n/4) * (price r ^ n / n.factorial) ≤
      (D^3)⁻¹ * ((2:ℝ)⁻¹)^n := by
  have a := h.gain n hn
  have y := h.pos
  have t := lt_of_le_of_lt h.ln hn
  have n0 : (0:ℝ) < n := (Real.log_nonneg (one_le_pow₀ h.one : 1 ≤ D^3)).trans_lt t
  have m0 : 0 < D^3 := by have := zero_lt_one.trans_le h.one;positivity
  have v := Real.pow_div_factorial_le_exp n n0.le n
  let e := bill T n/4 + n * Real.log (price r) - n * Real.log n
  have b : e + n ≤ -Real.log (D^3) + n * (-1) := by
    unfold e bill
    rw [if_pos hn]
    linarith [mul_le_mul_of_nonneg_left a n0.le]
  have f : Real.exp (-1) ≤ (2:ℝ)⁻¹ := by
    rw [Real.exp_neg]
    simpa only [one_div] using (one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]))
  calc
    _ = Real.exp e * ((n:ℝ)^n / n.factorial) := by
      unfold e
      rw [Real.exp_sub,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log y,Real.exp_log n0]
      field_simp
    _ ≤ Real.exp e * Real.exp n := mul_le_mul_of_nonneg_left v (Real.exp_pos _).le
    _ ≤ Real.exp (-Real.log (D^3) + n * (-1)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 b
    _ ≤ _ := by
      rw [Real.exp_add,Real.exp_neg (Real.log (D^3)),Real.exp_log m0,Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le f _) (by positivity)


theorem cell_term (h : Fits D T r) (z : Cell) (n : ℕ) :
    prize T z n * er ((price r)^n / n.factorial) ≤
      er ((D^3)⁻¹) * ((2:ℝ≥0∞)⁻¹)^n := by
  have u : 0 < D := one_pos.trans_le h.one
  by_cases a : T < (n:ℝ)
  · rw [prize,if_pos a,← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (ENNReal.ofReal_le_ofReal (rich_term h a)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (show (0:ℝ) < 2 by norm_num)]
    norm_num
  · simp [prize,a]

theorem cell_upper (Q : Box) (h : Fits D T r) (z : Cell) :
    oneCell Q r (prize T) z ≤ er (2/D^3) := by
  have hr : 0 ≤ r := by have u := h.pos;unfold price at u;linarith
  have hd := one_pos.trans_le h.one
  refine (class_le Q hr _ _).trans ((ENNReal.tsum_le_tsum (cell_term h z)).trans ?_)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,div_eq_inv_mul,ENNReal.ofReal_mul (by positivity)]
  norm_num
#print axioms cell_upper
end FH.Hot8
