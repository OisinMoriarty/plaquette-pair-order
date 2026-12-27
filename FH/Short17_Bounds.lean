/-
FH.Short17_Bounds. Uniformly bounded partition sum for all crowded labels.
-/
import FH.Short17_Factorial
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Short17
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

open FH.QG.SH.MF (anchor)
open FH.Hot8 (prize price Fits intensity bill_zero bill_nn)
variable {b : ℕ}
theorem cell_upper (hb : 0 < b) (Q : Box) (h : Fits D T r) (z : Cell) :
    oneCell b Q r (prize T) z ≤ er (2/D^3) := by
  have hr : 0 ≤ r := by have u := h.pos;unfold Hot8.price at u;linarith
  have hd := one_pos.trans_le h.one
  refine (class_le hb Q hr _ _).trans ((ENNReal.tsum_le_tsum (Hot8.cell_term h z)).trans ?_)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,div_eq_inv_mul,ENNReal.ofReal_mul (by positivity)]
  norm_num
#print axioms cell_upper
theorem product_estimate (hb : 0 < b) (h : Fits D T r) (hs : (S.card:ℝ) ≤ 24*D^3) :
    (∏ z ∈ S, (oneCell b Q r (prize T) z + 1)) ≤ E 48 := by
  have d : 0 < D := one_pos.trans_le h.one
  have u : 0 ≤ 2/D^3 := by positivity
  have a (z : Cell) : oneCell b Q r (prize T) z + 1 ≤ E (2/D^3) := by
    refine (add_le_add_right (cell_upper hb Q h z) 1).trans ?_
    have b := ENNReal.ofReal_le_ofReal (Real.add_one_le_exp (2/D^3))
    rw [ENNReal.ofReal_add u zero_le_one, ENNReal.ofReal_one] at b
    exact b
  refine (Finset.prod_le_prod' (fun z _ => a z)).trans ?_
  rw [Finset.prod_const,E,← ENNReal.ofReal_pow (by positivity),← Real.exp_nat_mul]
  apply E_le
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

#print axioms product_estimate
end FH.Short17
