/-
FH.Hot8_Exponential. The product over all possible charged cells costs at most exp(48), uniformly over both pressure regimes.
-/
import FH.Hot8_Scales
import FH.Hot8_Value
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

theorem product_estimate (h : Fits D T r) (hs : (S.card:ℝ) ≤ 24*D^3) :
    (∏ z ∈ S, (oneCell Q r (prize T) z + 1)) ≤ E 48 := by
  have d : 0 < D := one_pos.trans_le h.one
  have u : 0 ≤ 2/D^3 := by positivity
  have a (z : Cell) : oneCell Q r (prize T) z + 1 ≤ E (2/D^3) := by
    refine (add_le_add_right (cell_upper Q h z) 1).trans ?_
    have b := ENNReal.ofReal_le_ofReal (Real.add_one_le_exp (2/D^3))
    rw [ENNReal.ofReal_add u zero_le_one, ENNReal.ofReal_one] at b
    exact b
  refine (Finset.prod_le_prod' (fun z _ => a z)).trans ?_
  rw [Finset.prod_const,E,← ENNReal.ofReal_pow (by positivity),← Real.exp_nat_mul]
  apply E_le
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem exponential (hu : Ins.Law rk c w γ C) (hQ : w.Q.IsCube) (e : w.Q.s = c.D)
    (d : 256 ≤ c.D) (h : Fits c.D (limit c) (intensity c)) :
    w.E rk c (fun fl => E (total (limit c) fl/4)) ≤ E (C*c.D^c.P.δ*w.A c γ + (w.Q.len+1)) := by
  have el : w.Q.len = c.D := hQ.2.2.2.trans e
  have z := BR.cells_card (show 1 ≤ w.Q.len by rw [el];linarith)
  have p := size_vol (BP.sized hQ (e.ge.trans' d))
  rw [e] at p
  refine hu (W:=pay (BR.cellsOf w.Q) (limit c)) (fun n ev => prizes_mm _ _ n ev) (witness _ _) ?_
  refine (sumW_value _ _ _ _).trans ?_
  rw [value_bound _ _ _ (Ins.rate_pos _ _).le]
  exact (product_estimate h (by linarith)).trans (E_le (by linarith))
#print axioms product_estimate
#print axioms exponential
end FH.Hot8
