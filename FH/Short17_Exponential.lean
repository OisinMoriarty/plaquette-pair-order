/-
FH.Short17_Exponential. An exponential moment for the short time blocks under the actual test law.
-/
import FH.Short17_Bounds
import FH.Short17_Card
import FH.Short17_Cut
import FH.Short17_Value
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
theorem exponential (hu : Ins.Law rk c w γ C) (hQ : w.Q.IsCube) (e : w.Q.s = c.D)
    (d : 256 ≤ c.D) (nn : 0 < N c) (h : Fits (big c) T (intensity c)) :
    w.E rk c (fun fl => E (total (N c) T fl/4)) ≤ E (C*c.D^c.P.δ*w.A c γ + (w.Q.len+1)) := by
  have el : w.Q.len = c.D := hQ.2.2.2.trans e
  have p := generous nn hQ (e.ge.trans' d)
  rw [e] at p
  refine hu (W:=pay (N c) (labels (N c) w.Q) T)
    (fun n ev => prizes_mm _ _ n ev) (witness _ _ _) ?_
  refine (sumW_value _ _ _ _).trans ?_
  rw [value_bound _ _ _ (Ins.rate_pos _ _).le]
  exact (product_estimate nn h p).trans (E_le (by linarith))
#print axioms exponential
end FH.Short17
