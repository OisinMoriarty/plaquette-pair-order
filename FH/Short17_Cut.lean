/-
FH.Short17_Cut. Positive width and a power lower bound for the integer threshold N divided by 64.
-/
import FH.Short17_Tight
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
def cut (c : Case) : ℝ := ((N c / 64:ℕ):ℝ)
def big (c : Case) : ℝ := c.D*N c

theorem cut_bounds (c : Case) (h : 1 ≤ c.D) (t : 128 ≤ c.D^(c.P.σ/2)) :
    0 < N c ∧ c.D^(c.P.σ/2) ≤ cut c ∧ (N c:ℝ) ≤ c.D^c.P.σ := by
  have h0 : 0 < c.D := one_pos.trans_le h
  have a : c.D^c.P.σ < (N c:ℝ) + 1 := Nat.lt_floor_add_one _
  have k : c.D^c.P.σ = (c.D^(c.P.σ/2))^2 := by
    rw [sq,← Real.rpow_add h0,add_halves]
  have b : N c < (N c / 64 + 1)*64 := by omega
  have e : (N c:ℝ) < (cut c + 1)*64 := by unfold cut; exact_mod_cast b
  have u : (N c:ℝ) ≤ c.D^c.P.σ := Nat.floor_le (by positivity)
  have y := mul_le_mul_of_nonneg_left t (show 0 ≤ c.D^(c.P.σ/2) by positivity)
  rw [← sq,← k] at y
  exact ⟨by exact_mod_cast (show (0:ℝ) < N c by linarith),by linarith,u⟩
#print axioms cut_bounds
end FH.Short17
