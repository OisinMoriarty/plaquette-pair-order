/-
FH.GX8_Count. Count legal labels on any box and bound a term of the two ordered series.
-/
import FH.GX8_Invoice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.GX8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

open FH.BR (evs ok_mem evs_card)
theorem labels (Q : Box) (n : ℕ) :
    (∑' ev : Fin n → FreeEvent, FH.HX.Sh.ind (Legal Q ev)) ≤ er (((evs Q.sites).card:ℝ)^n) := by
  let V := Fintype.piFinset fun _ : Fin n => evs Q.sites
  rw [tsum_eq_sum (s:=V)]
  · refine le_trans (Finset.sum_le_sum (g:=fun _ => (1:ℝ≥0∞)) fun i _ => ?_) ?_
    · by_cases h : Legal Q i
      · rw [ind_t h]
      · rw [ind_f h];exact zero_le _
    simp [V,Fintype.card_piFinset]
  intro v hv
  exact ind_f fun h => hv (Fintype.mem_piFinset.mpr fun i => ok_mem (h i).1)

def unit (Q : Box) (r T : ℝ) :=
  r * (evs Q.sites).card * Real.exp (-T/4) * scale 1 1 (slots Q)

theorem term (hr : 0 ≤ r) (d : unit Q r T ≤ 1/2) (n : ℕ) :
    er (r^n) * (∑' ev : Fin n → FreeEvent, FH.HX.Sh.ind (Legal Q ev) *
      ∫⁻ ts in Sx Q.t0 Q.t1 n, invoice Q T n ts ev) ≤ er (Real.exp Q.len * (1/2)^n) := by
  refine le_trans (mul_le_mul_left' (ENNReal.tsum_le_tsum fun ev =>
    mul_le_mul_left' (invoice_int Q T n ev) _) _) ?_
  rw [ENNReal.tsum_mul_right]
  refine le_trans (mul_le_mul_left' (mul_le_mul_right' (labels Q n) _) _) ?_
  have a : 0 ≤ scale 1 1 (slots Q) := by unfold scale;positivity
  unfold E
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,← ENNReal.ofReal_pow a]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have u : 0 ≤ unit Q r T := by unfold unit; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u d n) (Real.exp_pos _).le)
  unfold unit
  simp only [mul_pow]
  exact le_of_eq (by ac_rfl)

theorem total (hr : 0 ≤ r) (d : unit Q r T ≤ 1/2) :
    Ins.sumW Q r (invoice Q T) ≤ E (Q.len+1) := by
  refine (ENNReal.tsum_le_tsum (term hr d)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (summable_geometric_two.mul_left _),tsum_mul_left,tsum_geometric_two, E, Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le)
#print axioms total
end FH.GX8
