/-
FH.Short17_Scales. The price of an ordinary move grows more slowly than the saving from the factorial tail.
-/
import FH.Short17_Cut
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
theorem scales {cs : ℕ → Case} {Y : Fixd}
    (p : 0 < Y.P₀.σ) (h : U.Sq rk Y cs) :
    ∀ᶠ i in atTop, 0 < N (cs i) ∧ Fits (big (cs i)) (cut (cs i)) (intensity (cs i)) := by
  let u := Y.P₀.σ
  have a : 0 < u := p
  have t := Real.tendsto_log_atTop.comp h.top
  filter_upwards [h.top.eventually_ge_atTop 1,
    h.top.eventually (DT.ev_ln (show 0 < u/2 by positivity) (show (0:ℝ) ≤ 3+3*u by positivity)),
    t.eventually_ge_atTop ((Real.log 3168 + 3) / (u/4)),
    h.top.eventually ((tendsto_rpow_atTop (half_pos a)).eventually_ge_atTop 128),
    Ins.intensity_seq (show 0 < u/8 by positivity) h] with i d l k b r
  let Q := cs i
  have hD : 0 < Q.D := one_pos.trans_le d
  have e0 : Q.P.σ = u := (h.pri i).same.2.2.1
  obtain ⟨nn,cut0,n0⟩ := cut_bounds Q d (by rw [e0];exact b)
  rw [e0] at cut0 n0
  have nq : 1 ≤ (N Q:ℝ) := by exact_mod_cast nn
  have hr : 0 < intensity Q := Ins.rate_pos _ _
  have ha : 1 ≤ big Q := one_le_mul_of_one_le_of_one_le d nq
  refine ⟨nn,ha,by change 0 < 3168*intensity Q;positivity,?_,?_⟩
  · have hN : 0 < (N Q:ℝ) := by positivity
    have z := Real.log_le_log hN n0
    rw [Real.log_rpow hD] at z
    change Real.log ((Q.D * N Q)^3) ≤ cut Q
    rw [Real.log_pow,Real.log_mul hD.ne' hN.ne']
    change 1+(3+3*u)*Real.log Q.D ≤ Q.D^(u/2) at l
    norm_num
    linarith only [z,l,cut0]
  · intro n hn
    have e := Real.log_le_log hr r
    have f := Real.log_lt_log (Real.rpow_pos_of_pos hD _) (cut0.trans_lt hn)
    rw [Real.log_rpow hD] at f
    change Real.log (intensity Q) ≤ Real.log (Q.D ^ (u/8)) at e
    rw [Real.log_rpow hD] at e
    have b : Real.log 3168 + 3 ≤ Real.log Q.D * (u/4) := (div_le_iff₀ (show 0 < u/4 by positivity)).mp k
    change Real.log (3168*intensity Q) + 3 ≤ _
    rw [Real.log_mul (by norm_num : (3168:ℝ) ≠ 0) hr.ne']
    linarith only [e,b,f]
#print axioms scales
end FH.Short17
