/-
FH.Hot8_Scales. On every admissible sequence the insertion rate eventually fits the crowded-cell price.
-/
import FH.Hot8_CellTail
import FH.Ins_Intensity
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

def limit (c : Case) := c.D^(2*c.P.σ)
def intensity (c : Case) := Ins.rate c.P (Ins.cap c)

theorem scales {cs : ℕ → Case} {Y : Fixd}
    (p : 0 < Y.P₀.σ) (h : U.Sq rk Y cs) :
    ∀ᶠ i in atTop, Fits (cs i).D (limit (cs i)) (intensity (cs i)) := by
  let u := Y.P₀.σ
  have a : 0 < u := p
  have t := Real.tendsto_log_atTop.comp h.top
  filter_upwards [h.top.eventually_ge_atTop 1,
    h.top.eventually (DT.ev_ln (show 0 < 2*u by positivity) (show (0:ℝ) ≤ 3 by norm_num)),
    t.eventually_ge_atTop ((Real.log 3168 + 3) / u),
    Ins.intensity_seq (half_pos a) h] with i d l k r
  let Q := cs i
  have hD : 0 < Q.D := one_pos.trans_le d
  have eq : limit Q = Q.D^(2*u) := by unfold limit;rw [(h.pri i).same.2.2.1]
  have hr : 0 < intensity Q := Ins.rate_pos _ _
  refine ⟨d,by unfold price;change 0 < 3168*intensity Q;positivity,?_,?_⟩
  · change Real.log (Q.D^3) ≤ limit Q
    rw [eq,Real.log_pow]
    norm_num
    change 1 + 3 * Real.log Q.D ≤ Q.D^(2*u) at l
    linarith
  · intro n hn
    rw [eq] at hn
    have e := Real.log_le_log hr r
    have f := Real.log_lt_log (Real.rpow_pos_of_pos hD _) hn
    rw [Real.log_rpow hD] at f
    change Real.log (intensity Q) ≤ Real.log (Q.D ^ (u/2)) at e
    rw [Real.log_rpow hD] at e
    have b : Real.log 3168 + 3 ≤ Real.log Q.D * u := (div_le_iff₀ a).mp k
    change Real.log (3168*intensity Q) + 3 ≤ _
    rw [Real.log_mul (by norm_num : (3168:ℝ) ≠ 0) hr.ne']
    linarith only [e,b,f]
#print axioms scales
end FH.Hot8
