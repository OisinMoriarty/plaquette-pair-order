/-
FH.GX8_Jensen. A mean bound from the exponential integral, with a constant first summand so no measurability of the test is presumed.
-/
import FH.GX8_Moves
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

theorem mean {f : FreeList → ℝ} {s t : ℝ}
    (a : FM8.Controlled rk c w C) (hm : U.MeasOk rk) (hp : U.PotOkM c.P.ε₀ c.Φ)
    (he : FM w.ev) (p : 0 < s) (q : 0 ≤ t)
    (u : w.E rk c (fun fl => E (f fl/s)) ≤ E t) :
    w.E rk c (fun fl => er (f fl)) ≤ er (s*(t+1)) := by
  have k := E_mono (rk:=rk) c w fun fl => FM8.tangency (f fl/s) t
  rw [U.E_add hm c w hp he (f:=fun _ => er t) (fun _ _ => measurable_const),
    E_const c w a.pos a.fin ENNReal.ofReal_ne_top,FM8.factorE c w (BP.E_ne _)] at k
  have y := k.trans (add_le_add le_rfl (mul_le_mul_left' u _))
  rw [← BP.E_add,neg_add_cancel,E_zero,← ENNReal.ofReal_one,← ENNReal.ofReal_add q zero_le_one] at y
  have v : ∀ fl, er (f fl) ≤ er s * er (f fl/s) := by
    intro fl
    rw [← ENNReal.ofReal_mul p.le,mul_div_cancel₀ _ p.ne']
  have j := E_mono (rk:=rk) c w v
  rw [FM8.factorE _ _ ENNReal.ofReal_ne_top] at j
  rw [ENNReal.ofReal_mul p.le]
  exact j.trans (mul_le_mul_left' y _)
#print axioms mean
end FH.GX8
