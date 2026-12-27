/-
FH.GX8_Small. The exponential gain beats the polynomial cost of vertices, clocks and event intensity.
-/
import FH.GX8_Count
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

def size (P : Params) (D : ℝ) := (ratio P)^(-4*P.σ)*D^(4*P.σ)
def bound (P : Params) (D : ℝ) := 2112*1203*D^10*Real.exp (-(size P D)/4)

theorem small {Y : Fixd} (hY : FixOk Y) :
    ∀ᶠ d : ℝ in atTop, bound Y.P₀ d ≤ 1/2 := by
  have hs := hY.g11.1
  have k := ratio_pos hY
  let a := (ratio Y.P₀)^(-4*Y.P₀.σ)/4
  have ha : 0 < a := by unfold a;positivity
  have u := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10/(4*Y.P₀.σ)) a ha).comp
    (tendsto_rpow_atTop (show 0 < 4 * Y.P₀.σ by positivity))
  have v := (u.const_mul (2112*1203:ℝ)).eventually
    (ge_mem_nhds (show (2112:ℝ)*1203*0 < 1/2 by norm_num))
  filter_upwards [v,eventually_gt_atTop (0:ℝ)] with d h hd
  simp only [Function.comp,← Real.rpow_mul hd.le] at h
  rw [show 4*Y.P₀.σ * (10/(4*Y.P₀.σ)) = 10 by field_simp,
    show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  unfold bound size
  rw [show -((ratio Y.P₀)^(-4*Y.P₀.σ)*d^(4*Y.P₀.σ))/4 = -a*d^(4*Y.P₀.σ) by unfold a;ring]
  linarith

theorem estimate (hc : Q.IsCube) (d : 256 ≤ Q.s) (u : r ≤ Q.s) :
    unit Q r (size P Q.s) ≤ bound P Q.s := by
  have s := sized hc d
  have e : ((BR.evs Q.sites).card:ℝ) ≤ 2112*Q.s^2 := by
    have a : ((BR.evs Q.sites).card:ℝ) ≤ 528*Q.sites.card := by exact_mod_cast BR.evs_card Q.sites
    rw [F4.card_sites] at a
    linarith only [a,mul_le_mul s.x s.y (Nat.cast_nonneg _) (by linarith)]
  have p : 0 ≤ scale 1 1 (slots Q) := by unfold scale;positivity
  have t : scale 1 1 (slots Q) ≤ 1203*Q.s^7 := by
    unfold scale
    linarith [slots_size hc (by linarith),one_le_pow₀ (by linarith : 1 ≤ Q.s) (n:=7)]
  have d0 : 0 < Q.s := by linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul u e (Nat.cast_nonneg _) d0.le)
    (Real.exp_pos (-(size P Q.s)/4)).le) t p (by positivity)).trans_eq ?_
  unfold bound
  ring
#print axioms estimate
#print axioms small
end FH.GX8
