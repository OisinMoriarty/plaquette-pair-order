/-
A small-rate tail dominates the comparison factor and every polynomial target.
-/
import FH.CY_Window
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (LCbrS CstLC)
open FH.R6.CN (thin)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
variable {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

theorem poly (L a : ℝ) (hχ : 0 < χ) :
    ∀ᶠ u : ℝ in atTop, a*Real.log (2+u)^L ≤ u^χ := by
  have m := half_pos hχ
  filter_upwards [FH.C.log_small L m, (tendsto_rpow_atTop m).eventually_ge_atTop a,
    eventually_gt_atTop (1:ℝ)] with u l k f
  have q : 0 < u := by linarith
  have b : 0 ≤ Real.log (2+u) := Real.log_nonneg (by linarith)
  have h : Real.log (2+u)^L ≤ u^(χ/2) := by linarith [Real.rpow_nonneg b L]
  refine (mul_le_mul k h (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add q,add_halves]

theorem decay (L a : ℝ) (hχ : 0 < χ) (ht : 0 < t) (hp : 0 ≤ p) :
    ∀ᶠ u : ℝ in atTop, ∀ H : ℝ, 1 ≤ H → H ≤ a*Real.log (2+u)^L →
      Real.exp (257*H^7-t*u^χ) ≤ u^(-p)/3 := by
  have m := half_pos hχ
  have c : 0 < χ/14 := by positivity
  filter_upwards [poly L a c, poly 1 1 m, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop m).eventually_ge_atTop ((257+p+Real.log 3)/t)]
    with u h l hu t₀
  intro H h1 h2
  have uq : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have a1 : 1 ≤ u^(χ/2) := Real.one_le_rpow hu m.le
  have z : H^7 ≤ u^(χ/2) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans h1) (h2.trans h) 7).trans ?_
    rw [← Real.rpow_mul_natCast uq.le,show χ/14*(7:ℕ) = χ/2 by push_cast;ring]
  rw [one_mul,Real.rpow_one] at l
  have pt := mul_le_mul_of_nonneg_left
    ((Real.log_le_log uq (show u ≤ 2+u by linarith)).trans l) hp
  rw [div_le_iff₀ ht] at t₀
  have k := mul_le_mul_of_nonneg_right t₀ (show 0 ≤ u^(χ/2) by positivity)
  rw [mul_right_comm (u^(χ/2)) t,←Real.rpow_add uq,add_halves] at k
  have e : Real.log 3 ≤ Real.log 3*u^(χ/2) :=
    le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) a1
  rw [Real.rpow_def_of_pos uq (-p),←Real.exp_log (show 0 < (3:ℝ) by norm_num),←Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith)

#print axioms decay
end FH.CY
