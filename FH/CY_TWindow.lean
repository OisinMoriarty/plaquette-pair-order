/-
Uniform analytic window through the cutoff, including arbitrary field amplitude fixed after the model threshold.
-/
import FH.CY_TRead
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

theorem Bridge.windowDisc (r : Bridge rk b cst Cl F q)
    (h : ‖FH.W.cx f‖ * (Real.log (2+u)^F.M₀)^11 ≤ 1)
    (hi : i < stop F q u) :
    ‖FH.W.cx f‖ ≤ (thin (cq cst F q) (Cl+1)).del q.R₀ (i+1) := by
  let x := FHG.Rj F q i
  let y := (thin (cq cst F q) (Cl+1)).cs
  have p : 0 < x := by linarith [show 2 ≤ x from r.r2 i]
  have b : 0 < y := r.ready.ctl.hc.s.1
  have d : 2 ≤ x*y := by
    apply (div_le_iff₀ b).mp
    refine r.ready.disc.trans ?_
    dsimp only [x]
    rw [←r.radius]
    exact R6.Rj_ge0 r.ready.hc r.ready.ctl.r1 _
  change ‖FH.W.cx f‖ ≤ y / (cq cst F q).Rj q.R₀ i ^ 10
  rw [r.radius]
  refine (le_div_iff₀ (pow_pos p 10)).mpr ((mul_le_mul_iff_left₀ p).mp ?_)
  rw [mul_assoc,←pow_succ]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le (stop_small hi) _) (norm_nonneg _)).trans
    (h.trans (by linarith))

theorem disk_eventual [FHGR.U.Item3] (hF : Adm3 F) (a : ℝ) :
    ∀ᶠ u : ℝ in atTop, ∀ f : FHG.Fld, f.nm ≤ a*u^(-F.γ) →
      ‖FH.W.cx f‖ * (Real.log (2+u)^F.M₀)^11 ≤ 1 := by
  have hp := (FHGR.exps9 hF.ok).2.2
  filter_upwards [poly (F.M₀ * (11:ℕ)) a hp,eventually_gt_atTop (0:ℝ)] with u h p
  intro f hf
  have t : 0 ≤ Real.log (2+u) := Real.log_nonneg (by linarith)
  rw [Real.rpow_mul_natCast t] at h
  refine (mul_le_mul_of_nonneg_right ((FHGR.U.R3.cx_le f).trans hf) (by positivity)).trans ?_
  rw [Real.rpow_neg p.le,mul_right_comm,←div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr h

#print axioms Bridge.windowDisc
#print axioms disk_eventual
end FH.CY
