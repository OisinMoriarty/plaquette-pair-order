/-
DrSide only tests supports, probability and trial depth. It lifts to
the full history space and the original drift induction then gives
zero-pin ordinary-field independence everywhere.
-/
import FH.Clip_NP_Cycle_Common
import FH.CY_TShell
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Cycle
open FH.C Classical FH.CY FH.RiskH.NP.Part
open FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (CstLC)
open FH.R6.CN (thin)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
variable {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

variable {k : ℕ}

theorem side_of_fam {M : PM} {F : Fam M 0} {T : Set M.Hist} {R : ℝ} {W : ℕ}
    (v : DrSide (fam T F) R W) : DrSide F R W :=
  ⟨fun j => ⟨(v.props j).inside,(v.props j).prob⟩,v.sub,v.trial⟩

set_option maxHeartbeats 1800000 in
theorem Path.ordinary (r : Path rk b cst Cl F q) (hD : D₀.Good)
    (hS : 1 ≤ S) (hi : InI (source b cst) F q S μ) (hs : FHG.Sub (source b cst) q.ε μ m)
    (hc : ∀ i < k, Assured rk (source b cst) F q Cl μ m 0 i) (v : Fin 3 → ℝ) :
    (source b cst).pref F q μ k (FHG.Fld.of v) 0 =
    (source b cst).pref F q μ k FHG.Fld.zero 0 := by
  let n := sid (FHG.Rj F q k)
  let P := Pm' D₀ F q μ m
  let c := cq cst F q
  obtain ⟨n1,n2⟩ := sid_ge (FHG.Rj F q k)
  have mo : ∀ i ≤ k, 200 * FHG.Rj F q i ≤ n := fun i h => by
    refine le_trans ?_ n1
    rw [← r.radius,← r.radius]
    exact mul_le_mul_of_nonneg_left (R6.Rj_mon r.ready.hc r.ready.ctl.r1 h) (by norm_num)
  unfold source
  rw [FH.P.modelP_pref hs,FH.P.modelP_pref hs]
  refine drRead v ?_
  refine (DrStage.path c q.R₀ _ (drBase (d:=n) (J:=n) hD b q.ε P true c.κ v) k ?_).free
  intro i hi'
  have side := (r.path μ m S i 0 hS hi hs le_rfl zero_le_one
      (fun l hl => hc l (hl.trans_lt hi')) n n2 (mo _ hi'.le) FHG.Fld.zero
      (R6.CN.cx_zero_le r.ready.ctl.hc r.ready.ctl.r1 _)).1.drSide
  rw [(General.cover 0 n n P true).stage] at side
  exact side_of_fam side

#print axioms Path.ordinary

theorem Path.windowDisc (r : Path rk b cst Cl F q)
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


#print axioms Path.windowDisc
end FH.RiskH.NP.Cycle
