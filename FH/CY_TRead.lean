/-
Read C.12(b) on the concrete local prefix. The resulting equality holds on every history and marker list.
-/
import FH.CY_TBegin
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
variable {k d J : ℕ} [NeZero d] [NeZero J] {v : Fin 3 → ℝ}

theorem drRead (v : Fin 3 → ℝ)
    (h : Free (tilt v) (R6.stB D₀ b cst F q μ m d J true 0 k).1) :
    R6.prefTB D₀ b cst F q μ m d J k (FHG.Fld.of v) 0 =
    R6.prefTB D₀ b cst F q μ m d J k FHG.Fld.zero 0 := by
  have a : (FHG.Fld.of v).hor = true := rfl
  have c : FHG.Fld.zero.hor = true := rfl
  have d : FH.W.cx (FHG.Fld.of v) = tilt v := rfl
  funext X H A
  simp only [R6.prefTB,a,c,d,R6.CN.cx_zero]
  simp only [R6.valB,h _ _ _]

set_option maxHeartbeats 1800000 in
theorem Bridge.ordinary (r : Bridge rk b cst Cl F q) (hD : D₀.Good)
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
  exact (r.path μ m S i 0 hS hi hs le_rfl zero_le_one
      (fun l hl => hc l (hl.trans_lt hi')) n n2 (mo _ hi'.le) FHG.Fld.zero
      (R6.CN.cx_zero_le r.ready.ctl.hc r.ready.ctl.r1 _)).drSide

#print axioms Bridge.ordinary
end FH.CY
