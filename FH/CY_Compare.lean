/-
The joint estimate on the actual prefix stopped at the polylogarithmic cutoff.
-/
import FH.CY_PrepareBridge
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
variable [FHGR.U.Item3] {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

omit [FHGR.U.Item3] in
theorem Bridge.r2 (r : Bridge rk b cst Cl F q) (i : ℕ) :
    2 ≤ FHG.Rj F q i := by
  rw [← r.radius]
  exact r.ready.ctl.r2.trans (R6.Rj_ge0 r.ready.hc r.ready.ctl.r1 _)

omit [FHGR.U.Item3] in
set_option maxHeartbeats 3600000 in
theorem Bridge.compare
    (r : Bridge rk b cst Cl F q)
    (hS : 1 ≤ S) (hi : InI (source b cst) F q S μ) (hs : FHG.Sub (source b cst) q.ε μ m)
    (g0 : 0 ≤ g) (g1 : g ≤ 1)
    (stable : Matched F.X.P₀ g 0 (Real.log (2+u)^F.M₀))
    (hc : ∀ i < stop F q u, Assured rk (source b cst) F q Cl μ m g i ∧
      Assured rk (source b cst) F q Cl μ m 0 i)
    (hy : ∀ i < stop F q u, ‖FH.W.cx f‖ ≤ (thin (cq cst F q) (Cl+1)).del q.R₀ (i+1)) :
    let k := stop F q u
    let n := sid (FHG.Rj F q k)
    Delta ((n:ℝ)*n*n*fee (envelope n) g (16*k)) ((source b cst).pref F q μ k f g)
      ((source b cst).pref F q μ k f 0) := by
  intro k n
  let c := cq cst F q
  let P := Pm' D₀ F q μ m
  obtain ⟨n1,n2⟩ := sid_ge (FHG.Rj F q k)
  have n16 : 16 ≤ n := by
    have : (16:ℝ) ≤ sid (FHG.Rj F q k) := by linarith [r.r2 k]
    exact_mod_cast this
  have mo : ∀ i ≤ k, 200 * FHG.Rj F q i ≤ n := fun i h => by
    refine le_trans ?_ n1
    rw [← r.radius,← r.radius]
    exact mul_le_mul_of_nonneg_left (R6.Rj_mon r.ready.hc r.ready.ctl.r1 h) (by norm_num)
  have s := fun (i : ℕ) (h : i < k) => r.path μ m S i g hS hi hs g0 g1
      (fun l hl => (hc l (hl.trans_lt h)).1) n n2 (mo _ h.le) f (hy _ h)
  have z := fun (i : ℕ) (h : i < k) => r.path μ m S i 0 hS hi hs le_rfl zero_le_one
      (fun l hl => (hc l (hl.trans_lt h)).2) n n2 (mo _ h.le) f (hy _ h)
  unfold source
  rw [FH.P.modelP_pref hs,FH.P.modelP_pref hs]
  refine finite (D₀:=D₀) (b:=b) (cst:=cst) (F:=F) (q:=q) (k:=k) (μ:=μ) (m:=m)
    n16 n16 g0 f rfl ?_ (fun i h => (s i h).side) (fun i h => (z i h).side)
  intro i h
  have hP : Matched P g 0 (Real.log (2+u)^F.M₀) := stable
  have hτ : 0 ≤ P.τ := P.hτ.le
  have cr := R6.crudeC hτ f.hor (g:=1) zero_le_one le_rfl
    (ok:=fun _ => (model n n P f.hor).balanced) (fun _ _ h => h)
    (r.cheap μ m S hS hi hs) r.ready.hc.s.2.2
  exact (s i h).frame (pmStable hP g0 g1
    (show 2 ≤ c.Rj q.R₀ i by rw [r.radius]; exact r.r2 i)
    (by change c.Rj q.R₀ i ≤ _;rw [r.radius]; exact stop_small h)) cr

#print axioms Bridge.compare
end FH.CY
