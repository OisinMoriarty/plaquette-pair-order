/-
The canonical G.16 shell comparison, with no extra pin-rate input.
-/
import FH.CY_TTilt
import FH.C13_All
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

open FH.T FH.T.U FH.RiskC FHGR.U.W

theorem shell (hD : D₀.Good) (h1 : CstB6 R6.CN.C40 D₀ cst t1)
    (hLC : CstLC D₀ cst t1)
    (h4 : LCbrS D₀ b cst (pull (FH.W.rkF (FH.K.rkK FH.b₀))) t4)
    (hp : FHGR.Pbd (source b cst))
    (hc : C10T (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (source b cst))
    (hs : PrefS (source b cst))
    (g7 : FHGR.U.X.G_7v (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (source b cst))
    {Cs ps : ℝ} (st : StdAt (source b cst) Cs ps) :
    FHGR.U.X.Shell16 (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (source b cst) :=
  C13.shell hD h1 hp hc hs (commonTilt hD h1 hLC h4) g7 st

#print axioms shell
end FH.CY
