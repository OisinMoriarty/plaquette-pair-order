/-
The two remaining common-stage estimates imply exactly the requested rate and shell interfaces for the canonical model.
-/
import FH.C13_Cube
import FH.C13_Periodic
import FH.RS16_Shell
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

open FH.T FH.T.U FH.RiskC
open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W
open FH.HI FH.PA FH.R6 FH.P
variable [FHGR.U.Item3]

theorem cube {Cf : ℝ → ℝ} {D : Local} (hD : D.Good)
    {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1)
    (hp : FHGR.Pbd (modelP D (prefB D b cst)))
    (hc : C10T (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)))
    (hs : PrefS (modelP D (prefB D b cst)))
    (co : Common (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst))) :
    FH.RS16.Rate7 (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) := by
  have z := c10z_of hc
  have p := modelP_Ok hD (prefB D b cst)
  exact rate7 co z (cleared_lc0 p canonical hp z (c11_of z hs)) (shapes hD h1)

theorem shell {Cf : ℝ → ℝ} {D : Local} (hD : D.Good)
    {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1)
    (hp : FHGR.Pbd (modelP D (prefB D b cst)))
    (hc : C10T (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)))
    (hs : PrefS (modelP D (prefB D b cst)))
    (co : CommonTilt (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)))
    (g7 : FHGR.U.X.G_7v (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)))
    {Cs ps : ℝ} (st : StdAt (modelP D (prefB D b cst)) Cs ps) :
    FHGR.U.X.Shell16 (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) := by
  have z := c10z_of hc
  have p := modelP_Ok hD (prefB D b cst)
  have v := c11_of z hs
  have g8 := FHGR.U.X.G8_of g7 z (cleared_lc0 p canonical hp z v)
    (positive_stage p canonical z (shapes hD h1))
  exact FH.RS16.shell st (rate16 co z (c10y_of hc) (ref_inclusive p canonical hp z v) g8 (shapesY hD h1))

#print axioms cube
#print axioms shell
end FH.C13
