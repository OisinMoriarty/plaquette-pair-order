/-
The cube rate is the only extra input here. Orientation, field, and shell estimates are instantiated at the concrete pressure model.
-/
import FH.Y7_Model
import FH.Axis_Prefix
import FH.C13_All

noncomputable section
namespace FH.Y7
open FH FH.C FH.R6 FH.HI FH.PA FH.P FHGR.U.W FH.CN
open FHG (Fix3 Thr)
open FH.T (pull)
local notation "kr" => FH.K.rkK FH.b₀
local notation "gr" => pull (FH.W.rkF kr)

theorem orient {D : Local} (hD : D.Good) (b : SBas D) (cst : CstF) : Axis D b cst :=
  FH.RiskH.Axis.prefix_zero hD b cst

theorem item : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local}, D.Good →
    ∀ {b : SBas D} {cst : CstF} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CstLC D cst t1 → CanB6 D b cst t3 → LCbrS D b cst gr t4 →
    PartBC kr (modelP D (prefB D b cst)) → FHGR.Pbd (modelP D (prefB D b cst)) →
    C13.Common gr (modelP D (prefB D b cst)) →
    FHGR.U.X.Cmp7 gr (modelP D (prefB D b cst)) := by
  obtain ⟨Cf,f⟩ := increments
  refine ⟨Cf,?_⟩
  intro _ D hD b cst t1 t3 t4 h1 lc can br bc pb co
  have inc := f hD h1 lc can br
  exact Gc7.item hD b cst bc pb (C13.cube hD h1 pb bc.c10 bc.pfx co)
    (field hD b cst (orient hD b cst) (field_c10y bc) inc)

#print axioms item
end FH.Y7
