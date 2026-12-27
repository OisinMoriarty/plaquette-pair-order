/-
FH.CN_All: summary of CN_*. `c10_CN`: Proposition C.10 for the definite prefix from `CstB6`, `CstLC` (constants; exist: `cstS_ok`) and the two NAMED statements `ChT` (one chart between two tori, FH.CN_Can) and `LCbrS` (corrected Lemma B.2 bridge, FH.CN_OutB), in place of `CanB6` and `LCbr6`. No axioms, no `sorry`.
-/
import FH.CN_OutB
import FH.CN_Can
set_option linter.all false
noncomputable section
namespace FH.CN
open FH.R6 FH.HI FH.PA
open FHG (Fix3 Thr)
theorem c10_CN : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CstLC D cst t1 → ChT D b cst t3 → LCbrS D b cst rk t4 → FHGR.U.W.C10T rk (FH.P.modelP D (FH.R6.prefB D b cst)) := by
  obtain ⟨Cf, h⟩ := c10_B6S
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t3 t4} h1 h2 h3 h4 => ?_⟩
  obtain ⟨t, hc⟩ := canB6_of hD h1 h3
  exact h hD h1 h2 hc h4
end FH.CN
#print axioms FH.CN.c10_CN
