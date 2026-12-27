/-
FH.R8_LCin. Discharge the earlier local conditions from the estimates
retained at G.10. This does not assert that C25 by itself implies LC.
-/
import FH.HY_H1
import FH.R5_Out
import FH.R8_Top
noncomputable section
namespace FH.R8
open FHGR.U.W

/-- The input to H.1 and H.14 is a consequence of LC0S, which is proved
    by field_lc0 at the actual rank and model in R8_All. -/
theorem lcin_of [FHGR.U.Item3] {rk : FHG.RankRule} {M : FHG.Model}
    (h : LC0S rk M) : ∃ Clow > 0, FH.HY.LCin rk M Clow := by
  refine ⟨h.choose, h.choose_spec.1, fun _ _ _ => ⟨⟨1, fun _ _ _ _ => 1, 1, one_pos⟩,
    fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ top _ k hk => ?_⟩⟩⟩
  exact FH.R5.lc2_of (top.2 h k hk)

#print axioms lcin_of
end FH.R8
