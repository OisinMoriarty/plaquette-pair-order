/-
FH.HX_UA: Proposition H.15 for the pure model in the form of the list `Assumed` (field `h15p` of FH.R3_All), from `FH.HX.Pm.H15p` (FH.HX_TQ) at slope 0.
-/
import FH.HX_TQ
import FH.X_HG

namespace FH.HX.U
open FH.HI FH.HR FH.HX FH.HX.Pm

/-- **field `h15p`** -/
theorem h15p_proof : FH.T.U.X.H15p := by
  obtain ⟨μ1, h1, K, -, L1, H⟩ := FH.HX.Pm.H15p
  refine ⟨K, L1, fun L nz ev hL β hβ _ => ?_⟩
  have h := H L nz ev hL β 0 (by simpa using h1.le) hβ
  have e : FH.HX.Hm L 0 = HX L := by unfold FH.HX.Hm; simp
  rwa [e] at h
end FH.HX.U
#print axioms FH.HX.U.h15p_proof
