/-
FH.HX_WL: consequences of the proofs of Part E in HX_WC, HX_WG, HX_WI, HX_WK: E.13, E.15(1),(2),(3),(7) without hypotheses, E.15(7) in the encoding of Part D
(`FH.E_15_7`), and Theorem 0.1 from the list of FH.Y_All with the field `onD` alone. No axioms, no `sorry`.
-/
import FH.HX_WI
import FH.HX_WK
import FH.ER_CmpD
import FH.HX_Y
noncomputable section
namespace FHE
theorem E13fun_proof : E13fun := E13fun_of Sob_proof E_12_proof
theorem E_13_proof : E_13 := E_13_of Sob_proof E_12_proof
theorem E_15_1_proof : E_15_1 := E_15_1_of Sob_proof E_11_proof E_15_3_proof
theorem E_15_7_proof : E_15_7 := E_15_7_of Sob_proof E_11_proof E_14_proof E_15_2_proof
end FHE
namespace FH.HX
/-- **E.15(7)** in the form of Part D (`FH.D_CiteLib`), the field `e157` -/
theorem D_E_15_7_proof : FH.E_15_7 := FHE.D_E_15_7 FHE.E13fun_proof FHE.E_15_7_proof
open FH.T.U.Y FH.HI in
/-- **Theorem 0.1** from `onD` alone: Lemmas A.1, I.15 and the four assumptions of Part E are proved -/
theorem Theorem_0_1_of_onD (onD : ∀ D : Local, D.Good → ∃ (_ : FHGR.U.Item3) (rk₀ : FH.B.RankRule) (M : FHG.Model), OnD D rk₀ M) : FH.A.Theorem_0_1 :=
  Theorem_0_1_of_Y FHE.Sob_proof FHE.E_11_proof FHE.E_12_proof FHE.E_15_3_proof onD
end FH.HX
#print axioms FHE.E_13_proof
#print axioms FHE.E_15_1_proof
#print axioms FHE.E_15_7_proof
#print axioms FH.HX.D_E_15_7_proof
#print axioms FH.HX.Theorem_0_1_of_onD
