/-
FH.HX_RD: **Lemma A.1 in full** (`A_1_proof : FH.A.A_1`), every number as stated in the text.
-/
import FH.HX_RB
import FH.HX_RC

noncomputable section
namespace FH.HX
theorem A_1_proof : FH.A.A_1 := by
  obtain ⟨d, hd⟩ := exists_loc
  obtain ⟨τ', σ, ht, H⟩ := one d hd
  obtain ⟨V, J, rest⟩ := items35 ht H
  exact ⟨d, hd, simple2 hd, simple4 hd, kernel hd, singlet hd, eig_gap hd, dstar_num hd, V, J, rest⟩
end FH.HX
#print axioms FH.HX.A_1_proof
