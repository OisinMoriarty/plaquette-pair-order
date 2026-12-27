/-
FH.R19_Indep. The target of FH.W14_Asm gives `RQ.IndepU`. Conditional on `IndepAll`.
-/
import FH.RQ_Close
import FH.W14_Asm
theorem FH.R19.indepU_of (h : FH.W14.Asm.IndepAll) : FH.RQ.IndepU := fun D _ c hc A _ =>
  let ⟨R, _, H⟩ := h D c A hc
  ⟨R, H⟩
#print axioms FH.R19.indepU_of
