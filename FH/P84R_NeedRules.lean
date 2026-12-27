/-
`FH.RZ.NeedRules` (the exact premise of `FH.RZ.Theorem_0_1_of_needs`) from the lateral opening
of one marked slab, for the chosen prefix and with `Setup` and `Known` as premises.
-/
import FH.P84R_LocalOfMark
import FH.RZ_Close
noncomputable section
namespace FH.P84R
open FH.R5 (Tl item3)
open FH.R6 (prefB)
open FH FHG FH.HI FH.P FH.PA FH.RZ

/-- `MarkStep` for the chosen prefix; `Setup` and `Known` may be used. -/
def NeedMark : Prop := ∃ Cf : ℝ → ℝ, ∀ (T : Tl) (D : Local) (hD : D.Good) (cst : CstF),
  Setup Cf T D cst → Known T D hD cst →
    @MarkStep (item3 T) (modelP D (prefB D (bs hD) cst))

theorem needRules_of_mark (h : NeedMark) : NeedRules := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun T D hD cst S K => ?_⟩
  have m := h T D hD cst S K
  letI := item3 T
  exact rules_of_markStep hD K.g9.pbd K.bc.c10 K.bc.pfx m

#print axioms needRules_of_mark
end FH.P84R
