/-
FH.W16_Term. The word expansion as one integral over the words `Wd (Itm ..)` with the measure `WM`: definitions, and `TermInt` (a proposition, not proved here). No axioms, no `sorry`.
-/
import FH.W16_Meet
import FH.W16_Merge
open MeasureTheory FH.AR FH.HI FH.PA FH.PD FH.C86Z FH.C86Z.Physical FH.W13
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (u : T → ℝ)
/-- term of a word with labels α at both ends -/
def WT (α : Sl d → b.Λ) (w : Wd (Itm b ε hor d)) : Jet (Coord T (Pl d) E) := fun s =>
  ∑ γ : Fin (w.1.1+1) → (Sl d → b.Λ), if γ 0 = α ∧ γ (Fin.last w.1.1) = α then
    wordF (J:ℝ) (diW b ε P hor d) (matW b ε P hor d) (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) u w.1.2 w.2 γ s else 0
/-- every coefficient of every term is integrable over the words -/
def TermInt : Prop := ∀ α s, Integrable (fun w => WT b ε P hor d J ρ τ u α w s) (WM (Itm b ε hor d) J)
end FH.W16
