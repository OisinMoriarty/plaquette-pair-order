/-
FH.PC_Ex: **the exact trace `Zrep(F_0) = ZexP` from Lemma A.7 alone**: `A6S`, (A16), (A25) and A.10(1) are proved. `InpC` = `InpA` with `A7S` as the only statement of Part A about the trace. No axioms, no `sorry`.
-/
import FH.PC_A6
import FH.PC_A10
open FH.C FH.AR FH.HI FH.PA FH.PB FHG
set_option linter.unusedVariables false
noncomputable section
namespace FH.PC
section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
/-- **exact trace, conditional on (A20) only** -/
theorem exact_A7 (hD : D.Good) (hτ : 0 < D.τ) (hε : 0 < ε) (hd : 4 ≤ d) {μ κ g : ℝ} (h7 : A7S b ε P hor d J μ g) {y : FHG.Fld} (hy : y.hor = hor) :
    Zrep (Pot.zero _) (F0B b ε P hor d J κ g) (FH.W.cx y) = ((FH.P.ZexP D ε μ P.ν d J y g : ℝ) : ℂ) :=
  exact_of b ε P hor d J hD hε hd (A6S_of hD b ε hor d) h7 (A25S_of b hD hε P hor d J hd κ) (A10S_of b ε P hor d J hτ κ g) hy
end
end FH.PC
#print axioms FH.PC.exact_A7
