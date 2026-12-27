/-
FH.PD_Stmt: **(A20) with the hypotheses under which it can hold**. `A7S` of FH.PB_A7 leaves `P` and `μ` free; `A7S2` fixes the slab length and the slope of the path model: `P.τ = D.τ`, `P.μ = μ`. `P.ν` is matched since `ZexP` is read at `P.ν`.
`exact_of2`: `Zrep(F_0) = ZexP` from `A7S2` alone. No axioms, no `sorry`.
-/
import FH.PC_Ex
open FH.C FH.AR FH.HI FH.PA FH.PB FHG
set_option linter.unusedVariables false
noncomputable section
namespace FH.PD
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
/-- NAMED: **Lemma A.7, (A20)**, `β = τJ`, periodic trace; `D` good, even torus -/
def A7S2 (g : ℝ) : Prop := D.Good → 0 < ε → Even d → 4 ≤ d → P.τ = D.τ → A16S b ε hor d P.μ g →
  ∀ y : FHG.Fld, y.hor = hor → Mid b ε P hor d J g (FH.W.cx y) = ((FH.P.ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ)
theorem A7S_of (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (h : A7S2 b ε P hor d J g) : A7S b ε P hor d J P.μ g :=
  fun _ h16 y hy => h hD hε hev hd hτ h16 y hy
/-- **the exact trace**, conditional on `A7S2` only -/
theorem exact_of2 (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {κ g : ℝ} (h7 : A7S2 b ε P hor d J g) {y : FHG.Fld} (hy : y.hor = hor) :
    Zrep (Pot.zero _) (F0B b ε P hor d J κ g) (FH.W.cx y) = ((FH.P.ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ) :=
  FH.PC.exact_A7 b ε P hor d J hD hD.τpos hε hd (A7S_of b ε P hor d J hD hε hev hd hτ h7) hy
end FH.PD
#print axioms FH.PD.exact_of2
