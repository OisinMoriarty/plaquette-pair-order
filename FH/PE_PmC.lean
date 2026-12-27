/-
FH.PE_PmC: the exact trace for the corrected path model `pmC` of FH.R6_PmC: same histories, measure and weight as `pmB`, so `exact_all` carries over by `zrepC`. No axioms, no `sorry`.
-/
import FH.PE_C3S
import FH.R6_PmC
open FH.C FH.PA FH.PB
noncomputable section
namespace FH.PE
theorem exact_allC {D : FH.HI.Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {κ g : ℝ} (hg : 0 ≤ g)
    {y : FHG.Fld} (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 2) :
    Zrep (Pot.zero (FH.R6.pmC d J P hor)) (FH.R6.famC (F0B b ε P hor d J κ g)) (FH.W.cx y) = ((FH.P.ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ) :=
  (FH.R6.zrepC _ _).trans (exact_all b ε P hor d J hD hε hev hd hτ hg hy hs)
end FH.PE
#print axioms FH.PE.exact_allC
