/-
V84K_Got. The finished items of H.13 put together, a check of their quantifiers against `NeedAt`.
`c4_left`: CONDITIONAL. `NeedAt C4` from the items not in this list: S1, SAV 2, SAV 3, SAVV 8, SAVV 9.
Proved and used: SB, S0 (V84K_Item0), S4, S5 (I4), S6, S7 (I7), S10 (V84K_Lift).
-/
import FH.V84K_Item0
import FH.I7_Item
import FH.I4_All
namespace FH.V84KB
open FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q FH.C FH.V84KW
theorem s0U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor S0 :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @s0 (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩
theorem sbU (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor SB :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @sb (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩

variable [FHGR.U.Item3] {D : FH.HI.Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}
theorem c4_left (hD : D.Good) (h1 : NeedAt rk b cst hor S1) (h2 : NeedAt rk b cst hor (SAV 2)) (h3 : NeedAt rk b cst hor (SAV 3))
    (h8 : NeedAt rk b cst hor (SAVV 8)) (h9 : NeedAt rk b cst hor (SAVV 9)) : NeedAt rk b cst hor C4 :=
  c4_of (sb hD) (s0 hD) h1 h2 h3 (FH.I4.s4 hD) (FH.I4.s5 hD) (FH.I7.s6 hD) (FH.I7.s7 hD) h8 h9 (s10 hD)
end FH.V84KB
#print axioms FH.V84KB.s0U
#print axioms FH.V84KB.sbU
#print axioms FH.V84KB.c4_left
