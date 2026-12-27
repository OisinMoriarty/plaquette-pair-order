/-
I4_All. Terms 5 and 6 of H.13 at the call sites, for all constants (the form of `needH13_from`).
-/
import FH.I4_Item4
namespace FH.I4
open FH.V84KW
theorem s4U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor S4 :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @s4 (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩
theorem s5U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor S5 :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @s5 (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩
end FH.I4
#print axioms FH.I4.s4U
#print axioms FH.I4.s5U
