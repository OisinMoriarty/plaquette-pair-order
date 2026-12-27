/-
FH.R20_All. FINAL FORM from what is still open: AsmP (for IndepU), C3, and five items of C4.
StageU, ModP and the other items are proved. Conditional: the hypotheses of `full` are not proved here.
-/
import FH.R19_All
import FH.R19_Parts
import FH.W16_Inst
import FH.W14_Mod
import FH.V84K_Got
namespace FH.R20
open FH.V84KW
theorem stageU : RQ.StageU := fun D _ c _ => ⟨0, fun R₀ _ => FH.W16.stageP D c R₀⟩
/-- one statement at all call sites; every finished item was proved in this form (from `D.Good` only) -/
def At (hor : Bool) (S : ∀ {D : FH.HI.Local}, Stat D) : Prop :=
  ∀ (I : FHGR.U.Item3) (D : FH.HI.Local) (hD : D.Good) (cst : FH.PA.CstF), @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor S
theorem indepU (a : FH.W14.Asm.AsmP) : RQ.IndepU := FH.R19.indepU_left a FH.W14.Mod.modP
theorem c3U (hor : Bool) (h : At hor C3) : RQ.C3U hor := ⟨fun _ => 0, fun T D hD cst _ _ _ => h (FH.R5.item3 T) D hD cst⟩
theorem c4U (hor : Bool) (s1 : At hor S1) (s2 : At hor (SAV 2)) (s3 : At hor (SAV 3)) (s8 : At hor (SAVV 8)) (s9 : At hor (SAVV 9)) :
    RQ.C4U hor := ⟨fun _ => 0, fun T D hD cst _ _ _ =>
  letI := FH.R5.item3 T
  FH.V84KB.c4_left hD (s1 _ D hD cst) (s2 _ D hD cst) (s3 _ D hD cst) (s8 _ D hD cst) (s9 _ D hD cst)⟩
theorem full (hor : Bool) (a : FH.W14.Asm.AsmP) (c3 : At hor C3) (s1 : At hor S1)
    (s2 : At hor (SAV 2)) (s3 : At hor (SAV 3)) (s8 : At hor (SAVV 8)) (s9 : At hor (SAVV 9)) : FH.S0.Full :=
  FH.R19.full hor stageU (indepU a) (c3U hor c3) (c4U hor s1 s2 s3 s8 s9)
#print axioms stageU
#print axioms indepU
#print axioms full
end FH.R20
