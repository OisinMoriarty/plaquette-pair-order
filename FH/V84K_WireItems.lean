/-
V84K_WireItems. The target forms of the items of `Clause4`, and `RZ.NeedH13`
from what is open.

  NeedAt (S0 .. S10, SB)  the items of V84K_Items at the call sites of h13
  c4_of                   they give `NeedAt C4`
  needH13_from            `RZ.NeedH13` from NeedH9U, NeedExactU, NeedTie, C3, C4

STATUS: every `NeedAt` and `NeedTie`, NeedH9U, NeedExactU ARE INPUT.
-/
import FH.V84K_Wire
import FH.C86Q_TAll

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84KW
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q
open FH.W14 (coupA)
open FH.W17
variable [FHGR.U.Item3] {D : Local}

/-- the squares and the bare sums -/
def SB : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  V84K.ItemB (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) (coupA b ε hor L h₂) h₂ g d
def S0 : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  V84K.Item0 (coupA b ε hor L h₂) h₂ B g d cs (fun e => ((0,e) : Ev3 L)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂)
def S1 : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  V84K.Item1 (coupA b ε hor L h₂) h₂ B g d cs (fun e => ((0,e) : Ev3 L)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂)
/-- n = 2, 3 -/
def SAV (n : Fin 11) : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  V84K.ItemAV (coupA b ε hor L h₂) h₂ B g d cs (fun e => ((0,e) : Ev3 L)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂) n
def S4 : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  V84K.Item4 (coupA b ε hor L h₂) h₂ B (J86.E.nearby J) g d cs (fun e => ((0,e) : Ev3 L)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂)
def S5 : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  V84K.Item5 (coupA b ε hor L h₂) h₂ B (J86.E.nearby J) g d cs (fun e => ((0,e) : Ev3 L)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂)
def S6 : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  V84K.Item6 (coupA b ε hor L h₂) h₂ B g d cs (fun e => ((0,e) : Ev3 L)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂)
def S7 : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  V84K.Item7 (coupA b ε hor L h₂) h₂ B g d cs (fun e => ((0,e) : Ev3 L)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂)
/-- n = 8, 9 -/
def SAVV (n : Fin 11) : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  V84K.ItemAVV (coupA b ε hor L h₂) h₂ B g d cs (fun e => ((0,e) : Ev3 L)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂) n
def S10 : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  V84K.Item10 (coupA b ε hor L h₂) h₂ B g d cs (fun e => ((0,e) : Ev3 L)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂)

variable {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}

/-- **`Clause4` at the call sites from its twelve items** -/
theorem c4_of (hB : NeedAt rk b cst hor SB) (h0 : NeedAt rk b cst hor S0) (h1 : NeedAt rk b cst hor S1)
    (h2 : NeedAt rk b cst hor (SAV 2)) (h3 : NeedAt rk b cst hor (SAV 3)) (h4 : NeedAt rk b cst hor S4) (h5 : NeedAt rk b cst hor S5)
    (h6 : NeedAt rk b cst hor S6) (h7 : NeedAt rk b cst hor S7) (h8 : NeedAt rk b cst hor (SAVV 8)) (h9 : NeedAt rk b cst hor (SAVV 9))
    (h10 : NeedAt rk b cst hor S10) : NeedAt rk b cst hor C4 := by
  refine (hB.and (h0.and (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and (h9.and h10))))))))))).mono ?_
  rintro b ε P hor L J _ _ c R₀ N h₂ B g d cs ⟨kB,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  exact V84K.clause4_of _ _ _ _ _ _ _ _ _ _ kB k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10

omit [FHGR.U.Item3] in
/-- **`RZ.NeedH13`** from the five open propositions -/
theorem needH13_from (hor : Bool) (n9 : FH.C86Q.Final.NeedH9U hor) (nx : FH.C86Q.Final.NeedExactU hor)
    (nt : FH.C86Q.Final.ForAll fun I D hD cst => @NeedTie I D FH.RZ.RK (FH.RZ.bs hD) cst hor)
    (n3 : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor C3)
    (n4 : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor C4) : FH.RZ.NeedH13 :=
  FH.C86Q.Final.needH13_of hor n9 nx (needFieldU_of hor nt n3 n4)
end FH.V84KW
#print axioms FH.V84KW.c4_of
#print axioms FH.V84KW.needH13_from
