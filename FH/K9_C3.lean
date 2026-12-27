/-
K9_C3. **C3 (H.19) closed**: `Reg3` of V84K_C3 from `K9.clause3`, and with the lift
`V84KC.c3_lift` the target `NeedAt rk b cst hor C3`; `c3U` is the form for all constants.
-/
import FH.K9_Clause
import FH.V84K_C3Int

open MeasureTheory Filter FH.C Topology
noncomputable section
namespace FH.K9
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q FH.V84S FH.V84KW FH.V84KC

theorem reg3 {D : Local} (hD : D.Good) : Reg3 D := by
  intro c hc A R₀ ε b P hor d J _ _ hτ N he h₂ i Cs δ₀ hC hδ h9 F hF h8 g o cs hk
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  haveI := i.prob
  have t := c3int_of hD i (book F hF) g o cs
  exact clause3 (l := fun e => (2,e)) (q := FH.W14.coupA b ε hor d h₂) (h₂ := h₂) (hD := hD) (h := he) (hm := i.mom) (hloc := i.loc) (h9 := h9)
    (hν := hc.n.1) (hδ := hδ) (hC := hC) (hp := i.probes) (hT := i.tame) (hE := i.num) (F := F) (hF := hF) (h8 := h8) (f := g) (o := o)
    i.slopes.lo i.slopes.lv i.ev i.den i.zero i.meas t.1 t.2 cs hk.1 hk.2.1 hk.2.2.2.2

/-- **C3 at the call sites** -/
theorem c3 [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool} (hD : D.Good) :
    NeedAt rk b cst hor (C3 (D := D)) := c3_lift hD (reg3 hD)

/-- **C3 for all constants** -/
theorem c3U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor C3 :=
  c3U_of hor fun _ hD => reg3 hD
end FH.K9
#print axioms FH.K9.reg3
#print axioms FH.K9.c3
#print axioms FH.K9.c3U
