/-
The measurable simple representative preserves CY.Regular on the exact
support. This is true of the original wall convention also at integer times.
-/
import FH.CY_Common
import FH.Inset_Show
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Cycle
open FH.C Classical FH.CY

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
  {δ g ε μ m B : ℝ} {y : Fld}
  {X : Finset (RC d J)} {h : HB d J} {G : Finset (MkB d J)}

theorem rep_vm (X : Finset (RC d J)) (h : HB d J) (x : Pl d) (t : ℝ) :
    vm h.1 x t = vm (Inset.rep X h).1 x t := by
  obtain ⟨s,e,f⟩ := ((before_left h.1 x t).and (before_left (Inset.rep X h).1 x t)).exists
  exact e.symm.trans ((Inset.letters X h x s).trans f)

theorem regular (r : CY.Regular X h G) : CY.Regular X (Inset.rep X h) G := by
  refine ⟨?_,fun x z => (Inset.letters X h x J).symm.trans (r.seam x z),?_,?_⟩
  · intro i x v e z
    have k := Inset.visible (ω:=h) (u:=(x,v)) (tu_mem e) (zone_self z)
    obtain ⟨j,hj⟩ := mem_acs'.mp (k.mpr (mem_acs'.mpr ⟨i,rfl⟩))
    obtain ⟨te,ae⟩ := Prod.mk.inj hj
    rw [← rep_vm,← te]
    exact r.cons j x v (by rw [ae];exact e) (by rw [te];exact z)
  · rintro ⟨t,a⟩ ha v hv z
    exact r.clean _ ((Inset.visible hv (zone_self z)).mpr ha) v hv z
  · rintro ⟨t,a⟩ ha v hv z
    exact (Inset.visible hv (zone_self z)).mp (r.units _ ha v hv z)

end FH.RiskH.Cycle
#print axioms FH.RiskH.Cycle.regular
