/-
FH/CY_RData for the restricted class of exteriors (no free pin at g = 0). The proof is that of the original.
Instantiation on the retained C.10 prefix and the actual (ambient) torus histories.
-/
import FH.RZ_RTransfer
import FH.Clip_NP_Inset_Inc
import FH.PF_C5
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RZ.GT
open FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.R6.CN
open FH.RiskH.Prim FH.RiskH.Wire FH.RiskH.Charts FH.RiskH.Part FH.RiskH.NP.Part FH.RiskH.NP.General
open FH.HI
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}
  {hor : Bool} {b : FHG.Fld} {Φ : FHG.MPot} {y : Fld} {Ct ct Λ ρ₀ ρ₁ : ℝ}
attribute [local irreducible] FHG.cps

theorem stage_sup (hv : s.Valid) (hp : s.Period k d J) (hor : Bool) :
    ∀ a, (((s.S d J hor k).1.sup a).Nonempty) :=
  FH.PF.stage_ne (hv.base _ _ _ hor hp).1 hv.hc hv.h1 _ _

theorem stage_small (hv : s.Valid) (hp : s.Period k d J) (hor : Bool) :
    ∀ a, Tight d J (hul (d:=d) (J:=J) ((s.S d J hor k).1.sup a)) := by
  refine support_small (c:=s.c) (R₀:=s.q.R₀) (i:=k) (s.initial d J hor)
    (fun j _ => (Rj0 hv.hc hv.h1 j).le) ?_ (stage_sup hv hp hor)
  intro j hj
  have hm := hp.lower hv hj.le
  have h := Rj1 hv.hc hv.h1 j
  exact lt_min (by linarith [hm.hd]) (by linarith [hm.hJ])

theorem stage_plan (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, FH.RiskH.NP.General.Good s j)
    (hy : ‖y‖ ≤ (thin s.c (s.A+1)).del s.q.R₀ k) (hR : 28672*s.c.C4 ≤ s.q.R₀) :
    Estimate (clipped s.g (s.S d J hor k).1) y (Spn (s.initial d J hor)) := by
  have pr := prior hv hp hor false prev
  refine clip_plan (thin_ok hv.hc hv.hA) hv.h1 pr.c17 pr.pot hy ?_
    (stage_sup hv hp hor) (stage_small hv hp hor) hR _ _ _
  exact fun _ _ => ⟨fun _ _ _ _ _ => ⟨rfl,fun _ _ => Iff.rfl⟩,fun _ _ => rfl⟩

theorem stage_meas (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, FH.RiskH.NP.General.Good s j)
    (hs : |b.s| ≤ 1/2) (hh : b.hor = hor) :
    DataMeas s.P hor b (clipped s.g (s.S d J hor k).1) :=
  clip_meas ((cover _ _ _ _ _).mod (FH.RiskH.NP.Inset.raw_data hv hp hor false).1
    (localK _ _ hor false)) (prior hv hp hor false prev).pot (stage_sup hv hp hor) hs hh

#print axioms stage_plan
#print axioms stage_meas
end FH.RZ.GT
