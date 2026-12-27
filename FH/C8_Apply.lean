/-
Use the pointwise geometric construction in the translated grid and return the integrated bound for the original core. The placement, phase and price are uniform in the datum.
-/
import FH.C8_Plan
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {Pal : Palette} {lam : Record} {f : Face → ℝ} {e : Ext} {S : State}
  {a ω Cm Csep A T R l L : ℝ} {v : V3_D}
  {d : CoreDatum} {ts : Fin d.n → ℝ} {hk : 5 ≤ k}
variable {P₀ : Params} {m θ : ℝ} {z : Site} {j : ℤ} {W : Box}


def Built (Pal : Palette) (P : Params) (c : DConst) (Q V : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (a ω : ℝ) (v : V3_D) (Cm Csep A T R m : ℝ) : Prop :=
  ∀ (d : CoreDatum) (ts : Fin d.n → ℝ), Hops (coreBox V k hk) d →
    X.CoreRec P a ω v V k hk (d.rcd ts) →
      Nonempty (Plan Pal P c Q V k hk lam d ts Cm Csep A T R m)

theorem link_plan (hS : StateOk P₀ c S) (hM : DR.MeasOk S.Φ) (he : e.ok Q lam)
    (g : Frame Pal S.P c Q V k lam f) (pl : Place W V z j)
    (hp : Built Pal S.P c Q V k hk lam a ω v Cm Csep A T R m) :
    Filled S e Q (coreBox W k hk) lam (X.CoreRec S.P a ω v W k hk)
      (X.FillOk Pal S.P c Cm Csep S.P.h₀ 1 (12 * 4 ^ k) Q.s (size Q k) A T
        (Q.vol - (coreBox W k hk).vol) R) (priceBound P₀.τ k m Q.s) := by
  have hc := pl.core hk
  have hq := g.toFit.tight
  have hV : size Q k = size V k := by rw [size,g.same,size]
  rw [hV,g.same,← hc.vol,← hS.same.τ]
  refine link hS.pot hM (grain_even pl.dx) (grain_even pl.dy) hc.tr hq.2.2.1.le hq.2.2.2.le
    (g.toFit.price _ m) _ _ (fun _ h => ⟨h.2.2.2.wf,h.1⟩) ?_
  intro d ts hd hr
  have ha := hc.hops hd
  have hb := pl.datum hr
  obtain ⟨p⟩ := hp _ _ ha hb
  obtain ⟨F,Y,h1,h2,h3⟩ := plan_one hS hM he g ha hb p
  refine ⟨F,Y,h1,h2,fun hD ht => h3 (plus_ok hc.tr hD) ?_⟩
  intro i u h
  exact add_lt_add_right (ht h) _

theorem Fine.frame (g : Fine P c Q k)
    (h : Fit c Q V k) (ht : V.t0 = θ + base Q) (hb : θ ∉ exc P Q lam k)
    (fit : Pal.Fits P.B) (slots : 2 * (P.B ^ 2 + 16) ≤ Pal.N) (hr : Regular Pal P Q lam f)
    (hs : ∀ b, |f b| * (2 * P.B) ^ 2 ≤ 1) (hd : delta Q.s ≤ Pal.gap) :
    Frame Pal P c Q V k lam f := by
  have dp : 0 < delta Q.s := by have : 0 < Q.s := by linarith [g.one]
                                unfold delta; positivity
  have hdv : dep P Q k = dep P V k := by rw [dep,dep,size,size,h.same]
  unfold exc at hb
  rw [hdv] at hb
  exact ⟨g.mesh h,fit,slots,hr,hs,hd,avoids h ht hb dp,fun {_} hu {_} hi => clear h ht hb (g.ends fit hr hd) hu hi⟩

end FH.C8
#print axioms FH.C8.link_plan
