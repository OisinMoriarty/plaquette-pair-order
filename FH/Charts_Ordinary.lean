/-
Read a lifted vertex as a prescribed action. Ordered coordinates on the
torus are recovered uniquely in the chart, including for a seam crossing.
-/
import FH.Charts_Balance
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Charts
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Wire Classical
open FHG (V3)
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {V : CbB d J}
variable {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
variable {x y : Pl d} {t : ℝ} {j : Fin J}

theorem clock_read {u : Time J} (hin : V.1.t0 < locClock V.1 J u.1 ∧
    locClock V.1 J u.1 < V.1.t1) :
    locClock V.1 J u.1 = liftClock V.1 J u.1 := by
  refine (clock_eq (cb_len V) u.2 ?_).symm
  unfold locClock Box.t1 at hin
  apply abs_lt.mpr
  constructor <;> linarith [hin.1,hin.2]

theorem represented (hin : (lift V.1 m).In V.1) :
    (lift V.1 m).timed? = (MkB.act m).map (unitOf V.1 J) := by
  cases m with
  | ps | ed => rfl
  | un x u a b s =>
    have hs := rep_tp (V:=V) (x:=up V.1 x) hin.1
    rw [up_tp] at hs
    have ht := clock_read (V:=V) (u:=u) hin.2
    simp only [lift,FHG.Node.timed?,MkB.act,Option.map_some,unitOf,ht,hs,uo,List.map_cons,
      List.map_nil,isSource,Option.getD_some]

theorem distinct (hd : Diagram G) (hp : p ∈ G) (hq : q ∈ G)
    (ip : (lift V.1 p).In V.1) (iq : (lift V.1 q).In V.1)
    (pp : (lift V.1 p).isPhys = true) (pq : (lift V.1 q).isPhys = true)
    (hs : (lift V.1 p).site = (lift V.1 q).site)
    (ht : (lift V.1 p).time = (lift V.1 q).time) : p = q := by
  cases p with
  | ps | ed => contradiction
  | un x t a b s =>
    cases q with
    | ps | ed => contradiction
    | un y u a' b' s' =>
      have ex : x = y := (up_tp V.1 x).symm.trans ((congrArg (tp d) hs).trans (up_tp _ _))
      have et : t = u := by
        apply Subtype.ext
        apply clock_inj V.1 t.2 u.2
        rw [← clock_read (V:=V) (u:=t) ip.2,← clock_read (V:=V) (u:=u) iq.2]
        exact ht
      subst y u
      exact hd.unique _ _ _ _ _ _ _ _ hp hq
end FH.RiskH.Charts
#print axioms FH.RiskH.Charts.represented
#print axioms FH.RiskH.Charts.distinct

