/-
Votes of the old flags at a cut. A flag whose trials all miss the cut has
one value for every filling, in the old graph and in the cut graph alike.
A flag nested in a copy of the cut becomes a flag of the local window.
-/
import FH.P84T_Rate
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.QG.SH.MF
open FH.HX.Sh hiding tmE
open FH.RiskH.Translate hiding sites
open FHG.Anchor (Inner)
open FH.P84A (TemplateT MixT LocalCut Offset shiftT spaceT clockT ReadsOutside)
open FH.P84R (recordAt)
open FH.RiskF
variable {d J : ℕ} {G B : FHG.Graph} {Q R : Box} {A : Fold d J G} {W : Window G}
  {fee : ℝ} {L I ℓ ℓ' : List Ev} {i i' j : PA.KT d} {K N : List Timed}
  {P : Params} {H : ℝ≥0∞} {F : FHG.Flag} {S : Names G}

structure Clearly (d J : ℕ) (Q : Box) (F : FHG.Flag) : Prop where
  sized : Sized d J F
  inner : ∀ R, Reads F R → Inner d J R
  outside : ∀ R, Reads F R → ReadsOutside d J Q R
  shield : ∀ R, Reads F R → Shield d J Q R

structure Nested (d J : ℕ) (Q : Box) (o : Offset) (F : FHG.Flag) : Prop where
  sized : Sized d J F
  inner : ∀ R, Reads F R → Inner d J R
  nest : ∀ R, Reads F R → Nest Q (shiftT d J o R)

theorem path_outside {z : TemplateT d J Q G L j}
    (s : z.Seen (P84A.base B ℓ) i N) (rk) {A' H' : FHG.Graph}
    (h : LocalCut d J Q rk G A' H' K) (m : MixT d J Q L I ℓ)
    (w : Inner d J R) (q : ReadsOutside d J Q R) :
    z.OutsideRead (path d J B i ℓ) R := by
  have e : ℓ = lst (pack ℓ).2.1 (pack ℓ).2.2 := (unroll_pack ℓ).symm
  have a := P84A.TemplateT.Seen.trial_outside (B:=B) (I:=I) (ts:=(pack ℓ).2.1)
    (ev:=(pack ℓ).2.2) (i:=i) (N:=N) (R:=R) (e ▸ s) h (e ▸ m) w q
  exact a

/-- two records with one exterior reading agree up to their caps -/
theorem read_same {z : TemplateT d J Q G L j} {h h' : FHG.THist} {M M' : FHG.Graph}
    (a : z.OutsideRead h R) (b : z.OutsideRead h' R)
    (c : (FHG.capsOf actual R M').Perm (FHG.capsOf actual R M)) :
    Related R 0 0 (recordAt h actual M R) (recordAt h' actual M' R) := by
  refine ⟨fun x hx => ?_,fun x hx => ?_,?_⟩
  · simp only [recordAt,add_zero]
    exact (b.1 x hx).trans (a.1 x hx).symm
  · simp only [recordAt,add_zero]
    exact (b.2.1 x hx).trans (a.2.1 x hx).symm
  · rw [show move 0 0 = id from funext move_zero,List.map_id]
    exact (b.2.2.trans a.2.2.symm).append c

variable {z : TemplateT d J Q G L j}

theorem vote_before (c : Clearly d J Q F) (rk) {A' H' : FHG.Graph}
    (h : LocalCut d J Q rk G A' H' K)
    (s : z.Seen (P84A.base G ℓ) i N) (m : MixT d J Q L I ℓ) :
    probe A S P H F (path d J G i ℓ) = probe A S P H F (path d J G z.original z.whole) := by
  have t := (z.forward h z.mix z.generic z.valid).2
  refine same_test (by linarith [c.sized.lo]) fun R u => ?_
  exact read_same (path_outside t rk h z.mix (c.inner R u) (c.outside R u))
    (path_outside s rk h m (c.inner R u) (c.outside R u)) (List.Perm.refl _)

theorem vote_after (E : P84T.Exit A W Q fee) (c : Clearly d J Q F) (rk) {A' : FHG.Graph}
    (h : LocalCut d J Q rk G A' E.toCut.after.graph K)
    (s : z.Seen (P84A.base E.toCut.after.graph ℓ) i N) (m : MixT d J Q L I ℓ) :
    probe E.recut (E.toCut.inheritNames S) P H F (path d J E.toCut.after.graph i ℓ) =
      probe A S P H F (path d J G z.original z.whole) := by
  have t := (z.forward h z.mix z.generic z.valid).2
  refine same_test (by linarith [c.sized.lo]) fun R u => ?_
  obtain ⟨a,w⟩ := c.sized.fits A S u
  obtain ⟨b,x⟩ := c.sized.fits E.recut (E.toCut.inheritNames S) u
  exact read_same (path_outside t rk h z.mix (c.inner R u) (c.outside R u))
    (path_outside s rk h m (c.inner R u) (c.outside R u))
    (E.pass_caps (c.shield R u) w x a b)

/-- a nested flag is read inside the local window, for the same filling -/
theorem vote_inside {o : Offset} (c : Nested d J Q o F)
    (h : LocalCut d J Q actual G (Cut.localG A W) B K)
    (cov : ∀ R, Reads F R → A.Covers W (shiftT d J o R) ∧ Labels A W S (shiftT d J o R))
    (m : MixT d J Q L I ℓ) (f : P84A.Generic J Q G ℓ) (v : P84A.Ready d J Q G ℓ i j) :
    probe A S P H F (path d J G i ℓ) =
      (relocate (spaceT d o) (clockT J o) F).prob actual P H
        ⟨Q,z.bare,Cut.localG A W,pack I,false⟩ := by
  symm
  refine flag (by linarith [c.sized.lo]) fun R u => ?_
  obtain ⟨a,w⟩ := c.sized.fits A S u
  obtain ⟨b,x⟩ := cov R u
  have e : ℓ = lst (pack ℓ).2.1 (pack ℓ).2.2 := (unroll_pack ℓ).symm
  have k : I = lst (pack I).2.1 (pack I).2.2 := (unroll_pack I).symm
  have t := P84A.TemplateT.trial (o:=o) (R:=R) z h (u:=(pack I).2.1) (v:=(pack I).2.2)
    (ts:=(pack ℓ).2.1) (ev:=(pack ℓ).2.2) (i:=i)
    (by rw [← e,← k]; exact m) (by rw [← e]; exact f) (by rw [← e]; exact v)
    (c.inner R u) (c.nest R u)
  exact (w.pairs (k:=o) x a b).record t.1 t.2.1 t.2.2

/-- the local half-actions decide the vote. Caps of the wall do not act. -/
theorem vote_wall (F : FHG.Flag) (M : FHG.Graph) (I : List Ev) :
    F.prob actual P H ⟨Q,z.bare,M,pack I,false⟩ =
      F.prob actual P H ⟨Q,z.wall actual M,M,pack I,false⟩ := by
  have p : FHG.presG Q (z.wall actual M) M = FHG.presG Q z.bare M := by
    rw [← FH.T.presG_eq,← FH.T.presG_eq]
    exact z.pres actual M _
  have r : FHG.candRec actual ⟨Q,z.bare,M,pack I,false⟩ =
      FHG.candRec actual ⟨Q,z.wall actual M,M,pack I,false⟩ := by
    funext R
    simp only [FHG.candRec,FHG.MHist.word,FHG.MHist.pres,Bool.false_eq_true,if_false,p]
    rfl
  unfold FHG.Flag.prob
  rw [r]

#print axioms vote_before
#print axioms vote_after
#print axioms vote_inside
#print axioms vote_wall
end P84T
