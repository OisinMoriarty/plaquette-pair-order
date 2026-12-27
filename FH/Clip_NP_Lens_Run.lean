/-
Realization of the relay hypotheses on the retained model. The argument
uses the chosen general position property only, with no legality
assumption on any stored exterior action or on the limit history.
-/
import FH.Clip_NP_Lens_Init
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool} {g : ℝ}
  {a : Ret g d J} {b : ℕ → Ret g d J} {Y : ℕ → Set ℝ}
  {X : Finset (RC d J)} {G : Finset (MkB d J)} {n : ℕ}
local notation "Co" => model g d J P hor
local notation "Ag" => Part.agrees (pmC d J P hor) (chosen g d J) agB

variable {U : Pot (model g d J P hor)} {F : Fam (model g d J P hor) g} {j : ℕ} {L : Label (model g d J P hor) g} {q : Tr (model g d J P hor) n}
  (f : Basis (M:=(model g d J P hor)) (Part.agrees (pmC d J P hor) (chosen g d J) agB) j U F)
local notation "Rj" => f.c.Rj f.R₀ j
local notation "B3" => PM.B (model g d J P hor) L.anchor (3*Rj)

set_option maxRecDepth 2000
theorem access (hU : Smooth (d:=d) (J:=J) (P:=P) (hor:=hor) U) (e : f.Fit L) (hc : (Tail Y)ᶜ.Countable)
    (H : Approx B3 Y a b) (h : TCl (M:=Co) (n:=n) L.anchor Rj q)
    (hl : ∀ l, Clear J (q.2 l).1 (Tail Y)) (i : Fin n) (G : Finset (MkB d J)) :
    Relay f L q i G a b (Refine (q.2 i).1 B3 Y) := by
  have hs (l : Fin n) := f.sub (h l)
  refine ⟨h,?_,?_,?_,?_,?_,?_⟩
  · exact ((later (hl i)).and H).mono fun m hm => admission P g hm.1 (hs i) hm.2 G
  · exact mass (P:=P) (g:=g) (hor:=hor) (V:=q.2 i) G (hl i) (hs i) H
  · intro W hW Z hz C hC conv
    haveI : IsFiniteMeasure (cond P g (q.2 i).1 W G a) :=
      f.md.mx.kfin (q.2 i) W (extAt q i G a)
    exact change P g (cb_len (q.2 i)) (hl i) hW (hs i) H G Z hz hC conv
  · intro w v p k hk W
    unfold Refine at p
    have p' : Approx B3 Y w v := Filter.Eventually.mono p fun _ t => t.2
    exact hU k Y w v hc (p'.mono (f.near (h i) k hk)) W
  · intro w v p
    unfold Refine at p
    exact Filter.Eventually.mono p fun m hm =>
      hm.1.read (fun z hz => f.positive (h i) (e.S hz))
  · intro w v p W
    unfold Refine at p
    have p' : Approx B3 Y w v := Filter.Eventually.mono p fun _ t => t.2
    exact flags (P:=P) (g:=g) (hor:=hor) (q:=q) hl hs p' W

theorem both {B : PM} {x : B.Pt} {R : ℝ} {n : ℕ} (W : Tr B n → Prop)
    (u : ∀ᵐ q ∂B.trLaw x R n, TCl x R q) (v : ∀ᵐ q ∂B.trLaw x R n, W q) :
    ∀ᵐ q ∂B.trLaw x R n, TCl x R q ∧ W q := u.and v

theorem run (hU : Smooth (d:=d) (J:=J) (P:=P) (hor:=hor) U) (e : f.Fit L) (hc : (Tail Y)ᶜ.Countable)
    (H : Approx B3 Y a b) (G : Finset (MkB d J)) :
    Tendsto (fun m => FH.C.GA U L Rj 0 (b m) G) atTop (𝓝 (FH.C.GA U L Rj 0 a G)) := by
  apply f.output e
  have ht := (f.trials L.anchor ((Co).nT g Rj)).2
  have hk := trial_clear (g:=g) (d:=d) (J:=J) P hor hc L.anchor Rj ((Co).nT g Rj)
    f.bigR f.st.per
  have hp := both (B:=Co) (x:=L.anchor) (R:=Rj) (n:=PM.nT Co g Rj)
    (fun q => ∀ l, Clear J (q.2 l).1 (Tail Y)) ht hk
  refine Filter.Eventually.mono hp ?_
  intro q hq i
  exact ⟨Refine (q.2 i).1 B3 Y,access (L:=L) (q:=q) (P:=P) (hor:=hor) (d:=d) (J:=J) f hU e hc H hq.1 hq.2 i G⟩

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.run
