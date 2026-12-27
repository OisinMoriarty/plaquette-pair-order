/-
INPUT, owned by the TT_ files. Definition only: the exact form in which the
(C12) group needs translation covariance of the torus stage potentials.

NeedAt: let X be a small support in ANY place of the plane, h a planar
history whose standard translate has a torus witness, and w any closed torus
history that matches h weakly on X, read modulo both periods. Then the prefix
term at (X,h) is the sum of w over the fibre of the projected support, at the
actual place. Both seams may be crossed. Edge.fibre (Clip_Show) proves the
special case where X already is at its standard place, i.e. everything except
the translation. The shift involved, (sA d X, sT J X), is even in space and
integral in time.

LookAt compares only free events with both ends in X: a move with one end in
X may be present in w while h shows a prescribed unit there. Prescribed units
of w are not compared (the potentials do not read them, Edge.val).
-/
import FH.Clip_Show
import FH.CY_HTurn
open MeasureTheory FH.C FH.PA FH.PB
noncomputable section
namespace FH.RiskH.Clip
open FH.R6 Classical
open FH.R6.CN (Data)
open FH.CY.GT (Tiny projection)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

/-- weak matching on X at its actual place, modulo the two periods -/
def LookAt (X : Finset Cell) (h : History) (ω : HB d J) : Prop :=
  ∀ z ∈ X, ∀ t ∈ cellTime z.2,
    vl ω.1 (tp d z.1) (md J t) = wordAt h.w h.acts t z.1 ∧
    ∀ e : EvT d, (∃ u ∈ uo (.inl e : Ac d), u.1 = tp d z.1) →
      (∀ u ∈ uo (.inl e : Ac d), ∃ x, (x,⌊t⌋) ∈ X ∧ tp d x = u.1) →
      ((md J t,.inl e) ∈ acs ω.1 ↔ isEv X h t e)

/-- INPUT -/
def NeedAt (s : Data) (k d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) : Prop :=
  ∀ (X : Finset Cell) (h : History) (ω : HB d J), Tiny d J X → fits d J X →
    ¬ (s.g = 0 ∧ pinIn X h) →
    (∃ ν : HB d J, Shw (shiftCells (sA d X) (sT J X) X)
      (h.shift (sA d X) (sT J X)) ν) →
    PA.cls J ω.1 → LookAt X h ω →
    s.Φ k X h [] = ∑' i : (s.S d J hor k).1.ι,
      if hul (d:=d) (J:=J) ((s.S d J hor k).1.sup i) = projection d J X then
        ((s.S d J hor k).1.val i ω ∅ 0).re else 0

/-- INPUT. No (LC) hypothesis on earlier stages: the (C12) route restricted at
rate zero does not have the old General.Good there. The transport by charts in
CY_HTurn.energy_at uses none either. If one is unavoidable, use only the
restricted FH.RiskH.NP.General.Good (files Clip_NP*), never General.Good. -/
def NeedShift (s : Data) : Prop :=
  ∀ (k d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), s.Valid → s.Period k d J →
    NeedAt s k d J hor

end FH.RiskH.Clip
