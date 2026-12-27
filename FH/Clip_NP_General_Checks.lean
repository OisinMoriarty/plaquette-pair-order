/-
Exterior restriction for the actual data of the paired application.
This uses the original stage potential at every order. It does not
deduce the original pointwise C12Bridge for excluded exteriors.
-/
import FH.Clip_NP_General_Prior
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.General
open FH.RiskH.General
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

open FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part
open FH.RiskH.Bridge (C13At)
variable {s : Data} {k : ℕ}

def Test (s : Data) (k : ℕ) : Prop :=
  ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), s.Period k d J →
    C12On (s.M d J hor) (good s.g) (Spn (s.initial d J hor)) s.g (s.R k) (s.S d J hor k).1
      s.c.r₀ s.c.K s.c.Ccl s.c.ccl

def Lower (s : Data) (k : ℕ) : Prop :=
  ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), s.Period k d J →
    C13At s.g (s.R k) (s.A + 1) (s.S d J hor k).1

theorem apply_test (a : Test s k) (b : Lower s k) : Good s k :=
  fun d J _ _ hor hp => (cover s.g d J s.P hor).lc (a d J hor hp) (b d J hor hp)

theorem paired (hv : s.Valid) (hp : s.Period k d J) (hor weak : Bool)
    (a : ∀ i < k, Test s i) (b : ∀ i < k, Lower s i) : Prior s k d J hor weak :=
  prior hv hp hor weak fun i hi => apply_test (a i hi) (b i hi)

end FH.RiskH.NP.General
#print axioms FH.RiskH.NP.General.paired
#print axioms FH.RiskH.NP.General.cut
#print axioms FH.RiskH.NP.Part.Cover.zrep
#print axioms FH.RiskH.NP.Part.Cover.stage
#print axioms FH.RiskH.General.simple_iff
