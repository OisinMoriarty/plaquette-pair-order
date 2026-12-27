/-
Iteration on the original (unrestricted) potentials, evaluated at
retained histories. No hypothesis on the new stage's C.12 bound.
-/
import FH.Clip_NP_Lens_Run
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

theorem produce (hU : Smooth (d:=d) (J:=J) (P:=P) (hor:=hor) U) :
    Smooth (d:=d) (J:=J) (P:=P) (hor:=hor) (Vpot U F Rj (2^j) j) := by
  rintro ⟨i,hi⟩ Y a b hc H W
  have e := f.fit i hi
  have sub : (Co).B (F.lab i).anchor (3*Rj) ⊆ (Co).B (F.lab i).anchor (4*Rj) :=
    f.md.bgeo.mono _ _ _ (by linarith [f.pos])
  exact run (L:=F.lab i) f hU e hc (H.mono sub) W

theorem add {V : Pot (model g d J P hor)}
    (u : Smooth (d:=d) (J:=J) (P:=P) (hor:=hor) U)
    (v : Smooth (d:=d) (J:=J) (P:=P) (hor:=hor) V) :
    Smooth (d:=d) (J:=J) (P:=P) (hor:=hor) (U.add V) := by
  rintro (i|i)
  · exact u i
  · exact v i

open FH.R6.CN (Data)
variable {s : Data} {k : ℕ}

theorem increment (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i ≤ k, General.Good s i)
    (u : Smooth (d:=d) (J:=J) (P:=s.P) (hor:=hor) (pot0 s d J hor k)) :
    Smooth (d:=d) (J:=J) (P:=s.P) (hor:=hor)
      (Part.pot (chosen s.g d J) (Inset.V s d J hor k)) := by
  unfold Inset.V
  rw [← (cover s.g d J s.P hor).V]
  exact produce (basis hv hp hor prev) u

theorem all_stages (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i < k, General.Good s i) :
    Smooth (d:=d) (J:=J) (P:=s.P) (hor:=hor) (pot0 s d J hor k) := by
  induction k with
  | zero => exact fun i => i.elim
  | succ k ih =>
    have hk := hp.lower hv (Nat.le_succ k)
    have h := ih hk (fun i hi => prev i (by omega))
    have v := increment hv hk hor (fun i hi => prev i (by omega)) h
    change Smooth (d:=d) (J:=J) (P:=s.P) (hor:=hor)
      (Part.pot (chosen s.g d J) ((s.S d J hor k).1.add (Inset.V s d J hor k)))
    rw [Inset.pot_add]
    exact add h v

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.all_stages
