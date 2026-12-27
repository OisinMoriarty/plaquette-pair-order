/-
The flux of a spatial cut is the signed sum through a normal section. Both sides see the same tangential feet.
-/
import FH.DT_TimePanel
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

def face (p upper : Bool) : Face :=
  if p then (if upper then .x1hi else .x1lo) else (if upper then .x2hi else .x2lo)
def perp (p : Bool) (x : Site) := if p then x.1 else x.2
def tan (p : Bool) (x : Site) := if p then x.2 else x.1
def beginAt (m j a : ℕ) (z : Site) (p : Bool) : Site :=
  if p then (z.1,z.2+start m j a) else (z.1+start m j a,z.2)
def passage (m : ℕ) (p : Bool) (x z : Site) :=
  ((perp p x + 1 : ℤ):ZMod m) = (perp p z:ZMod m)
def span (m j a : ℕ) (z : Site) (p : Bool) :=
  Set.Ico (xp m (tan p z) j a:ℝ) (xp m (tan p z) j (a+1))
def entry (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (j a b : ℕ) (p : Bool) (e : TE) : ℤ :=
  if passage m p (src e) y.1 ∧
      (liftZ m (tan p y.1) (tan p (src e)):ℝ) ∈ span m j a y.1 p ∧
      liftR m y.2 e.1 ∈ ivlt (cutBox m hm y) j b then Jm p e.2 else 0

theorem passage_iff (m : ℕ) [NeZero m] (p : Bool) (x z : Site) :
    passage m p x z ↔ lf m z (nbr x p) ≠ nbr (lf m z x) p := by
  have s (o x : ℤ) : ((x+1:ℤ):ZMod m) = (o:ZMod m) ↔
      liftZ m o (x+1) ≠ liftZ m o x + 1 := by
    have hm := NeZero.pos m
    have b := lfZ hm o (x+1)
    have c := lfZ hm o x
    rw [ZMod.intCast_eq_intCast_iff]
    constructor
    · intro t e
      have u := uniqZ hm ⟨b.1,b.2.1⟩ (show o ≤ o ∧ o < o + m by omega) (b.2.2.trans t)
      omega
    · intro n
      show (x+1) % (m:ℤ) = o % m
      rw [← b.2.2,(wrap hm n).2]
  cases p <;> simp [passage,perp,nbr,lf, -Int.cast_add] <;> exact s _ _

def sideAct (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (j a b : ℕ) (p upper : Bool)
    (e : TE) : ℤ :=
  sumDn ((cutActs m y e).filter fun v => decide (v.f = face p upper ∧
    v.foot ∈ (Tile.mk (face p upper) j a b).region (cutBox m hm y)))

theorem side_rule (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (j a b : ℕ) (p upper : Bool)
    (e : TE) (he : Mv m e.2) :
    sideAct m hm y j a b p upper e =
      if upper then -entry m hm y j a b p e else entry m hm y j a b p e := by
  haveI : NeZero m := ⟨hm.ne'⟩
  rcases e with ⟨t,e⟩
  obtain ⟨x,o,c,d,c',d',rfl,_,h⟩ := he
  have r := ord_cons h
  have src_eq : src (t,FreeEvent.move x o c d c' d') = x := rfl
  have E := passage_iff m o x y.1
  unfold lf at E
  by_cases ho : p = o
  swap
  · cases p <;> cases o <;> try contradiction
    all_goals cases upper <;> simp [sideAct,entry,cutActs,Jm,face,sumDn] <;> split_ifs <;> simp
  subst p
  unfold sideAct entry
  rw [src_eq]
  by_cases A : passage m o x y.1
  swap
  · have h1 := not_not.1 (mt E.mpr A)
    simp [cutActs,h1,A,sumDn]
  have h1 := E.mp A
  simp only [cutActs,h1,if_false,A,true_and]
  cases o <;> cases upper
  all_goals
    simp [face,Jm,Tile.region,nbr,span,tan,ivl1,ivl2,xp,cutBox,sumDn,List.filter_cons,Unit1.dn]
    split_ifs <;> simp <;> omega
end Net
end FH.DT
#print axioms FH.DT.Net.passage_iff
#print axioms FH.DT.Net.side_rule


