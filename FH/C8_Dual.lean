/-
Opposite actions at a shared wall. The outer letter is read from the actual crossing move. Opposite histories have opposite signed counts, even when truncated at an arbitrary time.
-/
import FH.C8_Walls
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
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}

def Dual (x y : Action) : Prop :=
  x.t = y.t ∧ x.f = y.f.opp ∧ x.foot = y.foot ∧ x.u.dn = - y.u.dn ∧ x.u.dpar = - y.u.dpar

def outer (d : CoreDatum) (ts : Fin d.n → ℝ) : Record :=
  ⟨d.whi,d.wlo,List.ofFn fun i => elm (ts i) (d.out i) (d.f i).opp⟩

theorem conserve : ∀ a b a' b' : Letter, ordMove a b a' b' = true →
    b'.n - b.n = -(a'.n - a.n) ∧ b'.par - b.par = -(a'.par - a.par) := by decide

theorem Crossing.dual {x y : Unit1} (h : Crossing Qc x y f) (t : ℝ) :
    Dual (elm t y f.opp) (elm t x f) := by
  have hw := conserve _ _ _ _ h.mov
  refine ⟨rfl,rfl,?_,hw⟩
  have p := h.pos
  cases f <;> simp only at p <;> first | contradiction | simp [elm,faceFoot,Face.opp,← p,nbr]

theorem Hops.dual (h : Hops Qc d) (ts : Fin d.n → ℝ) :
    List.Forall₂ Dual (outer d ts).acts (d.rcd ts).acts := by
  change List.Forall₂ Dual (List.ofFn _) (List.ofFn _)
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  induction List.finRange d.n with
  | nil => exact .nil
  | cons i l ih => exact .cons ((h i).dual _) ih

namespace Dual
theorem filter {p q : Action → Bool} (h : List.Forall₂ Dual L L')
    (he : ∀ x y, Dual x y → (p x = true ↔ q y = true)) :
    List.Forall₂ Dual (L.filter p) (L'.filter q) := by
  induction h with
  | nil => exact .nil
  | @cons x y l l' hh _ ih =>
    simp only [List.filter_cons,he x y hh]
    split
    · exact .cons hh ih
    · exact ih

theorem clock (h : List.Forall₂ Dual L L') : L.map (·.t) = L'.map (·.t) := by
  induction h with
  | nil => rfl
  | cons hh _ ih => simp only [List.map_cons,hh.1,ih]

theorem sum (h : List.Forall₂ Dual L L') : sumDn L = -sumDn L' := by
  unfold sumDn
  induction h with
  | nil => simp
  | cons hh _ ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,hh.2.2.2.1,ih,neg_add]

theorem trunc (h : List.Forall₂ Dual L L') (p : ℝ → Bool) :
    sumDn (L.filter fun b => p b.t) = -sumDn (L'.filter fun b => p b.t) :=
  sum (filter h fun _ _ e => by rw [e.1])

theorem tile (h : List.Forall₂ Dual w.acts r.acts)
    (ht : T.region W = (flip T).region V) :
    List.Forall₂ Dual (onTile W w T) (onTile V r (flip T)) := by
  refine filter h fun x y e => ?_
  rw [decide_eq_true_eq,decide_eq_true_eq,e.2.1,e.2.2.1,ht]
  simp [flip,show y.f.opp = T.f ↔ y.f = T.f.opp from
    ⟨fun h => by simpa using congrArg Face.opp h,fun h => by rw [h,opp_invol]⟩]

end Dual
end FH.C8
#print axioms FH.C8.Dual.tile
