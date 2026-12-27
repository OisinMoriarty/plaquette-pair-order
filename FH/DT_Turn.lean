/-
Reflection of free and prescribed actions about a plane j/2. The mirrored move retains the canonical bond orientation.
-/
import FH.DT_UnitReverse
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

namespace Mirror
open Classical FH.F4 FH.BR Transfer Temporal
variable {Q B : Box} {P : Params} {Φ : FHG.MPot} {ε : ℝ} {X : Finset Cell}
variable {s t r : ℝ} {j : ℤ} {a : Site} {h h' : History} {L : List Ev} {l π : List Timed} {w v : Word}


def act (j : ℤ) (q : Timed) : Timed := ⟨-q.t+j,q.us.map Unit1.flip,q.pin⟩
def rev : FreeEvent → FreeEvent
  | .move x b a c d f => .move x b d f a c
  | .pin x a b => .pin x b a

def atJ (j : ℤ) (x : Ev) : Ev := (-x.1+j,rev x.2)
def turn (j : ℤ) (L : List Ev) := (L.map (atJ j)).reverse
def back (j : ℤ) (l : List Timed) := (l.map (act j)).reverse

theorem double (e : FreeEvent) : rev (rev e) = e := by cases e <;> rfl
theorem tm_act (j : ℤ) (q : Ev) : FH.HX.Cu.tmE (atJ j q) = act j (FH.HX.Cu.tmE q) := by
  rcases q with ⟨t,e⟩
  cases e <;> rfl

theorem valid_turn {R : Finset Site} (p : Valid R L) (j : ℤ) : Valid R (turn j L) := by
  intro e he
  obtain ⟨⟨t,q⟩,hq,rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
  have h := p _ hq
  change (rev q).ok R
  change q.ok R at h
  cases q with
  | move x b a c d f => exact ⟨h.1,h.2.1,(ordMove_symm a c d f).symm.trans h.2.2⟩
  | pin x a b =>
    refine ⟨h.1,?_⟩
    have z := h.2
    cases a <;> cases b <;> simp_all [pinMove]

theorem factor_turn (P : Params) (L : List Ev) (j : ℤ) : factor P (turn j L) = factor P L := by
  unfold factor turn
  rw [List.map_reverse,List.prod_reverse,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun ⟨t,e⟩ _ => by
    cases e <;> simp [ampL,atJ,rev,amplitude,mvE])

theorem back_strict (q : l.Pairwise fun x y => x.t < y.t) (j : ℤ) :
    (back j l).Pairwise fun x y => x.t < y.t := by
  rw [back,List.pairwise_reverse,List.pairwise_map]
  exact q.imp (fun h => add_lt_add_right (neg_lt_neg h) (j:ℝ))

theorem turn_strict (q : Srt L) (j : ℤ) : Srt (turn j L) := by
  unfold FH.HX.Cu.Srt turn
  rw [List.pairwise_reverse,List.pairwise_map]
  exact q.imp (fun h => add_lt_add_right (neg_lt_neg h) (j:ℝ))

theorem turn_order (n : (order π L).Pairwise fun x y => x.t < y.t) (j : ℤ) :
    order (π.map (act j)) (turn j L) = back j (order π L) := by
  refine FH.R3.chron_eq ?_ (back_strict n j)
  have e : ((π ++ L.map FH.HX.Cu.tmE).map (act j)) =
      π.map (act j) ++ (L.map (atJ j)).map FH.HX.Cu.tmE := by
    rw [List.map_append,List.map_map,List.map_map]
    exact congrArg (π.map (act j) ++ ·) (List.map_congr_left fun y _ => (tm_act j y).symm)
  refine (List.reverse_perm _).trans (((chron_perm _).map (act j)).trans ?_)
  rw [e]
  exact List.Perm.append (List.Perm.refl _) ((List.reverse_perm _).symm.map _)

theorem back_thin (h : Thin l) (j : ℤ) : Thin (back j l) := by
  intro q hq x
  obtain ⟨a,ha,rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hq)
  simp only [act,List.filter_map,Function.comp_def,Unit1.flip]
  rw [← List.map_reverse,h _ ha]

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.turn_order
#print axioms FH.DT.Mirror.valid_turn

