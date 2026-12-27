/-
Reflecting a bond reverses its two units. If each site occurs at most once per action, this leaves the path and every per-site projection unchanged.
-/
import FH.DT_StartLoss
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

def opposite (q : Timed) : Timed := ⟨q.t,q.us.reverse,q.pin⟩

theorem step_order {q : Timed} (n : ∀ x, (q.us.filter fun u => decide (u.x = x)).reverse =
    q.us.filter fun u => decide (u.x = x)) (w : Word) :
    runUnits (opposite q).us w = runUnits q.us w := by
  refine Option.ext fun v => ?_
  rw [R4.runUnits_iff q.t q.pin,R4.runUnits_iff q.t q.pin q.us]
  simp only [R4.UV,opposite,List.filter_reverse,n]

theorem opposite_run (n : Thin l) (w : Word) : run (l.map opposite) w = run l w := by
  induction l generalizing w with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons,run,run,step_order (n q List.mem_cons_self)]
    congr 1
    funext u
    exact ih (fun a ha => n a (List.mem_cons_of_mem _ ha)) u

theorem opposite_word (n : Thin l) (w : Word) (t : ℝ) :
    wordAt w (l.map opposite) t = wordAt w l t := by
  unfold wordAt
  rw [List.filter_map,chron_map (φ:=opposite) (fun _ => rfl),opposite_run]
  · rfl
  · intro q hq
    exact n q (List.mem_filter.1 ((chron_perm _).mem_iff.1 hq)).1

theorem opposite_agree (n : Thin l) (w : Word) (X : Finset Cell) :
    AgreeOn X ⟨w,l.map opposite⟩ ⟨w,l⟩ := by
  intro z hz
  refine ⟨fun t _ => congrFun (opposite_word n w t) _,?_⟩
  have e : ((l.map opposite).filter fun a =>
      a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1) =
      (l.filter fun a => a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1).map opposite := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun a _ => by simp [opposite]
  dsimp only
  rw [e,List.map_map]
  refine List.map_congr_left fun q hq => ?_
  simp [opposite,n q (List.mem_filter.1 hq).1]

theorem thin_order (p : Thin π) (L : List Ev) : Thin (order π L) := by
  intro q hq x
  rcases List.mem_append.1 ((chron_perm _).mem_iff.1 hq) with u|u
  · exact p q u x
  obtain ⟨⟨s,e⟩,_,rfl⟩ := List.mem_map.1 u
  cases e with
  | move z b c d a f =>
    have h : nbr z b ≠ z := by cases b <;> simp [nbr,Prod.ext_iff]
    by_cases hz : z = x
    · subst x; simp [FH.HX.Cu.tmE, FreeEvent.units,h]
    · by_cases k : nbr z b = x <;> simp [FH.HX.Cu.tmE,FreeEvent.units,hz,k]
  | pin z a c =>
    by_cases hz : z = x <;> simp [FH.HX.Cu.tmE,FreeEvent.units,hz]

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.opposite_agree
#print axioms FH.DT.Mirror.thin_order

