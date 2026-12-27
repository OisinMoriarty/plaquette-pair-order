/-
FH.BP_Halves. Half-actions of the free history, indexed by the actual (time-ordered) events. Their parity is exactly the free contribution on the subbox.
-/
import FH.BP_Prefix
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.Fin Classical
variable {Q R : Box} {fl : FreeList} {ev : FreeEvent} {t : ℝ}

def oneHalf (Q' : Box) (t : ℝ) (ev : FreeEvent) : List Action :=
    match ev with
    | .move x h a b a' b' =>
      if Q'.t0 < t ∧ t < Q'.t1 then
        if x ∈ Q'.sites ∧ nbr x h ∉ Q'.sites then
          let f := if h then Face.x1hi else Face.x2hi
          [⟨t, ⟨x, a, a'⟩, f, faceFoot f x t, .half⟩]
        else if x ∉ Q'.sites ∧ nbr x h ∈ Q'.sites then
          let f := if h then Face.x1lo else Face.x2lo
          [⟨t, ⟨nbr x h, b, b'⟩, f, faceFoot f (nbr x h) t, .half⟩]
        else []
      else []
    | .pin .. => []


def event (t : ℝ) (ev : FreeEvent) : Timed := ⟨t,ev.units,ev.isPin⟩

def walk (R : Box) : FreeEvent → Prop
  | .pin .. => False
  | .move x h .. => ¬(x ∈ R.sites ↔ nbr x h ∈ R.sites)

def hit (R : Box) (t : ℝ) (ev : FreeEvent) : Prop := (R.t0 < t ∧ t < R.t1) ∧ walk R ev

def marks (R : Box) (fl : FreeList) : List (Fin fl.1) :=
  (List.finRange fl.1).filter fun i => decide (hit R (fl.2.1 i) (fl.2.2 i))

theorem halves_eq (R : Box) (fl : FreeList) : halves R fl =
    (List.finRange fl.1).flatMap fun i => oneHalf R (fl.2.1 i) (fl.2.2 i) := rfl

theorem half_times (R : Box) (t : ℝ) (ev : FreeEvent) :
    (oneHalf R t ev).map (·.t) = if hit R t ev then [t] else [] := by
  cases ev with
  | pin => simp [oneHalf,hit,walk]
  | move x hor a b a' b' =>
    by_cases h : R.t0 < t ∧ t < R.t1
    · by_cases x1 : x ∈ R.sites <;> by_cases x2 : nbr x hor ∈ R.sites <;>
        simp [oneHalf,hit,walk,h,x1,x2]
    simp [oneHalf,hit,h]

theorem all_half_times (R : Box) (fl : FreeList) :
    (halves R fl).map (·.t) = (marks R fl).map (fl.2.1) := by
  rw [halves_eq,marks]
  induction (List.finRange fl.1) with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,half_times,ih]
    by_cases k : hit R (fl.2.1 i) (fl.2.2 i) <;> simp [k]

theorem mem_marks {i : Fin fl.1} : i ∈ marks R fl ↔ hit R (fl.2.1 i) (fl.2.2 i) := by
  simp [marks]

theorem marks_distinct (R : Box) (fl : FreeList) : (marks R fl).Nodup :=
  (List.nodup_finRange _).filter _

theorem half_par (hv : ev.ok Q.sites) (ht : t ≠ R.t1) :
    slice R (event t ev) = ((oneHalf R t ev).map fun a => a.u.dpar).sum := by
  have p := (free_units ev hv).2.1
  have it : (R.t0 < t ∧ t ≤ R.t1) ↔ (R.t0 < t ∧ t < R.t1) := by
    rw [lt_iff_le_and_ne (a:=t) (b:=R.t1)]
    simp [ht]
  cases ev with
  | pin x a a' =>
    simp only [FreeEvent.units,unitsPar,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero] at p
    simp [slice,event,step,oneHalf,FreeEvent.units,parStep,p]
  | move x hor a b a' b' =>
    simp only [FreeEvent.units,unitsPar,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero] at p
    simp only [slice,event,it,oneHalf,step,FreeEvent.units]
    by_cases m : R.t0 < t ∧ t < R.t1
    · by_cases x1 : x ∈ R.sites <;> by_cases x2 : nbr x hor ∈ R.sites <;>
        simp [parStep,m,x1,x2,p]
    simp [m]

theorem all_halves_par (hv : ∀ i, (fl.2.2 i).ok Q.sites) (ht : ∀ i, fl.2.1 i ≠ R.t1) :
    ((List.ofFn fun i => event (fl.2.1 i) (fl.2.2 i)).map (slice R)).sum =
      ((halves R fl).map fun a => a.u.dpar).sum := by
  rw [List.ofFn_eq_map,halves_eq]
  induction (List.finRange fl.1) with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,half_par (hv i) (ht i),List.flatMap_cons,
      List.map_append,List.sum_append,ih]

#print axioms all_halves_par
#print axioms all_half_times
end FH.BP
