/-
FH.Cn17_Halves. The sum over halves equals the free contribution when all events are moves.
-/
import FH.Cn17_Prefix
import FH.BP_Halves
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
open FH.Fin
variable {Q R : Box} {fl : FreeList} {ev : FreeEvent} {t : ℝ}

theorem half_dn (hv : ev.ok Q.sites) (nop : ev.isPin = false) (ht : t ≠ R.t1) :
    cutDn R (event t ev) = ((oneHalf R t ev).map fun a => a.u.dn).sum := by
  have p := (free_units ev hv).1
  have it : (R.t0 < t ∧ t ≤ R.t1) ↔ (R.t0 < t ∧ t < R.t1) := by
    rw [lt_iff_le_and_ne (a:=t) (b:=R.t1)]
    simp [ht]
  cases ev with
  | pin x a a' => simp [FreeEvent.isPin] at nop
  | move x hor a b a' b' =>
    simp only [pinSign,FreeEvent.units,unitsDn,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero] at p
    simp only [cutDn,event,it,oneHalf,deltaDn,FreeEvent.units]
    by_cases m : R.t0 < t ∧ t < R.t1
    · by_cases x1 : x ∈ R.sites <;> by_cases x2 : nbr x hor ∈ R.sites <;>
        simp [siteDn,m,x1,x2,p]
    simp [m]

theorem all_halves_dn (hv : ∀ i, (fl.2.2 i).ok Q.sites) (nop : ∀ i, (fl.2.2 i).isPin = false)
    (ht : ∀ i, fl.2.1 i ≠ R.t1) :
    ((List.ofFn fun i => event (fl.2.1 i) (fl.2.2 i)).map (cutDn R)).sum =
      ((halves R fl).map fun a => a.u.dn).sum := by
  rw [List.ofFn_eq_map,halves_eq]
  induction (List.finRange fl.1) with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,half_dn (hv i) (nop i) (ht i),List.flatMap_cons,
      List.map_append,List.sum_append,ih]

#print axioms all_halves_dn
end FH.E17
