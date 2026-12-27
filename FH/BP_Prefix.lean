/-
FH.BP_Prefix. Parity on an arbitrary spatial subset along the actual time-ordered path. Ties use the order of the given list.
-/
import FH.BP_Reduction
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.Fin
variable {R : Finset Site} {w v : Word} {l : List Timed} {us : List Unit1}

def parStep (R : Finset Site) (u : Unit1) := if u.x ∈ R then u.dpar else 0
def step (R : Finset Site) (a : Timed) := (a.us.map (parStep R)).sum
def slice (B : Box) (a : Timed) :=
  if B.t0 < a.t ∧ a.t ≤ B.t1 then step B.sites a else 0

theorem step_one {u : Unit1} (h : u.app w = some v) (R : Finset Site) :
    parity R v = parity R w + parStep R u := by
  unfold parStep
  split
  · rename_i hm; exact (app_count h hm).2
  rename_i hm
  unfold Unit1.app at h
  split at h
  · obtain rfl := Option.some.inj h
    rw [add_zero]
    unfold parity
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (show x ≠ u.x by intro e; exact hm (e ▸ hx))]
  contradiction

theorem steps (h : runUnits us w = some v) (R : Finset Site) :
    parity R v = parity R w + (us.map (parStep R)).sum := by
  induction us generalizing w with
  | nil => simp [runUnits] at h; simp [h]
  | cons u us ih =>
    rw [runUnits,Option.bind_eq_some_iff] at h
    obtain ⟨z,hz,r⟩ := h
    rw [ih r,step_one hz,List.map_cons,List.sum_cons,add_assoc]

theorem apply_list (h : run l w = some v) (R : Finset Site) :
    parity R v = parity R w + (l.map (step R)).sum := by
  induction l generalizing w with
  | nil => simp [run] at h; simp [h]
  | cons a l ih =>
    rw [run,Option.bind_eq_some_iff] at h
    obtain ⟨z,hz,r⟩ := h
    rw [ih r,steps hz,List.map_cons,List.sum_cons,add_assoc]
    rfl

theorem prefix_par (ord : l.Pairwise (fun a b => a.t ≤ b.t)) (h : run l w = some v)
    (t : ℝ) (R : Finset Site) :
    parity R (wordAt w l t) =
      parity R w + ((l.filter (fun a => decide (a.t ≤ t))).map (step R)).sum := by
  have fl := ord.filter (fun a => decide (a.t ≤ t))
  have fix : chron (l.filter (fun a => decide (a.t ≤ t))) = l.filter (fun a => decide (a.t ≤ t)) :=
    List.mergeSort_of_sorted (fl.imp fun h => by simpa using h)
  rw [sorted_split t l ord,run_append,Option.bind_eq_some_iff] at h
  obtain ⟨z,r,_⟩ := h
  rw [wordAt,fix,r,Option.getD_some]
  exact apply_list r R

theorem difference (B : Box) (l : List Timed) :
    ((l.filter (fun a => decide (a.t ≤ B.t1))).map (step B.sites)).sum -
    ((l.filter (fun a => decide (a.t ≤ B.t0))).map (step B.sites)).sum =
    (l.map (slice B)).sum := by
  have t : B.t0 ≤ B.t1 := by unfold Box.t1; linarith [B.hlen]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    by_cases m : a.t ≤ B.t0
    · simp [m,m.trans t, slice,not_lt.mpr m]
    by_cases r : a.t ≤ B.t1
    · simp [r,m,slice,lt_of_not_ge m,add_sub_assoc]
    simp [r,m,slice]

theorem track (B : Box) (h : run (chron l) w = some v) :
    parity B.sites (wordAt w (chron l) B.t1) - parity B.sites (wordAt w (chron l) B.t0) =
    (l.map (slice B)).sum := by
  rw [prefix_par (chron_sorted _) h,prefix_par (chron_sorted _) h,
    add_sub_add_left_eq_sub,difference]
  exact ((chron_perm l).map _).sum_eq

#print axioms track
end FH.BP
