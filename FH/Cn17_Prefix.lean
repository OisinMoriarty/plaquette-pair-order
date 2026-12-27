/-
FH.Cn17_Prefix. Net count on a time window and arbitrary spatial subset along a valid run. Events at the right time are included.
-/
import FH.BP_Prefix
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
open FH.Fin
variable {R : Finset Site} {w v : Word} {l : List Timed} {us : List Unit1}

def siteDn (R : Finset Site) (u : Unit1) := if u.x ∈ R then u.dn else 0
def deltaDn (R : Finset Site) (a : Timed) := (a.us.map (siteDn R)).sum
def cutDn (B : Box) (a : Timed) :=
  if B.t0 < a.t ∧ a.t ≤ B.t1 then deltaDn B.sites a else 0

theorem deltaDn_one {u : Unit1} (h : u.app w = some v) (R : Finset Site) :
    count R v = count R w + siteDn R u := by
  unfold siteDn
  split
  · rename_i hm; exact (app_count h hm).1
  rename_i hm
  unfold Unit1.app at h
  split at h
  · obtain rfl := Option.some.inj h
    rw [add_zero]
    unfold count
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (show x ≠ u.x by intro e; exact hm (e ▸ hx))]
  contradiction

theorem deltaDns (h : runUnits us w = some v) (R : Finset Site) :
    count R v = count R w + (us.map (siteDn R)).sum := by
  induction us generalizing w with
  | nil => simp [runUnits] at h; simp [h]
  | cons u us ih =>
    rw [runUnits,Option.bind_eq_some_iff] at h
    obtain ⟨z,hz,r⟩ := h
    rw [ih r,deltaDn_one hz,List.map_cons,List.sum_cons,add_assoc]

theorem apply_list (h : run l w = some v) (R : Finset Site) :
    count R v = count R w + (l.map (deltaDn R)).sum := by
  induction l generalizing w with
  | nil => simp [run] at h; simp [h]
  | cons a l ih =>
    rw [run,Option.bind_eq_some_iff] at h
    obtain ⟨z,hz,r⟩ := h
    rw [ih r,deltaDns hz,List.map_cons,List.sum_cons,add_assoc]
    rfl

theorem prefix_dn (ord : l.Pairwise (fun a b => a.t ≤ b.t)) (h : run l w = some v)
    (t : ℝ) (R : Finset Site) :
    count R (wordAt w l t) =
      count R w + ((l.filter (fun a => decide (a.t ≤ t))).map (deltaDn R)).sum := by
  have fl := ord.filter (fun a => decide (a.t ≤ t))
  have fix : chron (l.filter (fun a => decide (a.t ≤ t))) = l.filter (fun a => decide (a.t ≤ t)) :=
    List.mergeSort_of_sorted (fl.imp fun h => by simpa using h)
  rw [sorted_split t l ord,run_append,Option.bind_eq_some_iff] at h
  obtain ⟨z,r,_⟩ := h
  rw [wordAt,fix,r,Option.getD_some]
  exact apply_list r R

theorem difference (B : Box) (l : List Timed) :
    ((l.filter (fun a => decide (a.t ≤ B.t1))).map (deltaDn B.sites)).sum -
    ((l.filter (fun a => decide (a.t ≤ B.t0))).map (deltaDn B.sites)).sum =
    (l.map (cutDn B)).sum := by
  have t : B.t0 ≤ B.t1 := by unfold Box.t1; linarith [B.hlen]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    by_cases m : a.t ≤ B.t0
    · simp [m,m.trans t, cutDn,not_lt.mpr m]
    by_cases r : a.t ≤ B.t1
    · simp [r,m,cutDn,lt_of_not_ge m,add_sub_assoc]
    simp [r,m,cutDn]

theorem track_dn (B : Box) (h : run (chron l) w = some v) :
    count B.sites (wordAt w (chron l) B.t1) - count B.sites (wordAt w (chron l) B.t0) =
    (l.map (cutDn B)).sum := by
  rw [prefix_dn (chron_sorted _) h,prefix_dn (chron_sorted _) h,
    add_sub_add_left_eq_sub,difference]
  exact ((chron_perm l).map _).sum_eq

#print axioms track_dn
end FH.E17
