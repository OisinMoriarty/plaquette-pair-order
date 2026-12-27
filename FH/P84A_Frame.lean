/-
Open one period immediately after a chosen real face. Keep all original zero-time events and allow ties at distinct sites.
-/
import FH.P84A_Place
import FH.DT_Occ
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {a b c t s u : ℝ}
  {k m : ℤ} {p q : Timed}

open FH.DT

def epoch (J : ℕ) (a : ℝ) := (⌊a / J⌋:ℝ) * J

def cycleTime (J : ℕ) (a s : ℝ) := rr J (reduceTime J a) s + epoch J a

theorem epoch_eq (J : ℕ) (a : ℝ) : a = reduceTime J a + epoch J a := by
  unfold reduceTime epoch
  ring

theorem cycleTime_fits (hJ : 0 < J) (a : ℝ) (p : 0 ≤ s ∧ s < J) :
    a < cycleTime J a s ∧ cycleTime J a s ≤ a+J := by
  have r := reduceTime_rng hJ a
  have e := epoch_eq J a
  unfold cycleTime rr
  split <;> constructor <;> linarith

theorem cycleTime_reduce (hJ : 0 < J) (a s : ℝ) :
    reduceTime J (cycleTime J a s) = reduceTime J s := by
  unfold cycleTime epoch
  rw [reduceTime_add hJ]
  unfold rr
  split
  · rfl
  · simpa using reduceTime_add hJ s 1

theorem reduceTime_inj (hJ : 0 < J) (p : a < t ∧ t ≤ a+J) (q : a < u ∧ u ≤ a+J)
    (h : reduceTime J t = reduceTime J u) : t = u := by
  obtain ⟨k,r⟩ := (reduceTime_iff hJ).mp h
  have j : (0:ℝ) < J := by exact_mod_cast hJ
  rcases lt_trichotomy k 0 with l|rfl|g
  · have m : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right m j.le]
  · simpa using r
  · have m : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right m j.le]

theorem cycleTime_unique (hJ : 0 < J) (p : a < t ∧ t ≤ a+J) :
    cycleTime J a (reduceTime J t) = t := by
  refine reduceTime_inj hJ (cycleTime_fits hJ a (reduceTime_rng hJ t)) p ?_
  rw [cycleTime_reduce hJ,reduceTime_id (reduceTime_rng hJ _)]

theorem cycleTime_translate (hJ : 0 < J) (a s : ℝ) : ∃ k : ℤ, cycleTime J a s = s + k*J :=
  (reduceTime_iff hJ).mp (cycleTime_reduce hJ _ _)

theorem cycleTime_inj (hJ : 0 < J) (a : ℝ) (p : 0 ≤ s ∧ s < J) (q : 0 ≤ t ∧ t < J)
    (e : cycleTime J a s = cycleTime J a t) : s = t := by
  have := congrArg (reduceTime J) e
  rwa [cycleTime_reduce hJ,cycleTime_reduce hJ,reduceTime_id p,reduceTime_id q] at this

def corner (V : Box) : Site := (V.x1,V.x2)

def alignUnit (d : ℕ) (V : Box) (u : Unit1) : Unit1 := ⟨lf d (corner V) u.x,u.a,u.a'⟩

def alignTimed (d J : ℕ) (V : Box) (p : Timed) : Timed :=
  ⟨cycleTime J V.t0 p.t,p.us.map (alignUnit d V),p.pin⟩

namespace Place
variable (h : Place d J V)
include h

theorem pos : 0 < d := lt_of_lt_of_le (by decide) h.hd

def frame (h : Place d J V) : Box :=
  {V with L1 := d, L2 := d, len := J, hlen := by exact_mod_cast h.hJ}

theorem sub : V.sites ⊆ h.frame.sites ∧ h.frame.t0 ≤ V.t0 ∧ V.t1 ≤ h.frame.t1 := by
  refine ⟨?_,le_rfl,add_le_add_left h.short.le V.t0⟩
  intro x hx
  have i := h.l1
  have j := h.l2
  simp only [Box.sites,frame,Finset.mem_product,Finset.mem_Ico] at hx ⊢
  omega

theorem win {x : Site} (hx : x ∈ V.sites) : winS d x := by
  have := h.sites x hx
  unfold winS
  omega

theorem time {s : ℝ} (r : V.t0 < s ∧ s < V.t1) :
    cycleTime J V.t0 (reduceTime J s) = s :=
  cycleTime_unique h.hJ ⟨r.1,r.2.le.trans h.sub.2.2⟩

theorem unit {u : Unit1} (r : u.x ∈ V.sites) : alignUnit d V (reduceUnit d u) = u := by
  have e : lf d (corner V) (redT d u.x) = u.x := (lf_eq (p:=corner V) (x:=u.x) (z:=redT d u.x) h.pos (h.sub.1 r)).2 (red_red _)
  simp [alignUnit,reduceUnit,e]

theorem timed (g : Internal V U) {p : Timed} (hp : p ∈ U) :
    alignTimed d J V (reduceTimed d J p) = p := by
  have hh : p.us.map (alignUnit d V ∘ reduceUnit d) = p.us := by
    conv_rhs => rw [← List.map_id p.us]
    exact List.map_congr_left fun u hu => h.unit ((g p hp).2 u hu)
  simp only [alignTimed,reduceTimed,h.time (g p hp).1,List.map_map,hh]

theorem restore (g : Internal V U) :
    (U.map (reduceTimed d J)).map (alignTimed d J V) = U := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id U]
  exact List.map_congr_left (fun _ hp => h.timed g hp)

end Place

#print axioms cycleTime_fits
#print axioms cycleTime_reduce
#print axioms reduceTime_inj
#print axioms cycleTime_unique
#print axioms cycleTime_inj
#print axioms Place.sub
#print axioms Place.unit
#print axioms Place.timed
#print axioms Place.restore
end FH.P84A
