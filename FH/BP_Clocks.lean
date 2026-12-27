/-
FH.BP_Clocks. The candidate clock is a list of marked free times and separated cap slots. This includes both conventions on the time faces.
-/
import FH.BP_Interior
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open Classical
variable {Q R : Box} {fl : FreeList} {G : Graph} {lam : Record} {rk : RankRule}

def times (rk : RankRule) (R : Box) (G : Graph) := (capsOf rk R G).map (·.t)

theorem clock_eq (ok : Valid Q lam G fl) (rk : RankRule) (R : Box) :
    (recd rk Q lam G fl R).clock = (marks R fl).map (fl.2.1) ++ times rk R G := by
  have f : ∀ a ∈ (recd rk Q lam G fl R).acts, decide (a.kind ≠ .added) = true := by
    intro a ha
    rcases List.mem_append.mp (show a ∈ halves R fl ++ capsOf rk R G from ha) with h|h
    · simp [(W.half_ok ok.1 h).1]
    obtain ⟨i,_,rfl⟩ := W.mem_capsOf h
    simp [capOf]
  rw [Record.clock,List.filter_eq_self.mpr f]
  change (halves R fl ++ capsOf rk R G).map _ = _
  rw [List.map_append,all_half_times]
  rfl

def base (R : Box) (G : Graph) (i : Fin G.E) :=
  baseOf R (if (G.node (G.edge i).hd).In R then G.node (G.edge i).hd else G.node (G.edge i).tl)

theorem cap_slot (rk : RankRule) (G : Graph) (R : Box) (i : Fin G.E) :
    (capOf rk R G i).t = capTime R (base R G i) (rk R G i) := rfl

theorem mem_times {t : ℝ} (h : t ∈ times rk R G) :
    ∃ i, Crossing R G i ∧ t = capTime R (base R G i) (rk R G i) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,m,rfl⟩ := W.mem_capsOf ha
  exact ⟨i,m,rfl⟩

theorem times_slots (h : Room Q R) (g : U.GraphOk Q G) (hr : RankOk rk)
    (hx : B.Excl R) (hl : 1 < R.len) (hs : 0 < R.s) (hd : R.s ≤ Q.s) (n : narrow R G) :
    ∀ t ∈ times rk R G, t ∈ slots Q := by
  intro t mt
  obtain ⟨i,m,rfl⟩ := mem_times mt
  have r := ((hr R G n).1 i m).2
  obtain ⟨a,b⟩ := (W.cap_ok g.toGraphOk g.base m r).2.2.2.2 hx hl
  rw [cap_slot] at a b
  exact slot_mem hs hd r (by linarith [h.lo]) (by linarith [h.hi])

def sep (R : Box) : ℝ := η / (2 * (Ms R.s + 1))

theorem sep_pos (R : Box) : 0 < sep R := by unfold sep η; positivity

theorem disjoint_caps (hr : RankOk rk) (n : narrow R G)
    {i j : Fin G.E} (hi : Crossing R G i) (hj : Crossing R G j) (hij : i ≠ j) :
    sep R ≤ |(capOf rk R G i).t - (capOf rk R G j).t| := by
  obtain ⟨h1,h2⟩ := (hr R G n).1 i hi
  obtain ⟨h3,h4⟩ := (hr R G n).1 j hj
  have neq : (base R G i,rk R G i) ≠ (base R G j,rk R G j) :=
    fun e => hij ((hr R G n).2 i j hi hj (congrArg Prod.snd e))
  exact B.B_3_4 R _ _ _ _ h1 h2 h3 h4 neq

theorem caps_gap (hr : RankOk rk) (n : narrow R G) {t u : ℝ} (ht : t ∈ times rk R G)
    (hu : u ∈ times rk R G) (ne : t ≠ u) : sep R ≤ |t-u| := by
  obtain ⟨i,hi,rfl⟩ := mem_times ht
  obtain ⟨j,hj,rfl⟩ := mem_times hu
  exact disjoint_caps hr n hi hj (by rintro rfl; contradiction)

theorem time_unique (hr : RankOk rk) (n : narrow R G) : (times rk R G).Nodup := by
  unfold times capsOf
  rw [List.map_map]
  refine List.Nodup.map_on ?_ ((List.nodup_finRange _).filter _)
  intro i hi j hj e
  by_contra ne
  have k := disjoint_caps hr n (i:=i) (j:=j) (by simpa using (List.mem_filter.mp hi).2)
    (by simpa using (List.mem_filter.mp hj).2) ne
  change (capOf rk R G i).t = (capOf rk R G j).t at e
  rw [e,sub_self,abs_zero] at k
  exact (sep_pos R).not_ge k

theorem clock_unique (hr : RankOk rk) (n : narrow R G) (ok : Valid Q lam G fl)
    (ts : StrictMono fl.2.1) (av : ∀ i, fl.2.1 i ∉ slots Q)
    (m : ∀ t ∈ times rk R G, t ∈ slots Q) :
    (recd rk Q lam G fl R).clock.Nodup := by
  rw [clock_eq ok,List.nodup_append]
  refine ⟨(marks_distinct R fl).map ts.injective,time_unique hr n,?_⟩
  intro x hx y hy e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact av i (e.symm ▸ m y hy)

#print axioms clock_unique
#print axioms times_slots
#print axioms caps_gap
end FH.BP
