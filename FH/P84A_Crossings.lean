/-
A crossing contributes precisely the inherited half-action in the opened site fibre, including all seams.
-/
import FH.P84A_Expanded
import FH.P84A_Quiet
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {t : ℝ}

open FH.RiskF

variable {v : En}

def halvesT (d J : ℕ) (V : Box) (L : List Ev) := hv V (expanded d J L)

theorem covered_shift (hJ : 0 < J) {s : ℝ} {k : ℤ}
    (ht : covered J t) (hs : 0 ≤ s ∧ s < J) (e : t = s + k*J) :
    -2 ≤ k ∧ k ≤ 2 := by
  have f := eq_shift hJ (reduceTime_rng hJ t) hs ((epoch_eq J t).symm.trans e)
  rw [← f.2]
  exact periods_mem.mp (floor_in_periods hJ ht)

theorem Regular.free_entry (g : Regular d J T) (p : Place d J V) (hx : x ∈ V.sites)
    (ht : V.t0 < v.1 ∧ v.1 < V.t1) :
    v ∈ TV (chron (freeCopies d J T)) x ↔ v ∈ TV (opening d J V T) x := by
  have f (z : Site) := FH.DT.lf_eq (p:=corner V) (x:=x) (z:=z) p.pos (p.sub.1 hx)
  rw [mem_TV_chron,mem_TV,mem_opening]
  constructor
  · rintro ⟨a,ha,u,hu,e,rfl⟩
    obtain ⟨o,_,h'⟩ := List.mem_flatMap.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    have z := congrArg (redT d) e
    rw [shU_red] at z
    have t := p.time ht
    change cycleTime J V.t0 (reduceTime J (q.t + o.2.2 * J)) = q.t + o.2.2 * J at t
    rw [reduceTime_add p.hJ,reduceTime_id (g.time q hq)] at t
    exact ⟨q,hq,r,hr,(f _).mpr z,Prod.ext t.symm rfl⟩
  · rintro ⟨q,hq,r,hr,e,rfl⟩
    obtain ⟨k,hk⟩ := cycleTime_translate p.hJ V.t0 q.t
    have b := covered_shift p.hJ (p.covered ⟨ht.1.le,ht.2.le⟩) (g.time q hq) hk
    obtain ⟨o,ho,t,l⟩ := lift_unit (B:=2) (by norm_num) p.pos (g.range _ hq _ hr)
      (by norm_num; exact p.sites _ hx) ((f _).mp e) b
    refine ⟨moveTimed d J o q,List.mem_flatMap.mpr ⟨o,ho,List.mem_map_of_mem hq⟩,
      shU d o r,List.mem_map_of_mem hr,l,?_⟩
    simp only [moveTimed,shU,t,hk]

theorem half_info {a : Action} (e : a ∈ hv V L) :
    inB V a ∧ a.kind = .half := by
  obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp e
  obtain ⟨t,u⟩ := y
  cases u with
  | pin => simp [hv1] at hy
  | move =>
    simp only [hv1] at hy
    split_ifs at hy <;> simp at hy <;> rw [hy] <;> unfold inB <;> dsimp only <;> tauto

theorem half_internal (d J : ℕ) (V : Box) (L : List Ev) :
    Internal V ((halvesT d J V L).map toT) := by
  intro q hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  have e := (half_info ha).1
  exact ⟨e.2,fun r hr => by rw [List.mem_singleton.mp hr]; exact e.1⟩

namespace External
variable (b : External d J V K L) (p : Place d J V)
include b p

theorem none_inside : ∀ y ∈ expanded d J L, ¬inP V y.1 y.2 := by
  intro y hy g
  obtain ⟨o,_,h⟩ := List.mem_flatMap.mp hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact b.outside z hz ⟨_,g,(move_free_reduce _ _ p.hJ o z).trans
    (reduced_fixes (b.ok _ hz) (b.time hz))⟩

theorem crossing_fibre (hx : x ∈ V.sites) (ht : V.t0 < t ∧ t < V.t1) :
    fibre ((halvesT d J V L).map toT) x t =
      fibre ((L.map tmE).map (alignTimed d J V)) x t := by
  unfold halvesT fibre
  rw [al_half hx ht (b.none_inside p),expanded_tm]
  refine same_fibre (b.reg.free_separate p.pos p.hJ) (b.reg.opened p) (fun v e => ?_)
  exact b.reg.free_entry p hx (by rw [e];exact ht)

theorem core (hx : x ∈ V.sites) (ht : V.t0 < t ∧ t < V.t1) :
    fibre (rest d J V K L) x t = fibre ((halvesT d J V L).map toT) x t := by
  rw [rest,List.map_append,fibre_append,b.quiet p hx ⟨ht.1,ht.2.le⟩,List.nil_append,
    b.crossing_fibre p hx ht]

end External

#print axioms covered_shift
#print axioms Regular.free_entry
#print axioms half_info
#print axioms half_internal
#print axioms External.none_inside
#print axioms External.crossing_fibre
#print axioms External.core
end FH.P84A
