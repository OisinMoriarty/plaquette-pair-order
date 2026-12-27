/-
The common exterior data have no projected graph actions in the active cylinder and no events at its upper face.
-/
import FH.P84A_Fibres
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

structure External (d J : ℕ) (V : Box) (K : List Timed) (L : List Ev) : Prop where
  dom : ∀ q ∈ K, ∀ r ∈ q.us, r.x ∈ sites d
  apart : Apart d J V K
  outside : ∀ y ∈ L, ¬InCut d J V y.1 y.2
  reg : Regular d J (L.map tmE)
  ok : legal d L
  upper : ∀ y ∈ L, y.1 ≠ reduceTime J V.t1

theorem MixT.free_reg (m : MixT d J V L I ℓ) (g : Regular d J (base G ℓ)) :
    Regular d J (L.map tmE) := by
  have mem (p : Timed) (hp : p ∈ L.map tmE) : p ∈ base G ℓ := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
    exact List.mem_append_right _ (List.mem_map_of_mem (m.subset hy))
  refine ⟨fun p hp => g.time _ (mem p hp),fun p hp => g.range _ (mem p hp),
    fun p hp => g.unit _ (mem p hp),?_⟩
  have a : (ℓ.map tmE).Pairwise (Different d) := (List.pairwise_append.mp g.sep).2.1
  have b := (m.perm.map tmE).pairwise a (fun q r hr z hz e => (q z hz r hr e.symm).symm)
  rw [List.map_append] at b
  exact (List.pairwise_append.mp b).1

theorem LocalCut.external (h : LocalCut d J V rk G A H K) (m : MixT d J V L I ℓ)
    (f : Generic J V G ℓ) (ok : legal d ℓ) : External d J V K L := by
  have r := regular h.place.hd h.old f m.order ok
  exact ⟨fun q hq => (h.old.info (h.before.mem_iff.mpr (List.mem_append_left _ hq))).2.1,
    h.outside,m.free,m.free_reg r,fun _ hy => ok _ (m.subset hy),fun _ hy => f.upper _ (m.subset hy)⟩

namespace External
variable (b : External d J V K L) (p : Place d J V)
include b

theorem time {y : Ev} (hy : y ∈ L) : 0 ≤ y.1 ∧ y.1 < J :=
  b.reg.time _ (List.mem_map_of_mem hy)

include p

theorem quiet (hx : x ∈ V.sites) (ht : V.t0 < t ∧ t ≤ V.t1) :
    fibre (K.map (alignTimed d J V)) x t = [] := by
  refine fibre_zero fun q hq r hr e eq => ?_
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  have k := congrArg (redT d) e
  simp only [alignUnit,FH.DT.red_lf p.pos,bx_red (b.dom y hy z hz)] at k
  obtain ⟨n,hn⟩ := cycleTime_translate p.hJ V.t0 y.t
  apply b.apart y hy z hz x hx k.symm n
  rw [← hn]
  change cycleTime J V.t0 y.t = t at eq
  rwa [eq]

theorem boundary (hx : x ∈ V.sites) : fibre (rest d J V K L) x V.t1 = [] := by
  have e : fibre ((L.map tmE).map (alignTimed d J V)) x V.t1 = [] := by
    refine fibre_zero fun q hq _ _ _ eq => ?_
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have h := congrArg (reduceTime J) eq
    simp only [alignTimed,tmE,cycleTime_reduce p.hJ,reduceTime_id (b.time hv)] at h
    exact b.upper v hv h
  rw [rest,List.map_append,fibre_append,b.quiet p hx ⟨ends V,le_rfl⟩,e,List.nil_append]

theorem still (r : Projection d J V K L T U) : Still V (opening d J V T) := by
  intro x hx
  rw [r.outside p (fun h => lt_irrefl _ h.2.2),b.boundary p hx]

end External

#print axioms MixT.free_reg
#print axioms LocalCut.external
#print axioms External.quiet
#print axioms External.boundary
#print axioms External.still
end FH.P84A
