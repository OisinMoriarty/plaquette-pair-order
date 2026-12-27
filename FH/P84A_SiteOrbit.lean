/-
The exact site list of the rotated marked period, with support on the selected spatial box.
-/
import FH.P84A_LocalOrder
import FH.P84A_Cycle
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
variable {Z : List En} {init f : Letter} {v : En}

theorem mem_primary :
    v ∈ TV (primary d T) x ↔
      ∃ p ∈ T, ∃ r ∈ p.us, redT d r.x = x ∧ v = (p.t,r.a,r.a',p.pin) := by
  rw [primary,mem_TV_chron,mem_TV]
  constructor
  · rintro ⟨a,ha,u,hu,e,rfl⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    exact ⟨p,hp,r,hr,e,rfl⟩
  · rintro ⟨p,hp,r,hr,e,rfl⟩
    exact ⟨_,List.mem_map_of_mem hp,_,List.mem_map_of_mem hr,e,rfl⟩

theorem primary_out (hd : 0 < d) (hx : x ∉ sites d) (T : List Timed) :
    TV (primary d T) x = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr (fun q h => ?_)
  obtain ⟨_,_,r,_,e,_⟩ := mem_primary.mp h
  exact hx (e ▸ red_bx hd r.x)

theorem mem_opening :
    v ∈ TV (opening d J V T) x ↔ ∃ p ∈ T, ∃ r ∈ p.us,
      lf d (corner V) r.x = x ∧ v = (cycleTime J V.t0 p.t,r.a,r.a',p.pin) := by
  rw [opening,mem_TV_chron,mem_TV]
  constructor
  · rintro ⟨a,ha,u,hu,e,rfl⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    exact ⟨p,hp,r,hr,e,rfl⟩
  · rintro ⟨p,hp,r,hr,e,rfl⟩
    exact ⟨_,List.mem_map_of_mem hp,_,List.mem_map_of_mem hr,e,rfl⟩

namespace Place
variable (h : Place d J V)
include h

theorem opening_out (hx : x ∉ h.frame.sites) (T : List Timed) :
    TV (opening d J V T) x = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr (fun q m => ?_)
  obtain ⟨_,_,r,_,e,_⟩ := mem_opening.mp m
  exact hx (e ▸ lf_mem (p:=corner V) h.pos r.x)

theorem list (g : Regular d J T) (hx : x ∈ h.frame.sites) :
    TV (opening d J V T) x = spin J V.t0 (TV (primary d T) (redT d x)) := by
  have f (z : Site) := lf_eq (p:=corner V) (x:=x) (z:=z) h.pos hx
  refine ((g.opened h).srt x).eq
    (spin_srt (fun _ m => g.times m) (g.standard.srt _) _) (fun q => ?_)
  change q ∈ TV (opening d J V T) x ↔ _
  rw [mem_opening,mem_spin]
  constructor
  · rintro ⟨p,hp,r,hr,e,rfl⟩
    exact ⟨_,mem_primary.mpr ⟨p,hp,r,hr,(f r.x).mp e,rfl⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨p,hp,r,hr,e,rfl⟩ := mem_primary.mp hv
    exact ⟨p,hp,r,hr,(f r.x).mpr e,rfl⟩

theorem rep (hx : x ∈ FH.P84A.sites d) :
    ∃ y ∈ h.frame.sites, redT d y = x :=
  ⟨lf d (corner V) x,lf_mem (p:=corner V) h.pos _,(red_lf (p:=corner V) h.pos _).trans (bx_red hx)⟩

end Place

#print axioms mem_primary
#print axioms primary_out
#print axioms mem_opening
#print axioms Place.opening_out
#print axioms Place.list
#print axioms Place.rep
end FH.P84A
