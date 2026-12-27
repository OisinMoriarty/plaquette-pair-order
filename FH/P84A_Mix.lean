/-
Separate the rotated action list into common exterior, inherited crossings and replaceable interior.
-/
import FH.P84A_Exterior
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {a b c t s u : ℝ}

open FH.DT
variable {i i' j : PA.KT d}

variable {y : Ev}

theorem ok_reduce (hd : 0 < d) (h : inP V y.1 y.2) :
    okT d (reduceFree d y.2) ↔ y.2.ok V.sites := by
  obtain ⟨t,u⟩ := y
  cases u with
  | pin x l r =>
    have h1 : x ∈ V.sites := h.1 ⟨x,l,r⟩ List.mem_cons_self
    simp [reduceFree,okT,FreeEvent.ok,red_bx hd x,h1]
  | move x o l r l' r' =>
    have h1 : x ∈ V.sites := h.1 ⟨x,l,l'⟩ List.mem_cons_self
    have h2 : nbr x o ∈ V.sites := h.1 ⟨nbr x o,r,r'⟩ (by simp [FreeEvent.units])
    simp [reduceFree,okT,FreeEvent.ok,red_bx hd x,h1,h2]

theorem map_ev (p : Place d J V) (h : inP V y.1 y.2) :
    alignTimed d J V (tmE (reduceEv d J y)) = tmE y := by
  have fix (x : Site) (hx : x ∈ V.sites) (z : Site) (e : redT d z = redT d x) :
      lf d (corner V) z = x :=
    (lf_eq (p:=corner V) (z:=z) (x:=x) p.pos (p.sub.1 hx)).mpr e
  have time := p.time h.2
  obtain ⟨t,u⟩ := y
  cases u with
  | pin x l r =>
    have h1 := fix x (h.1 ⟨x,l,r⟩ List.mem_cons_self) _ (red_red x)
    change cycleTime J V.t0 (reduceTime J t) = t at time
    simp [alignTimed,tmE,reduceEv,reduceFree,FreeEvent.units,FreeEvent.isPin,alignUnit,h1,time]
  | move x o l r l' r' =>
    have h1 := fix x (h.1 ⟨x,l,l'⟩ List.mem_cons_self) _ (red_red x)
    have h2 := fix (nbr x o) (h.1 ⟨nbr x o,r,r'⟩ (by simp [FreeEvent.units])) _
      (red_nbr (red_red x) o)
    change cycleTime J V.t0 (reduceTime J t) = t at time
    simp [alignTimed,tmE,reduceEv,reduceFree,FreeEvent.units,FreeEvent.isPin,alignUnit,h1,h2,time]

theorem part_internal (u : Internal V U) (i : ∀ y ∈ I, inP V y.1 y.2) :
    Internal V (U ++ I.map tmE) := by
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact u a h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact ⟨(i _ hy).2,(i _ hy).1⟩

def rest (d J : ℕ) (V : Box) (K : List Timed) (L : List Ev) :=
  (K ++ L.map tmE).map (alignTimed d J V)

structure Projection (d J : ℕ) (V : Box) (K : List Timed) (L : List Ev)
    (T U : List Timed) : Prop where
  valid : Regular d J T
  perm : (T.map (alignTimed d J V)).Perm (rest d J V K L ++ U)
  inside : Internal V U

namespace MixT
variable (m : MixT d J V L I ℓ)
include m

theorem subset (hy : y ∈ L) : y ∈ ℓ := m.perm.mem_iff.mpr (List.mem_append_left _ hy)

theorem legal_iff (hd : 0 < d) :
    legal d ℓ ↔ legal d L ∧ ∀ y ∈ I, y.2.ok V.sites := by
  constructor
  · intro g
    refine ⟨fun y hy => g _ (m.subset hy),fun y hy => (ok_reduce hd (m.kept _ hy)).mp ?_⟩
    exact g (reduceEv d J y) (m.perm.mem_iff.mpr
      (List.mem_append_right _ (List.mem_map_of_mem hy)))
  · rintro ⟨b,c⟩ y hy
    rcases List.mem_append.mp (m.perm.mem_iff.mp hy) with e|e
    · exact b y e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp e
    exact (ok_reduce hd (m.kept _ hz)).mpr (c _ hz)

theorem restore (p : Place d J V) :
    ((I.map (reduceEv d J)).map tmE).map (alignTimed d J V) = I.map tmE := by
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun y hy => map_ev p (m.kept _ hy))

theorem split (p : Place d J V)
    (a : (physical G).Perm (K ++ U.map (reduceTimed d J))) (b : Internal V U) :
    ((base G ℓ).map (alignTimed d J V)).Perm (rest d J V K L ++ (U ++ I.map tmE)) := by
  have k := (a.append (m.perm.map tmE)).map (alignTimed d J V)
  rw [List.map_append,List.map_append,List.map_append,List.map_append,
    List.map_append,p.restore b,m.restore p] at k
  unfold rest base
  rw [List.map_append,List.map_append]
  refine k.trans ?_
  rw [List.append_assoc,List.append_assoc,← List.append_assoc U,← List.append_assoc
    ((L.map tmE).map (alignTimed d J V))]
  exact ((List.perm_append_comm.append_right _).append_left _)

theorem project (p : Place d J V) (g : Based d J G)
    (a : (physical G).Perm (K ++ U.map (reduceTimed d J))) (b : Internal V U)
    (f : Generic J V G ℓ) (u : legal d ℓ) :
    Projection d J V K L (base G ℓ) (U ++ I.map tmE) :=
  ⟨regular p.hd g f m.order u,m.split p a b,part_internal b m.kept⟩

end MixT

#print axioms ok_reduce
#print axioms map_ev
#print axioms part_internal
#print axioms MixT.legal_iff
#print axioms MixT.restore
#print axioms MixT.split
#print axioms MixT.project
end FH.P84A
