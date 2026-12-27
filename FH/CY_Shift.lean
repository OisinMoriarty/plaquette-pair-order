/-
Translate clean histories into the chart used in the concrete potential.
-/
import FH.CY_Concrete
import FH.KG_Shift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.C13 FH.HX.Cu
variable {Y : Finset Cell} {H : History} {A : FHG.Marks}
  {a : Timed} {s t : ℝ} {u : Unit1} {w v : Word} {x y : Site}
  {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres l : List Timed}

open FH.KG

theorem shift_event {B : Finset Site} {e : FreeEvent} (z : Site) (h : e.ok B) :
    (shE z e).ok (B.image (R3.eAdd z)) := by
  cases e with
  | pin x a b => exact ⟨Finset.mem_image_of_mem _ h.1,h.2⟩
  | move x o a b i k =>
    rw [shE,FreeEvent.ok,nbr_sh]
    exact ⟨Finset.mem_image_of_mem _ h.1,Finset.mem_image_of_mem _ h.2.1,h.2.2⟩

theorem shift_run (z : Site) (j : ℤ) (pres : List Timed) (ts : Fin n → ℝ)
    (ev : Fin n → FreeEvent) :
    allActs (pres.map (R3.tmap (R3.eAdd z) j)) (fun i => ts i + j) (fun i => shE z (ev i)) =
      (allActs pres ts ev).map (R3.tmap (R3.eAdd z) j) := by
  unfold allActs
  rw [←chron_sh,List.map_append,List.map_ofFn]
  congr 3;funext i;simp only [Function.comp,R3.tmap,units_sh,pin_sh]

theorem clean_shift (c : Clean Y H A) (z : Site) (j : ℤ) :
    Clean (shiftCells z j Y) (H.shift z j) (FH.R6.mkS z j A) := by
  obtain ⟨p,pres,n,ts,ev,e,r⟩ := c
  have k : (H.shift z j).acts =
      allActs (pres.map (R3.tmap (R3.eAdd z) j)) (fun i => ts i + j) (fun i => shE z (ev i)) := by
    rw [shift_run,←e];rfl
  refine ⟨?_,_,_,_,_,k,?_,?_,?_,?_,?_⟩
  · intro q
    obtain ⟨a,ha,pi,u,hu,x,hx,s,t⟩ := q
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    change (y.1.1+z.1,y.1.2+z.2) = (v.x.1+z.1,v.x.2+z.2) at s
    have sy : y.1 = v.x := Prod.ext (add_right_cancel (Prod.mk.inj s).1) (add_right_cancel (Prod.mk.inj s).2)
    change b.t + j ∈ cellTime (y.2 + j) at t
    exact p ⟨b,hb,pi,v,hv,y,hy,sy,by simp [cellTime] at t ⊢; exact ⟨t.1,by linarith [t.2]⟩⟩
  · obtain ⟨v,hv⟩ := r.run
    rw [shift_run]
    exact ⟨_,(R3.run_map _ _ _ _).trans (by rw [hv];rfl)⟩
  · obtain ⟨B,hB⟩ := r.legal
    exact ⟨_,fun i => shift_event z (hB i)⟩
  · exact fun _ _ h => by simpa using add_lt_add_left (r.clock h) (j:ℝ)
  · intro i b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact fun h => r.fresh i a ha (add_right_cancel h)
  intro b hb v hv h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  change ((u.x.1+z.1,u.x.2+z.2),⌊a.t+j⌋) ∈ shiftCells z j Y at h
  rw [Int.floor_add_intCast] at h
  exact List.mem_map.mpr ⟨(u.x,a.t),r.visible a ha u hu (FH.R6.mem_shift.mp h),rfl⟩

#print axioms clean_shift
end FH.CY
