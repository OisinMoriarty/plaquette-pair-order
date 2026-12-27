/-
Each physical action is represented at each touched site, and conversely.
-/
import FH.Cut_Dst
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Marked
open FH.R6 FH.RiskH.Bridge Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {Q : Box} {g : ℝ} {V : CbB d J} {e : ExB d J}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)

variable {U : List Timed}

theorem fromOrd (hr : Rok V.1 e) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (ht : ts ∈ Ti V.1 J n) (w : SeamW V.1 J d) {u : Timed} (hu : u ∈ rawM V e U ev ts σ)
    {v : Unit1} (hv : v ∈ u.us) :
    ∃ A ∈ acs (filled V G e ev w ts), inT V.1 J A.1 ∧
      (tp d v.x,v.a,v.a') ∈ uo A.2 ∧ u.t = liftClock V.1 J A.1 := by
  rcases rawM_mem.mp hu with h|h
  · obtain ⟨A,hA,hT,hV,he⟩ := inside_unit hr ht w h hv
    exact ⟨A,filled_mem.mpr (.inl (joined_mem.mp hA)),hT,hV,he⟩
  · obtain ⟨A,hA,rfl⟩ := List.mem_map.mp (List.Perm.mem_iff hU |>.mp h)
    exact ⟨A,filled_mem.mpr (.inr hA),(marks_in hG hA).1,(unit_data hG hA hv).2,rfl⟩

theorem fromTor (hr : Rok V.1 e) (hU : Units V.1 G U) (hx : x ∈ V.1.sites)
    {A : ℝ × Ac d} (hA : A ∈ acs (filled V G e ev w ts)) (ht : inT V.1 J A.1)
    {a b : Letter} (hu : (tp d x,a,b) ∈ uo A.2) (σ : Equiv.Perm (Fin n)) :
    ∃ u ∈ rawM V e U ev ts σ, ∃ v ∈ u.us, v.x = x ∧ u.t = liftClock V.1 J A.1 := by
  rcases filled_mem.mp hA with h|h
  · obtain ⟨u,hu,v,hv,he,ht'⟩ := unit_inside (ev:=ev) (w:=w) (ts:=ts) hr hx (joined_mem.mpr h) ht hu σ
    exact ⟨u,rawM_mem.mpr (.inl hu),v,hv,he,ht'⟩
  · refine ⟨unitOf V.1 J A,rawM_mem.mpr (.inr ((List.Perm.mem_iff hU).mpr
      (List.mem_map.mpr ⟨A,h,rfl⟩))),⟨representative V.1 (tp d x),a,b⟩,?_,rep_tp hx,rfl⟩
    exact List.mem_map.mpr ⟨_,hu,rfl⟩

theorem period (h : adC P g V.1 e) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (hx : x ∈ V.1.sites) (σ : Equiv.Perm (Fin n)) :
    Period V.1 J (filled V G e ev w ts) (tp d x) (TV (chron (rawM V e U ev ts σ)) x) := by
  refine ⟨rawM_srt h hG hU ht hf hc σ x,fun q hq => ?_,fun i hi ha => ?_⟩
  · obtain ⟨u,hu,v,hv,rfl,rfl⟩ := FH.R4.mem_TV.mp (FH.R4.mem_TV_chron.mp hq)
    obtain ⟨A,hA,hT,hU,he⟩ := fromOrd h.1 hG hU ht w hu hv
    obtain ⟨i,rfl⟩ := mem_acs'.mp hA
    have hk := tu_of_unit (width V).2.2 (hc.gd i) hU
    refine ⟨i,hT,?_,he,?_,?_⟩
    all_goals simp [FH.R6.At,inL,outL,hk]
  · obtain ⟨u,hu,v,hv,he,hT⟩ := fromTor (ev:=ev) (w:=w) (ts:=ts) h.1 hU hx
      (mem_acs'.mpr ⟨i,rfl⟩) hi (at_mem ha) σ
    exact ⟨_,FH.R4.mem_TV_chron.mpr (FH.R4.mem_TV.mpr ⟨u,hu,v,hv,he,rfl⟩),hT⟩

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.period

