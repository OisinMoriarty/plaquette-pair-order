/-
For each site the ordinary list contains exactly the interior updates of the
canonical joined history, at their lifted times with both letters preserved.
-/
import FH.Proof_Actions
import FH.Proof_OneSite
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)


theorem tu_of_unit {A : Ac d} {z : Pl d} {a b : Letter} (hd : 2 ≤ d)
    (hg : gd A) (hu : (z,a,b) ∈ uo A) : tu A z = some (a,b) := by
  have hn := uo_nd hd hg
  unfold tu
  generalize uo A = L at hn hu ⊢
  induction L with
  | nil => contradiction
  | cons u l ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    rcases List.mem_cons.mp hu with rfl|hm
    · simp
    · have he : u.1 ≠ z := fun he => hn.1 (List.mem_map.mpr ⟨_,hm,he.symm⟩)
      rw [List.find?_cons_of_neg (by simp [he])]
      exact ih hn.2 hm

theorem inside_unit (hr : Rok V.1 e) (ht : ts ∈ Ti V.1 J n) (w : SeamW V.1 J d)
    {u : Timed} (hu : u ∈ raw V e ev ts σ) {v : Unit1} (hv : v ∈ u.us) :
    ∃ A ∈ acs (joined V e ev w ts), inT V.1 J A.1 ∧
      (tp d v.x,v.a,v.a') ∈ uo A.2 ∧ u.t = liftClock V.1 J A.1 := by
  rcases raw_mem.mp hu with ⟨m,hm,rfl⟩|⟨i,rfl⟩
  · obtain rfl := List.mem_singleton.mp hv
    obtain ⟨A,hA,hT,hU,he⟩ := (wall_to_ext V hr hm).2
    exact ⟨A,joined_mem.mpr (.inl hA),hT,hU,he⟩
  · refine ⟨_,joined_mem.mpr (.inr (adds_mem.mpr ⟨i,rfl⟩)),ht.2 i,?_,rfl⟩
    change (tp d v.x,v.a,v.a') ∈ uo (Sum.inl (redE0 d (ev i)) : Ac d)
    rw [red_units]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩

theorem unit_inside (hr : Rok V.1 e) (hx : x ∈ V.1.sites)
    {A : ℝ × Ac d} (hA : A ∈ acs (joined V e ev w ts)) (ht : inT V.1 J A.1)
    {a b : Letter} (hu : (tp d x,a,b) ∈ uo A.2) (σ : Equiv.Perm (Fin n)) :
    ∃ u ∈ raw V e ev ts σ, ∃ v ∈ u.us, v.x = x ∧ u.t = liftClock V.1 J A.1 := by
  rcases joined_mem.mp hA with hm|hm
  · obtain ⟨m,h₁,h₂,h₃⟩ := ext_to_wall V hr hx hm ht hu
    refine ⟨_,raw_mem.mpr (.inl ⟨m,h₁,rfl⟩),m.u,List.mem_singleton.mpr rfl,?_,h₃⟩
    rw [h₂]
  · obtain ⟨i,rfl⟩ := adds_mem.mp hm
    change (tp d x,a,b) ∈ uo (Sum.inl (redE0 d (ev i)) : Ac d) at hu
    rw [red_units] at hu
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hu
    refine ⟨_,raw_mem.mpr (.inr ⟨i,rfl⟩),v,hv,?_,rfl⟩
    exact tp_injOn V.1 (width V).1.le (width V).2.1.le (unit_mem (ev:=ev i) hv)
      hx (congrArg Prod.fst he)

theorem site_period (h : adC P g V.1 e) (ht : ts ∈ Ti V.1 J n)
    (hf : Fresh e ts) (hx : x ∈ V.1.sites)
    (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) (σ : Equiv.Perm (Fin n)) :
    Period V.1 J (joined V e ev w ts) (tp d x) (TV (chron (raw V e ev ts σ)) x) := by
  have hc := joined_can h.1 ht hf ev w
  refine ⟨raw_srt h ht hf ev σ x,fun q hq => ?_,fun i hi ha => ?_⟩
  · obtain ⟨u,hu,v,hv,rfl,rfl⟩ := FH.R4.mem_TV.mp (FH.R4.mem_TV_chron.mp hq)
    obtain ⟨A,hA,hT,hU,he⟩ := inside_unit h.1 ht w hu hv
    obtain ⟨i,rfl⟩ := mem_acs'.mp hA
    have hk := tu_of_unit (width V).2.2 (hc.gd i) hU
    refine ⟨i,hT,?_,he,?_,?_⟩
    all_goals simp [FH.R6.At,inL,outL,hk]
  · obtain ⟨u,hu,v,hv,he,hT⟩ := unit_inside h.1 hx (mem_acs'.mpr ⟨i,rfl⟩) hi (at_mem ha) σ
    exact ⟨_,FH.R4.mem_TV_chron.mpr (FH.R4.mem_TV.mpr ⟨u,hu,v,hv,he,rfl⟩),hT⟩

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.site_period
