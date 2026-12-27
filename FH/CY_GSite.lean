/-
One-period site tracks. Sorting does not discard simultaneous actions at other sites.
-/
import FH.CY_GDecode
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

theorem Reads.index (h : Reads ω L) {u : Timed} (hu : u ∈ L) :
    ∃ i, toTimed (ω.2 i,ω.1.2.2 i) = u := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.Perm.mem_iff h |>.mp hu)
  obtain ⟨i,rfl⟩ := mem_acs'.mp ha
  exact ⟨i,rfl⟩

theorem Reads.off (h : Reads ω L) (hz : z ∉ (tbox d 1).sites) : TV (chron L) z = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨u,hu,v,hv,rfl,rfl⟩ := FH.R4.mem_TV.mp (FH.R4.mem_TV_chron.mp hq)
  obtain ⟨i,rfl⟩ := h.index hu
  obtain ⟨x,hx,he⟩ := base_unit hv
  exact hz (he ▸ (show base x ∈ (tbox d 1).sites from dom_mem _))

theorem Reads.track (h : Reads ω L) (hd : 2 ≤ d) (k : Can J ω) (x : Pl d) :
    Seg ω x 0 J 0 (TV (chron L) (base x)) := by
  refine ⟨FH.R4.srt_chron (h.one hd k _) (h.dst k _),fun q hq => ?_,fun i _ hi => ?_⟩
  · obtain ⟨u,hu,v,hv,he,rfl⟩ := FH.R4.mem_TV.mp (FH.R4.mem_TV_chron.mp hq)
    obtain ⟨i,rfl⟩ := h.index hu
    obtain ⟨y,hy,hy'⟩ := base_unit hv
    have : y = x := base_inj (hy'.trans he)
    subst y
    have hk := tu_of_unit hd (k.gd i) hy
    refine ⟨i,k.tm i,?_,?_,?_,?_⟩
    all_goals simp [FH.R6.At,inL,outL,hk,toTimed]
  · have ht : toTimed (ω.2 i,ω.1.2.2 i) ∈ L :=
      (List.Perm.mem_iff h).mpr (List.mem_map.mpr ⟨_,mem_acs'.mpr ⟨i,rfl⟩,rfl⟩)
    refine ⟨_,FH.R4.mem_TV_chron.mpr (FH.R4.mem_TV.mpr ⟨_,ht,⟨base x,inL ω x i,outL ω x i⟩,
      ?_,rfl,rfl⟩),?_⟩
    · exact List.mem_map.mpr ⟨_,at_mem hi,rfl⟩
    · simp [toTimed]

#print axioms Reads.track
end FH.CY.GT
